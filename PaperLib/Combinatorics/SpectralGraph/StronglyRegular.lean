/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# Spectral Theory and Euclidean Representations of Strongly Regular Graphs

Spectral theory, orthogonal spectral projections, cosine sequences, and canonical unit-vector
Euclidean representations of strongly regular graphs on top of Mathlib's `SimpleGraph.IsSRGWith`,
TauCeti's `SimpleGraph.adjSpectrum` / `SimpleGraph.adjEigenvalues`
(`TauCeti.Combinatorics.SimpleGraph.Spectrum`, `TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic`),
and `PaperLib.Combinatorics.SpectralGraph.SpectralProjection`:

1. **Matrix identities, connectedness, and parameter bounds**:
   `A ^ 2 + (μ - ℓ) • A + (μ - k) • 1 = μ • J`; when `0 < μ` and `k + 1 < n`, `G` is connected and
   non-complete with `0 < k`, `ℓ + 1 < k`, `μ ≤ k`, and strictly positive discriminant
   `srgDiscriminant k ℓ μ = (ℓ - μ) ^ 2 + 4 * (k - μ) = (ℓ - μ + 2) ^ 2 + 4 * (k - ℓ - 1) > 0`.
2. **Exact eigenvalues and multiplicities**: `G.adjSpectrum` has support `{k, r, s}` with
   `s < r < k`, principal multiplicity `G.adjSpectrum.count k = 1`, multiplicity sum
   `1 + f + g = n`, trace identity `k + f * r + g * s = 0`, closed-form multiplicities, and
   `Module.finrank ℝ (G.adjEuclideanEigenspace θ) = G.adjSpectrum.count θ`.
3. **Explicit spectral projections and Euclidean representations**:
   `E_k = (1 / n) • J`, `E_θ = (1 / (θ - θ')) • (A - θ' • 1 - ((k - θ') / n) • J)`, distance-only
   entry formulas, canonical unit-vector representation `G.srgRep θ`, cosine sequence `(1, θ / k,
   (θ ^ 2 - ℓ * θ - k) / (k * (k - ℓ - 1)))`, eigenspace spanning, neighborhood sum
   `∑ y ∈ G.neighborFinset x, G.srgRep θ y = θ • G.srgRep θ x`, and Gram matrix PSD + rank bound.
4. **Concrete `[Nontrivial]` witnesses**: `cycleGraph 4` (`μ = k`) and `cycleGraph 5` (`μ < k`).

## Main declarations

- `SimpleGraph.IsSRGWith.adjMatrix_sq_add_smul_adjMatrix`, `SimpleGraph.IsSRGWith.ne_top`,
  `SimpleGraph.IsSRGWith.connected`, `SimpleGraph.IsSRGWith.k_pos`,
  `SimpleGraph.IsSRGWith.add_one_lt_k`, `SimpleGraph.IsSRGWith.μ_le_k`,
  `SimpleGraph.IsSRGWith.param_eq_real`.
- `SimpleGraph.srgDiscriminant`, `SimpleGraph.srgEigPos`, `SimpleGraph.srgEigNeg`,
  `SimpleGraph.IsSRGWith.srgDiscriminant_pos`, `SimpleGraph.IsSRGWith.srgEigNeg_lt_srgEigPos`,
  `SimpleGraph.IsSRGWith.srgEigPos_lt_k`, `SimpleGraph.IsSRGWith.count_adjSpectrum_k`,
  `SimpleGraph.IsSRGWith.adjSpectrum_eq`, `SimpleGraph.IsSRGWith.sum_count_adjSpectrum`,
  `SimpleGraph.IsSRGWith.trace_count_adjSpectrum_eq`,
  `SimpleGraph.IsSRGWith.count_adjSpectrum_srgEigPos_eq_div`,
  `SimpleGraph.IsSRGWith.count_adjSpectrum_srgEigPos_eq`,
  `SimpleGraph.IsSRGWith.count_adjSpectrum_srgEigNeg_eq_div`,
  `SimpleGraph.IsSRGWith.count_adjSpectrum_srgEigNeg_eq`,
  `SimpleGraph.IsSRGWith.count_adjSpectrum_srgEigPos_pos`,
  `SimpleGraph.IsSRGWith.count_adjSpectrum_srgEigNeg_pos`,
  `SimpleGraph.IsSRGWith.mem_adjSpectrum_iff`,
  `SimpleGraph.finrank_adjEuclideanEigenspace_eq_count_adjSpectrum`.
- `SimpleGraph.IsSRGWith.spectralProj_k`, `SimpleGraph.IsSRGWith.spectralProj_eq`,
  `SimpleGraph.IsSRGWith.spectralProj_diag`, `SimpleGraph.IsSRGWith.spectralProj_diag_pos`,
  `SimpleGraph.IsSRGWith.spectralProj_apply_of_adj`,
  `SimpleGraph.IsSRGWith.spectralProj_apply_of_ne_of_not_adj`,
  `SimpleGraph.IsSRGWith.spectralProj_apply_of_ne_of_not_adj_eq`.
- `SimpleGraph.srgRep`, `SimpleGraph.srgRep_mem_adjEuclideanEigenspace`, `SimpleGraph.inner_srgRep`,
  `SimpleGraph.IsSRGWith.inner_srgRep_self`, `SimpleGraph.IsSRGWith.inner_srgRep_of_adj`,
  `SimpleGraph.IsSRGWith.inner_srgRep_of_ne_of_not_adj`,
  `SimpleGraph.IsSRGWith.inner_srgRep_of_ne_of_not_adj_eq`, `SimpleGraph.span_range_srgRep`,
  `SimpleGraph.IsSRGWith.span_range_srgRep`, `SimpleGraph.sum_neighborFinset_srgRep`,
  `SimpleGraph.posSemidef_gram_srgRep`, `SimpleGraph.rank_gram_srgRep_le`.
- `SimpleGraph.srgEigPos_two_zero_two`, `SimpleGraph.srgEigNeg_two_zero_two`,
  `SimpleGraph.adjSpectrum_cycleGraph_four`,
  `SimpleGraph.count_adjSpectrum_cycleGraph_four_zero`,
  `SimpleGraph.count_adjSpectrum_cycleGraph_four_neg_two`,
  `SimpleGraph.isSRGWith_cycleGraph_five`, `SimpleGraph.adjSpectrum_cycleGraph_five`,
  `SimpleGraph.count_adjSpectrum_cycleGraph_five_pos`,
  `SimpleGraph.count_adjSpectrum_cycleGraph_five_neg`.

## References

* Valentino Smaldore, *Bent functions and strongly regular graphs*, arXiv:2212.11325 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

private lemma exists_nonadj_of_ne_top {V : Type*} {G : SimpleGraph V} (hntop : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h; push Not at h
  exact hntop (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)

/-! ### 1. Matrix Identities, Connectedness, and Parameter Bounds -/

section MatrixAndConnectedness

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- The quadratic adjacency matrix identity of a strongly regular graph with parameters
`(n, k, ℓ, μ)` over any ring `R`:
`A ^ 2 + (μ - ℓ) • A + (μ - k) • 1 = μ • J`. -/
theorem IsSRGWith.adjMatrix_sq_add_smul_adjMatrix [DecidableEq V] (R : Type*) [Ring R]
    (hG : G.IsSRGWith n k ℓ μ) :
    (G.adjMatrix R) ^ 2 + ((μ : R) - (ℓ : R)) • G.adjMatrix R + ((μ : R) - (k : R)) • 1 =
      (μ : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  have hC : Gᶜ.adjMatrix R = Matrix.of (fun _ _ ↦ (1 : R)) - 1 - G.adjMatrix R := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [adjMatrix_apply]
    · by_cases hadj : G.Adj u v <;>
        simp [adjMatrix_apply, compl_adj, Matrix.one_apply_ne huv, huv, hadj]
  have hsq := hG.matrix_eq (α := R)
  rw [hC, ← Nat.cast_smul_eq_nsmul R k, ← Nat.cast_smul_eq_nsmul R ℓ,
    ← Nat.cast_smul_eq_nsmul R μ] at hsq
  ext u v
  have huv := congrArg (fun M : Matrix V V R ↦ M u v) hsq
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    smul_eq_mul, mul_sub, sub_mul, mul_one] at huv ⊢
  rw [huv]; abel

/-- A strongly regular graph with `k + 1 < n` is not complete. -/
theorem IsSRGWith.ne_top (hG : G.IsSRGWith n k ℓ μ) (hkn : k + 1 < n) : G ≠ ⊤ := by
  intro htop; subst htop
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [hG.card]; omega)
  have hreg := hG.regular v
  have htopdeg : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by classical simp
  rw [htopdeg, hG.card] at hreg; omega

/-- A strongly regular graph with `0 < μ` and `k + 1 < n` is connected (indeed of diameter `2`). -/
theorem IsSRGWith.connected (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [hG.card]; omega)
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · obtain ⟨⟨w, hwu, hwv⟩⟩ :=
        Fintype.card_pos_iff.mp (show 0 < Fintype.card (G.commonNeighbors u v) by
          rw [hG.of_not_adj huv hadj]; exact hμ)
      exact hwu.reachable.trans hwv.symm.reachable

/-- A strongly regular graph with `0 < μ` and `k + 1 < n` has positive valency `0 < k`. -/
theorem IsSRGWith.k_pos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) : 0 < k := by
  obtain ⟨u, v, huv, hnuv⟩ := exists_nonadj_of_ne_top (hG.ne_top hkn)
  obtain ⟨⟨w, hwu, _⟩⟩ :=
    Fintype.card_pos_iff.mp (show 0 < Fintype.card (G.commonNeighbors u v) by
      rw [hG.of_not_adj huv hnuv]; exact hμ)
  have hdeg : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hwu⟩
  rwa [hG.regular u] at hdeg

/-- A strongly regular graph with `0 < μ` and `k + 1 < n` satisfies `ℓ + 1 < k`. -/
theorem IsSRGWith.add_one_lt_k (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    ℓ + 1 < k := by
  have hpos : 0 < k * (k - ℓ - 1) := by
    rw [IsSRGWith.param_eq G hG (by omega : 0 < n)]; exact Nat.mul_pos (by omega) hμ
  have hsub : 0 < k - ℓ - 1 := Nat.pos_of_mul_pos_left hpos
  omega

/-- A strongly regular graph with `k + 1 < n` satisfies `μ ≤ k`. -/
theorem IsSRGWith.μ_le_k (hG : G.IsSRGWith n k ℓ μ) (hkn : k + 1 < n) : μ ≤ k := by
  obtain ⟨u, v, huv, hnuv⟩ := exists_nonadj_of_ne_top (hG.ne_top hkn)
  rw [← hG.of_not_adj huv hnuv, ← hG.regular u]
  exact G.card_commonNeighbors_le_degree_left u v

/-- Real-cast parameter identity `k * (k - ℓ - 1) = (n - k - 1) * μ` for a strongly regular graph
with `0 < μ` and `k + 1 < n`. -/
theorem IsSRGWith.param_eq_real (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    (k : ℝ) * ((k : ℝ) - (ℓ : ℝ) - 1) = ((n : ℝ) - (k : ℝ) - 1) * (μ : ℝ) := by
  have hlk := hG.add_one_lt_k hμ hkn
  have hpar : ((k * (k - ℓ - 1) : ℕ) : ℝ) = (((n - k - 1) * μ : ℕ) : ℝ) := by
    exact_mod_cast IsSRGWith.param_eq G hG (by omega : 0 < n)
  have hksub : ((k - ℓ - 1 : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k - ℓ), Nat.cast_sub (by omega : ℓ ≤ k), Nat.cast_one]
  have hnsub : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
  push_cast at hpar; rwa [hksub, hnsub] at hpar

end MatrixAndConnectedness

/-! ### 2. Discriminant, Exact Eigenvalues, and Multiplicities -/

section SpectrumAndMultiplicities

/-- The discriminant `(ℓ - μ) ^ 2 + 4 * (k - μ)` of the quadratic equation satisfied by the
non-principal eigenvalues of a strongly regular graph with parameters `(n, k, ℓ, μ)`. -/
def srgDiscriminant (k ℓ μ : ℕ) : ℝ :=
  ((ℓ : ℝ) - (μ : ℝ)) ^ 2 + 4 * ((k : ℝ) - (μ : ℝ))

/-- Definitional expansion of `SimpleGraph.srgDiscriminant`. -/
theorem srgDiscriminant_def (k ℓ μ : ℕ) :
    srgDiscriminant k ℓ μ = ((ℓ : ℝ) - (μ : ℝ)) ^ 2 + 4 * ((k : ℝ) - (μ : ℝ)) := rfl

/-- Completed-square form of `srgDiscriminant`:
`srgDiscriminant k ℓ μ = (ℓ - μ + 2) ^ 2 + 4 * (k - ℓ - 1)`. -/
theorem srgDiscriminant_eq_sq_add (k ℓ μ : ℕ) :
    srgDiscriminant k ℓ μ =
      ((ℓ : ℝ) - (μ : ℝ) + 2) ^ 2 + 4 * ((k : ℝ) - (ℓ : ℝ) - 1) := by
  rw [srgDiscriminant_def]; ring

/-- Whenever `ℓ + 1 < k`, the discriminant `srgDiscriminant k ℓ μ` is strictly positive. -/
theorem srgDiscriminant_pos_of_add_one_lt {k ℓ μ : ℕ} (hlk : ℓ + 1 < k) :
    0 < srgDiscriminant k ℓ μ := by
  rw [srgDiscriminant_eq_sq_add]
  have h1 : (ℓ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hlk
  nlinarith [sq_nonneg ((ℓ : ℝ) - (μ : ℝ) + 2)]

/-- The larger non-principal eigenvalue `r = ((ℓ - μ) + √Δ) / 2` of a strongly regular graph with
parameters `(n, k, ℓ, μ)`. -/
noncomputable def srgEigPos (k ℓ μ : ℕ) : ℝ :=
  (((ℓ : ℝ) - (μ : ℝ)) + Real.sqrt (srgDiscriminant k ℓ μ)) / 2

/-- Definitional expansion of `SimpleGraph.srgEigPos`. -/
theorem srgEigPos_def (k ℓ μ : ℕ) :
    srgEigPos k ℓ μ = (((ℓ : ℝ) - (μ : ℝ)) + Real.sqrt (srgDiscriminant k ℓ μ)) / 2 := rfl

/-- The smaller non-principal eigenvalue `s = ((ℓ - μ) - √Δ) / 2` of a strongly regular graph with
parameters `(n, k, ℓ, μ)`. -/
noncomputable def srgEigNeg (k ℓ μ : ℕ) : ℝ :=
  (((ℓ : ℝ) - (μ : ℝ)) - Real.sqrt (srgDiscriminant k ℓ μ)) / 2

/-- Definitional expansion of `SimpleGraph.srgEigNeg`. -/
theorem srgEigNeg_def (k ℓ μ : ℕ) :
    srgEigNeg k ℓ μ = (((ℓ : ℝ) - (μ : ℝ)) - Real.sqrt (srgDiscriminant k ℓ μ)) / 2 := rfl

/-- Sum of the two non-principal eigenvalues: `r + s = ℓ - μ`. -/
@[simp, grind =]
theorem srgEigPos_add_srgEigNeg (k ℓ μ : ℕ) :
    srgEigPos k ℓ μ + srgEigNeg k ℓ μ = (ℓ : ℝ) - (μ : ℝ) := by
  rw [srgEigPos_def, srgEigNeg_def]; ring

/-- Difference of the two non-principal eigenvalues: `r - s = √(srgDiscriminant k ℓ μ)`. -/
@[simp, grind =]
theorem srgEigPos_sub_srgEigNeg (k ℓ μ : ℕ) :
    srgEigPos k ℓ μ - srgEigNeg k ℓ μ = Real.sqrt (srgDiscriminant k ℓ μ) := by
  rw [srgEigPos_def, srgEigNeg_def]; ring

/-- Product of the two non-principal eigenvalues: `r * s = μ - k` whenever the discriminant is
nonnegative. -/
theorem srgEigPos_mul_srgEigNeg {k ℓ μ : ℕ} (hΔ : 0 ≤ srgDiscriminant k ℓ μ) :
    srgEigPos k ℓ μ * srgEigNeg k ℓ μ = (μ : ℝ) - (k : ℝ) := by
  have hsq : Real.sqrt (srgDiscriminant k ℓ μ) ^ 2 = srgDiscriminant k ℓ μ := Real.sq_sqrt hΔ
  rw [srgEigPos_def, srgEigNeg_def]
  linear_combination -(1 / 4 : ℝ) * hsq - (1 / 4 : ℝ) * srgDiscriminant_def k ℓ μ

/-- Both `srgEigPos k ℓ μ` and `srgEigNeg k ℓ μ` satisfy the quadratic equation
`θ ^ 2 + (μ - ℓ) * θ + (μ - k) = 0` when the discriminant is nonnegative. -/
theorem srgEig_quad {k ℓ μ : ℕ} {θ : ℝ} (hΔ : 0 ≤ srgDiscriminant k ℓ μ)
    (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) :
    θ ^ 2 + ((μ : ℝ) - (ℓ : ℝ)) * θ + ((μ : ℝ) - (k : ℝ)) = 0 := by
  have hsum := srgEigPos_add_srgEigNeg k ℓ μ
  have hmul := srgEigPos_mul_srgEigNeg hΔ
  rcases hθ with rfl | rfl
  · linear_combination srgEigPos k ℓ μ * hsum - hmul
  · linear_combination srgEigNeg k ℓ μ * hsum - hmul

/-- Equivalent quadratic identity `θ ^ 2 - ℓ * θ - k = -μ * (θ + 1)` for `θ ∈ {r, s}`. -/
theorem srgEig_sq_sub_mul_sub {k ℓ μ : ℕ} {θ : ℝ} (hΔ : 0 ≤ srgDiscriminant k ℓ μ)
    (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) :
    θ ^ 2 - (ℓ : ℝ) * θ - (k : ℝ) = -(μ : ℝ) * (θ + 1) := by
  linarith [srgEig_quad hΔ hθ]

section NoDecidableEq

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- A strongly regular graph with `0 < μ` and `k + 1 < n` has strictly positive discriminant. -/
theorem IsSRGWith.srgDiscriminant_pos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    0 < srgDiscriminant k ℓ μ :=
  srgDiscriminant_pos_of_add_one_lt (hG.add_one_lt_k hμ hkn)

/-- For a strongly regular graph with `0 < μ` and `k + 1 < n`, `srgEigNeg k ℓ μ < srgEigPos k ℓ μ`.
-/
theorem IsSRGWith.srgEigNeg_lt_srgEigPos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    srgEigNeg k ℓ μ < srgEigPos k ℓ μ := by
  have hdiff : 0 < srgEigPos k ℓ μ - srgEigNeg k ℓ μ := by
    rw [srgEigPos_sub_srgEigNeg]; exact Real.sqrt_pos.mpr (hG.srgDiscriminant_pos hμ hkn)
  linarith

/-- For a strongly regular graph with `0 < μ` and `k + 1 < n`, `srgEigPos k ℓ μ < (k : ℝ)`. -/
theorem IsSRGWith.srgEigPos_lt_k (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    srgEigPos k ℓ μ < (k : ℝ) := by
  have hlk : (ℓ : ℝ) + 1 < (k : ℝ) := by exact_mod_cast hG.add_one_lt_k hμ hkn
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hG.k_pos hμ hkn)
  have hμR : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hμ
  have hrhs_pos : 0 < 2 * (k : ℝ) - (ℓ : ℝ) + (μ : ℝ) := by linarith
  have hlt : srgDiscriminant k ℓ μ < (2 * (k : ℝ) - (ℓ : ℝ) + (μ : ℝ)) ^ 2 := by
    rw [srgDiscriminant_def]
    nlinarith
  have hsqrt : Real.sqrt (srgDiscriminant k ℓ μ) < 2 * (k : ℝ) - (ℓ : ℝ) + (μ : ℝ) :=
    (Real.sqrt_lt' hrhs_pos).mpr hlt
  rw [srgEigPos_def]
  linarith

private lemma IsSRGWith.srgEigPos_nonneg_aux (hG : G.IsSRGWith n k ℓ μ) (hkn : k + 1 < n) :
    0 ≤ srgEigPos k ℓ μ := by
  have hμk : (μ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hG.μ_le_k hkn
  have hle : ((ℓ : ℝ) - (μ : ℝ)) ^ 2 ≤ srgDiscriminant k ℓ μ := by
    rw [srgDiscriminant_def]; linarith
  have habs : |(ℓ : ℝ) - (μ : ℝ)| ≤ Real.sqrt (srgDiscriminant k ℓ μ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
  rw [srgEigPos_def]
  linarith [neg_le_abs ((ℓ : ℝ) - (μ : ℝ))]

private lemma IsSRGWith.srgEigNeg_lt_neg_one_aux (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    srgEigNeg k ℓ μ < -1 := by
  have hlk : (ℓ : ℝ) + 1 < (k : ℝ) := by exact_mod_cast hG.add_one_lt_k hμ hkn
  have hlt : ((ℓ : ℝ) - (μ : ℝ) + 2) ^ 2 < srgDiscriminant k ℓ μ := by
    rw [srgDiscriminant_eq_sq_add]; linarith
  have hpos : 0 < Real.sqrt (srgDiscriminant k ℓ μ) :=
    Real.sqrt_pos.mpr (hG.srgDiscriminant_pos hμ hkn)
  have habs : |(ℓ : ℝ) - (μ : ℝ) + 2| < Real.sqrt (srgDiscriminant k ℓ μ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  rw [srgEigNeg_def]
  linarith [le_abs_self ((ℓ : ℝ) - (μ : ℝ) + 2)]

end NoDecidableEq

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The geometric multiplicity `Module.finrank ℝ (G.adjEuclideanEigenspace θ)` equals the
multiplicity `G.adjSpectrum.count θ` in TauCeti's `SimpleGraph.adjSpectrum`. -/
theorem finrank_adjEuclideanEigenspace_eq_count_adjSpectrum (G : SimpleGraph V)
    [DecidableRel G.Adj] (θ : ℝ) :
    Module.finrank ℝ (G.adjEuclideanEigenspace θ) = G.adjSpectrum.count θ := by
  rw [G.finrank_adjEuclideanEigenspace_eq_count_roots, G.adjSpectrum_eq_roots_charpoly]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

private lemma IsSRGWith.adjMatrix_cubic_eq_zero (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    (G.adjMatrix ℝ - (k : ℝ) • 1) *
        ((G.adjMatrix ℝ - srgEigPos k ℓ μ • 1) * (G.adjMatrix ℝ - srgEigNeg k ℓ μ • 1)) = 0 := by
  have hΔ := (hG.srgDiscriminant_pos hμ hkn).le
  have hquad : (G.adjMatrix ℝ - srgEigPos k ℓ μ • 1) *
      (G.adjMatrix ℝ - srgEigNeg k ℓ μ • 1) = (μ : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    have hmat := hG.adjMatrix_sq_add_smul_adjMatrix ℝ
    have hsum := srgEigPos_add_srgEigNeg k ℓ μ
    have hmul := srgEigPos_mul_srgEigNeg hΔ
    have hleft : (G.adjMatrix ℝ - srgEigPos k ℓ μ • 1) *
        (G.adjMatrix ℝ - srgEigNeg k ℓ μ • 1) =
        (G.adjMatrix ℝ) ^ 2 + ((μ : ℝ) - (ℓ : ℝ)) • G.adjMatrix ℝ + ((μ : ℝ) - (k : ℝ)) • 1 := by
      simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_smul,
        ← sq]
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(G.adjMatrix ℝ u v) * hsum + (1 : Matrix V V ℝ) u v * hmul
    rw [hleft, hmat]
  rw [hquad, Matrix.mul_smul, hG.regular.adjMatrix_sub_smul_one_mul_of_one, smul_zero]

private lemma IsSRGWith.mem_adjSpectrum_imp (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ ∈ G.adjSpectrum) :
    θ = (k : ℝ) ∨ θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ := by
  have : Nonempty V := (hG.connected hμ hkn).nonempty
  rw [G.mem_adjSpectrum_iff] at hθ
  let p : Polynomial ℝ :=
    (Polynomial.X - Polynomial.C (k : ℝ)) *
      ((Polynomial.X - Polynomial.C (srgEigPos k ℓ μ)) *
        (Polynomial.X - Polynomial.C (srgEigNeg k ℓ μ)))
  have hp : Polynomial.aeval (G.adjMatrix ℝ) p = 0 := by
    simpa only [p, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] using hG.adjMatrix_cubic_eq_zero hμ hkn
  have h0 := spectrum.subset_polynomial_aeval (G.adjMatrix ℝ) p ⟨θ, hθ, rfl⟩
  rw [hp, spectrum.zero_eq, Set.mem_singleton_iff] at h0
  simp only [p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero] at h0
  exact h0

/-- The principal eigenvalue `k` of a strongly regular graph with `0 < μ` and `k + 1 < n` has
multiplicity `1` in `G.adjSpectrum`. -/
theorem IsSRGWith.count_adjSpectrum_k (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    G.adjSpectrum.count (k : ℝ) = 1 := by
  have hcount : G.adjSpectrum.count (k : ℝ) =
      (Finset.univ.filter fun i ↦ G.adjEigenvalues i = (k : ℝ)).card := by
    rw [G.adjSpectrum_def, Multiset.count_map]
    simp_rw [eq_comm (a := (k : ℝ))]
    rw [← Finset.filter_val, Finset.card_val]
  rw [hcount, G.card_adjEigenvalues_eq_degree hG.regular,
    G.card_connectedComponent_eq_one_iff.mpr (hG.connected hμ hkn)]

/-- Exact multiset decomposition of `G.adjSpectrum` for a strongly regular graph with `0 < μ` and
`k + 1 < n`. -/
theorem IsSRGWith.adjSpectrum_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    G.adjSpectrum =
      Multiset.replicate 1 (k : ℝ) +
        Multiset.replicate (G.adjSpectrum.count (srgEigPos k ℓ μ)) (srgEigPos k ℓ μ) +
        Multiset.replicate (G.adjSpectrum.count (srgEigNeg k ℓ μ)) (srgEigNeg k ℓ μ) := by
  have hsr := hG.srgEigNeg_lt_srgEigPos hμ hkn
  have hrk := hG.srgEigPos_lt_k hμ hkn
  have hkr : (k : ℝ) ≠ srgEigPos k ℓ μ := hrk.ne'
  have hks : (k : ℝ) ≠ srgEigNeg k ℓ μ := (hsr.trans hrk).ne'
  have hrs : srgEigPos k ℓ μ ≠ srgEigNeg k ℓ μ := hsr.ne'
  ext θ
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h1 : θ = (k : ℝ)
  · subst h1; simp [hG.count_adjSpectrum_k hμ hkn, hkr.symm, hks.symm]
  · by_cases h2 : θ = srgEigPos k ℓ μ
    · subst h2; simp [hkr, hrs.symm]
    · by_cases h3 : θ = srgEigNeg k ℓ μ
      · subst h3; simp [hks, hrs]
      · have hnot : θ ∉ G.adjSpectrum := fun hm ↦ by
          rcases hG.mem_adjSpectrum_imp hμ hkn hm with rfl | rfl | rfl <;> contradiction
        simp [Multiset.count_eq_zero.mpr hnot, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- The multiplicities `1`, `f`, and `g` of `k`, `r`, and `s` sum to `n`. -/
theorem IsSRGWith.sum_count_adjSpectrum (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    1 + G.adjSpectrum.count (srgEigPos k ℓ μ) + G.adjSpectrum.count (srgEigNeg k ℓ μ) = n := by
  have hcard := congrArg Multiset.card (hG.adjSpectrum_eq hμ hkn)
  simp only [G.card_adjSpectrum, hG.card, Multiset.card_add, Multiset.card_replicate] at hcard
  exact hcard.symm

/-- The trace identity `k + f * r + g * s = 0` for a strongly regular graph with `0 < μ` and
`k + 1 < n`. -/
theorem IsSRGWith.trace_count_adjSpectrum_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    (k : ℝ) + (G.adjSpectrum.count (srgEigPos k ℓ μ) : ℝ) * srgEigPos k ℓ μ +
      (G.adjSpectrum.count (srgEigNeg k ℓ μ) : ℝ) * srgEigNeg k ℓ μ = 0 := by
  have hsum := congrArg Multiset.sum (hG.adjSpectrum_eq hμ hkn)
  have h0 : G.adjSpectrum.sum = 0 := by
    rw [G.adjSpectrum_def]
    exact G.sum_adjEigenvalues
  simp only [h0, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_one,
    one_mul] at hsum
  exact hsum.symm

/-- Multiplicity of `r = srgEigPos k ℓ μ` in terms of `r` and `s`:
`f = ((n - 1) * (-s) - k) / (r - s)`. -/
theorem IsSRGWith.count_adjSpectrum_srgEigPos_eq_div (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    (G.adjSpectrum.count (srgEigPos k ℓ μ) : ℝ) =
      (((n : ℝ) - 1) * (-srgEigNeg k ℓ μ) - (k : ℝ)) /
        (srgEigPos k ℓ μ - srgEigNeg k ℓ μ) := by
  have hdiff : srgEigPos k ℓ μ - srgEigNeg k ℓ μ ≠ 0 :=
    sub_ne_zero.mpr (hG.srgEigNeg_lt_srgEigPos hμ hkn).ne'
  have hsum : (1 : ℝ) + (G.adjSpectrum.count (srgEigPos k ℓ μ) : ℝ) +
      (G.adjSpectrum.count (srgEigNeg k ℓ μ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hG.sum_count_adjSpectrum hμ hkn
  have htr := hG.trace_count_adjSpectrum_eq hμ hkn
  rw [eq_div_iff hdiff]; linear_combination htr - srgEigNeg k ℓ μ * hsum

/-- Explicit closed-form multiplicity of `r = srgEigPos k ℓ μ`:
`f = (1 / 2) * ((n - 1) - (2 * k + (n - 1) * (ℓ - μ)) / √Δ)`. -/
theorem IsSRGWith.count_adjSpectrum_srgEigPos_eq (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    (G.adjSpectrum.count (srgEigPos k ℓ μ) : ℝ) =
      1 / 2 * (((n : ℝ) - 1) -
        (2 * (k : ℝ) + ((n : ℝ) - 1) * ((ℓ : ℝ) - (μ : ℝ))) /
          Real.sqrt (srgDiscriminant k ℓ μ)) := by
  have hsqrt : Real.sqrt (srgDiscriminant k ℓ μ) ≠ 0 :=
    (Real.sqrt_pos.mpr (hG.srgDiscriminant_pos hμ hkn)).ne'
  rw [hG.count_adjSpectrum_srgEigPos_eq_div hμ hkn, srgEigPos_sub_srgEigNeg, srgEigNeg_def]
  field_simp [hsqrt]; ring

/-- Multiplicity of `s = srgEigNeg k ℓ μ` in terms of `r` and `s`:
`g = ((n - 1) * r + k) / (r - s)`. -/
theorem IsSRGWith.count_adjSpectrum_srgEigNeg_eq_div (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    (G.adjSpectrum.count (srgEigNeg k ℓ μ) : ℝ) =
      (((n : ℝ) - 1) * srgEigPos k ℓ μ + (k : ℝ)) /
        (srgEigPos k ℓ μ - srgEigNeg k ℓ μ) := by
  have hdiff : srgEigPos k ℓ μ - srgEigNeg k ℓ μ ≠ 0 :=
    sub_ne_zero.mpr (hG.srgEigNeg_lt_srgEigPos hμ hkn).ne'
  have hsum : (1 : ℝ) + (G.adjSpectrum.count (srgEigPos k ℓ μ) : ℝ) +
      (G.adjSpectrum.count (srgEigNeg k ℓ μ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hG.sum_count_adjSpectrum hμ hkn
  have htr := hG.trace_count_adjSpectrum_eq hμ hkn
  rw [eq_div_iff hdiff]; linear_combination srgEigPos k ℓ μ * hsum - htr

/-- Explicit closed-form multiplicity of `s = srgEigNeg k ℓ μ`:
`g = (1 / 2) * ((n - 1) + (2 * k + (n - 1) * (ℓ - μ)) / √Δ)`. -/
theorem IsSRGWith.count_adjSpectrum_srgEigNeg_eq (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    (G.adjSpectrum.count (srgEigNeg k ℓ μ) : ℝ) =
      1 / 2 * (((n : ℝ) - 1) +
        (2 * (k : ℝ) + ((n : ℝ) - 1) * ((ℓ : ℝ) - (μ : ℝ))) /
          Real.sqrt (srgDiscriminant k ℓ μ)) := by
  have hsqrt : Real.sqrt (srgDiscriminant k ℓ μ) ≠ 0 :=
    (Real.sqrt_pos.mpr (hG.srgDiscriminant_pos hμ hkn)).ne'
  rw [hG.count_adjSpectrum_srgEigNeg_eq_div hμ hkn, srgEigPos_sub_srgEigNeg, srgEigPos_def]
  field_simp [hsqrt]; ring

/-- The larger non-principal eigenvalue `srgEigPos k ℓ μ` has strictly positive multiplicity. -/
theorem IsSRGWith.count_adjSpectrum_srgEigPos_pos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    0 < G.adjSpectrum.count (srgEigPos k ℓ μ) := by
  have hcast : (0 : ℝ) < (G.adjSpectrum.count (srgEigPos k ℓ μ) : ℝ) := by
    rw [hG.count_adjSpectrum_srgEigPos_eq_div hμ hkn]
    have hdiff : 0 < srgEigPos k ℓ μ - srgEigNeg k ℓ μ :=
      sub_pos.mpr (hG.srgEigNeg_lt_srgEigPos hμ hkn)
    have hs : srgEigNeg k ℓ μ < -1 := hG.srgEigNeg_lt_neg_one_aux hμ hkn
    have hknR : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hkn
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hG.k_pos hμ hkn)
    exact div_pos (by nlinarith) hdiff
  exact_mod_cast hcast

/-- The smaller non-principal eigenvalue `srgEigNeg k ℓ μ` has strictly positive multiplicity. -/
theorem IsSRGWith.count_adjSpectrum_srgEigNeg_pos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    0 < G.adjSpectrum.count (srgEigNeg k ℓ μ) := by
  have hcast : (0 : ℝ) < (G.adjSpectrum.count (srgEigNeg k ℓ μ) : ℝ) := by
    rw [hG.count_adjSpectrum_srgEigNeg_eq_div hμ hkn]
    have hdiff : 0 < srgEigPos k ℓ μ - srgEigNeg k ℓ μ :=
      sub_pos.mpr (hG.srgEigNeg_lt_srgEigPos hμ hkn)
    have hr : 0 ≤ srgEigPos k ℓ μ := hG.srgEigPos_nonneg_aux hkn
    have hknR : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hkn
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hG.k_pos hμ hkn)
    exact div_pos (by nlinarith) hdiff
  exact_mod_cast hcast

/-- Exact support of `G.adjSpectrum` for a strongly regular graph with `0 < μ` and `k + 1 < n`:
`θ ∈ G.adjSpectrum ↔ θ = k ∨ θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ`. -/
theorem IsSRGWith.mem_adjSpectrum_iff (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    (θ : ℝ) :
    θ ∈ G.adjSpectrum ↔ θ = (k : ℝ) ∨ θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ := by
  refine ⟨hG.mem_adjSpectrum_imp hμ hkn, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact Multiset.count_pos.mp (by rw [hG.count_adjSpectrum_k hμ hkn]; decide)
  · exact Multiset.count_pos.mp (hG.count_adjSpectrum_srgEigPos_pos hμ hkn)
  · exact Multiset.count_pos.mp (hG.count_adjSpectrum_srgEigNeg_pos hμ hkn)

end SpectrumAndMultiplicities

/-! ### 3. Explicit Spectral Projections and Euclidean Representations -/

section SpectralProjectionsAndRepresentations

variable {V : Type*} [Fintype V] [DecidableEq V]

section SRGProjections

variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

private lemma IsSRGWith.roots_toFinset_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    ((G.adjMatrix ℝ).charpoly).roots.toFinset = {(k : ℝ), srgEigPos k ℓ μ, srgEigNeg k ℓ μ} := by
  rw [← G.adjSpectrum_eq_roots_charpoly]
  ext θ
  simp [hG.mem_adjSpectrum_iff hμ hkn]

/-- The principal spectral projection of a strongly regular graph with `0 < μ` and `k + 1 < n`
equals `(1 / n) • J`. -/
theorem IsSRGWith.spectralProj_k (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    G.spectralProj (k : ℝ) = (1 / (n : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have hcnt : ((G.adjMatrix ℝ).charpoly).roots.count (k : ℝ) = 1 := by
    rw [← G.adjSpectrum_eq_roots_charpoly]
    exact hG.count_adjSpectrum_k hμ hkn
  let ones : V → ℝ := Function.const V 1
  obtain ⟨x₀⟩ := (hG.connected hμ hkn).nonempty
  have hones_ne : ones ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 x₀)
  have hones_eig : G.adjMatrix ℝ *ᵥ ones = (k : ℝ) • ones := by
    ext x; simp [ones, hG.regular x]
  have hdot : ones ⬝ᵥ ones = (n : ℝ) := by simp [ones, dotProduct, hG.card]
  ext u v
  rw [G.spectralProj_apply_of_count_roots_eq_one hcnt hones_ne hones_eig u v, hdot]
  simp [ones]

/-- Explicit matrix formula for the orthogonal spectral projection `G.spectralProj θ` onto a
non-principal eigenspace `θ ∈ {r, s}` (with companion non-principal eigenvalue `θ'`):
`E_θ = (1 / (θ - θ')) • (A - θ' • 1 - ((k - θ') / n) • J)`. -/
theorem IsSRGWith.spectralProj_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {θ θ' : ℝ}
    (hθ : (θ = srgEigPos k ℓ μ ∧ θ' = srgEigNeg k ℓ μ) ∨
      (θ = srgEigNeg k ℓ μ ∧ θ' = srgEigPos k ℓ μ)) :
    G.spectralProj θ =
      (1 / (θ - θ')) •
        (G.adjMatrix ℝ - θ' • (1 : Matrix V V ℝ) -
          (((k : ℝ) - θ') / (n : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  have hsr := hG.srgEigNeg_lt_srgEigPos hμ hkn
  have hrk := hG.srgEigPos_lt_k hμ hkn
  have hkr : (k : ℝ) ≠ srgEigPos k ℓ μ := hrk.ne'
  have hks : (k : ℝ) ≠ srgEigNeg k ℓ μ := (hsr.trans hrk).ne'
  have hrs : srgEigPos k ℓ μ ≠ srgEigNeg k ℓ μ := hsr.ne'
  have hsum1 := G.sum_spectralProj_eq_one
  have hsumA := G.sum_smul_spectralProj_eq_adjMatrix
  rw [hG.roots_toFinset_eq hμ hkn, Finset.sum_insert (by simp [hkr, hks]),
    Finset.sum_insert (by simp [hrs]), Finset.sum_singleton] at hsum1 hsumA
  have hEk := hG.spectralProj_k hμ hkn
  have hne : θ - θ' ≠ 0 := by
    rcases hθ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sub_ne_zero.mpr hrs
    · exact sub_ne_zero.mpr hrs.symm
  have hlin : (θ - θ') • G.spectralProj θ =
      G.adjMatrix ℝ - θ' • (1 : Matrix V V ℝ) -
        (((k : ℝ) - θ') / (n : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext u v
    have h1 := congrArg (fun M : Matrix V V ℝ ↦ M u v) hsum1
    have hA := congrArg (fun M : Matrix V V ℝ ↦ M u v) hsumA
    have hk := congrArg (fun M : Matrix V V ℝ ↦ M u v) hEk
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one] at h1 hA hk ⊢
    rcases hθ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linear_combination hA - srgEigNeg k ℓ μ * h1 - ((k : ℝ) - srgEigNeg k ℓ μ) * hk
    · linear_combination hA - srgEigPos k ℓ μ * h1 - ((k : ℝ) - srgEigPos k ℓ μ) * hk
  rw [← hlin, smul_smul, one_div_mul_cancel hne, one_smul]

private lemma IsSRGWith.exists_spectralProj_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) :
    ∃ θ' : ℝ, G.spectralProj θ =
      (1 / (θ - θ')) •
        (G.adjMatrix ℝ - θ' • (1 : Matrix V V ℝ) -
          (((k : ℝ) - θ') / (n : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  rcases hθ with rfl | rfl
  · exact ⟨srgEigNeg k ℓ μ, hG.spectralProj_eq hμ hkn (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨srgEigPos k ℓ μ, hG.spectralProj_eq hμ hkn (Or.inr ⟨rfl, rfl⟩)⟩

/-- Every diagonal entry of a non-principal spectral projection `G.spectralProj θ` equals
`G.adjSpectrum.count θ / n`. -/
theorem IsSRGWith.spectralProj_diag (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) (u : V) :
    G.spectralProj θ u u = (G.adjSpectrum.count θ : ℝ) / (n : ℝ) := by
  obtain ⟨θ', hE⟩ := hG.exists_spectralProj_eq hμ hkn hθ
  have hconst : ∀ w : V, G.spectralProj θ w w = G.spectralProj θ u u := fun w ↦ by
    have hw := congrArg (fun M : Matrix V V ℝ ↦ M w w) hE
    have hu := congrArg (fun M : Matrix V V ℝ ↦ M u u) hE
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq,
      adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte] at hw hu
    rw [hw, hu]
  have htr := G.trace_spectralProj_eq_count_roots θ
  rw [Matrix.trace] at htr
  simp only [Matrix.diag_apply, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hG.card] at htr
  rw [eq_div_iff (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0), mul_comm, htr,
    G.adjSpectrum_eq_roots_charpoly]

/-- Every diagonal entry of a non-principal spectral projection `G.spectralProj θ` is strictly
positive. -/
theorem IsSRGWith.spectralProj_diag_pos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) (u : V) :
    0 < G.spectralProj θ u u := by
  rw [hG.spectralProj_diag hμ hkn hθ u]
  refine div_pos (Nat.cast_pos.mpr ?_) (Nat.cast_pos.mpr (by omega))
  rcases hθ with rfl | rfl
  · exact hG.count_adjSpectrum_srgEigPos_pos hμ hkn
  · exact hG.count_adjSpectrum_srgEigNeg_pos hμ hkn

/-- For adjacent vertices `u` and `v`, the `(u, v)` entry of a non-principal spectral projection
`G.spectralProj θ` equals `(m_θ / n) * (θ / k)`. -/
theorem IsSRGWith.spectralProj_apply_of_adj (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ)
    {u v : V} (hadj : G.Adj u v) :
    G.spectralProj θ u v = ((G.adjSpectrum.count θ : ℝ) / (n : ℝ)) * (θ / (k : ℝ)) := by
  obtain ⟨θ', hE⟩ := hG.exists_spectralProj_eq hμ hkn hθ
  have hconst_adj : ∀ w : V, G.Adj u w → G.spectralProj θ w u = G.spectralProj θ u v := by
    intro w hw
    have hwu := congrArg (fun M : Matrix V V ℝ ↦ M w u) hE
    have huv := congrArg (fun M : Matrix V V ℝ ↦ M u v) hE
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply_ne hw.symm.ne, Matrix.one_apply_ne hadj.ne, adjMatrix_apply, hw.symm, hadj,
      ↓reduceIte] at hwu huv
    rw [hwu, huv]
  have hAE := congrArg (fun M : Matrix V V ℝ ↦ M u u) (G.adjMatrix_mul_spectralProj θ)
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hG.spectralProj_diag hμ hkn hθ u] at hAE
  have hsum : ∑ w : V, G.adjMatrix ℝ u w * G.spectralProj θ w u =
      (k : ℝ) * G.spectralProj θ u v := by
    have hterm : ∀ w : V, G.adjMatrix ℝ u w * G.spectralProj θ w u =
        if w ∈ G.neighborFinset u then G.spectralProj θ u v else 0 := fun w ↦ by
      by_cases hw : G.Adj u w
      · simp [adjMatrix_apply, hw, mem_neighborFinset, hconst_adj w hw]
      · simp [adjMatrix_apply, hw, mem_neighborFinset]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, G.card_neighborFinset_eq_degree, hG.regular u,
      nsmul_eq_mul]
  rw [hsum] at hAE
  rw [mul_div_assoc', eq_div_iff (Nat.cast_pos.mpr (hG.k_pos hμ hkn)).ne', mul_comm]; linarith

/-- For distinct non-adjacent vertices `u` and `v`, the `(u, v)` entry of a non-principal spectral
projection `G.spectralProj θ` equals `(m_θ / n) * (-(θ + 1) / (n - k - 1))`. -/
theorem IsSRGWith.spectralProj_apply_of_ne_of_not_adj_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.spectralProj θ u v =
      ((G.adjSpectrum.count θ : ℝ) / (n : ℝ)) * (-(θ + 1) / ((n : ℝ) - (k : ℝ) - 1)) := by
  obtain ⟨θ', hE⟩ := hG.exists_spectralProj_eq hμ hkn hθ
  have hconst : ∀ w : V, w ≠ u → ¬ G.Adj u w → G.spectralProj θ w u = G.spectralProj θ u v := by
    intro w hwu hnw
    have hnw' : ¬ G.Adj w u := fun h ↦ hnw h.symm
    have hw1 := congrArg (fun M : Matrix V V ℝ ↦ M w u) hE
    have hv1 := congrArg (fun M : Matrix V V ℝ ↦ M u v) hE
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hwu,
      Matrix.one_apply_ne hne, adjMatrix_apply, hnw', hnadj, ↓reduceIte] at hw1 hv1
    rw [hw1, hv1]
  have hne_k : (k : ℝ) ≠ θ := by
    have hsr := hG.srgEigNeg_lt_srgEigPos hμ hkn
    have hrk := hG.srgEigPos_lt_k hμ hkn
    rcases hθ with rfl | rfl
    · exact hrk.ne'
    · exact (hsr.trans hrk).ne'
  have hcol : ∑ w : V, G.spectralProj θ w u = 0 := by
    have hmul := G.spectralProj_mul_spectralProj_of_ne hne_k
    rw [hG.spectralProj_k hμ hkn, Matrix.smul_mul] at hmul
    have hJE0 := (smul_eq_zero.mp hmul).resolve_left
      (one_div_ne_zero (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0))
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix V V ℝ ↦ M u u) hJE0
  let N : Finset V := G.neighborFinset u
  let S : Finset V := (Finset.univ.erase u) \ N
  have hN_sub : N ⊆ Finset.univ.erase u := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp hw).symm.ne, Finset.mem_univ w⟩
  have hsplit : ∑ w : V, G.spectralProj θ w u =
      G.spectralProj θ u u + (∑ w ∈ N, G.spectralProj θ w u) +
        ∑ w ∈ S, G.spectralProj θ w u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), add_assoc, ← Finset.sum_sdiff hN_sub,
      add_comm (∑ w ∈ S, _)]
  have hsumN : ∑ w ∈ N, G.spectralProj θ w u =
      θ * ((G.adjSpectrum.count θ : ℝ) / (n : ℝ)) := by
    have hAE := congrArg (fun M : Matrix V V ℝ ↦ M u u) (G.adjMatrix_mul_spectralProj θ)
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hG.spectralProj_diag hμ hkn hθ u] at hAE
    rw [← hAE]
    have hterm : ∀ w : V, G.adjMatrix ℝ u w * G.spectralProj θ w u =
        if w ∈ N then G.spectralProj θ w u else 0 := fun w ↦ by
      by_cases hw : G.Adj u w <;> simp [N, adjMatrix_apply, hw, mem_neighborFinset]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hcardS : (S.card : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    have hnat : S.card = n - k - 1 := by
      rw [Finset.card_sdiff_of_subset hN_sub, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, hG.card, G.card_neighborFinset_eq_degree, hG.regular u]; omega
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
  have hsumS : ∑ w ∈ S, G.spectralProj θ w u = ((n : ℝ) - (k : ℝ) - 1) * G.spectralProj θ u v := by
    have hcongr : ∑ w ∈ S, G.spectralProj θ w u = ∑ _w ∈ S, G.spectralProj θ u v :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [Finset.mem_sdiff, Finset.mem_erase, G.mem_neighborFinset] at hw
        exact hconst w hw.1.1 hw.2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcardS]
  rw [hsplit, hG.spectralProj_diag hμ hkn hθ u, hsumN, hsumS] at hcol
  have hden : (n : ℝ) - (k : ℝ) - 1 ≠ 0 := by
    have : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hkn
    linarith
  rw [mul_div_assoc', eq_div_iff hden, mul_comm]; linarith

/-- For distinct non-adjacent vertices `u` and `v`, the `(u, v)` entry of a non-principal spectral
projection `G.spectralProj θ` equals `(m_θ / n) * ((θ ^ 2 - ℓ * θ - k) / (k * (k - ℓ - 1)))`. -/
theorem IsSRGWith.spectralProj_apply_of_ne_of_not_adj (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.spectralProj θ u v =
      ((G.adjSpectrum.count θ : ℝ) / (n : ℝ)) *
        ((θ ^ 2 - (ℓ : ℝ) * θ - (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - (ℓ : ℝ) - 1))) := by
  rw [hG.spectralProj_apply_of_ne_of_not_adj_eq hμ hkn hθ hne hnadj,
    srgEig_sq_sub_mul_sub (hG.srgDiscriminant_pos hμ hkn).le hθ, hG.param_eq_real hμ hkn]
  have hden : (n : ℝ) - (k : ℝ) - 1 ≠ 0 := by
    linarith [(by exact_mod_cast hkn : (k : ℝ) + 1 < (n : ℝ))]
  congr 1; field_simp [(Nat.cast_pos.mpr hμ).ne', hden]

end SRGProjections

/-! ### 4. Canonical Euclidean Representation, Cosine Sequence, Spanning, and Gram Matrices -/

section EuclideanRepresentation

/-- The canonical unit-vector Euclidean representation of a finite simple graph `G` in the
`θ`-eigenspace, assigning to each vertex `u` the normalized orthogonal projection
`√(|V| / m_θ) • (E_θ e_u)` in `EuclideanSpace ℝ V`. -/
noncomputable def srgRep (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u : V) :
    EuclideanSpace ℝ V :=
  Real.sqrt ((Fintype.card V : ℝ) / (G.adjSpectrum.count θ : ℝ)) •
    WithLp.toLp 2 (G.spectralProj θ *ᵥ Pi.single u 1)

/-- Definitional expansion of `SimpleGraph.srgRep`. -/
theorem srgRep_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u : V) :
    G.srgRep θ u =
      Real.sqrt ((Fintype.card V : ℝ) / (G.adjSpectrum.count θ : ℝ)) •
        WithLp.toLp 2 (G.spectralProj θ *ᵥ Pi.single u 1) := rfl

/-- Coordinatewise evaluation of `G.srgRep θ u`. -/
@[simp, grind =]
theorem srgRep_apply (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u w : V) :
    (G.srgRep θ u) w =
      Real.sqrt ((Fintype.card V : ℝ) / (G.adjSpectrum.count θ : ℝ)) *
        G.spectralProj θ w u := by
  simp [srgRep_def]

/-- Every representation vector `G.srgRep θ u` belongs to `G.adjEuclideanEigenspace θ`. -/
theorem srgRep_mem_adjEuclideanEigenspace (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ)
    (u : V) :
    G.srgRep θ u ∈ G.adjEuclideanEigenspace θ := by
  rw [srgRep_def]
  exact Submodule.smul_mem _ _ (G.toLp_spectralProj_mulVec θ _ ▸
    (G.adjEuclideanEigenspace θ).starProjection_apply_mem _)

/-- Inner product of two representation vectors `G.srgRep θ u` and `G.srgRep θ v`:
`⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = (|V| / m_θ) * (E_θ)_{u, v}`. -/
theorem inner_srgRep (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u v : V) :
    ⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ =
      ((Fintype.card V : ℝ) / (G.adjSpectrum.count θ : ℝ)) * G.spectralProj θ u v := by
  let r : ℝ := (Fintype.card V : ℝ) / (G.adjSpectrum.count θ : ℝ)
  have hsq : Real.sqrt r * Real.sqrt r = r :=
    Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hmul : ∑ w : V, G.spectralProj θ w u * G.spectralProj θ w v = G.spectralProj θ u v := by
    have hE := congrArg (fun M : Matrix V V ℝ ↦ M u v) (G.spectralProj_mul_self θ)
    rw [Matrix.mul_apply] at hE
    rw [← hE]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hsym : G.spectralProj θ w u = G.spectralProj θ u w := by
      simpa using congrArg (fun M : Matrix V V ℝ ↦ M u w) (G.spectralProj_transpose θ)
    rw [hsym]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, srgRep_apply]
  rw [show (∑ w : V, (Real.sqrt r * G.spectralProj θ w v) * (Real.sqrt r * G.spectralProj θ w u)) =
      (Real.sqrt r * Real.sqrt r) * ∑ w : V, G.spectralProj θ w u * G.spectralProj θ w v from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsq, hmul]

/-- **Neighborhood sum identity**: for every finite simple graph `G`, scalar `θ : ℝ`, and vertex
`x : V`, the sum of `G.srgRep θ y` over all neighbors `y` of `x` equals `θ • G.srgRep θ x`. -/
theorem sum_neighborFinset_srgRep (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (x : V) :
    ∑ y ∈ G.neighborFinset x, G.srgRep θ y = θ • G.srgRep θ x := by
  ext w
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, srgRep_apply, ← Finset.mul_sum]
  have hEA := congrArg (fun M : Matrix V V ℝ ↦ M w x) (G.spectralProj_mul_adjMatrix θ)
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hEA
  have hsum : ∑ y ∈ G.neighborFinset x, G.spectralProj θ w y = θ * G.spectralProj θ w x := by
    rw [← hEA]
    have hterm : ∀ y : V, G.spectralProj θ w y * G.adjMatrix ℝ y x =
        if y ∈ G.neighborFinset x then G.spectralProj θ w y else 0 := fun y ↦ by
      by_cases hy : G.Adj x y
      · simp [adjMatrix_apply, hy.symm, mem_neighborFinset, hy]
      · simp [adjMatrix_apply, show ¬ G.Adj y x from fun h ↦ hy h.symm, mem_neighborFinset, hy]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hsum]; ring

/-- Whenever `θ` is an eigenvalue of `G` (`0 < G.adjSpectrum.count θ`), the representation
vectors `{G.srgRep θ u | u ∈ V}` span the entire Euclidean eigenspace `G.adjEuclideanEigenspace θ`.
-/
theorem span_range_srgRep (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}
    (hm : 0 < G.adjSpectrum.count θ) :
    Submodule.span ℝ (Set.range (G.srgRep θ)) = G.adjEuclideanEigenspace θ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨u, rfl⟩
    exact G.srgRep_mem_adjEuclideanEigenspace θ u
  intro x hx
  have hcard_pos : 0 < Fintype.card V := by
    rw [← G.card_adjSpectrum]
    exact lt_of_lt_of_le hm (Multiset.count_le_card _ _)
  let c : ℝ := Real.sqrt ((Fintype.card V : ℝ) / (G.adjSpectrum.count θ : ℝ))
  have hc_ne : c ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hcard_pos) (Nat.cast_pos.mpr hm))).ne'
  have hfix := G.spectralProj_mulVec_eq_self ((G.mem_adjEuclideanEigenspace_iff θ x).mp hx)
  have hlin : x = ∑ u : V, (x u / c) • G.srgRep θ u := by
    ext w
    rw [WithLp.ofLp_sum, Finset.sum_apply, ← congrFun hfix w, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, srgRep_apply, c]
    field_simp [hc_ne]
  rw [hlin]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)

/-- For any family of vertices `t : ι → V`, the Gram matrix of `G.srgRep θ ∘ t` is positive
semidefinite. -/
theorem posSemidef_gram_srgRep {ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) (t : ι → V) :
    (Matrix.of fun i j : ι ↦ ⟪G.srgRep θ (t i), G.srgRep θ (t j)⟫_ℝ).PosSemidef :=
  Matrix.posSemidef_gram ℝ (fun i ↦ G.srgRep θ (t i))

/-- For any finite family of vertices `t : ι → V`, the rank of the Gram matrix of `G.srgRep θ ∘ t`
is at most `G.adjSpectrum.count θ`. -/
theorem rank_gram_srgRep_le {ι : Type*} [Finite ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) (t : ι → V) :
    (Matrix.of fun i j : ι ↦ ⟪G.srgRep θ (t i), G.srgRep θ (t j)⟫_ℝ).rank ≤
      G.adjSpectrum.count θ := by
  let B : Matrix V ι ℝ := Matrix.of fun v i ↦ (G.srgRep θ (t i)) v
  have hgram : Matrix.of (fun i j : ι ↦ ⟪G.srgRep θ (t i), G.srgRep θ (t j)⟫_ℝ) = Bᵀ * B := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [B, mul_comm]
  rw [hgram]
  have hle1 : (Bᵀ * B).rank ≤ B.rank := Matrix.rank_mul_le_right Bᵀ B
  have hle2 : B.rank ≤ G.adjSpectrum.count θ := by
    rw [← Matrix.finrank_span_range_col, G.count_adjSpectrum θ]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have hmem := (G.mem_adjEuclideanEigenspace_iff θ (G.srgRep θ (t i))).mp
      (G.srgRep_mem_adjEuclideanEigenspace θ (t i))
    exact Module.End.mem_eigenspace_iff.mpr hmem
  exact hle1.trans hle2

section SRGCosineSequence

variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

private lemma IsSRGWith.inner_srgRep_eq_of_spectralProj (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) {u v : V}
    {c : ℝ} (hE : G.spectralProj θ u v = ((G.adjSpectrum.count θ : ℝ) / (n : ℝ)) * c) :
    ⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = c := by
  rw [G.inner_srgRep, hG.card, hE]
  have hm_ne : (G.adjSpectrum.count θ : ℝ) ≠ 0 := by
    rcases hθ with rfl | rfl
    · exact (Nat.cast_pos.mpr (hG.count_adjSpectrum_srgEigPos_pos hμ hkn)).ne'
    · exact (Nat.cast_pos.mpr (hG.count_adjSpectrum_srgEigNeg_pos hμ hkn)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hm_ne, hn_ne]

/-- In a strongly regular graph with `0 < μ` and `k + 1 < n`, every vector `G.srgRep θ u` for
`θ ∈ {r, s}` is a unit vector: `⟪G.srgRep θ u, G.srgRep θ u⟫_ℝ = 1`. -/
theorem IsSRGWith.inner_srgRep_self (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) (u : V) :
    ⟪G.srgRep θ u, G.srgRep θ u⟫_ℝ = 1 :=
  hG.inner_srgRep_eq_of_spectralProj hμ hkn hθ (by
    rw [hG.spectralProj_diag hμ hkn hθ u, mul_one])

/-- **Cosine sequence at distance `1`**: for adjacent vertices `u` and `v` in a strongly regular
graph with `0 < μ` and `k + 1 < n`, `⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = θ / k`. -/
theorem IsSRGWith.inner_srgRep_of_adj (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) {u v : V} (hadj : G.Adj u v) :
    ⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = θ / (k : ℝ) :=
  hG.inner_srgRep_eq_of_spectralProj hμ hkn hθ (hG.spectralProj_apply_of_adj hμ hkn hθ hadj)

/-- **Cosine sequence at distance `2` (parameter form)**: for distinct non-adjacent vertices `u`
and `v` in a strongly regular graph with `0 < μ` and `k + 1 < n`,
`⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = (θ ^ 2 - ℓ * θ - k) / (k * (k - ℓ - 1))`. -/
theorem IsSRGWith.inner_srgRep_of_ne_of_not_adj (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ =
      (θ ^ 2 - (ℓ : ℝ) * θ - (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - (ℓ : ℝ) - 1)) :=
  hG.inner_srgRep_eq_of_spectralProj hμ hkn hθ
    (hG.spectralProj_apply_of_ne_of_not_adj hμ hkn hθ hne hnadj)

/-- **Cosine sequence at distance `2` (order form)**: for distinct non-adjacent vertices `u` and
`v` in a strongly regular graph with `0 < μ` and `k + 1 < n`,
`⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = -(θ + 1) / (n - k - 1)`. -/
theorem IsSRGWith.inner_srgRep_of_ne_of_not_adj_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = -(θ + 1) / ((n : ℝ) - (k : ℝ) - 1) :=
  hG.inner_srgRep_eq_of_spectralProj hμ hkn hθ
    (hG.spectralProj_apply_of_ne_of_not_adj_eq hμ hkn hθ hne hnadj)

/-- For a strongly regular graph with `0 < μ` and `k + 1 < n` and `θ ∈ {r, s}`, the canonical unit
vectors `G.srgRep θ u` span `G.adjEuclideanEigenspace θ`. -/
theorem IsSRGWith.span_range_srgRep (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) :
    Submodule.span ℝ (Set.range (G.srgRep θ)) = G.adjEuclideanEigenspace θ := by
  refine G.span_range_srgRep ?_
  rcases hθ with rfl | rfl
  · exact hG.count_adjSpectrum_srgEigPos_pos hμ hkn
  · exact hG.count_adjSpectrum_srgEigNeg_pos hμ hkn

end SRGCosineSequence

end EuclideanRepresentation

end SpectralProjectionsAndRepresentations

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The larger non-principal eigenvalue of `srg(4, 2, 0, 2)` is `0`. -/
theorem srgEigPos_two_zero_two : srgEigPos 2 0 2 = 0 := by
  rw [srgEigPos_def, srgDiscriminant_def]; norm_num [sqrt_four]

/-- The smaller non-principal eigenvalue of `srg(4, 2, 0, 2)` is `-2`. -/
theorem srgEigNeg_two_zero_two : srgEigNeg 2 0 2 = -2 := by
  rw [srgEigNeg_def, srgDiscriminant_def]; norm_num [sqrt_four]

/-- The eigenvalue `0` of `cycleGraph 4` has multiplicity `2`. -/
theorem count_adjSpectrum_cycleGraph_four_zero :
    (cycleGraph 4).adjSpectrum.count 0 = 2 := by
  have h := isSRGWith_cycleGraph_four.count_adjSpectrum_srgEigPos_eq (by decide) (by decide)
  rw [srgEigPos_two_zero_two, srgDiscriminant_def] at h
  norm_num [sqrt_four] at h; exact_mod_cast h

/-- The eigenvalue `-2` of `cycleGraph 4` has multiplicity `1`. -/
theorem count_adjSpectrum_cycleGraph_four_neg_two :
    (cycleGraph 4).adjSpectrum.count (-2) = 1 := by
  have h := isSRGWith_cycleGraph_four.count_adjSpectrum_srgEigNeg_eq (by decide) (by decide)
  rw [srgEigNeg_two_zero_two, srgDiscriminant_def] at h
  norm_num [sqrt_four] at h; exact_mod_cast h

/-- The `4`-cycle `cycleGraph 4` has adjacency spectrum `{2, 0, 0, -2}`. -/
theorem adjSpectrum_cycleGraph_four :
    (cycleGraph 4).adjSpectrum = {2, 0, 0, -2} := by
  have h := isSRGWith_cycleGraph_four.adjSpectrum_eq (by decide) (by decide)
  rw [srgEigPos_two_zero_two, srgEigNeg_two_zero_two, Nat.cast_ofNat,
    count_adjSpectrum_cycleGraph_four_zero, count_adjSpectrum_cycleGraph_four_neg_two] at h
  rw [h]
  simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
    Multiset.zero_add]; rfl

/-- The `5`-cycle `cycleGraph 5` is strongly regular with parameters `(5, 2, 0, 1)`, witnessing the
strict inequality `μ < k`. -/
theorem isSRGWith_cycleGraph_five : (cycleGraph 5).IsSRGWith 5 2 0 1 where
  card := Fintype.card_fin 5
  regular _ := cycleGraph_degree_three_le
  of_adj u v huv := by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert u v huv; decide
  of_not_adj u v hne hnadj := by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert u v hne hnadj; decide

private lemma srgEigPos_two_zero_one : srgEigPos 2 0 1 = (Real.sqrt 5 - 1) / 2 := by
  rw [srgEigPos_def, srgDiscriminant_def]; norm_num; ring

private lemma srgEigNeg_two_zero_one : srgEigNeg 2 0 1 = (-1 - Real.sqrt 5) / 2 := by
  rw [srgEigNeg_def, srgDiscriminant_def]; norm_num

/-- The eigenvalue `(√5 - 1) / 2` of `cycleGraph 5` has multiplicity `2`. -/
theorem count_adjSpectrum_cycleGraph_five_pos :
    (cycleGraph 5).adjSpectrum.count ((Real.sqrt 5 - 1) / 2) = 2 := by
  have h := isSRGWith_cycleGraph_five.count_adjSpectrum_srgEigPos_eq (by decide) (by decide)
  rw [srgEigPos_two_zero_one, srgDiscriminant_def] at h
  norm_num at h; exact_mod_cast h

/-- The eigenvalue `(-1 - √5) / 2` of `cycleGraph 5` has multiplicity `2`. -/
theorem count_adjSpectrum_cycleGraph_five_neg :
    (cycleGraph 5).adjSpectrum.count ((-1 - Real.sqrt 5) / 2) = 2 := by
  have h := isSRGWith_cycleGraph_five.count_adjSpectrum_srgEigNeg_eq (by decide) (by decide)
  rw [srgEigNeg_two_zero_one, srgDiscriminant_def] at h
  norm_num at h; exact_mod_cast h

/-- The `5`-cycle `cycleGraph 5` has adjacency spectrum
`{2, (√5 - 1) / 2, (√5 - 1) / 2, (-1 - √5) / 2, (-1 - √5) / 2}`. -/
theorem adjSpectrum_cycleGraph_five :
    (cycleGraph 5).adjSpectrum =
      {2, (Real.sqrt 5 - 1) / 2, (Real.sqrt 5 - 1) / 2, (-1 - Real.sqrt 5) / 2,
        (-1 - Real.sqrt 5) / 2} := by
  have h := isSRGWith_cycleGraph_five.adjSpectrum_eq (by decide) (by decide)
  rw [srgEigPos_two_zero_one, srgEigNeg_two_zero_one, Nat.cast_ofNat,
    count_adjSpectrum_cycleGraph_five_pos, count_adjSpectrum_cycleGraph_five_neg] at h
  rw [h]
  simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
    Multiset.zero_add]; rfl

end ConcreteWitnesses

end SimpleGraph
