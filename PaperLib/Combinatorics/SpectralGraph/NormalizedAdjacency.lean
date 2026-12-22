/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Normalized Adjacency Matrix, Degree Inner Products, and Extremal Eigenvalues

Canonical spectral theory of normalized adjacency operators for finite simple graphs, supporting
the random-walk operator `SimpleGraph.normWalkMatrix` (`D⁻¹ A` under Moore–Penrose `0⁻¹ = 0`)
and Fan Chung's symmetric normalized adjacency operator `SimpleGraph.normSymmAdjMatrix`
(`1 - G.normLapMatrix`):

1. **Degree-weighted inner product & norm (`degInner`, `degNorm`, `degConstVec`)**: bilinear API,
   positivity when `∀ v, 0 < G.degree v`, Cauchy–Schwarz, and unit constant vector `degConstVec`.
2. **Walk & symmetric normalized adjacency (`normWalkMatrix`, `normSymmAdjMatrix`)**: entries,
   symmetry, agreement with `normAdjMatrix d` on regular graphs, unconditional intertwining
   `D^{1/2} P(G) = M(G) D^{1/2}`, Lemma-1 edge-energy identities `⟨f, (I ∓ D⁻¹A) f⟩_G`, and
   similarity when `∀ v, 0 < G.degree v`.
3. **Sorted eigenvalues `SimpleGraph.normAdjEigenvalue`**: duality `μᵢ = 1 - λ_{|V|-1-i}(ℒ)`,
   `[-1, 1]` enclosure, `μ₀ = 1`, component multiplicity `#{i | μᵢ = 1} = #ConnectedComponent`,
   `-1` characterization via a non-edgeless bipartite component, and isolated-vertex pruning.
4. **Rayleigh bounds, orthogonal eigenfunctions, and witnesses**: variational bounds for `μ_{n-1}`
   and `μ₁`, orthogonal `(μ_{n-1}, μ_{n-2})` eigenpairs, isomorphism invariance, and concrete
   witnesses on `Fin 1`, `K₂`, `K₃`, and `K₂ ⊔ K₁`.

## Main declarations

- `SimpleGraph.degInner`, `SimpleGraph.degNorm`, `SimpleGraph.degConstVec`,
  `SimpleGraph.abs_degInner_le`, `SimpleGraph.degNorm_pos_of_ne_zero`.
- `SimpleGraph.normWalkMatrix`, `SimpleGraph.normSymmAdjMatrix`,
  `SimpleGraph.normSymmAdjMatrix_eq_normAdjMatrix_of_regular`,
  `SimpleGraph.sqrtDegMatrix_mulVec_normWalkMatrix`, `SimpleGraph.degInner_normWalkMatrix_comm`,
  `SimpleGraph.degInner_sub_normWalkMatrix`, `SimpleGraph.degInner_add_normWalkMatrix`,
  `SimpleGraph.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one`,
  `SimpleGraph.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one`,
  `SimpleGraph.charpoly_normWalkMatrix_eq`, `SimpleGraph.normWalkMatrix_mulVec_eq_smul_iff`.
- `SimpleGraph.normAdjEigenvalue`, `SimpleGraph.normAdjEigenvalue_eq_one_sub_normLapMatrix`,
  `SimpleGraph.neg_one_le_normAdjEigenvalue`, `SimpleGraph.normAdjEigenvalue_le_one`,
  `SimpleGraph.normAdjEigenvalue_zero_eq_one`,
  `SimpleGraph.finrank_ker_normLapMatrix_eq_card_connectedComponent`,
  `SimpleGraph.card_filter_normAdjEigenvalue_eq_one`,
  `SimpleGraph.normAdjEigenvalue_one_eq_one_iff`,
  `SimpleGraph.Connected.normAdjEigenvalue_one_lt_one`,
  `SimpleGraph.normAdjEigenvalue_last_eq_neg_one_iff`,
  `SimpleGraph.Connected.normAdjEigenvalue_last_eq_neg_one_iff`,
  `SimpleGraph.normAdjEigenvalue_induce_posDegree`, `SimpleGraph.Iso.normAdjEigenvalue_eq`.
- `SimpleGraph.normAdjEigenvalue_last_mul_degInner_le`,
  `SimpleGraph.Connected.degInner_normWalkMatrix_le_normAdjEigenvalue_one`,
  `SimpleGraph.exists_normWalkMatrix_eigenvector_pair`,
  `SimpleGraph.exists_normWalkMatrix_eigenvector_of_connected`, and `Fin 1`/`K₂`/`K₃`/`K₂ ⊔ K₁`
  witnesses.

## References

* Wenbo Li, Shiping Liu, *On the nontrivial extremal eigenvalues of graphs*, arXiv:2310.17520
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix
open scoped InnerProductSpace Polynomial

namespace SimpleGraph

/-! ### 1. Degree-Weighted Inner Product and Norm -/

section DegInner

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The degree-weighted inner product `∑ u, f u * g u * deg_G(u)` on `V → ℝ`. -/
def degInner (f g : V → ℝ) : ℝ :=
  ∑ u : V, f u * g u * (G.degree u : ℝ)

/-- Definitional expansion of `SimpleGraph.degInner`. -/
theorem degInner_def (f g : V → ℝ) :
    G.degInner f g = ∑ u : V, f u * g u * (G.degree u : ℝ) := rfl

/-- Symmetry of `SimpleGraph.degInner`. -/
theorem degInner_comm (f g : V → ℝ) : G.degInner f g = G.degInner g f := by
  simp only [degInner_def, mul_comm]

@[simp] theorem degInner_zero_left (g : V → ℝ) : G.degInner 0 g = 0 := by simp [degInner_def]

@[simp] theorem degInner_zero_right (f : V → ℝ) : G.degInner f 0 = 0 := by simp [degInner_def]

@[simp] theorem degInner_neg_left (f g : V → ℝ) : G.degInner (-f) g = -G.degInner f g := by
  simp [degInner_def, Finset.sum_neg_distrib]

@[simp] theorem degInner_neg_right (f g : V → ℝ) : G.degInner f (-g) = -G.degInner f g := by
  simp [degInner_def, Finset.sum_neg_distrib]

/-- Linearity of `SimpleGraph.degInner` in the first argument under addition. -/
theorem degInner_add_left (f₁ f₂ g : V → ℝ) :
    G.degInner (f₁ + f₂) g = G.degInner f₁ g + G.degInner f₂ g := by
  simp only [degInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `SimpleGraph.degInner` in the second argument under addition. -/
theorem degInner_add_right (f g₁ g₂ : V → ℝ) :
    G.degInner f (g₁ + g₂) = G.degInner f g₁ + G.degInner f g₂ := by
  rw [G.degInner_comm, G.degInner_add_left, G.degInner_comm g₁, G.degInner_comm g₂]

/-- Linearity of `SimpleGraph.degInner` in the first argument under subtraction. -/
theorem degInner_sub_left (f₁ f₂ g : V → ℝ) :
    G.degInner (f₁ - f₂) g = G.degInner f₁ g - G.degInner f₂ g := by
  simp only [degInner_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `SimpleGraph.degInner` in the second argument under subtraction. -/
theorem degInner_sub_right (f g₁ g₂ : V → ℝ) :
    G.degInner f (g₁ - g₂) = G.degInner f g₁ - G.degInner f g₂ := by
  rw [G.degInner_comm, G.degInner_sub_left, G.degInner_comm g₁, G.degInner_comm g₂]

/-- Scalar homogeneity of `SimpleGraph.degInner` in the first argument. -/
theorem degInner_smul_left (c : ℝ) (f g : V → ℝ) :
    G.degInner (c • f) g = c * G.degInner f g := by
  simp only [degInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `SimpleGraph.degInner` in the second argument. -/
theorem degInner_smul_right (c : ℝ) (f g : V → ℝ) :
    G.degInner f (c • g) = c * G.degInner f g := by
  rw [G.degInner_comm, G.degInner_smul_left, G.degInner_comm]

@[simp] theorem degInner_abs_self (f : V → ℝ) :
    G.degInner (fun u ↦ |f u|) (fun u ↦ |f u|) = G.degInner f f := by
  simp only [degInner_def]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (f u))]

/-- Nonnegativity of the quadratic form `G.degInner f f`. -/
theorem degInner_self_nonneg (f : V → ℝ) : 0 ≤ G.degInner f f := by
  rw [degInner_def]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (mul_self_nonneg (f u)) (Nat.cast_nonneg _)

/-- Exact characterization of when `G.degInner f f` vanishes. -/
theorem degInner_self_eq_zero_iff (f : V → ℝ) :
    G.degInner f f = 0 ↔ ∀ u : V, G.degree u ≠ 0 → f u = 0 := by
  rw [degInner_def, Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    mul_nonneg (mul_self_nonneg (f u)) (Nat.cast_nonneg _)]
  refine ⟨fun h u hdeg ↦ ?_, fun h u _ ↦ ?_⟩
  · rcases mul_eq_zero.mp (h u (Finset.mem_univ u)) with hff | hdeg0
    · exact mul_self_eq_zero.mp hff
    · exact absurd (Nat.cast_eq_zero.mp hdeg0) hdeg
  · by_cases hdeg : G.degree u = 0 <;> simp [hdeg, h]

/-- Positivity of `G.degInner f f` for nonzero `f` on a graph without isolated vertices. -/
theorem degInner_self_pos_of_ne_zero (hdeg : ∀ v : V, 0 < G.degree v) {f : V → ℝ}
    (hf : f ≠ 0) : 0 < G.degInner f f := by
  refine (G.degInner_self_nonneg f).lt_of_ne' fun h0 ↦ hf ?_
  ext u
  exact (G.degInner_self_eq_zero_iff f).mp h0 u (hdeg u).ne'

/-- Expressing `G.degInner f g` via `G.sqrtDegMatrix`. -/
theorem degInner_eq_dotProduct_sqrtDeg [DecidableEq V] (f g : V → ℝ) :
    G.degInner f g = (G.sqrtDegMatrix *ᵥ f) ⬝ᵥ (G.sqrtDegMatrix *ᵥ g) := by
  simp only [degInner_def, dotProduct, sqrtDegMatrix_mulVec_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  conv_lhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg (G.degree u))]
  ring

/-- The degree-weighted `ℓ²`-norm `‖f‖_G := √(⟨f, f⟩_G)`. -/
noncomputable def degNorm (f : V → ℝ) : ℝ :=
  Real.sqrt (G.degInner f f)

/-- Definitional expansion of `SimpleGraph.degNorm`. -/
theorem degNorm_def (f : V → ℝ) : G.degNorm f = Real.sqrt (G.degInner f f) := rfl

/-- Nonnegativity of `SimpleGraph.degNorm`. -/
theorem degNorm_nonneg (f : V → ℝ) : 0 ≤ G.degNorm f := Real.sqrt_nonneg _

/-- Squaring `SimpleGraph.degNorm` recovers `G.degInner f f`. -/
theorem degNorm_sq (f : V → ℝ) : (G.degNorm f) ^ 2 = G.degInner f f :=
  Real.sq_sqrt (G.degInner_self_nonneg f)

@[simp] theorem degNorm_zero : G.degNorm 0 = 0 := by simp [degNorm_def]

@[simp] theorem degNorm_neg (f : V → ℝ) : G.degNorm (-f) = G.degNorm f := by simp [degNorm_def]

@[simp] theorem degNorm_abs (f : V → ℝ) : G.degNorm (fun u ↦ |f u|) = G.degNorm f := by
  simp [degNorm_def]

/-- Positivity of `G.degNorm f` for nonzero `f` when `∀ v, 0 < G.degree v`. -/
theorem degNorm_pos_of_ne_zero (hdeg : ∀ v : V, 0 < G.degree v) {f : V → ℝ}
    (hf : f ≠ 0) : 0 < G.degNorm f :=
  Real.sqrt_pos.mpr (G.degInner_self_pos_of_ne_zero hdeg hf)

/-- Scalar homogeneity of `SimpleGraph.degNorm`. -/
theorem degNorm_smul (c : ℝ) (f : V → ℝ) : G.degNorm (c • f) = |c| * G.degNorm f := by
  rw [degNorm_def, G.degInner_smul_left, G.degInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, degNorm_def]

/-- Cauchy–Schwarz inequality for `SimpleGraph.degInner` in squared form. -/
theorem degInner_sq_le (f g : V → ℝ) :
    (G.degInner f g) ^ 2 ≤ G.degInner f f * G.degInner g g := by
  classical
  rw [G.degInner_eq_dotProduct_sqrtDeg, G.degInner_eq_dotProduct_sqrtDeg f f,
    G.degInner_eq_dotProduct_sqrtDeg g g]
  simpa only [dotProduct, ← sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (G.sqrtDegMatrix *ᵥ f) (G.sqrtDegMatrix *ᵥ g)

/-- Cauchy–Schwarz inequality for `SimpleGraph.degInner`. -/
theorem abs_degInner_le (f g : V → ℝ) : |G.degInner f g| ≤ G.degNorm f * G.degNorm g := by
  rw [degNorm_def, degNorm_def, ← Real.sqrt_mul (G.degInner_self_nonneg f)]
  exact Real.abs_le_sqrt (G.degInner_sq_le f g)

/-- Upper bound `G.degInner f g ≤ G.degNorm f * G.degNorm g`. -/
theorem degInner_le_degNorm_mul_degNorm (f g : V → ℝ) :
    G.degInner f g ≤ G.degNorm f * G.degNorm g :=
  (le_abs_self _).trans (G.abs_degInner_le f g)

/-- The canonical unit-norm positive constant function `v ↦ (√(∑ u, deg_G(u)))⁻¹`. -/
noncomputable def degConstVec : V → ℝ :=
  fun _ ↦ (Real.sqrt (∑ u : V, (G.degree u : ℝ)))⁻¹

/-- Definitional expansion of `SimpleGraph.degConstVec`. -/
theorem degConstVec_def :
    G.degConstVec = fun _ ↦ (Real.sqrt (∑ u : V, (G.degree u : ℝ)))⁻¹ := rfl

@[simp, grind =]
theorem degConstVec_apply (v : V) :
    G.degConstVec v = (Real.sqrt (∑ u : V, (G.degree u : ℝ)))⁻¹ := rfl

/-- Positivity of `G.degConstVec` whenever at least one vertex has positive degree. -/
theorem degConstVec_pos {u : V} (hu : 0 < G.degree u) (v : V) : 0 < G.degConstVec v := by
  have hsum : 0 < ∑ w : V, (G.degree w : ℝ) :=
    Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨u, Finset.mem_univ u, Nat.cast_pos.mpr hu⟩
  exact inv_pos.mpr (Real.sqrt_pos.mpr hsum)

/-- `G.degConstVec` has unit `degNorm` whenever at least one vertex has positive degree. -/
theorem degNorm_degConstVec {u : V} (hu : 0 < G.degree u) : G.degNorm G.degConstVec = 1 := by
  have hsum : 0 < ∑ w : V, (G.degree w : ℝ) :=
    Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨u, Finset.mem_univ u, Nat.cast_pos.mpr hu⟩
  have hinner : G.degInner G.degConstVec G.degConstVec = 1 := by
    rw [degInner_def]
    simp only [degConstVec_apply, ← Finset.mul_sum]
    rw [← mul_inv, Real.mul_self_sqrt hsum.le, inv_mul_cancel₀ hsum.ne']
  rw [degNorm_def, hinner, Real.sqrt_one]

/-- Orthogonality to `G.degConstVec` is equivalent to `G.degInner f 1 = 0` when an edge exists. -/
theorem degInner_degConstVec_eq_zero_iff {u : V} (hu : 0 < G.degree u) (f : V → ℝ) :
    G.degInner f G.degConstVec = 0 ↔ G.degInner f 1 = 0 := by
  have hc : (Real.sqrt (∑ w : V, (G.degree w : ℝ)))⁻¹ ≠ 0 := (G.degConstVec_pos hu u).ne'
  have hconst : G.degConstVec = (Real.sqrt (∑ w : V, (G.degree w : ℝ)))⁻¹ • (1 : V → ℝ) :=
    funext fun _ ↦ by simp [degConstVec_apply]
  rw [hconst, G.degInner_smul_right, mul_eq_zero, or_iff_right hc]

end DegInner

/-! ### 2. Random-Walk and Symmetric Normalized Adjacency Operators -/

section Operators

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The random-walk normalized adjacency matrix `D⁻¹ A` with the Moore–Penrose convention `0⁻¹ = 0`
at isolated vertices: entry `(u, v)` is `(deg_G(u))⁻¹` if `G.Adj u v` and `0` otherwise. -/
noncomputable def normWalkMatrix : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0

/-- Definitional expansion of `SimpleGraph.normWalkMatrix`. -/
theorem normWalkMatrix_def :
    G.normWalkMatrix = Matrix.of fun u v ↦ if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0 := rfl

@[simp, grind =] theorem normWalkMatrix_apply (u v : V) :
    G.normWalkMatrix u v = if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0 := rfl

/-- Row evaluation `(G.normWalkMatrix *ᵥ f) u = (deg_G(u))⁻¹ * ∑ v ∈ G.neighborFinset u, f v`. -/
theorem normWalkMatrix_mulVec_apply (f : V → ℝ) (u : V) :
    (G.normWalkMatrix *ᵥ f) u = (G.degree u : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset u, f v := by
  simp only [Matrix.mulVec, dotProduct, normWalkMatrix_apply, ite_mul, zero_mul, Finset.mul_sum]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp [mem_neighborFinset]) fun _ _ ↦ rfl

/-- Action of `G.normWalkMatrix` on the constant-ones vector `1` at vertex `u`. -/
theorem normWalkMatrix_mulVec_one_apply (u : V) :
    (G.normWalkMatrix *ᵥ 1) u = if G.degree u = 0 then 0 else 1 := by
  rw [normWalkMatrix_mulVec_apply]
  simp only [Pi.one_apply, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  by_cases h : G.degree u = 0 <;> simp [h]

/-- Whenever every vertex has positive degree, `1` is a `1`-eigenvector of `G.normWalkMatrix`. -/
theorem normWalkMatrix_mulVec_one (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normWalkMatrix *ᵥ (1 : V → ℝ) = 1 := by
  ext u; simp [normWalkMatrix_mulVec_one_apply, (hdeg u).ne']

/-- Fan Chung's symmetric normalized adjacency matrix `1 - G.normLapMatrix`. At isolated vertices
(`deg_G(u) = 0`) the diagonal entry is `1`, so eigenvalue `1` counts connected components. -/
noncomputable def normSymmAdjMatrix [DecidableEq V] : Matrix V V ℝ :=
  1 - G.normLapMatrix

/-- Definitional expansion of `SimpleGraph.normSymmAdjMatrix`. -/
theorem normSymmAdjMatrix_def [DecidableEq V] :
    G.normSymmAdjMatrix = 1 - G.normLapMatrix := rfl

/-- Addition identity `G.normLapMatrix + G.normSymmAdjMatrix = 1`. -/
theorem normLapMatrix_add_normSymmAdjMatrix [DecidableEq V] :
    G.normLapMatrix + G.normSymmAdjMatrix = 1 := by rw [normSymmAdjMatrix_def, add_sub_cancel]

/-- Addition identity `G.normSymmAdjMatrix + G.normLapMatrix = 1`. -/
theorem normSymmAdjMatrix_add_normLapMatrix [DecidableEq V] :
    G.normSymmAdjMatrix + G.normLapMatrix = 1 := by
  rw [add_comm, normLapMatrix_add_normSymmAdjMatrix]

/-- Complement relation `G.normLapMatrix = 1 - G.normSymmAdjMatrix`. -/
theorem normLapMatrix_eq_one_sub_normSymmAdjMatrix [DecidableEq V] :
    G.normLapMatrix = 1 - G.normSymmAdjMatrix := by rw [normSymmAdjMatrix_def, sub_sub_cancel]

@[simp, grind =]
theorem normSymmAdjMatrix_apply_self [DecidableEq V] (u : V) :
    G.normSymmAdjMatrix u u = if G.degree u = 0 then 1 else 0 := by
  rw [normSymmAdjMatrix_def, Matrix.sub_apply, Matrix.one_apply_eq, G.normLapMatrix_apply_self]
  by_cases h : G.degree u = 0 <;> simp [h]

@[simp, grind =]
theorem normSymmAdjMatrix_apply_of_adj [DecidableEq V] {u v : V} (hadj : G.Adj u v) :
    G.normSymmAdjMatrix u v = (Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ := by
  rw [normSymmAdjMatrix_def, Matrix.sub_apply, Matrix.one_apply_ne hadj.ne,
    G.normLapMatrix_apply_of_adj hadj]
  ring

@[simp, grind =]
theorem normSymmAdjMatrix_apply_of_ne_not_adj [DecidableEq V] {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) :
    G.normSymmAdjMatrix u v = 0 := by
  rw [normSymmAdjMatrix_def, Matrix.sub_apply, Matrix.one_apply_ne hne,
    G.normLapMatrix_apply_of_ne_not_adj hne hnadj, sub_zero]

/-- Symmetry of `SimpleGraph.normSymmAdjMatrix`. -/
theorem isSymm_normSymmAdjMatrix [DecidableEq V] : G.normSymmAdjMatrix.IsSymm := by
  rw [normSymmAdjMatrix_def]; exact Matrix.isSymm_one.sub G.isSymm_normLapMatrix

/-- `SimpleGraph.normSymmAdjMatrix` is Hermitian over `ℝ`. -/
theorem isHermitian_normSymmAdjMatrix [DecidableEq V] : G.normSymmAdjMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_normSymmAdjMatrix

@[simp] theorem normSymmAdjMatrix_bot [DecidableEq V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).normSymmAdjMatrix = 1 := by
  rw [normSymmAdjMatrix_def, normLapMatrix_bot, sub_zero]

/-- On a `d`-regular graph (`1 ≤ d`), `G.normSymmAdjMatrix` agrees identically with
`G.normAdjMatrix d = (1 / d) • G.adjMatrix ℝ`. -/
theorem normSymmAdjMatrix_eq_normAdjMatrix_of_regular [DecidableEq V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    G.normSymmAdjMatrix = G.normAdjMatrix d := by
  ext u v
  by_cases huv : u = v
  · subst huv
    have hd0 : G.degree u ≠ 0 := by rw [hreg.degree_eq u]; omega
    simp [hd0]
  · by_cases hadj : G.Adj u v
    · simp only [G.normSymmAdjMatrix_apply_of_adj hadj, hreg.degree_eq u, hreg.degree_eq v,
        ← sq, Real.sqrt_sq (Nat.cast_nonneg _), G.normAdjMatrix_apply, hadj, ↓reduceIte, one_div]
    · simp [huv, hadj]

private lemma degree_pos_of_adj {u v : V} (h : G.Adj u v) : 0 < G.degree u := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- Unconditional intertwining `D^{1/2} (D⁻¹ A f) = (I - ℒ(G)) (D^{1/2} f)`, valid even when
`G` has isolated vertices. -/
theorem sqrtDegMatrix_mulVec_normWalkMatrix [DecidableEq V] (f : V → ℝ) :
    G.sqrtDegMatrix *ᵥ (G.normWalkMatrix *ᵥ f) =
      G.normSymmAdjMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) := by
  ext u
  rw [sqrtDegMatrix_mulVec_apply, normWalkMatrix_mulVec_apply]
  by_cases hu : G.degree u = 0
  · rw [hu, Nat.cast_zero, Real.sqrt_zero, zero_mul, Matrix.mulVec, dotProduct]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [sqrtDegMatrix_mulVec_apply, hu]
    · rw [G.normSymmAdjMatrix_apply_of_ne_not_adj huv
        (fun h ↦ (G.degree_pos_of_adj h).ne' hu), zero_mul]
  · have hupos : 0 < G.degree u := Nat.pos_of_ne_zero hu
    have hsqrt_ne : Real.sqrt (G.degree u) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hupos)).ne'
    have hmul : Real.sqrt (G.degree u) * (G.degree u : ℝ)⁻¹ = (Real.sqrt (G.degree u))⁻¹ := by
      calc Real.sqrt (G.degree u) * (G.degree u : ℝ)⁻¹
          = Real.sqrt (G.degree u) * (Real.sqrt (G.degree u) * Real.sqrt (G.degree u))⁻¹ := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        _ = (Real.sqrt (G.degree u))⁻¹ := by field_simp [hsqrt_ne]
    rw [← mul_assoc, hmul, Matrix.mulVec, dotProduct]
    have hfilt : Finset.univ.filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
      ext v; simp [mem_neighborFinset]
    calc (Real.sqrt (G.degree u))⁻¹ * ∑ v ∈ G.neighborFinset u, f v
        = ∑ v ∈ G.neighborFinset u, (Real.sqrt (G.degree u))⁻¹ * f v := Finset.mul_sum ..
      _ = ∑ v : V, if G.Adj u v then (Real.sqrt (G.degree u))⁻¹ * f v else 0 := by
          rw [← Finset.sum_filter, hfilt]
      _ = ∑ v : V, G.normSymmAdjMatrix u v * (G.sqrtDegMatrix *ᵥ f) v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [sqrtDegMatrix_mulVec_apply]
          by_cases huv : u = v
          · subst huv; simp [hu]
          · by_cases hadj : G.Adj u v
            · have hv_ne : Real.sqrt (G.degree v) ≠ 0 :=
                (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj.symm))).ne'
              simp only [hadj, ↓reduceIte, G.normSymmAdjMatrix_apply_of_adj hadj,
                Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
              field_simp [hsqrt_ne, hv_ne]
            · simp [hadj, G.normSymmAdjMatrix_apply_of_ne_not_adj huv hadj]

/-- Unconditional degree-inner-product representation of `G.normWalkMatrix` via
`G.normSymmAdjMatrix`. -/
theorem degInner_normWalkMatrix_eq_dotProduct [DecidableEq V] (f g : V → ℝ) :
    G.degInner f (G.normWalkMatrix *ᵥ g) =
      (G.sqrtDegMatrix *ᵥ f) ⬝ᵥ (G.normSymmAdjMatrix *ᵥ (G.sqrtDegMatrix *ᵥ g)) := by
  rw [G.degInner_eq_dotProduct_sqrtDeg, G.sqrtDegMatrix_mulVec_normWalkMatrix]

/-- Unconditional self-adjointness of `G.normWalkMatrix` with respect to `G.degInner`. -/
theorem degInner_normWalkMatrix_comm (f g : V → ℝ) :
    G.degInner f (G.normWalkMatrix *ᵥ g) = G.degInner (G.normWalkMatrix *ᵥ f) g := by
  classical
  rw [G.degInner_normWalkMatrix_eq_dotProduct, G.isSymm_normSymmAdjMatrix.dotProduct_mulVec_comm,
    ← G.degInner_normWalkMatrix_eq_dotProduct, G.degInner_comm]

/-- Edge-difference energy identity: `⟨f, (I - D⁻¹ A) f⟩_G = ∑_{{u,v} ∈ E} (f u - f v)^2`. -/
theorem degInner_sub_normWalkMatrix (f : V → ℝ) :
    G.degInner f (f - G.normWalkMatrix *ᵥ f) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun _ _ ↦ by ring⟩ e := by
  classical
  calc G.degInner f (f - G.normWalkMatrix *ᵥ f)
      = G.degInner f f - G.degInner f (G.normWalkMatrix *ᵥ f) := G.degInner_sub_right _ _ _
    _ = (G.sqrtDegMatrix *ᵥ f) ⬝ᵥ ((1 - G.normSymmAdjMatrix) *ᵥ (G.sqrtDegMatrix *ᵥ f)) := by
        rw [G.degInner_eq_dotProduct_sqrtDeg, G.degInner_normWalkMatrix_eq_dotProduct,
          ← dotProduct_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
    _ = f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
        rw [← G.normLapMatrix_eq_one_sub_normSymmAdjMatrix,
          G.dotProduct_normLapMatrix_mulVec_sqrtDeg]
    _ = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun _ _ ↦ by ring⟩ e :=
        G.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset f

private lemma two_mul_degInner_self_eq_sum_edgeFinset (f : V → ℝ) :
    2 * G.degInner f f =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ 2 * (f u ^ 2 + f v ^ 2), fun _ _ ↦ by ring⟩ e := by
  classical
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ f u ^ 2 + f v ^ 2, fun _ _ ↦ by ring⟩
  have hrow : ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) = G.degInner f f := by
    rw [degInner_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [G.degree_eq_sum_if_adj (R := ℝ) u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  have hcol : ∑ u : V, ∑ v : V, (if G.Adj u v then f v ^ 2 else 0) = G.degInner f f := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by
      simp [G.adj_comm]).trans hrow
  have h2 : 2 * G.degInner f f =
      (∑ u : V, ∑ v : V, if G.Adj u v then f u ^ 2 else 0) +
        ∑ u : V, ∑ v : V, if G.Adj u v then f v ^ 2 else 0 := by
    rw [two_mul, hrow, hcol]
  have hsum : 2 * G.degInner f f = ∑ u : V, ∑ v : V, (if G.Adj u v then g s(u, v) else 0) := by
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp [g]
  have hdart :
      ∑ u : V, ∑ v : V, (if G.Adj u v then g s(u, v) else 0) = ∑ d : G.Dart, g d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; symm
    exact Finset.sum_bij (fun (d : G.Dart) _ ↦ (d.fst, d.snd))
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun _ _ _ _ h ↦ by ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum, hdart, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
    (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hc : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g d.edge =
      ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g e :=
    Finset.sum_congr rfl fun d hd ↦ congrArg g (Finset.mem_filter.mp hd).2
  rw [hc, Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he),
    nsmul_eq_mul, Nat.cast_ofNat]
  cases e using Sym2.ind with | _ u v => simp [g]

/-- Edge-sum energy identity: `⟨f, (I + D⁻¹ A) f⟩_G = ∑_{{u,v} ∈ E} (f u + f v)^2`. -/
theorem degInner_add_normWalkMatrix (f : V → ℝ) :
    G.degInner f (f + G.normWalkMatrix *ᵥ f) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u + f v) ^ 2, fun _ _ ↦ by ring⟩ e := by
  have h1 : G.degInner f (f + G.normWalkMatrix *ᵥ f) =
      2 * G.degInner f f - G.degInner f (f - G.normWalkMatrix *ᵥ f) := by
    rw [G.degInner_add_right, G.degInner_sub_right]; ring
  rw [h1, G.two_mul_degInner_self_eq_sum_edgeFinset f, G.degInner_sub_normWalkMatrix f,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by
    cases e using Sym2.ind with | _ u v => simp only [Sym2.lift_mk]; ring

section PositiveDegreeSimilarity

variable [DecidableEq V]

/-- `D^{-1/2} D^{1/2} = I` whenever every vertex has positive degree. -/
theorem invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one (hdeg : ∀ v : V, 0 < G.degree v) :
    G.invSqrtDegMatrix * G.sqrtDegMatrix = 1 := by
  rw [G.invSqrtDegMatrix_mul_sqrtDegMatrix, ← Matrix.diagonal_one]
  congr 1; ext v; simp [(hdeg v).ne']

/-- `D^{1/2} D^{-1/2} = I` whenever every vertex has positive degree. -/
theorem sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one (hdeg : ∀ v : V, 0 < G.degree v) :
    G.sqrtDegMatrix * G.invSqrtDegMatrix = 1 := by
  rw [G.sqrtDegMatrix_mul_invSqrtDegMatrix, ← Matrix.diagonal_one]
  congr 1; ext v; simp [(hdeg v).ne']

/-- Matrix similarity `P(G) = D^{-1/2} M(G) D^{1/2}` when every vertex has positive degree. -/
theorem normWalkMatrix_eq_invSqrtDegMatrix_mul_normSymmAdjMatrix_mul
    (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normWalkMatrix = G.invSqrtDegMatrix * G.normSymmAdjMatrix * G.sqrtDegMatrix := by
  have hinv := G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg
  ext u v
  let ev : V → ℝ := fun w ↦ if w = v then 1 else 0
  have hlhs : (G.invSqrtDegMatrix *ᵥ (G.sqrtDegMatrix *ᵥ (G.normWalkMatrix *ᵥ ev))) u =
      G.normWalkMatrix u v := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct, ev]
  have hrhs : (G.invSqrtDegMatrix *ᵥ (G.normSymmAdjMatrix *ᵥ (G.sqrtDegMatrix *ᵥ ev))) u =
      (G.invSqrtDegMatrix * G.normSymmAdjMatrix * G.sqrtDegMatrix) u v := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, ev]
  rw [← hlhs, ← hrhs]
  exact congrArg (fun x ↦ (G.invSqrtDegMatrix *ᵥ x) u) (G.sqrtDegMatrix_mulVec_normWalkMatrix ev)

/-- When every vertex has positive degree, `G.normWalkMatrix` and `G.normSymmAdjMatrix` have the
same characteristic polynomial. -/
theorem charpoly_normWalkMatrix_eq (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normWalkMatrix.charpoly = G.normSymmAdjMatrix.charpoly := by
  rw [G.normWalkMatrix_eq_invSqrtDegMatrix_mul_normSymmAdjMatrix_mul hdeg,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mul]

/-- When `∀ v, 0 < G.degree v`, `f` is a `μ`-eigenvector of `G.normWalkMatrix` iff
`D^{1/2} f` is a `μ`-eigenvector of `G.normSymmAdjMatrix`. -/
theorem normWalkMatrix_mulVec_eq_smul_iff (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) (μ : ℝ) :
    G.normWalkMatrix *ᵥ f = μ • f ↔
      G.normSymmAdjMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) = μ • (G.sqrtDegMatrix *ᵥ f) := by
  have hinv := G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg
  refine ⟨fun h ↦ by rw [← G.sqrtDegMatrix_mulVec_normWalkMatrix, h, Matrix.mulVec_smul],
    fun h ↦ ?_⟩
  have h' := congrArg (G.invSqrtDegMatrix *ᵥ ·) h
  rwa [← G.sqrtDegMatrix_mulVec_normWalkMatrix, Matrix.mulVec_mulVec, hinv,
    Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h'

/-- Inverse eigenvector correspondence: when `∀ v, 0 < G.degree v`, `y` is a `μ`-eigenvector of
`G.normSymmAdjMatrix` iff `D^{-1/2} y` is a `μ`-eigenvector of `G.normWalkMatrix`. -/
theorem normSymmAdjMatrix_mulVec_eq_smul_iff (hdeg : ∀ v : V, 0 < G.degree v)
    (y : V → ℝ) (μ : ℝ) :
    G.normSymmAdjMatrix *ᵥ y = μ • y ↔
      G.normWalkMatrix *ᵥ (G.invSqrtDegMatrix *ᵥ y) = μ • (G.invSqrtDegMatrix *ᵥ y) := by
  have hy : G.sqrtDegMatrix *ᵥ (G.invSqrtDegMatrix *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec]
  rw [G.normWalkMatrix_mulVec_eq_smul_iff hdeg, hy]

end PositiveDegreeSimilarity

end Operators

/-! ### 3. Sorted Eigenvalues `normAdjEigenvalue` and Extremal Characterizations -/

section SortedSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eigenvalues₀_eq_of_orthonormalBasis {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext; intro x
      simpa [B', T, Matrix.toLpLin_apply] using congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    rw [← hT_std, LinearMap.charpoly_toMatrix T (EuclideanSpace.basisFun V ℝ).toBasis,
      ← LinearMap.charpoly_toMatrix T B'.toBasis, hT_B', Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]; simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn, decide_eq_true_eq, ge_iff_le]
    exact hlam (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

/-- Decreasingly sorted eigenvalues `μ₀ ≥ μ₁ ≥ ⋯ ≥ μ_{|V|-1}` of `G.normSymmAdjMatrix`. -/
noncomputable def normAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : ℝ :=
  G.isHermitian_normSymmAdjMatrix.eigenvalues₀ i

/-- Definitional expansion of `SimpleGraph.normAdjEigenvalue`. -/
theorem normAdjEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    G.normAdjEigenvalue i = G.isHermitian_normSymmAdjMatrix.eigenvalues₀ i := rfl

/-- `G.normAdjEigenvalue` is antitone (nonincreasing). -/
theorem normAdjEigenvalue_antitone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone G.normAdjEigenvalue :=
  G.isHermitian_normSymmAdjMatrix.eigenvalues₀_antitone

/-- Exact duality between the sorted normalized adjacency eigenvalues and the sorted normalized
Laplacian eigenvalues: `μᵢ(G) = 1 - λ_{|V|-1-i}(ℒ(G))`. -/
theorem normAdjEigenvalue_eq_one_sub_normLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    G.normAdjEigenvalue i = 1 - G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i) := by
  let hL := G.isHermitian_normLapMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hL.eigenvectorBasis.reindex (e.symm.trans Fin.revPerm)
  let lam : Fin (Fintype.card V) → ℝ := fun k ↦ 1 - hL.eigenvalues₀ (Fin.rev k)
  have hlam : Antitone lam := fun _ _ hab ↦
    sub_le_sub_left (hL.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab)) 1
  have hBeig : ∀ k, G.normSymmAdjMatrix *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    have hBk : (⇑(B k) : V → ℝ) = ⇑(hL.eigenvectorBasis (e (Fin.rev k))) := by
      simp [B, OrthonormalBasis.reindex_apply]
    have heig := hL.mulVec_eigenvectorBasis (e (Fin.rev k))
    have hval : hL.eigenvalues (e (Fin.rev k)) = hL.eigenvalues₀ (Fin.rev k) :=
      hL.eigenvalues_apply_equivOfCardEq (Fin.rev k)
    rw [hBk, G.normSymmAdjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, heig, hval,
      sub_smul, one_smul]
  rw [normAdjEigenvalue_def]
  exact congrFun
    (eigenvalues₀_eq_of_orthonormalBasis G.isHermitian_normSymmAdjMatrix B lam hlam hBeig) i

/-- Lower spectral enclosure: every eigenvalue `G.normAdjEigenvalue i` satisfies `-1 ≤ μᵢ`. -/
theorem neg_one_le_normAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : -1 ≤ G.normAdjEigenvalue i := by
  rw [G.normAdjEigenvalue_eq_one_sub_normLapMatrix]
  linarith [G.eigenvalues₀_normLapMatrix_le_two (Fin.rev i)]

/-- Upper spectral enclosure: every eigenvalue `G.normAdjEigenvalue i` satisfies `μᵢ ≤ 1`. -/
theorem normAdjEigenvalue_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : G.normAdjEigenvalue i ≤ 1 := by
  rw [G.normAdjEigenvalue_eq_one_sub_normLapMatrix]
  linarith [G.eigenvalues₀_normLapMatrix_nonneg (Fin.rev i)]

/-- Uniform spectral bound `|G.normAdjEigenvalue i| ≤ 1`. -/
theorem abs_normAdjEigenvalue_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : |G.normAdjEigenvalue i| ≤ 1 :=
  abs_le.mpr ⟨G.neg_one_le_normAdjEigenvalue i, G.normAdjEigenvalue_le_one i⟩

/-- On a `d`-regular graph (`1 ≤ d`), `G.normAdjEigenvalue` coincides with the sorted eigenvalues
of `G.normAdjMatrix d`. -/
theorem normAdjEigenvalue_eq_normAdjMatrix_of_regular (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (i : Fin (Fintype.card V)) :
    G.normAdjEigenvalue i = (G.isHermitian_normAdjMatrix d).eigenvalues₀ i := by
  have hlist : List.ofFn G.normAdjEigenvalue =
      List.ofFn (G.isHermitian_normAdjMatrix d).eigenvalues₀ := by
    rw [show G.normAdjEigenvalue = G.isHermitian_normSymmAdjMatrix.eigenvalues₀ from rfl,
      ← G.isHermitian_normSymmAdjMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      ← (G.isHermitian_normAdjMatrix d).sort_roots_charpoly_eq_eigenvalues₀,
      G.normSymmAdjMatrix_eq_normAdjMatrix_of_regular hreg hd]
  exact congrFun (List.ofFn_inj.mp hlist) i

private lemma normSymmAdjMatrix_basis_eig (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (Fintype.card V)) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
    (⇑(b j) : V → ℝ) ⬝ᵥ ⇑(b j) = 1 ∧
      (∀ i ≠ j, (⇑(b i) : V → ℝ) ⬝ᵥ ⇑(b j) = 0) ∧
      G.normSymmAdjMatrix *ᵥ ⇑(b j) = G.normAdjEigenvalue j • ⇑(b j) := by
  intro e b
  have hinner : ∀ x y : Fin (Fintype.card V),
      inner ℝ (b x) (b y) = (⇑(b x) : V → ℝ) ⬝ᵥ ⇑(b y) := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  refine ⟨?_, fun i hij ↦ ?_, ?_⟩
  · rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  · rw [← hinner, b.orthonormal.2 hij]
  · simpa [b, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, normAdjEigenvalue_def, e] using
      G.isHermitian_normSymmAdjMatrix.mulVec_eigenvectorBasis (e j)

private lemma normSymmAdjMatrix_spectral_quad (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
    let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (y ⬝ᵥ y = ∑ j : Fin (Fintype.card V), (b.repr yL j) ^ 2) ∧
      (y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) =
        ∑ j : Fin (Fintype.card V), G.normAdjEigenvalue j * (b.repr yL j) ^ 2) := by
  intro e b yL
  have hnorm_y : y ⬝ᵥ y = ∑ j : Fin (Fintype.card V), (b.repr yL j) ^ 2 := by
    calc y ⬝ᵥ y = ‖yL‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [yL, dotProduct, sq]
      _ = ‖b.repr yL‖ ^ 2 := (LinearIsometryEquiv.norm_map b.repr yL).symm ▸ rfl
      _ = ∑ j, (b.repr yL j) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  have hrepr : ∀ j : Fin (Fintype.card V),
      b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL) j =
        G.normAdjEigenvalue j * b.repr yL j := fun j ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, yL]
    rw [dotProduct_comm, ← G.isSymm_normSymmAdjMatrix.dotProduct_mulVec_comm,
      (G.normSymmAdjMatrix_basis_eig j).2.2, dotProduct_smul, smul_eq_mul]
  have hquad : y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) =
      ∑ j : Fin (Fintype.card V), G.normAdjEigenvalue j * (b.repr yL j) ^ 2 := by
    calc y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y)
        = ⟪yL, Matrix.toEuclideanLin G.normSymmAdjMatrix yL⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; rfl
      _ = ⟪b.repr yL, b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL)⟫_ℝ :=
          (b.repr.inner_map_map _ _).symm
      _ = ∑ j, G.normAdjEigenvalue j * (b.repr yL j) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [hrepr j]; ring
  exact ⟨hnorm_y, hquad⟩

/-- On any nonempty finite graph, `μ₀(G) = 1`. -/
theorem normAdjEigenvalue_zero_eq_one [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normAdjEigenvalue ⟨0, Fintype.card_pos⟩ = 1 := by
  refine le_antisymm (G.normAdjEigenvalue_le_one _) ?_
  suffices h : ∃ w : V → ℝ, 0 < w ⬝ᵥ w ∧ G.normSymmAdjMatrix *ᵥ w = w by
    obtain ⟨w, hw_pos, hw_eig⟩ := h
    obtain ⟨hnorm, hquad⟩ := G.normSymmAdjMatrix_spectral_quad w
    have hmax : w ⬝ᵥ (G.normSymmAdjMatrix *ᵥ w) ≤
        G.normAdjEigenvalue ⟨0, Fintype.card_pos⟩ * (w ⬝ᵥ w) := by
      rw [hnorm, hquad, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (G.normAdjEigenvalue_antitone (Nat.zero_le j.val)) (sq_nonneg _)
    rw [hw_eig] at hmax
    exact le_of_mul_le_mul_right (by simpa using hmax) hw_pos
  by_cases h : ∃ v : V, G.degree v ≠ 0
  · obtain ⟨v₀, hv₀⟩ := h
    refine ⟨fun v ↦ Real.sqrt (G.degree v), ?_, ?_⟩
    · rw [dotProduct]
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨v₀, Finset.mem_univ v₀,
        mul_self_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv₀))).ne'⟩
    · rw [G.normSymmAdjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
        G.normLapMatrix_mulVec_sqrtDeg_eq_zero, sub_zero]
  · push Not at h
    have hmat : G.normSymmAdjMatrix = 1 := by
      ext u v; by_cases huv : u = v
      · subst huv; simp [h u]
      · rw [G.normSymmAdjMatrix_apply_of_ne_not_adj huv
          (fun hadj ↦ (G.degree_pos_of_adj hadj).ne' (h u)), Matrix.one_apply_ne huv]
    exact ⟨1, by simp [dotProduct, Fintype.card_pos], by rw [hmat, Matrix.one_mulVec]⟩

private noncomputable def normLapConjugator (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  Matrix.diagonal fun u ↦ if G.degree u = 0 then (1 : ℝ) else Real.sqrt (G.degree u)

private noncomputable def normLapConjugatorInv (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  Matrix.diagonal fun u ↦ if G.degree u = 0 then (1 : ℝ) else (Real.sqrt (G.degree u))⁻¹

private lemma normLapConjugator_mul_inv (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normLapConjugator * G.normLapConjugatorInv = 1 := by
  rw [normLapConjugator, normLapConjugatorInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext u; by_cases h : G.degree u = 0 <;> simp [h]

private lemma normLapConjugatorInv_mul (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normLapConjugatorInv * G.normLapConjugator = 1 := by
  rw [normLapConjugator, normLapConjugatorInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext u; by_cases h : G.degree u = 0 <;> simp [h]

private lemma normLapConjugator_mul_normLapMatrix_mul (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normLapConjugator * G.normLapMatrix * G.normLapConjugator = G.lapMatrix ℝ := by
  ext u v; rw [normLapConjugator, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv
    simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply,
      G.loopless.irrefl u, ↓reduceIte, sub_zero, normLapMatrix_apply_self]
    by_cases h : G.degree u = 0 <;> simp [h, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · by_cases hadj : G.Adj u v
    · rw [G.normLapMatrix_apply_of_adj_eq_inv_mul hadj]
      simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_ne _ huv,
        adjMatrix_apply, hadj, ↓reduceIte, zero_sub, (G.degree_pos_of_adj hadj).ne',
        (G.degree_pos_of_adj hadj.symm).ne']
      field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj))).ne',
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj.symm))).ne']
    · rw [G.normLapMatrix_apply_of_ne_not_adj huv hadj]
      simp [lapMatrix, degMatrix, huv, adjMatrix_apply, hadj]

/-- Nullspace dimension of `G.normLapMatrix` unconditionally equals the number of connected
components of `G`. -/
theorem finrank_ker_normLapMatrix_eq_card_connectedComponent (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Module.finrank ℝ (LinearMap.ker (G.normLapMatrix.toLin')) =
      Fintype.card G.ConnectedComponent := by
  let S := G.normLapConjugator; let Sinv := G.normLapConjugatorInv
  have hSSinv : S * Sinv = 1 := normLapConjugator_mul_inv G
  have hSinvS : Sinv * S = 1 := normLapConjugatorInv_mul G
  let e : LinearMap.ker G.normLapMatrix.mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (G.lapMatrix ℝ).mulVecLin :=
    { toFun := fun y ↦ ⟨Sinv *ᵥ y.val, by
        have hy : G.normLapMatrix *ᵥ y.val = 0 :=
          (Matrix.mulVecLin_apply G.normLapMatrix y.val).symm.trans
            (LinearMap.mem_ker.mp y.property)
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← normLapConjugator_mul_normLapMatrix_mul G,
          Matrix.mulVec_mulVec, show Sinv = G.normLapConjugatorInv from rfl,
          Matrix.mul_assoc (G.normLapConjugator * G.normLapMatrix), normLapConjugator_mul_inv G,
          Matrix.mul_one, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]⟩
      invFun := fun x ↦ ⟨S *ᵥ x.val, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hx0 : G.lapMatrix ℝ *ᵥ x.val = 0 :=
          (Matrix.mulVecLin_apply (G.lapMatrix ℝ) x.val).symm.trans
            (LinearMap.mem_ker.mp x.property)
        have hx : (S * G.normLapMatrix * S) *ᵥ x.val = 0 := by
          rwa [normLapConjugator_mul_normLapMatrix_mul G]
        have h' := congrArg (Sinv *ᵥ ·) hx
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_zero,
          ← Matrix.mul_assoc Sinv (S * G.normLapMatrix) S,
          ← Matrix.mul_assoc Sinv S G.normLapMatrix,
          hSinvS, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h'⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.mulVec_add ..)
      map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mulVec_smul ..)
      left_inv := fun _ ↦ Subtype.ext (by
        dsimp only; rw [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec])
      right_inv := fun _ ↦ Subtype.ext (by
        dsimp only; rw [Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec]) }
  rw [Matrix.toLin'_apply', e.finrank_eq,
    G.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix]

/-- The multiplicity of eigenvalue `1` in `G.normSymmAdjMatrix` unconditionally equals
`Fintype.card G.ConnectedComponent`. -/
theorem card_filter_normAdjEigenvalue_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.normAdjEigenvalue i = 1).card =
      Fintype.card G.ConnectedComponent := by
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin G.normSymmAdjMatrix
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normSymmAdjMatrix
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) 1
  let e : Module.End.eigenspace T 1 ≃ₗ[ℝ] LinearMap.ker G.normLapMatrix.mulVecLin :=
    { toFun := fun x ↦ ⟨x.val.ofLp, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
          G.normLapMatrix_eq_one_sub_normSymmAdjMatrix,
          Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
        simpa [T, Matrix.toLpLin_apply] using
          (congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp x.property)).symm⟩
      invFun := fun y ↦ ⟨WithLp.toLp 2 y.val, by
        have hy : (1 - G.normSymmAdjMatrix) *ᵥ y.val = 0 := by
          rw [← G.normLapMatrix_eq_one_sub_normSymmAdjMatrix]; exact LinearMap.mem_ker.mp y.property
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hy
        rw [Module.End.mem_eigenspace_iff]
        apply WithLp.ofLp_injective 2
        simpa [T, Matrix.toLpLin_apply] using hy.symm⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [← G.finrank_ker_normLapMatrix_eq_card_connectedComponent, Matrix.toLin'_apply',
    ← e.finrank_eq, ← hcard]
  rfl

/-- For any graph on `2 ≤ Fintype.card V` vertices, `μ₁(G) = 1 ↔ ¬ G.Connected`. -/
theorem normAdjEigenvalue_one_eq_one_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) :
    G.normAdjEigenvalue ⟨1, hcard⟩ = 1 ↔ ¬ G.Connected := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcomp_iff : G.Connected ↔ Fintype.card G.ConnectedComponent = 1 := by
    rw [← Nat.card_eq_fintype_card, G.card_connectedComponent_eq_one_iff]
  have hlt1 : G.normAdjEigenvalue ⟨1, hcard⟩ = 1 ↔
      2 ≤ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.normAdjEigenvalue i = 1).card := by
    refine ⟨fun h1 ↦ ?_, fun hge ↦ by_contra fun hne1 ↦ ?_⟩
    · have hsub : ({⟨0, by omega⟩, ⟨1, hcard⟩} : Finset (Fin (Fintype.card V))) ⊆
          Finset.univ.filter fun i ↦ G.normAdjEigenvalue i = 1 := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.normAdjEigenvalue_zero_eq_one⟩
        · rw [Finset.mem_singleton.mp hi1]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      have hpair : ({⟨0, by omega⟩, ⟨1, hcard⟩} : Finset (Fin (Fintype.card V))).card = 2 :=
        Finset.card_pair (by simp)
      exact hpair ▸ Finset.card_le_card hsub
    · have hlt : G.normAdjEigenvalue ⟨1, hcard⟩ < 1 := (G.normAdjEigenvalue_le_one _).lt_of_ne hne1
      have hsub : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.normAdjEigenvalue i = 1) ⊆
            {⟨0, by omega⟩} := by
        intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_singleton, Fin.ext_iff]
        by_contra hi0
        have hi1 : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ i :=
          Fin.mk_le_mk.mpr (Nat.one_le_iff_ne_zero.mpr hi0)
        linarith [(G.normAdjEigenvalue_antitone hi1).trans_lt hlt, hi.2]
      have hle1 := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le; omega
  rw [hlt1, G.card_filter_normAdjEigenvalue_eq_one, hcomp_iff]
  have hpos : 0 < Fintype.card G.ConnectedComponent :=
    Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk hne.some⟩
  omega

/-- On a connected graph with `2 ≤ Fintype.card V`, `μ₁(G) < 1`. -/
theorem Connected.normAdjEigenvalue_one_lt_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.normAdjEigenvalue ⟨1, hcard⟩ < 1 :=
  (G.normAdjEigenvalue_le_one _).lt_of_ne
    (mt (G.normAdjEigenvalue_one_eq_one_iff hcard).mp (not_not.mpr hconn))

private lemma dotProduct_one_add_normSymmAdjMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → ℝ) :
    let f := G.invSqrtDegMatrix *ᵥ y
    y ⬝ᵥ ((1 + G.normSymmAdjMatrix) *ᵥ y) =
      2 * (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) +
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u + f v) ^ 2, fun _ _ ↦ by ring⟩ e := by
  intro f
  have hsplit : y ⬝ᵥ ((1 + G.normSymmAdjMatrix) *ᵥ y) =
      2 * (y ⬝ᵥ y) - y ⬝ᵥ (G.normLapMatrix *ᵥ y) := by
    rw [G.normSymmAdjMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub]; ring
  have hdeg_split :
      y ⬝ᵥ y = (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) + G.degInner f f := by
    rw [G.degInner_def]; simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : G.degree u = 0
    · simp [hu, sq]
    · have hupos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu)
      have hne : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hupos).ne'
      simp only [f, G.invSqrtDegMatrix_mulVec_apply, hu, ↓reduceIte, zero_add]
      calc y u * y u = (Real.sqrt (G.degree u))⁻¹ * y u * ((Real.sqrt (G.degree u))⁻¹ * y u) *
            (Real.sqrt (G.degree u) * Real.sqrt (G.degree u)) := by field_simp [hne]
        _ = _ := by rw [Real.mul_self_sqrt hupos.le]
  have hquad : y ⬝ᵥ (G.normLapMatrix *ᵥ y) = G.degInner f (f - G.normWalkMatrix *ᵥ f) := by
    rw [G.degInner_sub_normWalkMatrix, G.dotProduct_normLapMatrix_mulVec_eq_sum_edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk, f, G.invSqrtDegMatrix_mulVec_apply, div_eq_inv_mul, mul_comm]
  rw [hsplit, hdeg_split, hquad, mul_add, G.two_mul_degInner_self_eq_sum_edgeFinset f,
    G.degInner_sub_normWalkMatrix f]
  have hsub :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ 2 * (f u ^ 2 + f v ^ 2), fun _ _ ↦ by ring⟩ e) -
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun _ _ ↦ by ring⟩ e =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u + f v) ^ 2, fun _ _ ↦ by ring⟩ e := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by
      cases e using Sym2.ind with | _ u v => simp only [Sym2.lift_mk]; ring
  linarith

/-- Full characterization of when the smallest normalized adjacency eigenvalue equals `-1`:
`μ_{n-1}(G) = -1` iff `G` has a connected component containing a positive-degree vertex whose
induced subgraph is bipartite. -/
theorem normAdjEigenvalue_last_eq_neg_one_iff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.normAdjEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -1 ↔
      ∃ C : G.ConnectedComponent,
        (∃ u ∈ C.supp, 0 < G.degree u) ∧ (G.induce C.supp).IsBipartite := by
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  constructor
  · intro heig
    let y : V → ℝ := ⇑(G.isHermitian_normSymmAdjMatrix.eigenvectorBasis (e last))
    have hy_ne : y ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2
      (G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.orthonormal.ne_zero (e last))
    have hy_eig : G.normSymmAdjMatrix *ᵥ y = (-1 : ℝ) • y := by
      have h := G.isHermitian_normSymmAdjMatrix.mulVec_eigenvectorBasis (e last)
      rwa [G.isHermitian_normSymmAdjMatrix.eigenvalues_apply_equivOfCardEq,
        ← normAdjEigenvalue_def, heig] at h
    have hy_quad : y ⬝ᵥ ((1 + G.normSymmAdjMatrix) *ᵥ y) = 0 := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hy_eig, neg_one_smul, add_neg_cancel,
        dotProduct_zero]
    rw [dotProduct_one_add_normSymmAdjMatrix_eq] at hy_quad
    have hnn1 : 0 ≤ 2 * (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    have hnn2 : 0 ≤ ∑ s ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ ((G.invSqrtDegMatrix *ᵥ y) u + (G.invSqrtDegMatrix *ᵥ y) v) ^ 2,
          fun _ _ ↦ by ring⟩ s :=
      Finset.sum_nonneg fun s _ ↦ by cases s using Sym2.ind with | _ u v => simp [sq_nonneg]
    have hzero1 : (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) = 0 := by linarith
    have hzero2 : (∑ s ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ ((G.invSqrtDegMatrix *ᵥ y) u + (G.invSqrtDegMatrix *ᵥ y) v) ^ 2,
          fun _ _ ↦ by ring⟩ s) = 0 := by linarith
    let f := G.invSqrtDegMatrix *ᵥ y
    have hedge : ∀ u v : V, G.Adj u v → f u = -f v := fun u v hadj ↦ by
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ by
        cases s using Sym2.ind with | _ a b => simp [sq_nonneg]).mp hzero2 s(u, v)
        (G.mem_edgeFinset.mpr hadj)
      simp only [Sym2.lift_mk, sq_eq_zero_iff] at hs0
      exact eq_neg_of_add_eq_zero_left hs0
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy_ne
    have hdu₀ : 0 < G.degree u₀ := Nat.pos_of_ne_zero fun h0 ↦ by
      have hu := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by
        split_ifs <;> positivity).mp hzero1 u₀ (Finset.mem_univ u₀)
      simp only [h0, ↓reduceIte, sq_eq_zero_iff] at hu; exact hu₀ hu
    have hfu₀ : f u₀ ≠ 0 := by
      simp only [f, G.invSqrtDegMatrix_mulVec_apply]
      exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdu₀)).ne') hu₀
    have hreach : ∀ {a b : V}, G.Walk a b → |f b| = |f a| := @fun a b w ↦ by
      induction w with | nil => rfl | cons hadj _ ih => rw [ih, hedge _ _ hadj, abs_neg]
    refine ⟨G.connectedComponentMk u₀, ⟨u₀, rfl, hdu₀⟩, ⟨Coloring.mk
      (fun v ↦ if 0 < f v.val then (0 : Fin 2) else 1) fun {u v} hadj ↦ ?_⟩⟩
    obtain ⟨w⟩ := ConnectedComponent.exact u.property.symm
    have hfu : f u.val ≠ 0 := abs_ne_zero.mp ((hreach w).symm ▸ abs_ne_zero.mpr hfu₀)
    have hfv : f v.val = -f u.val := hedge v.val u.val hadj.symm
    rcases lt_or_gt_of_ne hfu with hneg | hpos
    · simp [not_lt.mpr hneg.le, show (0 : ℝ) < f v.val by linarith]
    · simp [hpos, not_lt.mpr (show f v.val < 0 by linarith).le]
  · rintro ⟨C, ⟨u₀, hu₀C, hdu₀⟩, ⟨c⟩⟩
    classical
    let f : V → ℝ := fun v ↦ if hv : v ∈ C.supp then (if c ⟨v, hv⟩ = 0 then 1 else -1) else 0
    let y : V → ℝ := G.sqrtDegMatrix *ᵥ f
    have hy_ne : y ≠ 0 := fun h0 ↦ by
      have hyu := congrFun h0 u₀
      simp only [y, G.sqrtDegMatrix_mulVec_apply, Pi.zero_apply, f, hu₀C, ↓reduceDIte] at hyu
      have hne : Real.sqrt (G.degree u₀) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdu₀)).ne'
      split_ifs at hyu with hc <;> exact hne (by linarith)
    have hy_quad : y ⬝ᵥ ((1 + G.normSymmAdjMatrix) *ᵥ y) = 0 := by
      rw [dotProduct_one_add_normSymmAdjMatrix_eq]
      have h1 : (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by by_cases hu : G.degree u = 0 <;> simp [y, hu]
      have h2 : (∑ s ∈ G.edgeFinset, Sym2.lift
            ⟨fun u v ↦ ((G.invSqrtDegMatrix *ᵥ y) u + (G.invSqrtDegMatrix *ᵥ y) v) ^ 2,
              fun _ _ ↦ by ring⟩ s) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        cases s using Sym2.ind with | _ u v =>
          have hadj : G.Adj u v := (G.mem_edgeFinset).mp hs
          have hdu : (G.invSqrtDegMatrix *ᵥ y) u = f u := by
            simp [y, G.invSqrtDegMatrix_mulVec_apply, G.sqrtDegMatrix_mulVec_apply,
              (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj))).ne']
          have hdv : (G.invSqrtDegMatrix *ᵥ y) v = f v := by
            simp [y, G.invSqrtDegMatrix_mulVec_apply, G.sqrtDegMatrix_mulVec_apply,
              (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj.symm))).ne']
          simp only [Sym2.lift_mk, hdu, hdv]
          have hc_iff : u ∈ C.supp ↔ v ∈ C.supp := ConnectedComponent.mem_supp_congr_adj C hadj
          by_cases hu : u ∈ C.supp
          · have hv : v ∈ C.supp := hc_iff.mp hu
            have hne : c ⟨u, hu⟩ ≠ c ⟨v, hv⟩ := c.valid hadj
            simp only [f, hu, hv, ↓reduceDIte]
            have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
            rcases h01 (c ⟨u, hu⟩) with hcu | hcu <;>
              rcases h01 (c ⟨v, hv⟩) with hcv | hcv <;> simp [hcu, hcv] at hne ⊢
          · have hv : v ∉ C.supp := fun h ↦ hu (hc_iff.mpr h)
            simp only [f, hu, hv, ↓reduceDIte, add_zero, sq_eq_zero_iff]
      rw [h1, mul_zero, zero_add, h2]
    have hy_dot_mul : y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) = (-1 : ℝ) * (y ⬝ᵥ y) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add] at hy_quad; linarith
    have hy_dot_pos : 0 < y ⬝ᵥ y := by
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy_ne
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨v₀, Finset.mem_univ v₀, by simpa [← sq] using sq_pos_of_ne_zero hv₀⟩
    obtain ⟨hnorm, hquad⟩ := G.normSymmAdjMatrix_spectral_quad y
    have hray : G.normAdjEigenvalue last * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) := by
      rw [hnorm, hquad, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (G.normAdjEigenvalue_antitone (Nat.le_sub_one_of_lt j.is_lt))
          (sq_nonneg _)
    rw [hy_dot_mul] at hray
    exact le_antisymm (le_of_mul_le_mul_right hray hy_dot_pos) (G.neg_one_le_normAdjEigenvalue last)

omit [DecidableEq V] in
private lemma Connected.degree_pos_of_two_le_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hconn.preconnected.degree_pos_of_nontrivial v

/-- On a connected graph with `2 ≤ Fintype.card V`, `μ_{n-1}(G) = -1 ↔ G.IsBipartite`. -/
theorem Connected.normAdjEigenvalue_last_eq_neg_one_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.normAdjEigenvalue ⟨Fintype.card V - 1, by omega⟩ = -1 ↔ G.IsBipartite := by
  have : Nonempty V := hconn.nonempty
  rw [G.normAdjEigenvalue_last_eq_neg_one_iff]
  refine ⟨?_, fun ⟨c⟩ ↦ ⟨G.connectedComponentMk hconn.nonempty.some,
    ⟨hconn.nonempty.some, rfl, Connected.degree_pos_of_two_le_card hconn hcard _⟩,
    ⟨c.comp ⟨Subtype.val, fun h ↦ h⟩⟩⟩⟩
  rintro ⟨C, _, hbip⟩
  have hsupp : ∀ v : V, v ∈ C.supp :=
    fun v ↦ hconn.preconnected.subsingleton_connectedComponent.elim _ _
  obtain ⟨c⟩ := hbip
  exact ⟨c.comp ⟨fun v ↦ ⟨v, hsupp v⟩, fun h ↦ h⟩⟩

omit [DecidableEq V] in
/-- In any finite graph, every vertex of the induced subgraph on `{v | 0 < G.degree v}` has the
same degree as in `G`, hence positive degree. -/
theorem degree_induce_posDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : {v : V // 0 < G.degree v}) :
    (G.induce {v : V | 0 < G.degree v}).degree u = G.degree u.val := by
  let H := G.induce {v : V | 0 < G.degree v}
  rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : {v : V // 0 < G.degree v}) _ ↦ w.val)
    (fun w hw ↦ (G.mem_neighborFinset u.val w.val).mpr ((H.mem_neighborFinset u w).mp hw))
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
  have hadj : G.Adj u.val w := (G.mem_neighborFinset u.val w).mp hw
  exact ⟨⟨w, G.degree_pos_of_adj hadj.symm⟩,
    (H.mem_neighborFinset u ⟨w, G.degree_pos_of_adj hadj.symm⟩).mpr hadj, rfl⟩

/-- The characteristic polynomial of `G.normSymmAdjMatrix` factors as that of the induced subgraph
on non-isolated vertices times `(X - 1) ^ |{v | ¬ 0 < G.degree v}|`. -/
theorem charpoly_normSymmAdjMatrix_eq_induce_posDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    let U : Set V := {v : V | 0 < G.degree v}
    G.normSymmAdjMatrix.charpoly =
      (G.induce U).normSymmAdjMatrix.charpoly *
        (Polynomial.X - 1) ^ Fintype.card {v : V // ¬ 0 < G.degree v} := by
  classical
  intro U
  let H := G.induce U
  let e : V ≃ ↑U ⊕ {v : V // v ∉ U} := (Equiv.sumCompl (· ∈ U)).symm
  have hdeg_pos : ∀ a : ↑U, H.degree a = G.degree a.val := G.degree_induce_posDegree
  have hblock : G.normSymmAdjMatrix.reindex e e =
      Matrix.fromBlocks H.normSymmAdjMatrix 0 0
        (1 : Matrix {v : V // v ∉ U} {v : V // v ∉ U} ℝ) := by
    ext x y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    change G.normSymmAdjMatrix (Equiv.sumCompl (· ∈ U) x) (Equiv.sumCompl (· ∈ U) y) = _
    rcases x with a | a <;> rcases y with b | b
    · simp only [Equiv.sumCompl_apply_inl, Matrix.fromBlocks_apply₁₁]
      by_cases hab : a = b
      · subst hab; simp [hdeg_pos a]
      · have hab' : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
        by_cases hadj : H.Adj a b
        · have hadj' : G.Adj a.val b.val := hadj
          rw [G.normSymmAdjMatrix_apply_of_adj hadj', H.normSymmAdjMatrix_apply_of_adj hadj,
            hdeg_pos a, hdeg_pos b]
        · rw [G.normSymmAdjMatrix_apply_of_ne_not_adj hab' hadj,
            H.normSymmAdjMatrix_apply_of_ne_not_adj hab hadj]
    · have hb0 : G.degree b.val = 0 :=
        Nat.eq_zero_of_not_pos (show ¬ 0 < G.degree b.val from b.property)
      have hne : a.val ≠ b.val := fun h ↦ by
        have ha : 0 < G.degree a.val := a.property; rw [h] at ha; omega
      simp [G.normSymmAdjMatrix_apply_of_ne_not_adj hne
        fun h ↦ (G.degree_pos_of_adj h.symm).ne' hb0]
    · have ha0 : G.degree a.val = 0 :=
        Nat.eq_zero_of_not_pos (show ¬ 0 < G.degree a.val from a.property)
      have hne : a.val ≠ b.val := fun h ↦ by
        have hb : 0 < G.degree b.val := b.property; rw [← h] at hb; omega
      simp [G.normSymmAdjMatrix_apply_of_ne_not_adj hne fun h ↦ (G.degree_pos_of_adj h).ne' ha0]
    · simp only [Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₂₂]
      have ha0 : G.degree a.val = 0 :=
        Nat.eq_zero_of_not_pos (show ¬ 0 < G.degree a.val from a.property)
      by_cases hab : a = b
      · subst hab; simp [ha0]
      · have hab' : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
        simp [G.normSymmAdjMatrix_apply_of_ne_not_adj hab'
          (fun h ↦ (G.degree_pos_of_adj h).ne' ha0), Matrix.one_apply_ne hab]
  have h1char : (1 : Matrix {v : V // v ∉ U} {v : V // v ∉ U} ℝ).charpoly =
      (Polynomial.X - 1) ^ Fintype.card {v : V // ¬ 0 < G.degree v} := by
    rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal]
    have hc : Fintype.card {v : V // v ∉ U} = Fintype.card {v : V // ¬ 0 < G.degree v} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (Iff.of_eq Set.mem_ofPred_eq).not)
    simp [hc]
  rw [← Matrix.charpoly_reindex e G.normSymmAdjMatrix, hblock,
    Matrix.charpoly_fromBlocks_zero₁₂, h1char]

omit [DecidableEq V] in
private lemma card_posDegree_set (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype ↑{v : V | 0 < G.degree v}] :
    Fintype.card ↑{v : V | 0 < G.degree v} = Fintype.card {v : V // 0 < G.degree v} := by
  simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.of_eq Set.mem_ofPred_eq)

/-- Deleting isolated vertices preserves the tail of the sorted normalized adjacency spectrum:
if `U = {v | 0 < G.degree v}` has at least `2` vertices, then `μ_{n-1}(G) = μ_{|U|-1}(G[U])` and
`μ_{n-2}(G) = μ_{|U|-2}(G[U])`. -/
theorem normAdjEigenvalue_induce_posDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hU : 2 ≤ Fintype.card {v : V // 0 < G.degree v}) :
    let U : Set V := {v : V | 0 < G.degree v}
    let H := G.induce U
    G.normAdjEigenvalue ⟨Fintype.card V - 2, by
      have := Fintype.card_subtype_le (fun v : V ↦ 0 < G.degree v); omega⟩ =
        H.normAdjEigenvalue ⟨Fintype.card U - 2, by
          dsimp only [U]; rw [G.card_posDegree_set]; omega⟩ ∧
      G.normAdjEigenvalue ⟨Fintype.card V - 1, by
        have := Fintype.card_subtype_le (fun v : V ↦ 0 < G.degree v); omega⟩ =
        H.normAdjEigenvalue ⟨Fintype.card U - 1, by
          dsimp only [U]; rw [G.card_posDegree_set]; omega⟩ := by
  intro U H
  let m := Fintype.card {v : V // ¬ 0 < G.degree v}
  have hcardU : Fintype.card U = Fintype.card {v : V // 0 < G.degree v} := G.card_posDegree_set
  have hU' : 2 ≤ Fintype.card U := hcardU ▸ hU
  have hcard : Fintype.card V = m + Fintype.card U := by
    simp only [m, hcardU, ← Nat.card_eq_fintype_card]
    have hs := Nat.card_congr (Equiv.sumCompl (fun v : V ↦ 0 < G.degree v))
    rw [Nat.card_sum] at hs; omega
  have hpoly : G.normSymmAdjMatrix.charpoly =
      H.normSymmAdjMatrix.charpoly * (Polynomial.X - Polynomial.C (1 : ℝ)) ^ m := by
    rw [Polynomial.C_1]; exact G.charpoly_normSymmAdjMatrix_eq_induce_posDegree
  have hroots : G.normSymmAdjMatrix.charpoly.roots =
      Multiset.replicate m (1 : ℝ) + Multiset.map H.normAdjEigenvalue Finset.univ.val := by
    rw [hpoly, Polynomial.roots_mul (mul_ne_zero
        (Matrix.charpoly_monic H.normSymmAdjMatrix).ne_zero
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (1 : ℝ)))),
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      H.isHermitian_normSymmAdjMatrix.roots_charpoly_eq_eigenvalues₀, add_comm]
    rfl
  have hmap : Multiset.map RCLike.re (Multiset.map H.normAdjEigenvalue Finset.univ.val) =
      (List.ofFn H.normAdjEigenvalue : Multiset ℝ) := by
    rw [Multiset.map_map, ← Fin.univ_val_map H.normAdjEigenvalue]; simp [RCLike.re_to_real]
  have hsort : (G.normSymmAdjMatrix.charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.replicate m (1 : ℝ) ++ List.ofFn H.normAdjEigenvalue := by
    rw [hroots, Multiset.map_add, Multiset.map_replicate, RCLike.re_to_real, hmap,
      ← Multiset.coe_replicate]
    change (↑(List.replicate m (1 : ℝ) ++ List.ofFn H.normAdjEigenvalue) : Multiset ℝ).sort
      (· ≥ ·) = _
    rw [Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, fun a ha b hb ↦ ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn, ge_iff_le]
      exact H.normAdjEigenvalue_antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact H.normAdjEigenvalue_le_one i
  have hofFn : List.ofFn G.normAdjEigenvalue =
      List.replicate m (1 : ℝ) ++ List.ofFn H.normAdjEigenvalue :=
    G.isHermitian_normSymmAdjMatrix.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort
  have hidx : ∀ k (hk : k < Fintype.card U) (hmk : m + k < Fintype.card V),
      G.normAdjEigenvalue ⟨m + k, hmk⟩ = H.normAdjEigenvalue ⟨k, hk⟩ := fun k hk hmk ↦ by
    have hlen1 : m + k < (List.ofFn G.normAdjEigenvalue).length := by
      rw [List.length_ofFn]; exact hmk
    have hlen2 : m + k < (List.replicate m (1 : ℝ) ++ List.ofFn H.normAdjEigenvalue).length := by
      rw [List.length_append, List.length_replicate, List.length_ofFn]; omega
    have hget : (List.ofFn G.normAdjEigenvalue)[m + k]'hlen1 =
        (List.replicate m (1 : ℝ) ++ List.ofFn H.normAdjEigenvalue)[m + k]'hlen2 := by
      simp only [hofFn]
    rw [List.getElem_ofFn, List.getElem_append_right (by simp)] at hget
    simp only [List.length_replicate, add_tsub_cancel_left, List.getElem_ofFn] at hget
    exact hget
  refine ⟨?_, ?_⟩
  · have h1 := hidx (Fintype.card U - 2) (by omega) (by omega)
    exact (congrArg G.normAdjEigenvalue (Fin.ext (by dsimp only; omega))).trans h1
  · have h2 := hidx (Fintype.card U - 1) (by omega) (by omega)
    exact (congrArg G.normAdjEigenvalue (Fin.ext (by dsimp only; omega))).trans h2

end SortedSpectrum

/-! ### 4. Rayleigh Bounds, Orthogonal Eigenfunctions, and Isomorphism Invariance -/

section RayleighAndEigenfunctions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lower Rayleigh bound for the smallest normalized adjacency eigenvalue `μ_{n-1}` in terms of
`degInner` and `normWalkMatrix`, valid unconditionally on all nonempty finite graphs. -/
theorem normAdjEigenvalue_last_mul_degInner_le [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) :
    G.normAdjEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        G.degInner f f ≤
      G.degInner f (G.normWalkMatrix *ᵥ f) := by
  obtain ⟨hnorm, hquad⟩ := G.normSymmAdjMatrix_spectral_quad (G.sqrtDegMatrix *ᵥ f)
  rw [G.degInner_eq_dotProduct_sqrtDeg f f, G.degInner_normWalkMatrix_eq_dotProduct f f,
    hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (G.normAdjEigenvalue_antitone (Nat.le_sub_one_of_lt j.is_lt))
      (sq_nonneg _)

private lemma Connected.basis_zero_eq_const_mul_sqrtDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
    let j₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    ∃ c : ℝ, c ≠ 0 ∧ (⇑(b j₀) : V → ℝ) = fun u ↦ c * Real.sqrt (G.degree u) := by
  intro e b j₀
  have : Nonempty V := hconn.nonempty
  have hb0_eig : G.normLapMatrix *ᵥ ⇑(b j₀) = 0 := by
    have hev := (G.normSymmAdjMatrix_basis_eig j₀).2.2
    rw [G.normAdjEigenvalue_zero_eq_one, one_smul] at hev
    rw [G.normLapMatrix_eq_one_sub_normSymmAdjMatrix, Matrix.sub_mulVec, Matrix.one_mulVec,
      hev, sub_self]
  have hedge := (G.normLapMatrix_mulVec_eq_zero_iff _).mp hb0_eig
  have hb0_const : ∀ u v : V,
      (⇑(b j₀)) u / Real.sqrt (G.degree u) = (⇑(b j₀)) v / Real.sqrt (G.degree v) := by
    intro u v
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  obtain ⟨v₀⟩ := hconn.nonempty
  have hdeg := Connected.degree_pos_of_two_le_card hconn hcard
  refine ⟨(⇑(b j₀)) v₀ / Real.sqrt (G.degree v₀), fun hc0 ↦ ?_, funext fun u ↦ ?_⟩
  · have hzero : b j₀ = 0 := by
      ext u
      have hu := (hb0_const u v₀).trans hc0
      have hsqrt : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))).ne'
      exact (div_eq_zero_iff.mp hu).resolve_right hsqrt
    exact b.orthonormal.ne_zero j₀ hzero
  · have hsqrt : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))).ne'
    exact (div_eq_iff hsqrt).mp (hb0_const u v₀)

private lemma repr_sqrtDeg_zero_eq_mul_degInner_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {b₀ : V → ℝ} {c : ℝ} (hb₀ : b₀ = fun u ↦ c * Real.sqrt (G.degree u)) (f : V → ℝ) :
    (G.sqrtDegMatrix *ᵥ f) ⬝ᵥ b₀ = c * G.degInner f 1 := by
  rw [G.degInner_def, Finset.mul_sum]
  simp only [dotProduct, G.sqrtDegMatrix_mulVec_apply, hb₀]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Pi.one_apply, mul_one]
  conv_rhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg (G.degree u))]
  ring

/-- Upper Rayleigh bound for `μ₁(G)` (i.e. `μ₂` in 1-indexed notation) on connected finite graphs
with `2 ≤ Fintype.card V`: every `f` with `⟨f, 1⟩_G = 0` satisfies
`⟨f, D⁻¹ A f⟩_G ≤ μ₁(G) ⟨f, f⟩_G`. -/
theorem Connected.degInner_normWalkMatrix_le_normAdjEigenvalue_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {f : V → ℝ} (hf : G.degInner f 1 = 0) :
    G.degInner f (G.normWalkMatrix *ᵥ f) ≤ G.normAdjEigenvalue ⟨1, hcard⟩ * G.degInner f f := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
  let j₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  obtain ⟨c, _, hb0_eq⟩ := Connected.basis_zero_eq_const_mul_sqrtDeg hconn hcard
  let y := G.sqrtDegMatrix *ᵥ f
  let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hrepr0 : b.repr yL j₀ = 0 := by
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change y ⬝ᵥ ⇑(b j₀) = 0
    rw [G.repr_sqrtDeg_zero_eq_mul_degInner_one hb0_eq f, hf, mul_zero]
  obtain ⟨hnorm, hquad⟩ := G.normSymmAdjMatrix_spectral_quad y
  change y ⬝ᵥ y = ∑ j, (b.repr yL j) ^ 2 at hnorm
  change y ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) = ∑ j, G.normAdjEigenvalue j * (b.repr yL j) ^ 2 at hquad
  rw [G.degInner_eq_dotProduct_sqrtDeg f f, G.degInner_normWalkMatrix_eq_dotProduct f f,
    hnorm, hquad, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hrepr0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have h1le : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ j :=
    Fin.mk_le_mk.mpr (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0))
  exact mul_le_mul_of_nonneg_right (G.normAdjEigenvalue_antitone h1le) (sq_nonneg _)

/-- Existence of a unit-norm `μᵢ`-eigenfunction of `G.normWalkMatrix` whenever all vertices have
positive degree. -/
theorem exists_normWalkMatrix_eigenvector (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (i : Fin (Fintype.card V)) :
    ∃ f : V → ℝ, G.degNorm f = 1 ∧ G.normWalkMatrix *ᵥ f = G.normAdjEigenvalue i • f := by
  let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  let f := G.invSqrtDegMatrix *ᵥ ⇑(b i)
  have hSf : G.sqrtDegMatrix *ᵥ f = ⇑(b i) := by
    rw [Matrix.mulVec_mulVec, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec]
  obtain ⟨hnorm_bi, _, hBi⟩ := G.normSymmAdjMatrix_basis_eig i
  exact ⟨f, by rw [G.degNorm_def, G.degInner_eq_dotProduct_sqrtDeg, hSf, hnorm_bi, Real.sqrt_one],
    (G.normSymmAdjMatrix_mulVec_eq_smul_iff hdeg ⇑(b i) _).mp hBi⟩

/-- On a connected graph with `2 ≤ Fintype.card V`, every non-top sorted eigenvalue `μᵢ` (`0 < i`)
admits a unit-norm eigenfunction of `G.normWalkMatrix` orthogonal to `1` (`⟨f, 1⟩_G = 0`). -/
theorem exists_normWalkMatrix_eigenvector_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    ∃ f : V → ℝ, G.degNorm f = 1 ∧ G.degInner f 1 = 0 ∧
      G.normWalkMatrix *ᵥ f = G.normAdjEigenvalue i • f := by
  have hdeg := Connected.degree_pos_of_two_le_card hconn hcard
  let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  let j₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let f := G.invSqrtDegMatrix *ᵥ ⇑(b i)
  have hSf : G.sqrtDegMatrix *ᵥ f = ⇑(b i) := by
    rw [Matrix.mulVec_mulVec, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec]
  obtain ⟨hnorm_bi, _, hBi⟩ := G.normSymmAdjMatrix_basis_eig i
  obtain ⟨c, hc_ne, hb0_eq⟩ := Connected.basis_zero_eq_const_mul_sqrtDeg hconn hcard
  have hne : j₀ ≠ i := fun h ↦ by have := Fin.ext_iff.mp h; dsimp [j₀] at this; omega
  have hf1 : G.degInner f 1 = 0 := by
    have hmul : c * G.degInner f 1 = 0 := by
      rw [← G.repr_sqrtDeg_zero_eq_mul_degInner_one hb0_eq f, hSf]
      exact (G.normSymmAdjMatrix_basis_eig j₀).2.1 i hne.symm
    exact (mul_eq_zero.mp hmul).resolve_left hc_ne
  exact ⟨f, by rw [G.degNorm_def, G.degInner_eq_dotProduct_sqrtDeg, hSf, hnorm_bi, Real.sqrt_one],
    hf1, (G.normSymmAdjMatrix_mulVec_eq_smul_iff hdeg ⇑(b i) _).mp hBi⟩

/-- Whenever `∀ v, 0 < G.degree v` and `2 ≤ Fintype.card V`, there exists a pair of orthogonal
unit-norm eigenfunctions `(f, g)` for `(μ_{n-1}, μ_{n-2})` of `G.normWalkMatrix`. -/
theorem exists_normWalkMatrix_eigenvector_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hdeg : ∀ v : V, 0 < G.degree v) :
    ∃ f g : V → ℝ,
      G.degNorm f = 1 ∧ G.degNorm g = 1 ∧ G.degInner f g = 0 ∧
        G.normWalkMatrix *ᵥ f = G.normAdjEigenvalue ⟨Fintype.card V - 1, by omega⟩ • f ∧
        G.normWalkMatrix *ᵥ g = G.normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩ • g := by
  let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  let i₁ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  let i₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  have hne : i₁ ≠ i₂ := fun h ↦ by have := Fin.ext_iff.mp h; dsimp [i₁, i₂] at this; omega
  let f := G.invSqrtDegMatrix *ᵥ ⇑(b i₁)
  let g := G.invSqrtDegMatrix *ᵥ ⇑(b i₂)
  have hSf : G.sqrtDegMatrix *ᵥ f = ⇑(b i₁) := by
    rw [Matrix.mulVec_mulVec, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec]
  have hSg : G.sqrtDegMatrix *ᵥ g = ⇑(b i₂) := by
    rw [Matrix.mulVec_mulVec, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec]
  obtain ⟨hnorm1, _, hB1⟩ := G.normSymmAdjMatrix_basis_eig i₁
  obtain ⟨hnorm2, horth2, hB2⟩ := G.normSymmAdjMatrix_basis_eig i₂
  exact ⟨f, g,
    by rw [G.degNorm_def, G.degInner_eq_dotProduct_sqrtDeg, hSf, hnorm1, Real.sqrt_one],
    by rw [G.degNorm_def, G.degInner_eq_dotProduct_sqrtDeg, hSg, hnorm2, Real.sqrt_one],
    by rw [G.degInner_eq_dotProduct_sqrtDeg, hSf, hSg, horth2 i₁ hne],
    (G.normSymmAdjMatrix_mulVec_eq_smul_iff hdeg ⇑(b i₁) _).mp hB1,
    (G.normSymmAdjMatrix_mulVec_eq_smul_iff hdeg ⇑(b i₂) _).mp hB2⟩

/-- Isomorphic finite simple graphs have identical sorted normalized adjacency eigenvalues. -/
theorem Iso.normAdjEigenvalue_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (i : Fin (Fintype.card W)) :
    H.normAdjEigenvalue i =
      G.normAdjEigenvalue (finCongr (Fintype.card_congr e.toEquiv).symm i) := by
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [H.normAdjEigenvalue_eq_one_sub_normLapMatrix, G.normAdjEigenvalue_eq_one_sub_normLapMatrix]
  have heig := congrFun e.eigenvalues₀_normLapMatrix_eq (Fin.rev i)
  change H.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i) =
    G.isHermitian_normLapMatrix.eigenvalues₀ (finCongr hc.symm (Fin.rev i)) at heig
  rw [heig]; congr 2; ext; simp [Fin.rev, hc]

end RayleighAndEigenfunctions

/-! ### 5. Concrete Witnesses and Sharpness -/

section Witnesses

/-- On the single-vertex graph `K₁`, `M(K₁) = 1`, `P(K₁) = 0`, and `μ₀ = 1`. -/
theorem normSymmAdjMatrix_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).normSymmAdjMatrix = 1 ∧
      (⊥ : SimpleGraph (Fin 1)).normWalkMatrix = 0 ∧
      (⊥ : SimpleGraph (Fin 1)).normAdjEigenvalue 0 = 1 := by
  refine ⟨normSymmAdjMatrix_bot, ?_, normAdjEigenvalue_zero_eq_one _⟩
  ext u v; simp [normWalkMatrix_apply]

/-- On `K₂`, the sorted eigenvalues of `M(K₂)` are `![1, -1]`. -/
theorem normAdjEigenvalue_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue = ![1, -1] := by
  ext i
  rw [(⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue_eq_one_sub_normLapMatrix i]
  fin_cases i
  · change 1 - (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ 1 = 1
    rw [eigenvalues₀_normLapMatrix_top_fin_two_one]; norm_num
  · change 1 - (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ 0 = -1
    rw [eigenvalues₀_normLapMatrix_top_fin_two_zero]; norm_num

/-- On `K₃`, the sorted eigenvalues of `M(K₃)` are `![1, -1/2, -1/2]`. -/
theorem normAdjEigenvalue_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue = ![1, -1 / 2, -1 / 2] := by
  ext i
  rw [(⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue_eq_normAdjMatrix_of_regular
    IsRegularOfDegree.top (by norm_num) i]
  simpa using congrFun eigenvalues₀_normAdjMatrix_completeGraph_fin_three i

/-- On `K₂ ⊔ K₁`, `μ₁ = 1` and `μ₂ = -1` while `⟨e₂, P e₂⟩_G = 0`, witnessing both
disconnectedness and isolated-vertex zero norm. -/
theorem normAdjEigenvalue_k2_disjoint_k1 :
    let G : SimpleGraph (Fin 2 ⊕ Fin 1) :=
      (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))
    let f : Fin 2 ⊕ Fin 1 → ℝ := fun x ↦ match x with | .inl _ => 0 | .inr _ => 1
    ∀ [DecidableRel G.Adj],
      G.normAdjEigenvalue ⟨1, by simp⟩ = 1 ∧
        G.normAdjEigenvalue ⟨2, by simp⟩ = -1 ∧
        G.degInner f 1 = 0 ∧ G.degInner f f = 0 ∧ f ≠ 0 := by
  intro G f _
  let C := G.connectedComponentMk (.inl 0)
  have hbip : (G.induce C.supp).IsBipartite := by
    refine ⟨Coloring.mk (fun v ↦ match v.val with | .inl a => a | .inr _ => 0) ?_⟩
    rintro ⟨a | _, _⟩ ⟨b | _, _⟩ hadj
    · exact fun h ↦ by fin_cases a <;> fin_cases b <;> simp_all [G]
    all_goals simp [G] at hadj
  have hlast : G.normAdjEigenvalue ⟨2, by simp⟩ = -1 := by
    have h2 : (⟨2, by simp⟩ : Fin (Fintype.card (Fin 2 ⊕ Fin 1))) =
        ⟨Fintype.card (Fin 2 ⊕ Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
      Fin.ext (by simp)
    refine h2 ▸ (G.normAdjEigenvalue_last_eq_neg_one_iff).mpr ⟨C, ⟨.inl 0, rfl, ?_⟩, hbip⟩
    exact @SimpleGraph.Adj.degree_pos_left _ G (.inl 0) (Subtype.fintype _) (.inl 1)
      (SimpleGraph.sum_adj_inl.mpr (by decide))
  have hnotconn : ¬ G.Connected := fun h ↦ by
    have hc : ∀ {u v : Fin 2 ⊕ Fin 1}, G.Adj u v → u.isLeft = v.isLeft := by
      rintro (a | a) (b | b) hadj <;> simp [G] at hadj; rfl
    have hwalk : ∀ {u v : Fin 2 ⊕ Fin 1}, G.Walk u v → u.isLeft = v.isLeft :=
      @fun u v w ↦ by induction w with | nil => rfl | cons ha _ ih => exact (hc ha).trans ih
    obtain ⟨w⟩ := h (.inl 0) (.inr 0)
    exact Bool.false_ne_true (hwalk w).symm
  have hone : G.normAdjEigenvalue ⟨1, by simp⟩ = 1 :=
    (G.normAdjEigenvalue_one_eq_one_iff (by simp : 2 ≤ Fintype.card (Fin 2 ⊕ Fin 1))).mpr hnotconn
  have hiso : G.IsIsolated (.inr (0 : Fin 1)) := fun x hadj ↦ by
    rcases x with a | b <;> simp [G] at hadj
  have hzero : ∀ inst : Fintype ↑(G.neighborSet (.inr (0 : Fin 1))),
      @SimpleGraph.degree _ G (.inr 0) inst = 0 := fun inst ↦
    @SimpleGraph.IsIsolated.degree_eq_zero _ G (.inr 0) inst hiso
  have hf1 : G.degInner f 1 = 0 := by
    rw [G.degInner_def, Fintype.sum_sum_type, Fin.sum_univ_one, hzero _]; simp [f]
  have hff : G.degInner f f = 0 := by
    rw [G.degInner_def, Fintype.sum_sum_type, Fin.sum_univ_one, hzero _]; simp [f]
  exact ⟨hone, hlast, hf1, hff, fun h ↦ by have := congrFun h (.inr 0); simp [f] at this⟩

end Witnesses

end SimpleGraph
