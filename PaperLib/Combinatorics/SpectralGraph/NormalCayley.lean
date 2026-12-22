module

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard

import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition
import TauCeti.RingTheory.Idempotents.Module

/-!
# Weighted Cayley Matrices and the Spectrum of Normal Cayley Graphs

This module develops the spectral theory of weighted Cayley convolution matrices and normal
(conjugation-invariant) Cayley simple graphs on finite groups, culminating in the
Babai–Diaconis–Shahshahani–Roichman character formula for characteristic polynomials, real spectrum
multisets, and eigenvalue multiplicities:

1. **Weighted Cayley matrices and normal Cayley graphs**: `SimpleGraph.cayleyWeightMatrix`,
   linearity, entrywise functoriality, trace, transpose/symmetry and conjugate-transpose/Hermitian
   criteria, constant row and column sums, all-ones eigenvector, left/right and conjugation
   symmetry of `SimpleGraph.mulCayley S` under conjugation invariance, membership in
   `(mulCayley S).weightedAdjSet`, and identification of `(mulCayley S).adjMatrix R` with an
   indicator weighted Cayley matrix.
2. **Normal Cayley character eigenvalues and spectrum decomposition**:
   `SimpleGraph.normalCayleyEigenvalue` and `SimpleGraph.normalCayleySetEigenvalue`, reality of
   character eigenvalues for inverse-symmetric real weights, the central group-algebra
   factorization of `(cayleyWeightMatrix w).charpoly` over `ℂ` and `ℝ` via primitive central
   idempotents, root multiset and algebraic multiplicity formulas, and specializations to
   `SimpleGraph.mulCayley S` both for arbitrary complete irreducible families and canonically via
   `TauCeti.irreducibleRepresentation`.
3. **Non-abelian `S₃` transposition witnesses and normality sharpness**: on the non-abelian
   symmetric group `Equiv.Perm (Fin 3)`, the conjugacy class of transpositions
   `swapClassFinThree = {σ | σ.IsSwap}` realizes `mulCayley swapClassFinThree ≃g K_{3,3}` with
   character eigenvalues `3`, `-3`, and `0` on the trivial, sign, and two-dimensional standard
   representations and multiplicities `1`, `1`, and `2² = 4`; by contrast, the non-normal singleton
   transposition `{Equiv.swap 0 1}` has standard-character value `0` yet multiplicity `0` at `0`.

## Main declarations

- **Weighted Cayley matrices & normal `mulCayley` bridges**: `SimpleGraph.cayleyWeightMatrix`,
  `SimpleGraph.cayleyWeightMatrix_def`, `SimpleGraph.cayleyWeightMatrix_apply`,
  `SimpleGraph.trace_cayleyWeightMatrix`, `SimpleGraph.cayleyWeightMatrix_zero`,
  `SimpleGraph.cayleyWeightMatrix_add`, `SimpleGraph.cayleyWeightMatrix_sub`,
  `SimpleGraph.cayleyWeightMatrix_neg`, `SimpleGraph.cayleyWeightMatrix_smul`,
  `SimpleGraph.cayleyWeightMatrix_sum`, `SimpleGraph.map_cayleyWeightMatrix`,
  `SimpleGraph.transpose_cayleyWeightMatrix`, `SimpleGraph.isSymm_cayleyWeightMatrix`,
  `SimpleGraph.conjTranspose_cayleyWeightMatrix`, `SimpleGraph.isHermitian_cayleyWeightMatrix`,
  `SimpleGraph.sum_cayleyWeightMatrix_row`, `SimpleGraph.sum_cayleyWeightMatrix_col`,
  `SimpleGraph.cayleyWeightMatrix_mulVec_const`, `SimpleGraph.mulCayley_isConj_adj_iff`,
  `SimpleGraph.mulCayley_adj_mul_right_iff`, `SimpleGraph.mulCayley_adj_conj_iff`,
  `SimpleGraph.mulCayley_adj_iff_mul_inv_mem`,
  `SimpleGraph.mulCayley_adj_iff_mul_inv_mem_of_one_notMem`,
  `SimpleGraph.cayleyWeightMatrix_mem_weightedAdjSet`,
  `SimpleGraph.adjMatrix_mulCayley_eq_cayleyWeightMatrix`,
  `SimpleGraph.adjMatrix_mulCayley_eq_cayleyWeightMatrix_of_one_notMem`.
- **Babai–Diaconis–Shahshahani–Roichman theorem**: `SimpleGraph.normalCayleyEigenvalue`,
  `SimpleGraph.normalCayleySetEigenvalue`, `SimpleGraph.normalCayleyEigenvalue_trivial`,
  `SimpleGraph.normalCayleyEigenvalue_eq_of_equiv`,
  `SimpleGraph.im_normalCayleyEigenvalue_ofReal`,
  `SimpleGraph.coe_re_normalCayleyEigenvalue_ofReal`,
  `SimpleGraph.charpoly_cayleyWeightMatrix_complex`,
  `SimpleGraph.charpoly_cayleyWeightMatrix_real`,
  `SimpleGraph.roots_charpoly_cayleyWeightMatrix_real`,
  `SimpleGraph.count_roots_charpoly_cayleyWeightMatrix_real`,
  `SimpleGraph.charpoly_normalMulCayley_complex`,
  `SimpleGraph.charpoly_adjMatrix_mulCayley_real`,
  `SimpleGraph.spectrumMultiset_mulCayley`, `SimpleGraph.eigenvalueMultiplicity_normalMulCayley`,
  `SimpleGraph.spectrumMultiset_mulCayley_eq_sum_irreducibleRepresentation`,
  `SimpleGraph.eigenvalueMultiplicity_mulCayley_eq_sum_irreducibleRepresentation`.
- **Non-abelian `Equiv.Perm (Fin 3)` witnesses**: `SimpleGraph.not_mul_comm_perm_fin_three`,
  `SimpleGraph.swapClassFinThree`,
  `SimpleGraph.mulCayleyPermFinThreeSwapSetIsoCompleteBipartite`,
  `SimpleGraph.normalCayleySetEigenvalue_permFinThreeSwapSet_trivial`,
  `SimpleGraph.normalCayleySetEigenvalue_permFinThreeSwapSet_sign`,
  `SimpleGraph.normalCayleySetEigenvalue_permFinThreeSwapSet_standard`,
  `SimpleGraph.charpoly_adjMatrix_mulCayley_permFinThreeSwapSet`,
  `SimpleGraph.eigenvalueMultiplicity_mulCayley_permFinThreeSwapSet_three`,
  `SimpleGraph.eigenvalueMultiplicity_mulCayley_permFinThreeSwapSet_neg_three`,
  `SimpleGraph.eigenvalueMultiplicity_mulCayley_permFinThreeSwapSet_zero`,
  `SimpleGraph.not_conjInvariant_singleton_swap_perm_fin_three`,
  `SimpleGraph.normalCayleySetEigenvalue_singleton_swap_standard`,
  `SimpleGraph.eigenvalueMultiplicity_mulCayley_singleton_swap_zero`.

## References

* Jiaqi Liao, Guiying Yan, *An Erdős-Ko-Rado result for some principal series representations*,
  arXiv:2604.01953 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum Matrix MonoidAlgebra Pointwise Polynomial

namespace SimpleGraph

/-! ### 1. Weighted Cayley Matrices and Normal Cayley Graph Bridges -/

section CayleyWeightMatrix

variable {G R : Type*} [Group G]

/-- The weighted Cayley matrix `W_w ∈ M_G(R)` associated with a weight `w : G → R`, with `(u, v)`
entry `w (u * v⁻¹)`. -/
def cayleyWeightMatrix (w : G → R) : Matrix G G R :=
  Matrix.of fun u v ↦ w (u * v⁻¹)

/-- Definitional expansion of `SimpleGraph.cayleyWeightMatrix`. -/
theorem cayleyWeightMatrix_def (w : G → R) :
    cayleyWeightMatrix w = Matrix.of fun u v ↦ w (u * v⁻¹) :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.cayleyWeightMatrix`. -/
@[simp, grind =]
theorem cayleyWeightMatrix_apply (w : G → R) (u v : G) :
    cayleyWeightMatrix w u v = w (u * v⁻¹) :=
  rfl

/-- The trace of a weighted Cayley matrix on a finite group `G` equals `|G| • w 1`. -/
theorem trace_cayleyWeightMatrix [Fintype G] [AddCommMonoid R] (w : G → R) :
    (cayleyWeightMatrix w).trace = Fintype.card G • w 1 := by
  simp [Matrix.trace]

/-- The weighted Cayley matrix of the zero weight function is `0`. -/
@[simp, grind =]
theorem cayleyWeightMatrix_zero [Zero R] :
    cayleyWeightMatrix (0 : G → R) = 0 := by
  ext u v; rfl

/-- Additivity of `SimpleGraph.cayleyWeightMatrix` in the weight function. -/
theorem cayleyWeightMatrix_add [Add R] (w₁ w₂ : G → R) :
    cayleyWeightMatrix (w₁ + w₂) = cayleyWeightMatrix w₁ + cayleyWeightMatrix w₂ := by
  ext u v; rfl

/-- Subtraction compatibility of `SimpleGraph.cayleyWeightMatrix`. -/
theorem cayleyWeightMatrix_sub [Sub R] (w₁ w₂ : G → R) :
    cayleyWeightMatrix (w₁ - w₂) = cayleyWeightMatrix w₁ - cayleyWeightMatrix w₂ := by
  ext u v; rfl

/-- Negation compatibility of `SimpleGraph.cayleyWeightMatrix`. -/
theorem cayleyWeightMatrix_neg [Neg R] (w : G → R) :
    cayleyWeightMatrix (-w) = -cayleyWeightMatrix w := by
  ext u v; rfl

/-- Scalar multiplication compatibility of `SimpleGraph.cayleyWeightMatrix`. -/
theorem cayleyWeightMatrix_smul {S : Type*} [SMul S R] (c : S) (w : G → R) :
    cayleyWeightMatrix (c • w) = c • cayleyWeightMatrix w := by
  ext u v; rfl

/-- Finite sum compatibility of `SimpleGraph.cayleyWeightMatrix`. -/
theorem cayleyWeightMatrix_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → G → R) :
    cayleyWeightMatrix (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, cayleyWeightMatrix (f i) := by
  ext u v; simp [Matrix.sum_apply]

/-- Entrywise application of a function commutes with `SimpleGraph.cayleyWeightMatrix`. -/
theorem map_cayleyWeightMatrix {S : Type*} (w : G → R) (f : R → S) :
    (cayleyWeightMatrix w).map f = cayleyWeightMatrix (f ∘ w) := by
  ext u v; rfl

/-- Transposing `cayleyWeightMatrix w` inverts the group argument of `w`. -/
theorem transpose_cayleyWeightMatrix (w : G → R) :
    (cayleyWeightMatrix w)ᵀ = cayleyWeightMatrix (fun x ↦ w x⁻¹) := by
  ext u v; simp [Matrix.transpose_apply]

/-- If `w` is inverse-symmetric (`∀ x, w x⁻¹ = w x`), then `cayleyWeightMatrix w` is symmetric. -/
theorem isSymm_cayleyWeightMatrix {w : G → R} (hw : ∀ x, w x⁻¹ = w x) :
    (cayleyWeightMatrix w).IsSymm := by
  rw [Matrix.IsSymm, transpose_cayleyWeightMatrix]
  ext u v; exact hw (u * v⁻¹)

/-- Taking the conjugate transpose of `cayleyWeightMatrix w` conjugates and inverts the weight. -/
theorem conjTranspose_cayleyWeightMatrix [Star R] (w : G → R) :
    (cayleyWeightMatrix w)ᴴ = cayleyWeightMatrix (fun x ↦ star (w x⁻¹)) := by
  ext u v; simp [Matrix.conjTranspose_apply]

/-- Over any `⋆`-type (in particular `[RCLike 𝕜]`), if `∀ x, star (w x⁻¹) = w x`, then
`cayleyWeightMatrix w` is Hermitian. -/
theorem isHermitian_cayleyWeightMatrix [Star R] {w : G → R} (hw : ∀ x, star (w x⁻¹) = w x) :
    (cayleyWeightMatrix w).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_cayleyWeightMatrix]
  ext u v; exact hw (u * v⁻¹)

/-- Every row of `cayleyWeightMatrix w` on a finite group `G` sums to `∑ x : G, w x`. -/
theorem sum_cayleyWeightMatrix_row [Fintype G] [AddCommMonoid R] (w : G → R) (u : G) :
    ∑ v : G, cayleyWeightMatrix w u v = ∑ x : G, w x := by
  simpa using Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft u)) w

/-- Every column of `cayleyWeightMatrix w` on a finite group `G` sums to `∑ x : G, w x`. -/
theorem sum_cayleyWeightMatrix_col [Fintype G] [AddCommMonoid R] (w : G → R) (v : G) :
    ∑ u : G, cayleyWeightMatrix w u v = ∑ x : G, w x := by
  simpa using Equiv.sum_comp (Equiv.mulRight v⁻¹) w

/-- On a finite group `G`, the constant all-ones vector `fun _ ↦ 1` is an eigenvector of
`cayleyWeightMatrix w` with eigenvalue `∑ x : G, w x`. -/
theorem cayleyWeightMatrix_mulVec_const [Fintype G] [Semiring R] (w : G → R) :
    cayleyWeightMatrix w *ᵥ (fun _ ↦ (1 : R)) = (∑ x : G, w x) • (fun _ ↦ (1 : R)) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
  exact sum_cayleyWeightMatrix_row w u

end CayleyWeightMatrix

section NormalMulCayley

variable {G : Type*} [Group G] {S : Set G}

/-- Left/right symmetry of normal Cayley graphs: when `S` is conjugation-invariant, adjacency in
`mulCayley S` (`u ≠ v ∧ (u⁻¹ * v ∈ S ∨ v⁻¹ * u ∈ S)`) is equivalent to the right-quotient
condition `u ≠ v ∧ (u * v⁻¹ ∈ S ∨ v * u⁻¹ ∈ S)`. -/
theorem mulCayley_isConj_adj_iff (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S) (u v : G) :
    (mulCayley S).Adj u v ↔ u ≠ v ∧ (u * v⁻¹ ∈ S ∨ v * u⁻¹ ∈ S) := by
  rw [mulCayley_adj]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h1 | h2
    · exact Or.inr (by simpa [mul_assoc] using hSconj v (u⁻¹ * v) h1)
    · exact Or.inl (by simpa [mul_assoc] using hSconj u (v⁻¹ * u) h2)
  · rcases h with h1 | h2
    · exact Or.inr (by simpa [mul_assoc] using hSconj u⁻¹ (u * v⁻¹) h1)
    · exact Or.inl (by simpa [mul_assoc] using hSconj v⁻¹ (v * u⁻¹) h2)

/-- Right-translation invariance of `mulCayley S` when `S` is conjugation-invariant. -/
theorem mulCayley_adj_mul_right_iff (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S)
    (u v g : G) :
    (mulCayley S).Adj (u * g) (v * g) ↔ (mulCayley S).Adj u v := by
  rw [mulCayley_isConj_adj_iff hSconj, mulCayley_isConj_adj_iff hSconj]
  simp [mul_assoc]

/-- Inner-automorphism (conjugation) invariance of `mulCayley S` when `S` is
conjugation-invariant. -/
theorem mulCayley_adj_conj_iff (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S)
    (g u v : G) :
    (mulCayley S).Adj (g * u * g⁻¹) (g * v * g⁻¹) ↔ (mulCayley S).Adj u v := by
  have hconj_eq (a b : G) :
      (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹) = g * (a⁻¹ * b) * g⁻¹ := by group
  have hinj : g * u * g⁻¹ ≠ g * v * g⁻¹ ↔ u ≠ v :=
    not_congr ⟨fun h ↦ by
      have h1 := congrArg (fun x ↦ g⁻¹ * x * g) h
      simpa [mul_assoc] using h1,
     fun h ↦ h ▸ rfl⟩
  rw [mulCayley_adj, mulCayley_adj, hinj, hconj_eq u v, hconj_eq v u]
  refine and_congr_right fun _ ↦ or_congr ?_ ?_
  · exact ⟨fun h ↦ by simpa [mul_assoc] using hSconj g⁻¹ _ h, hSconj g _⟩
  · exact ⟨fun h ↦ by simpa [mul_assoc] using hSconj g⁻¹ _ h, hSconj g _⟩

/-- When `S` is inverse-closed and conjugation-invariant, `u` and `v` are adjacent in
`mulCayley S` if and only if `u ≠ v` and `u * v⁻¹ ∈ S`. -/
theorem mulCayley_adj_iff_mul_inv_mem (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S)
    (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S) (u v : G) :
    (mulCayley S).Adj u v ↔ u ≠ v ∧ u * v⁻¹ ∈ S := by
  rw [mulCayley_isConj_adj_iff hSconj]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id fun h' ↦ ?_, Or.inl⟩
  simpa using hSsymm (v * u⁻¹) h'

/-- When `S` is inverse-closed, conjugation-invariant, and satisfies `1 ∉ S`, adjacency in
`mulCayley S` simplifies to `u * v⁻¹ ∈ S`. -/
theorem mulCayley_adj_iff_mul_inv_mem_of_one_notMem (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S)
    (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S) (h1 : (1 : G) ∉ S) (u v : G) :
    (mulCayley S).Adj u v ↔ u * v⁻¹ ∈ S := by
  rw [mulCayley_adj_iff_mul_inv_mem hSsymm hSconj]
  exact ⟨And.right, fun hmem ↦ ⟨fun huv ↦ h1 (by simpa [huv] using hmem), hmem⟩⟩

/-- If `S` is conjugation-invariant and `w : G → ℝ` satisfies `w 1 = 0`, `∀ x, w x⁻¹ = w x`, and
`∀ x, x ≠ 1 → x ∉ S → w x = 0`, then `cayleyWeightMatrix w ∈ (mulCayley S).weightedAdjSet`. -/
theorem cayleyWeightMatrix_mem_weightedAdjSet (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S)
    {w : G → ℝ} (hw1 : w 1 = 0) (hwsymm : ∀ x, w x⁻¹ = w x)
    (hw0 : ∀ x, x ≠ 1 → x ∉ S → w x = 0) :
    cayleyWeightMatrix w ∈ (mulCayley S).weightedAdjSet := by
  refine ⟨isSymm_cayleyWeightMatrix hwsymm, fun u ↦ by simp [hw1], fun u v huv hna ↦ ?_⟩
  rw [cayleyWeightMatrix_apply]
  refine hw0 (u * v⁻¹) (mt mul_inv_eq_one.mp huv) fun hmem ↦ hna ?_
  exact (mulCayley_isConj_adj_iff hSconj u v).mpr ⟨huv, Or.inl hmem⟩

/-- For any inverse-closed, conjugation-invariant subset `S : Set G`, the adjacency matrix of
`mulCayley S` over a semiring `R` equals the weighted Cayley matrix of the punctured indicator
`x ↦ if x ≠ 1 ∧ x ∈ S then 1 else 0`. -/
theorem adjMatrix_mulCayley_eq_cayleyWeightMatrix {R : Type*} [Semiring R] [DecidableEq G]
    [DecidablePred (· ∈ S)] [DecidableRel (mulCayley S).Adj]
    (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S) (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S) :
    (mulCayley S).adjMatrix R =
      cayleyWeightMatrix (fun x ↦ if x ≠ 1 ∧ x ∈ S then (1 : R) else 0) := by
  ext u v
  simp [adjMatrix_apply, mulCayley_adj_iff_mul_inv_mem hSsymm hSconj, mul_inv_eq_one]

/-- For any loopless (`1 ∉ S`), inverse-closed, conjugation-invariant subset `S : Set G`, the
adjacency matrix of `mulCayley S` over a semiring `R` equals the weighted Cayley matrix of the
indicator `x ↦ if x ∈ S then 1 else 0`. -/
theorem adjMatrix_mulCayley_eq_cayleyWeightMatrix_of_one_notMem {R : Type*} [Semiring R]
    [DecidablePred (· ∈ S)] [DecidableRel (mulCayley S).Adj]
    (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S) (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S)
    (h1 : (1 : G) ∉ S) :
    (mulCayley S).adjMatrix R =
      cayleyWeightMatrix (fun x ↦ if x ∈ S then (1 : R) else 0) := by
  ext u v
  simp [adjMatrix_apply, mulCayley_adj_iff_mul_inv_mem_of_one_notMem hSsymm hSconj h1]

end NormalMulCayley

/-! ### 2. Normal Cayley Character Eigenvalues and the Babai–Diaconis–Shahshahani Theorem -/

section NormalCayleySpectrum

section EigenvalueDefs

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

/-- The character eigenvalue `(dim_ℂ V)⁻¹ * ∑ x : G, w x * χ_ρ(x)` associated with a complex
weight `w : G → ℂ` and a complex representation `ρ : Representation ℂ G V` (for finite-dimensional
irreducible `ρ`, `Module.finrank ℂ V > 0`). -/
noncomputable def normalCayleyEigenvalue (w : G → ℂ) (ρ : Representation ℂ G V) : ℂ :=
  (Module.finrank ℂ V : ℂ)⁻¹ * ∑ x : G, w x * ρ.character x

/-- Definitional expansion of `SimpleGraph.normalCayleyEigenvalue`. -/
theorem normalCayleyEigenvalue_def (w : G → ℂ) (ρ : Representation ℂ G V) :
    normalCayleyEigenvalue w ρ = (Module.finrank ℂ V : ℂ)⁻¹ * ∑ x : G, w x * ρ.character x :=
  rfl

/-- The zero weight function has `normalCayleyEigenvalue = 0`. -/
@[simp]
theorem normalCayleyEigenvalue_zero (ρ : Representation ℂ G V) :
    normalCayleyEigenvalue 0 ρ = 0 := by
  simp [normalCayleyEigenvalue_def]

/-- Additivity of `SimpleGraph.normalCayleyEigenvalue` in the weight `w`. -/
theorem normalCayleyEigenvalue_add (w₁ w₂ : G → ℂ) (ρ : Representation ℂ G V) :
    normalCayleyEigenvalue (w₁ + w₂) ρ =
      normalCayleyEigenvalue w₁ ρ + normalCayleyEigenvalue w₂ ρ := by
  simp only [normalCayleyEigenvalue_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Complex scalar linearity of `SimpleGraph.normalCayleyEigenvalue` in the weight `w`. -/
theorem normalCayleyEigenvalue_smul (c : ℂ) (w : G → ℂ) (ρ : Representation ℂ G V) :
    normalCayleyEigenvalue (c • w) ρ = c * normalCayleyEigenvalue w ρ := by
  simp only [normalCayleyEigenvalue_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Division-free character sum identity for any finite-dimensional irreducible representation `ρ`:
`normalCayleyEigenvalue w ρ * (Module.finrank ℂ V : ℂ) = ∑ x : G, w x * ρ.character x`. -/
theorem normalCayleyEigenvalue_mul_finrank [FiniteDimensional ℂ V] (w : G → ℂ)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    normalCayleyEigenvalue w ρ * (Module.finrank ℂ V : ℂ) = ∑ x : G, w x * ρ.character x := by
  have hpos : 0 < Module.finrank ℂ V :=
    Representation.IsIrreducible.finrank_pos (inferInstance : ρ.IsIrreducible)
  have hne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [normalCayleyEigenvalue_def, mul_comm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- On the trivial one-dimensional representation, `normalCayleyEigenvalue w` evaluates to the
total weight sum `∑ x : G, w x`. -/
@[simp]
theorem normalCayleyEigenvalue_trivial (w : G → ℂ) :
    normalCayleyEigenvalue w (Representation.trivial ℂ G ℂ) = ∑ x : G, w x := by
  simp [normalCayleyEigenvalue_def, Representation.char_trivial]

/-- Equivalent representations have equal `normalCayleyEigenvalue`. -/
theorem normalCayleyEigenvalue_eq_of_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (w : G → ℂ) {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    normalCayleyEigenvalue w ρ = normalCayleyEigenvalue w σ := by
  rw [normalCayleyEigenvalue_def, normalCayleyEigenvalue_def, e.toLinearEquiv.finrank_eq,
    Representation.char_iso e]

/-- The character eigenvalue `(dim_ℂ V)⁻¹ * ∑ x ∈ S, χ_ρ(x)` associated with a subset `S : Set G`
and a complex representation `ρ : Representation ℂ G V`. -/
noncomputable def normalCayleySetEigenvalue (S : Set G) (ρ : Representation ℂ G V) : ℂ :=
  normalCayleyEigenvalue (S.indicator 1) ρ

/-- Definitional expansion of `SimpleGraph.normalCayleySetEigenvalue`. -/
theorem normalCayleySetEigenvalue_def (S : Set G) (ρ : Representation ℂ G V) :
    normalCayleySetEigenvalue S ρ = normalCayleyEigenvalue (S.indicator 1) ρ :=
  rfl

/-- Explicit `if`-sum formula for `SimpleGraph.normalCayleySetEigenvalue`. -/
theorem normalCayleySetEigenvalue_eq_sum (S : Set G) [DecidablePred (· ∈ S)]
    (ρ : Representation ℂ G V) :
    normalCayleySetEigenvalue S ρ =
      (Module.finrank ℂ V : ℂ)⁻¹ *
        ∑ x : G, (if x ∈ S then (1 : ℂ) else 0) * ρ.character x := by
  rw [normalCayleySetEigenvalue_def, normalCayleyEigenvalue_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Set.indicator_apply]

/-- Finset-sum formula for `SimpleGraph.normalCayleySetEigenvalue` on `(T : Set G)`. -/
theorem normalCayleySetEigenvalue_coe_finset (T : Finset G) (ρ : Representation ℂ G V) :
    normalCayleySetEigenvalue (T : Set G) ρ =
      (Module.finrank ℂ V : ℂ)⁻¹ * ∑ x ∈ T, ρ.character x := by
  classical
  rw [normalCayleySetEigenvalue_eq_sum]
  congr 1
  simp

/-- Complex conjugation fixes `normalCayleyEigenvalue (fun x ↦ (w x : ℂ)) ρ` whenever `w : G → ℝ`
is inverse-symmetric (`∀ x, w x⁻¹ = w x`). -/
theorem conj_normalCayleyEigenvalue_ofReal {w : G → ℝ} (hwsymm : ∀ x : G, w x⁻¹ = w x)
    (ρ : Representation ℂ G V) :
    starRingEnd ℂ (normalCayleyEigenvalue (fun x ↦ (w x : ℂ)) ρ) =
      normalCayleyEigenvalue (fun x ↦ (w x : ℂ)) ρ := by
  rw [normalCayleyEigenvalue_def, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  calc
    ∑ x : G, (starRingEnd ℂ) ((w x : ℂ) * ρ.character x)
        = ∑ x : G, (w x⁻¹ : ℂ) * ρ.character x⁻¹ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_mul, Complex.conj_ofReal, Representation.conj_char, hwsymm x]
    _ = ∑ x : G, (w x : ℂ) * ρ.character x :=
          Equiv.sum_comp (Equiv.inv G) fun y ↦ (w y : ℂ) * ρ.character y

/-- Every character eigenvalue of an inverse-symmetric real weight `w : G → ℝ` has zero imaginary
part. -/
theorem im_normalCayleyEigenvalue_ofReal {w : G → ℝ} (hwsymm : ∀ x : G, w x⁻¹ = w x)
    (ρ : Representation ℂ G V) :
    (normalCayleyEigenvalue (fun x ↦ (w x : ℂ)) ρ).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_normalCayleyEigenvalue_ofReal hwsymm ρ)

/-- Every character eigenvalue of an inverse-symmetric real weight `w : G → ℝ` equals the complex
cast of its real part. -/
theorem coe_re_normalCayleyEigenvalue_ofReal {w : G → ℝ} (hwsymm : ∀ x : G, w x⁻¹ = w x)
    (ρ : Representation ℂ G V) :
    (((normalCayleyEigenvalue (fun x ↦ (w x : ℂ)) ρ).re : ℝ) : ℂ) =
      normalCayleyEigenvalue (fun x ↦ (w x : ℂ)) ρ :=
  Complex.conj_eq_iff_re.mp (conj_normalCayleyEigenvalue_ofReal hwsymm ρ)

/-- For any inverse-closed subset `S : Set G`, `normalCayleySetEigenvalue S ρ` has zero imaginary
part. -/
theorem im_normalCayleySetEigenvalue {S : Set G} (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S)
    (ρ : Representation ℂ G V) :
    (normalCayleySetEigenvalue S ρ).im = 0 := by
  have hind : S.indicator (1 : G → ℂ) = fun x ↦ ((S.indicator (1 : G → ℝ) x : ℝ) : ℂ) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  have hsymmR : ∀ x : G, S.indicator (1 : G → ℝ) x⁻¹ = S.indicator (1 : G → ℝ) x := fun x ↦ by
    have hiff : x⁻¹ ∈ S ↔ x ∈ S := ⟨fun h ↦ by simpa using hSsymm x⁻¹ h, hSsymm x⟩
    by_cases hx : x ∈ S <;> simp [hx, hiff.mpr, mt hiff.mp]
  rw [normalCayleySetEigenvalue_def, hind]
  exact im_normalCayleyEigenvalue_ofReal hsymmR ρ

/-- For any inverse-closed subset `S : Set G`, `normalCayleySetEigenvalue S ρ` equals the complex
cast of its real part. -/
theorem coe_re_normalCayleySetEigenvalue {S : Set G} (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S)
    (ρ : Representation ℂ G V) :
    (((normalCayleySetEigenvalue S ρ).re : ℝ) : ℂ) = normalCayleySetEigenvalue S ρ :=
  Complex.ext rfl (by simp [im_normalCayleySetEigenvalue hSsymm ρ])

end EigenvalueDefs

section GroupAlgebraBridge

private lemma monoidAlgebra_eq_sum_coeff {k G : Type*} [Semiring k] [Fintype G] (a : k[G]) :
    a = ∑ x : G, MonoidAlgebra.single x (a.coeff x) := by
  classical
  ext g
  simp [MonoidAlgebra.coeff_sum]

private lemma coeff_mul_single_one {k G : Type*} [Semiring k] [Group G]
    (a : k[G]) (u v : G) :
    (a * MonoidAlgebra.single v 1).coeff u = a.coeff (u * v⁻¹) := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of x =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    exact if_congr mul_inv_eq_iff_eq_mul.symm rfl rfl
  | add x y hx hy => simp [add_mul, hx, hy]
  | smul r x hx => simp [smul_mul_assoc, hx]

private lemma toMatrix_lmul_basis_eq_cayleyWeightMatrix {k G : Type*} [CommSemiring k] [Group G]
    [Fintype G] [DecidableEq G] (a : k[G]) :
    LinearMap.toMatrix (MonoidAlgebra.basis G k) (MonoidAlgebra.basis G k)
      (Algebra.lmul k k[G] a) = cayleyWeightMatrix (fun x ↦ a.coeff x) := by
  ext u v
  rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply]
  change ((MonoidAlgebra.basis G k).repr (a * MonoidAlgebra.single v 1)) u = _
  rw [MonoidAlgebra.basis_repr, coeff_mul_single_one, cayleyWeightMatrix_apply]

private lemma finrank_primitiveCentralIdempotent_smul_top {G V : Type*} [Group G] [Fintype G]
    [Invertible (Nat.card G : ℂ)] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    Module.finrank ℂ ↥(TauCeti.Representation.primitiveCentralIdempotent ρ •
      (⊤ : Submodule ℂ ℂ[G])) = Module.finrank ℂ V ^ 2 := by
  classical
  let e : ℂ[G] := TauCeti.Representation.primitiveCentralIdempotent ρ
  let P : Module.End ℂ ℂ[G] := Algebra.lmul ℂ ℂ[G] e
  have he_idem : IsIdempotentElem e :=
    TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent ρ
  have hproj : LinearMap.IsProj (e • (⊤ : Submodule ℂ ℂ[G])) P :=
    ⟨fun x ↦ Submodule.smul_mem_pointwise_smul x e ⊤ trivial,
     fun _ hx ↦ he_idem.smul_eq_self_of_mem_smul_top hx⟩
  have htr_proj : LinearMap.trace ℂ ℂ[G] P =
      (Module.finrank ℂ ↥(e • (⊤ : Submodule ℂ ℂ[G])) : ℂ) :=
    hproj.trace
  have htr_mat : LinearMap.trace ℂ ℂ[G] P = ((Module.finrank ℂ V ^ 2 : ℕ) : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ) P,
      toMatrix_lmul_basis_eq_cayleyWeightMatrix e, trace_cayleyWeightMatrix, nsmul_eq_mul]
    have hcard_eq : (Fintype.card G : ℂ) = (Nat.card G : ℂ) := by
      rw [Nat.card_eq_fintype_card]
    have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Invertible.ne_zero _
    rw [hcard_eq]
    dsimp [e]
    rw [TauCeti.Representation.primitiveCentralIdempotent_coeff, inv_one, ρ.char_one]
    push_cast
    calc
      (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * (Module.finrank ℂ V : ℂ) *
          (Module.finrank ℂ V : ℂ))
          = ((Nat.card G : ℂ) * (Nat.card G : ℂ)⁻¹) * (Module.finrank ℂ V : ℂ) ^ 2 := by ring
      _ = (Module.finrank ℂ V : ℂ) ^ 2 := by rw [mul_inv_cancel₀ hcard_ne, one_mul]
  exact Nat.cast_injective (htr_proj.symm.trans htr_mat)

private lemma centralCharacter_ofConjClassesCenter_eq_normalCayleyEigenvalue {G V : Type*}
    [Group G] [Fintype G] [DecidableEq G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] {w : G → ℂ}
    (hw : ∀ g x : G, w (g * x * g⁻¹) = w x) :
    TauCeti.Representation.centralCharacter ρ
      (TauCeti.ofConjClassesCenter
        (TauCeti.ClassFunction.toConjClasses
          ⟨w, TauCeti.ClassFunction.mem_iff.mpr fun x g ↦ hw g x⟩)) =
      normalCayleyEigenvalue w ρ := by
  let z : Subalgebra.center ℂ ℂ[G] :=
    TauCeti.ofConjClassesCenter
      (TauCeti.ClassFunction.toConjClasses
        ⟨w, TauCeti.ClassFunction.mem_iff.mpr fun x g ↦ hw g x⟩)
  have hcoeff : ∀ x : G, (z : ℂ[G]).coeff x = w x := fun x ↦ by
    simp [z]
  have htr : LinearMap.trace ℂ V (ρ.asAlgebraHom (z : ℂ[G])) =
      ∑ x : G, w x * ρ.character x := by
    have hz_sum : (z : ℂ[G]) = ∑ x : G, MonoidAlgebra.single x (w x) := by
      simpa [hcoeff] using monoidAlgebra_eq_sum_coeff (z : ℂ[G])
    rw [hz_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Representation.asAlgebraHom_single, map_smul, smul_eq_mul]
    rfl
  have hpos : 0 < Module.finrank ℂ V :=
    Representation.IsIrreducible.finrank_pos (inferInstance : ρ.IsIrreducible)
  have hne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  refine mul_right_cancel₀ hne ?_
  rw [← TauCeti.Representation.trace_asAlgebraHom_center ρ z, htr,
    normalCayleyEigenvalue_mul_finrank w ρ]

private lemma roots_prod_X_sub_C_pow {K ι : Type*} [Field K] [Fintype ι] (r : ι → K) (m : ι → ℕ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (r i)) ^ m i).roots =
      ∑ i : ι, Multiset.replicate (m i) (r i) := by
  classical
  have haux : ∀ s : Finset ι,
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i)) ^ m i).roots =
        ∑ i ∈ s, Multiset.replicate (m i) (r i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has]
      have hmon_a : ((Polynomial.X - Polynomial.C (r a)) ^ m a).Monic :=
        (Polynomial.monic_X_sub_C (r a)).pow (m a)
      have hmon_s : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i)) ^ m i).Monic :=
        Polynomial.monic_prod_of_monic s _ fun i _ ↦ (Polynomial.monic_X_sub_C (r i)).pow (m i)
      rw [Polynomial.roots_mul (hmon_a.mul hmon_s).ne_zero, Polynomial.roots_pow,
        Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, ih]
  exact haux Finset.univ

end GroupAlgebraBridge

section MainTheorems

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]

/-- **Babai–Diaconis–Shahshahani–Roichman theorem (complex conjugation-invariant weights)**: for
any conjugation-invariant weight `w : G → ℂ` and any complete pairwise-inequivalent family `ρ` of
finite-dimensional irreducible complex representations of `G`, the monic characteristic polynomial
of `cayleyWeightMatrix w` factors into `(X - C (normalCayleyEigenvalue w (ρ i))) ^ d_i²`. -/
theorem charpoly_cayleyWeightMatrix_complex (ρ : ∀ i : ι, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) {w : G → ℂ}
    (hw : ∀ g x : G, w (g * x * g⁻¹) = w x) :
    (cayleyWeightMatrix w).charpoly =
      ∏ i : ι,
        (Polynomial.X - Polynomial.C (normalCayleyEigenvalue w (ρ i))) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  classical
  let _instInv : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let z : Subalgebra.center ℂ ℂ[G] :=
    TauCeti.ofConjClassesCenter
      (TauCeti.ClassFunction.toConjClasses
        ⟨w, TauCeti.ClassFunction.mem_iff.mpr fun x g ↦ hw g x⟩)
  have hw_eq : w = fun x ↦ (z : ℂ[G]).coeff x := by
    ext x; simp [z]
  let L : Module.End ℂ ℂ[G] := Algebra.lmul ℂ ℂ[G] (z : ℂ[G])
  have hchar_L : (cayleyWeightMatrix w).charpoly = L.charpoly := by
    rw [hw_eq, ← toMatrix_lmul_basis_eq_cayleyWeightMatrix (z : ℂ[G]),
      LinearMap.charpoly_toMatrix L (MonoidAlgebra.basis G ℂ)]
  let e : ι → ℂ[G] := fun i ↦ TauCeti.Representation.primitiveCentralIdempotent (ρ i)
  have he : CompleteOrthogonalIdempotents e :=
    TauCeti.Representation.completeOrthogonalIdempotents_primitiveCentralIdempotent ρ hind hcard
  have hz_decomp : (z : ℂ[G]) = ∑ j : ι, normalCayleyEigenvalue w (ρ j) • e j := by
    have hcenter :=
      congrArg Subtype.val
        (TauCeti.Representation.sum_centralCharacter_smul_primitiveCentralIdempotentCenter
          ρ hind hcard z).symm
    rw [AddSubmonoidClass.coe_finsetSum] at hcenter
    refine hcenter.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [SetLike.val_smul, TauCeti.Representation.primitiveCentralIdempotentCenter_coe,
      centralCharacter_ofConjClassesCenter_eq_normalCayleyEigenvalue (ρ j) hw]
  let M : ι → Submodule ℂ ℂ[G] := fun i ↦ e i • (⊤ : Submodule ℂ ℂ[G])
  have hInt : DirectSum.IsInternal M := TauCeti.isInternal_smul_top he
  let b : ∀ i, Module.Basis (Fin (Module.finrank ℂ (M i))) ℂ (M i) :=
    fun i ↦ Module.finBasis ℂ (M i)
  let B := hInt.collectedBasis b
  have hact : ∀ q : Σ i : ι, Fin (Module.finrank ℂ (M i)),
      L (B q) = normalCayleyEigenvalue w (ρ q.1) • B q := fun q ↦ by
    have hmem : B q ∈ M q.1 := hInt.collectedBasis_mem b q
    change (z : ℂ[G]) * B q = _
    rw [hz_decomp, Finset.sum_mul, Finset.sum_eq_single q.1]
    · rw [Algebra.smul_mul_assoc]
      congr 1
      exact (he.idem q.1).smul_eq_self_of_mem_smul_top hmem
    · intro j _ hjq
      rw [Algebra.smul_mul_assoc]
      change normalCayleyEigenvalue w (ρ j) • (e j • B q) = 0
      rw [TauCeti.smul_eq_zero_of_ne_of_mem_smul_top he.toOrthogonalIdempotents hjq hmem,
        smul_zero]
    · intro habs
      exact absurd (Finset.mem_univ q.1) habs
  have hmat : LinearMap.toMatrix B B L =
      Matrix.diagonal (fun q : Σ i : ι, Fin (Module.finrank ℂ (M i)) ↦
        normalCayleyEigenvalue w (ρ q.1)) := by
    ext p q
    rw [LinearMap.toMatrix_apply, hact q, map_smul, B.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  rw [hchar_L, ← LinearMap.charpoly_toMatrix L B, hmat, Matrix.charpoly_diagonal,
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  refine (Finset.prod_eq_pow_card
    (b := Polynomial.X - Polynomial.C (normalCayleyEigenvalue w (ρ i)))
    fun _ _ ↦ rfl).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, finrank_primitiveCentralIdempotent_smul_top (ρ i)]

/-- **Babai–Diaconis–Shahshahani–Roichman theorem (real conjugation-invariant symmetric
weights)**: over `ℝ`, when `w : G → ℝ` is conjugation-invariant and inverse-symmetric,
`(cayleyWeightMatrix w).charpoly` splits into real linear factors
`(X - C (normalCayleyEigenvalue (fun x ↦ (w x : ℂ)) (ρ i)).re) ^ d_i²`. -/
theorem charpoly_cayleyWeightMatrix_real (ρ : ∀ i : ι, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) {w : G → ℝ}
    (hwconj : ∀ g x : G, w (g * x * g⁻¹) = w x) (hwsymm : ∀ x : G, w x⁻¹ = w x) :
    (cayleyWeightMatrix w).charpoly =
      ∏ i : ι,
        (Polynomial.X - Polynomial.C (normalCayleyEigenvalue (fun x ↦ (w x : ℂ)) (ρ i)).re) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  refine Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective ?_
  have hwC : ∀ g x : G, ((w (g * x * g⁻¹) : ℝ) : ℂ) = (w x : ℂ) := fun g x ↦ by rw [hwconj g x]
  have hmap_mat : (cayleyWeightMatrix w).map Complex.ofRealHom =
      cayleyWeightMatrix (fun x ↦ (w x : ℂ)) := map_cayleyWeightMatrix w Complex.ofRealHom
  rw [← Matrix.charpoly_map, hmap_mat,
    charpoly_cayleyWeightMatrix_complex ρ hind hcard hwC, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 2
  simpa using (coe_re_normalCayleyEigenvalue_ofReal hwsymm (ρ i)).symm

/-- Real root multiset decomposition of `(cayleyWeightMatrix w).charpoly` for conjugation-invariant
inverse-symmetric `w : G → ℝ`. -/
theorem roots_charpoly_cayleyWeightMatrix_real (ρ : ∀ i : ι, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) {w : G → ℝ}
    (hwconj : ∀ g x : G, w (g * x * g⁻¹) = w x) (hwsymm : ∀ x : G, w x⁻¹ = w x) :
    ((cayleyWeightMatrix w).charpoly).roots =
      ∑ i : ι,
        Multiset.replicate (Module.finrank ℂ (V i) ^ 2)
          (normalCayleyEigenvalue (fun x ↦ (w x : ℂ)) (ρ i)).re := by
  rw [charpoly_cayleyWeightMatrix_real ρ hind hcard hwconj hwsymm, roots_prod_X_sub_C_pow]

/-- Algebraic multiplicity formula for any `μ : ℝ` in `(cayleyWeightMatrix w).charpoly` when
`w : G → ℝ` is conjugation-invariant and inverse-symmetric. -/
theorem count_roots_charpoly_cayleyWeightMatrix_real (ρ : ∀ i : ι, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) {w : G → ℝ}
    (hwconj : ∀ g x : G, w (g * x * g⁻¹) = w x) (hwsymm : ∀ x : G, w x⁻¹ = w x) (μ : ℝ) :
    ((cayleyWeightMatrix w).charpoly).roots.count μ =
      ∑ i ∈ Finset.univ.filter
        (fun i ↦ normalCayleyEigenvalue (fun x ↦ (w x : ℂ)) (ρ i) = (μ : ℂ)),
        Module.finrank ℂ (V i) ^ 2 := by
  rw [roots_charpoly_cayleyWeightMatrix_real ρ hind hcard hwconj hwsymm, Multiset.count_sum',
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.count_replicate]
  have hre := coe_re_normalCayleyEigenvalue_ofReal hwsymm (ρ i)
  exact if_congr ⟨fun h ↦ by rw [← hre, h], fun h ↦ by rw [h, Complex.ofReal_re]⟩ rfl rfl

/-- Complex adjacency characteristic polynomial factorization of a loopless normal Cayley graph
`mulCayley S`. -/
theorem charpoly_normalMulCayley_complex (ρ : ∀ i : ι, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) {S : Set G} [DecidableRel (mulCayley S).Adj]
    (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S) (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S)
    (h1 : (1 : G) ∉ S) :
    ((mulCayley S).adjMatrix ℂ).charpoly =
      ∏ i : ι,
        (Polynomial.X - Polynomial.C (normalCayleySetEigenvalue S (ρ i))) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  classical
  have hadj : (mulCayley S).adjMatrix ℂ = cayleyWeightMatrix (S.indicator (1 : G → ℂ)) := by
    rw [adjMatrix_mulCayley_eq_cayleyWeightMatrix_of_one_notMem hSsymm hSconj h1]
    ext u v; simp [Set.indicator_apply]
  have hwC : ∀ g x : G, S.indicator (1 : G → ℂ) (g * x * g⁻¹) = S.indicator (1 : G → ℂ) x :=
    fun g x ↦ by
      have hiff : g * x * g⁻¹ ∈ S ↔ x ∈ S :=
        ⟨fun h ↦ by simpa [mul_assoc] using hSconj g⁻¹ (g * x * g⁻¹) h, hSconj g x⟩
      by_cases hx : x ∈ S <;> simp [hx, hiff.mpr, mt hiff.mp]
  rw [hadj, charpoly_cayleyWeightMatrix_complex ρ hind hcard hwC]
  rfl

/-- Real adjacency characteristic polynomial factorization of a loopless normal Cayley graph
`mulCayley S`. -/
theorem charpoly_adjMatrix_mulCayley_real (ρ : ∀ i : ι, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) {S : Set G} [DecidableRel (mulCayley S).Adj]
    (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S) (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S)
    (h1 : (1 : G) ∉ S) :
    ((mulCayley S).adjMatrix ℝ).charpoly =
      ∏ i : ι,
        (Polynomial.X - Polynomial.C (normalCayleySetEigenvalue S (ρ i)).re) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  classical
  have hadj : (mulCayley S).adjMatrix ℝ = cayleyWeightMatrix (S.indicator (1 : G → ℝ)) := by
    rw [adjMatrix_mulCayley_eq_cayleyWeightMatrix_of_one_notMem hSsymm hSconj h1]
    ext u v; simp [Set.indicator_apply]
  have hwconj : ∀ g x : G, S.indicator (1 : G → ℝ) (g * x * g⁻¹) = S.indicator (1 : G → ℝ) x :=
    fun g x ↦ by
      have hiff : g * x * g⁻¹ ∈ S ↔ x ∈ S :=
        ⟨fun h ↦ by simpa [mul_assoc] using hSconj g⁻¹ (g * x * g⁻¹) h, hSconj g x⟩
      by_cases hx : x ∈ S <;> simp [hx, hiff.mpr, mt hiff.mp]
  have hwsymm : ∀ x : G, S.indicator (1 : G → ℝ) x⁻¹ = S.indicator (1 : G → ℝ) x := fun x ↦ by
    have hiff : x⁻¹ ∈ S ↔ x ∈ S := ⟨fun h ↦ by simpa using hSsymm x⁻¹ h, hSsymm x⟩
    by_cases hx : x ∈ S <;> simp [hx, hiff.mpr, mt hiff.mp]
  have hindC : (fun x ↦ ((S.indicator (1 : G → ℝ) x : ℝ) : ℂ)) = S.indicator (1 : G → ℂ) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [hadj, charpoly_cayleyWeightMatrix_real ρ hind hcard hwconj hwsymm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hindC]; rfl

/-- Real adjacency spectrum multiset of a loopless normal Cayley graph `mulCayley S`. -/
theorem spectrumMultiset_mulCayley (ρ : ∀ i : ι, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) {S : Set G} [DecidableRel (mulCayley S).Adj]
    (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S) (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S)
    (h1 : (1 : G) ∉ S) :
    (mulCayley S).spectrumMultiset =
      ∑ i : ι,
        Multiset.replicate (Module.finrank ℂ (V i) ^ 2) (normalCayleySetEigenvalue S (ρ i)).re := by
  rw [spectrumMultiset_def, charpoly_adjMatrix_mulCayley_real ρ hind hcard hSsymm hSconj h1,
    roots_prod_X_sub_C_pow]

/-- Real adjacency eigenvalue multiplicity of any `μ : ℝ` in a loopless normal Cayley graph
`mulCayley S`. -/
theorem eigenvalueMultiplicity_normalMulCayley (ρ : ∀ i : ι, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) {S : Set G} [DecidableRel (mulCayley S).Adj]
    (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S) (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S)
    (h1 : (1 : G) ∉ S) (μ : ℝ) :
    (mulCayley S).eigenvalueMultiplicity μ =
      ∑ i ∈ Finset.univ.filter (fun i ↦ normalCayleySetEigenvalue S (ρ i) = (μ : ℂ)),
        Module.finrank ℂ (V i) ^ 2 := by
  rw [eigenvalueMultiplicity_def, spectrumMultiset_mulCayley ρ hind hcard hSsymm hSconj h1,
    Multiset.count_sum', Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.count_replicate]
  have hre := coe_re_normalCayleySetEigenvalue hSsymm (ρ i)
  exact if_congr ⟨fun h ↦ by rw [← hre, h], fun h ↦ by rw [h, Complex.ofReal_re]⟩ rfl rfl

end MainTheorems

section CanonicalEnumeration

/-- Character-table evaluation of `normalCayleyEigenvalue` on
`TauCeti.irreducibleRepresentation ℂ`:
`(characterDegree ℂ i)⁻¹ * ∑ x : G, w x * irreducibleCharacter ℂ i x`. -/
theorem normalCayleyEigenvalue_irreducibleRepresentation {G : Type*} [Group G] [Fintype G]
    [Invertible (Nat.card G : ℂ)] (w : G → ℂ) (i : Fin (Nat.card (ConjClasses G))) :
    normalCayleyEigenvalue w (TauCeti.irreducibleRepresentation ℂ i) =
      (TauCeti.characterDegree ℂ (G := G) i : ℂ)⁻¹ *
        ∑ x : G, w x * TauCeti.irreducibleCharacter ℂ i x := by
  rw [normalCayleyEigenvalue_def, Module.finrank_fin_fun,
    TauCeti.character_irreducibleRepresentation]

section CanonicalMatrixAndGraph

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [Invertible (Nat.card G : ℂ)]

/-- Canonical characteristic polynomial factorization of `cayleyWeightMatrix w` over `ℂ` indexed
by `TauCeti.irreducibleRepresentation ℂ`. -/
theorem charpoly_cayleyWeightMatrix_eq_prod_irreducibleRepresentation {w : G → ℂ}
    (hw : ∀ g x : G, w (g * x * g⁻¹) = w x) :
    (cayleyWeightMatrix w).charpoly =
      ∏ i : Fin (Nat.card (ConjClasses G)),
        (Polynomial.X -
          Polynomial.C (normalCayleyEigenvalue w (TauCeti.irreducibleRepresentation ℂ i))) ^
            (TauCeti.characterDegree ℂ (G := G) i ^ 2) := by
  rw [charpoly_cayleyWeightMatrix_complex (TauCeti.irreducibleRepresentation ℂ)
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _) hw]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_fin_fun]

/-- Canonical real spectrum multiset formula for a loopless normal Cayley graph `mulCayley S`
indexed by `TauCeti.irreducibleRepresentation ℂ`. -/
theorem spectrumMultiset_mulCayley_eq_sum_irreducibleRepresentation {S : Set G}
    [DecidableRel (mulCayley S).Adj] (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S)
    (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S) (h1 : (1 : G) ∉ S) :
    (mulCayley S).spectrumMultiset =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        Multiset.replicate (TauCeti.characterDegree ℂ (G := G) i ^ 2)
          (normalCayleySetEigenvalue S (TauCeti.irreducibleRepresentation ℂ i)).re := by
  rw [spectrumMultiset_mulCayley (TauCeti.irreducibleRepresentation ℂ)
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _)
    hSsymm hSconj h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_fin_fun]

/-- Canonical eigenvalue multiplicity formula for a loopless normal Cayley graph `mulCayley S`
indexed by `TauCeti.irreducibleRepresentation ℂ`. -/
theorem eigenvalueMultiplicity_mulCayley_eq_sum_irreducibleRepresentation {S : Set G}
    [DecidableRel (mulCayley S).Adj] (hSsymm : ∀ x ∈ S, x⁻¹ ∈ S)
    (hSconj : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S) (h1 : (1 : G) ∉ S) (μ : ℝ) :
    (mulCayley S).eigenvalueMultiplicity μ =
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (Nat.card (ConjClasses G)) ↦
          normalCayleySetEigenvalue S (TauCeti.irreducibleRepresentation ℂ i) = (μ : ℂ)),
        TauCeti.characterDegree ℂ (G := G) i ^ 2 := by
  rw [eigenvalueMultiplicity_normalMulCayley (TauCeti.irreducibleRepresentation ℂ)
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _)
    hSsymm hSconj h1 μ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_fin_fun]

end CanonicalMatrixAndGraph

end CanonicalEnumeration

end NormalCayleySpectrum

/-! ### 3. Concrete Non-Abelian Witnesses on `Equiv.Perm (Fin 3)` (`S₃`) -/

section PermFinThreeWitnesses

/-- `Equiv.Perm (Fin 3)` (`S₃`) is non-abelian. -/
theorem not_mul_comm_perm_fin_three :
    ¬ ∀ σ τ : Equiv.Perm (Fin 3), σ * τ = τ * σ := by
  intro hcomm
  have h := congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0)
    (hcomm (Equiv.swap 0 1) (Equiv.swap 1 2))
  exact absurd h (by decide)

/-- The conjugacy class of transpositions in `Equiv.Perm (Fin 3)`. -/
def swapClassFinThree : Set (Equiv.Perm (Fin 3)) :=
  {σ | σ.IsSwap}

/-- Membership in `SimpleGraph.swapClassFinThree` unfolds to `Equiv.Perm.IsSwap`. -/
@[simp, grind =]
theorem mem_swapClassFinThree_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ swapClassFinThree ↔ σ.IsSwap :=
  Iff.rfl

/-- Decidability of membership in `SimpleGraph.swapClassFinThree`. -/
instance instDecidablePredMemSwapClassFinThree : DecidablePred (· ∈ swapClassFinThree) :=
  fun σ ↦ decidable_of_iff (∃ x y : Fin 3, x ≠ y ∧ σ = Equiv.swap x y) Iff.rfl

/-- The identity permutation is not a transposition (`1 ∉ swapClassFinThree`). -/
theorem one_notMem_swapClassFinThree : (1 : Equiv.Perm (Fin 3)) ∉ swapClassFinThree := by
  rintro ⟨x, y, hxy, heq⟩
  exact hxy (by simpa using congrArg (fun π : Equiv.Perm (Fin 3) ↦ π x) heq)

/-- `swapClassFinThree` is closed under inversion. -/
theorem inv_mem_permFinThreeSwapSet :
    ∀ σ ∈ swapClassFinThree, σ⁻¹ ∈ swapClassFinThree := by
  rintro _ ⟨x, y, hxy, rfl⟩
  exact ⟨x, y, hxy, Equiv.swap_inv x y⟩

/-- `swapClassFinThree` is conjugation-invariant in `Equiv.Perm (Fin 3)`. -/
theorem conj_mem_permFinThreeSwapSet :
    ∀ g σ : Equiv.Perm (Fin 3), σ ∈ swapClassFinThree → g * σ * g⁻¹ ∈ swapClassFinThree := by
  decide

private lemma perm_fin_three_isSwap_iff_sign_eq_neg_one (σ : Equiv.Perm (Fin 3)) :
    σ.IsSwap ↔ Equiv.Perm.sign σ = -1 := by
  rw [← mem_swapClassFinThree_iff]
  revert σ
  decide

/-- Explicit bipartition equivalence splitting `Equiv.Perm (Fin 3)` into its three even and three
odd permutations. -/
def permFinThreeBipartiteEquiv : Equiv.Perm (Fin 3) ≃ Fin 3 ⊕ Fin 3 where
  toFun σ :=
    if σ = 1 then .inl 0
    else if σ = Equiv.swap 0 1 * Equiv.swap 1 2 then .inl 1
    else if σ = Equiv.swap 1 2 * Equiv.swap 0 1 then .inl 2
    else if σ = Equiv.swap 0 1 then .inr 0
    else if σ = Equiv.swap 0 2 then .inr 1
    else .inr 2
  invFun
    | .inl 0 => 1
    | .inl 1 => Equiv.swap 0 1 * Equiv.swap 1 2
    | .inl 2 => Equiv.swap 1 2 * Equiv.swap 0 1
    | .inr 0 => Equiv.swap 0 1
    | .inr 1 => Equiv.swap 0 2
    | .inr 2 => Equiv.swap 1 2
  left_inv := by decide
  right_inv := by decide

/-- The transposition Cayley graph `mulCayley swapClassFinThree` on `Equiv.Perm (Fin 3)` is
isomorphic to the complete bipartite graph `K_{3,3}` (`completeBipartiteGraph (Fin 3) (Fin 3)`). -/
def mulCayleyPermFinThreeSwapSetIsoCompleteBipartite :
    mulCayley swapClassFinThree ≃g completeBipartiteGraph (Fin 3) (Fin 3) where
  toEquiv := permFinThreeBipartiteEquiv
  map_rel_iff' {u v} := by
    rw [completeBipartiteGraph_adj, mulCayley_adj_iff_mul_inv_mem_of_one_notMem
      inv_mem_permFinThreeSwapSet conj_mem_permFinThreeSwapSet one_notMem_swapClassFinThree,
      mem_swapClassFinThree_iff, perm_fin_three_isSwap_iff_sign_eq_neg_one]
    revert u v
    decide

private lemma permFinThreeSwapFinset_eq :
    Finset.univ.filter (· ∈ swapClassFinThree) =
      ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))) := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_swapClassFinThree_iff,
    perm_fin_three_isSwap_iff_sign_eq_neg_one]
  revert σ
  decide

private lemma normalCayleySetEigenvalue_permFinThreeSwapSet_eq {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin 3)) V) :
    normalCayleySetEigenvalue swapClassFinThree ρ =
      (Module.finrank ℂ V : ℂ)⁻¹ *
        (ρ.character (Equiv.swap 0 1) + ρ.character (Equiv.swap 0 2) +
          ρ.character (Equiv.swap 1 2)) := by
  have hset : swapClassFinThree =
      ((Finset.univ.filter (· ∈ swapClassFinThree) : Finset (Equiv.Perm (Fin 3))) :
        Set (Equiv.Perm (Fin 3))) := by
    ext σ; simp
  have h01_02 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 2 := by decide
  have h01_12 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
  have h02_12 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
  rw [hset, normalCayleySetEigenvalue_coe_finset, permFinThreeSwapFinset_eq,
    Finset.sum_insert (by simp [h01_02, h01_12]), Finset.sum_insert (by simp [h02_12]),
    Finset.sum_singleton, add_assoc]

private lemma char_ofMulAction_perm_fin_three_swap {i j : Fin 3} (hij : i ≠ j) :
    (Representation.ofMulAction ℂ (Equiv.Perm (Fin 3)) (Fin 3)).character (Equiv.swap i j) = 1 := by
  rw [Representation.character,
    LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis (Fin 3) ℂ)]
  simp only [Matrix.trace, Matrix.diag_apply]
  have hdiag : ∀ k : Fin 3,
      LinearMap.toMatrix (MonoidAlgebra.basis (Fin 3) ℂ) (MonoidAlgebra.basis (Fin 3) ℂ)
        (Representation.ofMulAction ℂ (Equiv.Perm (Fin 3)) (Fin 3) (Equiv.swap i j)) k k =
        if Equiv.swap i j k = k then (1 : ℂ) else 0 := fun k ↦ by
    rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
      Equiv.Perm.smul_def, MonoidAlgebra.basis_repr, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  simp_rw [hdiag]
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun k : Fin 3 ↦ Equiv.swap i j k = k).card = 1 := by
    clear hdiag
    revert i j hij
    decide
  rw [hcard, Nat.cast_one]

private lemma char_standardRepresentation_perm_fin_three_swap {i j : Fin 3} (hij : i ≠ j) :
    (TauCeti.standardRepresentation ℂ (Fin 3)).character (Equiv.swap i j) = 0 := by
  rw [TauCeti.char_standardRepresentation, char_ofMulAction_perm_fin_three_swap hij, sub_self]

/-- On `Equiv.Perm (Fin 3)`, the trivial representation has `normalCayleySetEigenvalue = 3` on
`swapClassFinThree`. -/
theorem normalCayleySetEigenvalue_permFinThreeSwapSet_trivial :
    normalCayleySetEigenvalue swapClassFinThree
      (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ) = 3 := by
  rw [normalCayleySetEigenvalue_permFinThreeSwapSet_eq]
  simp only [Representation.char_trivial, Module.finrank_self, Nat.cast_one, inv_one, one_mul]
  norm_num

/-- On `Equiv.Perm (Fin 3)`, the one-dimensional sign representation has
`normalCayleySetEigenvalue = -3` on `swapClassFinThree`. -/
theorem normalCayleySetEigenvalue_permFinThreeSwapSet_sign :
    normalCayleySetEigenvalue swapClassFinThree
      (Representation.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin 3))) = -3 := by
  rw [normalCayleySetEigenvalue_permFinThreeSwapSet_eq]
  simp only [Representation.char_ofLinearCharacter, Module.finrank_self, Nat.cast_one, inv_one,
    one_mul, TauCeti.signLinearCharacter_swap (by decide : (0 : Fin 3) ≠ 1),
    TauCeti.signLinearCharacter_swap (by decide : (0 : Fin 3) ≠ 2),
    TauCeti.signLinearCharacter_swap (by decide : (1 : Fin 3) ≠ 2), Units.val_neg, Units.val_one]
  norm_num

/-- On `Equiv.Perm (Fin 3)`, the two-dimensional standard representation has
`normalCayleySetEigenvalue = 0` on `swapClassFinThree`. -/
theorem normalCayleySetEigenvalue_permFinThreeSwapSet_standard :
    normalCayleySetEigenvalue swapClassFinThree
      (TauCeti.standardRepresentation ℂ (Fin 3)) = 0 := by
  rw [normalCayleySetEigenvalue_permFinThreeSwapSet_eq,
    char_standardRepresentation_perm_fin_three_swap (by decide : (0 : Fin 3) ≠ 1),
    char_standardRepresentation_perm_fin_three_swap (by decide : (0 : Fin 3) ≠ 2),
    char_standardRepresentation_perm_fin_three_swap (by decide : (1 : Fin 3) ≠ 2)]
  simp

private inductive PermFinThreeIrrepIdx
  | trivial
  | sign
  | standard
  deriving DecidableEq

private instance instFintypePermFinThreeIrrepIdx : Fintype PermFinThreeIrrepIdx where
  elems := {.trivial, .sign, .standard}
  complete := by rintro (_ | _ | _) <;> simp

private abbrev PermFinThreeCarrier : PermFinThreeIrrepIdx → Type
  | .trivial => ℂ
  | .sign => ℂ
  | .standard => (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule

private noncomputable instance instAddCommGroupPermFinThreeCarrier (i : PermFinThreeIrrepIdx) :
    AddCommGroup (PermFinThreeCarrier i) :=
  match i with
  | .trivial => inferInstanceAs (AddCommGroup ℂ)
  | .sign => inferInstanceAs (AddCommGroup ℂ)
  | .standard =>
    inferInstanceAs
      (AddCommGroup
        (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)

private noncomputable instance instModulePermFinThreeCarrier (i : PermFinThreeIrrepIdx) :
    Module ℂ (PermFinThreeCarrier i) :=
  match i with
  | .trivial => inferInstanceAs (Module ℂ ℂ)
  | .sign => inferInstanceAs (Module ℂ ℂ)
  | .standard =>
    inferInstanceAs
      (Module ℂ
        (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)

private noncomputable instance instFiniteDimensionalPermFinThreeCarrier
    (i : PermFinThreeIrrepIdx) :
    FiniteDimensional ℂ (PermFinThreeCarrier i) :=
  match i with
  | .trivial => Module.Finite.self ℂ
  | .sign => Module.Finite.self ℂ
  | .standard =>
    have _instFD : FiniteDimensional ℂ (MonoidAlgebra ℂ (Fin 3)) :=
      Module.Finite.of_basis (MonoidAlgebra.basis (Fin 3) ℂ)
    inferInstanceAs
      (FiniteDimensional ℂ
        (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)

private noncomputable def permFinThreeIrrep :
    ∀ i : PermFinThreeIrrepIdx, Representation ℂ (Equiv.Perm (Fin 3)) (PermFinThreeCarrier i)
  | .trivial => Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ
  | .sign => Representation.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin 3))
  | .standard => TauCeti.standardRepresentation ℂ (Fin 3)

private instance instIsIrreduciblePermFinThreeIrrep (i : PermFinThreeIrrepIdx) :
    (permFinThreeIrrep i).IsIrreducible := by
  cases i
  · exact inferInstanceAs (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ).IsIrreducible
  · exact Representation.isIrreducible_ofLinearCharacter
      (TauCeti.signLinearCharacter ℂ (Fin 3))
  · exact TauCeti.isIrreducible_standardRepresentation_fin_three (by norm_num : (3 : ℂ) ≠ 0)

private lemma finrank_permFinThreeCarrier_trivial :
    Module.finrank ℂ (PermFinThreeCarrier .trivial) = 1 :=
  Module.finrank_self ℂ

private lemma finrank_permFinThreeCarrier_sign :
    Module.finrank ℂ (PermFinThreeCarrier .sign) = 1 :=
  Module.finrank_self ℂ

private lemma finrank_permFinThreeCarrier_standard :
    Module.finrank ℂ (PermFinThreeCarrier .standard) = 2 := by
  change Module.finrank ℂ
    (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule = 2
  rw [TauCeti.finrank_augmentationSubrepresentation]
  simp

private lemma pairwise_permFinThreeIrrep :
    Pairwise fun i j : PermFinThreeIrrepIdx ↦
      IsEmpty ((permFinThreeIrrep i).Equiv (permFinThreeIrrep j)) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  have hdim := e.toLinearEquiv.finrank_eq
  have hchar := Representation.char_iso e
  cases i <;> cases j
  · exact hij rfl
  · have hswap :
        (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ).character (Equiv.swap 0 1) =
          (Representation.ofLinearCharacter
            (TauCeti.signLinearCharacter ℂ (Fin 3))).character (Equiv.swap 0 1) :=
      congrFun hchar (Equiv.swap 0 1)
    rw [Representation.char_trivial, Module.finrank_self, Nat.cast_one,
      Representation.char_ofLinearCharacter,
      TauCeti.signLinearCharacter_swap (by decide : (0 : Fin 3) ≠ 1)] at hswap
    norm_num at hswap
  · rw [finrank_permFinThreeCarrier_trivial, finrank_permFinThreeCarrier_standard] at hdim
    omega
  · have hswap :
        (Representation.ofLinearCharacter
            (TauCeti.signLinearCharacter ℂ (Fin 3))).character (Equiv.swap 0 1) =
          (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ).character (Equiv.swap 0 1) :=
      congrFun hchar (Equiv.swap 0 1)
    rw [Representation.char_trivial, Module.finrank_self, Nat.cast_one,
      Representation.char_ofLinearCharacter,
      TauCeti.signLinearCharacter_swap (by decide : (0 : Fin 3) ≠ 1)] at hswap
    norm_num at hswap
  · exact hij rfl
  · rw [finrank_permFinThreeCarrier_sign, finrank_permFinThreeCarrier_standard] at hdim
    omega
  · rw [finrank_permFinThreeCarrier_standard, finrank_permFinThreeCarrier_trivial] at hdim
    omega
  · rw [finrank_permFinThreeCarrier_standard, finrank_permFinThreeCarrier_sign] at hdim
    omega
  · exact hij rfl

private lemma card_permFinThreeIrrepIdx :
    Nat.card PermFinThreeIrrepIdx = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

private lemma card_conjClasses_perm_fin_three :
    Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
  let _instInv : Invertible (Nat.card (Equiv.Perm (Fin 3)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hle : 3 ≤ Nat.card (ConjClasses (Equiv.Perm (Fin 3))) := by
    have h := TauCeti.ClassFunction.card_le_card_conjClasses permFinThreeIrrep
      pairwise_permFinThreeIrrep
    have hfintype : Fintype.card PermFinThreeIrrepIdx = 3 := by decide
    rwa [hfintype] at h
  have hge : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) ≤ 3 := by
    let rep : Fin 3 → ConjClasses (Equiv.Perm (Fin 3)) := fun i ↦
      ConjClasses.mk
        (match i with
         | 0 => (1 : Equiv.Perm (Fin 3))
         | 1 => Equiv.swap 0 1
         | 2 => Equiv.swap 0 1 * Equiv.swap 1 2)
    have hsurj : Function.Surjective rep := by
      intro C
      obtain ⟨σ, rfl⟩ := C.exists_rep
      suffices ∃ i : Fin 3, IsConj
          (match i with
           | 0 => (1 : Equiv.Perm (Fin 3))
           | 1 => Equiv.swap 0 1
           | 2 => Equiv.swap 0 1 * Equiv.swap 1 2) σ by
        obtain ⟨i, hi⟩ := this
        exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr hi⟩
      revert σ
      decide
    simpa using Nat.card_le_card_of_surjective rep hsurj
  omega

private lemma card_permFinThreeIrrepIdx_eq_conjClasses :
    Nat.card PermFinThreeIrrepIdx = Nat.card (ConjClasses (Equiv.Perm (Fin 3))) := by
  rw [card_permFinThreeIrrepIdx, card_conjClasses_perm_fin_three]

private lemma normalCayleySetEigenvalue_permFinThreeIrrep_eq (i : PermFinThreeIrrepIdx) :
    normalCayleySetEigenvalue swapClassFinThree (permFinThreeIrrep i) =
      match i with
      | .trivial => 3
      | .sign => -3
      | .standard => 0 := by
  cases i
  · exact normalCayleySetEigenvalue_permFinThreeSwapSet_trivial
  · exact normalCayleySetEigenvalue_permFinThreeSwapSet_sign
  · exact normalCayleySetEigenvalue_permFinThreeSwapSet_standard

/-- The real adjacency characteristic polynomial of `mulCayley swapClassFinThree` on
`Equiv.Perm (Fin 3)` equals `(X - C 3) * (X + C 3) * X ^ 4`. -/
theorem charpoly_adjMatrix_mulCayley_permFinThreeSwapSet :
    ((mulCayley swapClassFinThree).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 3) * (Polynomial.X + Polynomial.C 3) * Polynomial.X ^ 4 := by
  rw [charpoly_adjMatrix_mulCayley_real permFinThreeIrrep pairwise_permFinThreeIrrep
    card_permFinThreeIrrepIdx_eq_conjClasses inv_mem_permFinThreeSwapSet
    conj_mem_permFinThreeSwapSet one_notMem_swapClassFinThree]
  change ∏ i ∈ ({.trivial, .sign, .standard} : Finset PermFinThreeIrrepIdx),
    (Polynomial.X - Polynomial.C (normalCayleySetEigenvalue swapClassFinThree
      (permFinThreeIrrep i)).re) ^ (Module.finrank ℂ (PermFinThreeCarrier i) ^ 2) = _
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    normalCayleySetEigenvalue_permFinThreeIrrep_eq .trivial,
    normalCayleySetEigenvalue_permFinThreeIrrep_eq .sign,
    normalCayleySetEigenvalue_permFinThreeIrrep_eq .standard,
    finrank_permFinThreeCarrier_trivial, finrank_permFinThreeCarrier_standard]
  norm_num
  ring

private lemma eigenvalueMultiplicity_mulCayley_permFinThreeSwapSet_eq (μ : ℝ) :
    (mulCayley swapClassFinThree).eigenvalueMultiplicity μ =
      (if (3 : ℂ) = (μ : ℂ) then 1 else 0) +
        (if (-3 : ℂ) = (μ : ℂ) then 1 else 0) +
        (if (0 : ℂ) = (μ : ℂ) then 4 else 0) := by
  rw [eigenvalueMultiplicity_normalMulCayley permFinThreeIrrep pairwise_permFinThreeIrrep
    card_permFinThreeIrrepIdx_eq_conjClasses inv_mem_permFinThreeSwapSet
    conj_mem_permFinThreeSwapSet one_notMem_swapClassFinThree μ, Finset.sum_filter]
  change ∑ i ∈ ({.trivial, .sign, .standard} : Finset PermFinThreeIrrepIdx),
    (if normalCayleySetEigenvalue swapClassFinThree (permFinThreeIrrep i) = (μ : ℂ) then
      Module.finrank ℂ (PermFinThreeCarrier i) ^ 2 else 0) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    normalCayleySetEigenvalue_permFinThreeIrrep_eq .trivial,
    normalCayleySetEigenvalue_permFinThreeIrrep_eq .sign,
    normalCayleySetEigenvalue_permFinThreeIrrep_eq .standard,
    finrank_permFinThreeCarrier_trivial, finrank_permFinThreeCarrier_standard]
  norm_num [add_assoc]

/-- Eigenvalue `3` has multiplicity `1` in `mulCayley swapClassFinThree`. -/
theorem eigenvalueMultiplicity_mulCayley_permFinThreeSwapSet_three :
    (mulCayley swapClassFinThree).eigenvalueMultiplicity 3 = 1 := by
  rw [eigenvalueMultiplicity_mulCayley_permFinThreeSwapSet_eq]; norm_num

/-- Eigenvalue `-3` has multiplicity `1` in `mulCayley swapClassFinThree`. -/
theorem eigenvalueMultiplicity_mulCayley_permFinThreeSwapSet_neg_three :
    (mulCayley swapClassFinThree).eigenvalueMultiplicity (-3) = 1 := by
  rw [eigenvalueMultiplicity_mulCayley_permFinThreeSwapSet_eq]; norm_num

/-- Eigenvalue `0` has multiplicity `4 = 2²` in `mulCayley swapClassFinThree`, contributed by the
two-dimensional standard irreducible representation of `Equiv.Perm (Fin 3)`. -/
theorem eigenvalueMultiplicity_mulCayley_permFinThreeSwapSet_zero :
    (mulCayley swapClassFinThree).eigenvalueMultiplicity 0 = 4 := by
  rw [eigenvalueMultiplicity_mulCayley_permFinThreeSwapSet_eq]; norm_num

/-- The singleton transposition set `{Equiv.swap 0 1}` in `Equiv.Perm (Fin 3)` is not
conjugation-invariant. -/
theorem not_conjInvariant_singleton_swap_perm_fin_three :
    ¬ ∀ g σ : Equiv.Perm (Fin 3),
        σ ∈ ({Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))) →
          g * σ * g⁻¹ ∈ ({Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))) := by
  intro hconj
  have h := hconj (Equiv.swap 1 2) (Equiv.swap 0 1) (Set.mem_singleton _)
  rw [Set.mem_singleton_iff] at h
  have h0 := congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0) h
  exact absurd h0 (by decide)

/-- For the non-normal singleton transposition `{Equiv.swap 0 1}`, `normalCayleySetEigenvalue` on
the standard representation of `Equiv.Perm (Fin 3)` still evaluates to `0`. -/
theorem normalCayleySetEigenvalue_singleton_swap_standard :
    normalCayleySetEigenvalue ({Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3)))
      (TauCeti.standardRepresentation ℂ (Fin 3)) = 0 := by
  have hset : ({Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))) =
      (({Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by simp
  rw [hset, normalCayleySetEigenvalue_coe_finset, Finset.sum_singleton,
    char_standardRepresentation_perm_fin_three_swap (by decide : (0 : Fin 3) ≠ 1), mul_zero]

/-- Sharpness of conjugation invariance: although `normalCayleySetEigenvalue` on the standard
representation vanishes for `{Equiv.swap 0 1}`, `0` does not belong to the spectrum of
`mulCayley {Equiv.swap 0 1}`. -/
theorem zero_notMem_spectrumMultiset_mulCayley_singleton_swap :
    (0 : ℝ) ∉ (mulCayley ({Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3)))).spectrumMultiset := by
  rw [mem_spectrumMultiset_iff_exists_eigenvector]
  rintro ⟨v, hv_ne, hv_eig⟩
  rw [mem_eigenspace_iff_sum_neighborFinset] at hv_eig
  refine hv_ne (funext fun u ↦ ?_)
  have hnbhd : ∀ a : Equiv.Perm (Fin 3),
      (mulCayley ({Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3)))).neighborFinset a =
        {a * Equiv.swap 0 1} := fun a ↦ by
    ext w
    simp only [mem_neighborFinset, Finset.mem_singleton, mulCayley_adj, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rcases h with h1 | h2
      · exact eq_mul_of_inv_mul_eq h1
      · rw [eq_mul_of_inv_mul_eq h2, mul_assoc, Equiv.swap_mul_self, mul_one]
    · subst hw
      refine ⟨fun heq ↦ ?_, Or.inl (by group)⟩
      have h1 : (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 :=
        mul_left_cancel ((mul_one a).symm.trans heq)
      have h0 := congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0) h1
      exact absurd h0 (by decide)
  have hu := hv_eig (u * Equiv.swap 0 1)
  rw [hnbhd, mul_assoc, Equiv.swap_mul_self, mul_one, Finset.sum_singleton, zero_mul] at hu
  exact hu

/-- Eigenvalue `0` has multiplicity `0` in the non-normal Cayley graph
`mulCayley {Equiv.swap 0 1}` on `Equiv.Perm (Fin 3)`. -/
theorem eigenvalueMultiplicity_mulCayley_singleton_swap_zero :
    (mulCayley ({Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3)))).eigenvalueMultiplicity 0 = 0 := by
  rw [eigenvalueMultiplicity_def, Multiset.count_eq_zero]
  exact zero_notMem_spectrumMultiset_mulCayley_singleton_swap

end PermFinThreeWitnesses

end SimpleGraph
