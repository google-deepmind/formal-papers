/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ComplementaryPrism
public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic

/-!
# Complementary Prisms and Their Adjacency, Laplacian, and Signless Laplacian Spectra

Combinatorial degree and regularity characterizations, block-matrix identities, explicit
eigenvectors, full eigenvalue multisets, and main-eigenvalue sets of
`SimpleGraph.complementaryPrism` (`G G̅` on `V ⊕ V`), following Cardoso, Carvalho, de Freitas, and
Vinagre (2018), with the Petersen-graph witness.

## Main declarations

- **Degrees, regularity & path isomorphism (`SimpleGraph`)**: `degree_complementaryPrism_inl`,
  `degree_complementaryPrism_inr`, `degree_complementaryPrism_inr_eq_card_sub`,
  `complementaryPrism_isRegularOfDegree_iff`, `topFinTwoComplementaryPrismIsoPathGraphFour`.
- **Complement & block matrices (`SimpleGraph`)**: `signlessLapMatrix_compl`,
  `adjMatrix_compl_mulVec_of_dotProduct_ones_eq_zero`,
  `lapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero`,
  `signlessLapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero`, `adjMatrix_complementaryPrism`,
  `lapMatrix_complementaryPrism`, `signlessLapMatrix_complementaryPrism`.
- **Spectra & eigenvectors (`SimpleGraph`)**: `prismAdjAlphaPos`, `prismAdjAlphaNeg`,
  `prismAdjBetaPos`, `prismAdjBetaNeg`, `prismLapAlphaPos`, `prismLapAlphaNeg`,
  `prismSignlessAlphaPos`, `prismSignlessAlphaNeg`, `prismSignlessBetaPos`, `prismSignlessBetaNeg`,
  `adjMatrix_complementaryPrism_mulVec_prismAdjAlphaPos`,
  `adjMatrix_complementaryPrism_mulVec_prismAdjAlphaNeg`,
  `IsRegularOfDegree.adjMatrix_complementaryPrism_mulVec_prismAdjBetaPos`,
  `IsRegularOfDegree.adjMatrix_complementaryPrism_mulVec_prismAdjBetaNeg`,
  `lapMatrix_dotProduct_ones_eq_zero_of_ne_zero`,
  `lapMatrix_complementaryPrism_mulVec_prismLapAlphaPos`,
  `lapMatrix_complementaryPrism_mulVec_prismLapAlphaNeg`,
  `lapMatrix_complementaryPrism_mulVec_prismLapAlphaPos_of_ne_zero`,
  `lapMatrix_complementaryPrism_mulVec_prismLapAlphaNeg_of_ne_zero`,
  `lapMatrix_complementaryPrism_mulVec_two`, `lapMatrix_complementaryPrism_mulVec_zero`,
  `signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaPos`,
  `signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaNeg`,
  `IsRegularOfDegree.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaPos_of_ne`,
  `IsRegularOfDegree.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaNeg_of_ne`,
  `IsRegularOfDegree.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessBetaPos`,
  `IsRegularOfDegree.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessBetaNeg`,
  `adjSpectrum_complementaryPrism`,
  `count_adjSpectrum_complementaryPrism_prismAdjAlphaPos`,
  `count_adjSpectrum_complementaryPrism_prismAdjAlphaNeg`,
  `roots_charpoly_lapMatrix_complementaryPrism`,
  `roots_charpoly_signlessLapMatrix_complementaryPrism`.
- **Main eigenvalues & Petersen witness (`SimpleGraph`)**: `IsSignlessMainEigenvalue`,
  `signlessMainEigenvalues`, `mainEigenvalues_complementaryPrism`,
  `mainEigenvalues_complementaryPrism_of_card_ne`, `signlessMainEigenvalues_complementaryPrism`,
  `signlessMainEigenvalues_complementaryPrism_of_card_ne`,
  `isRegularOfDegree_cycleGraph_five`, `isRegularOfDegree_complementaryPrism_cycleGraph_five`,
  `adjSpectrum_complementaryPrism_cycleGraph_five`,
  `count_adjSpectrum_complementaryPrism_cycleGraph_five_one`,
  `mainEigenvalues_complementaryPrism_cycleGraph_five`.

## References

* Sarojini Mohapatra, Hiranmoy Pal, *Fractional revival in complementary prisms of graphs*,
  arXiv:2609.12725 (2026) (source licensed under CC BY 4.0).
-/
public section
open scoped Matrix Polynomial InnerProductSpace
namespace SimpleGraph

/-! ### 1. Degrees, Regularity, and Path Isomorphism of Complementary Prisms -/

section ComplementaryPrism

/-- Every left-copy vertex `Sum.inl a` has degree `G.degree a + 1`. -/
@[simp, grind =] theorem degree_complementaryPrism_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    G.complementaryPrism.degree (.inl a) = G.degree a + 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, show
    G.complementaryPrism.neighborFinset (.inl a) = (G.neighborFinset a).map .inl ∪ {.inr a} by
    ext (b | b) <;> simp [eq_comm],
    Finset.card_union_of_disjoint (by simp), Finset.card_map, Finset.card_singleton]

/-- Every right-copy vertex `Sum.inr a` has degree `Gᶜ.degree a + 1`. -/
@[simp, grind =] theorem degree_complementaryPrism_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    G.complementaryPrism.degree (.inr a) = Gᶜ.degree a + 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, show
    G.complementaryPrism.neighborFinset (.inr a) = (Gᶜ.neighborFinset a).map .inr ∪ {.inl a} by
    ext (b | b) <;> simp [eq_comm],
    Finset.card_union_of_disjoint (by simp), Finset.card_map, Finset.card_singleton]

/-- On finite `V`, `G.complementaryPrism.degree (.inr a) = Fintype.card V - G.degree a`. -/
theorem degree_complementaryPrism_inr_eq_card_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    G.complementaryPrism.degree (.inr a) = Fintype.card V - G.degree a := by
  have hlt : G.degree a < Fintype.card V := G.degree_lt_card_verts a
  rw [degree_complementaryPrism_inr, G.degree_compl]; omega


/-- Regularity characterization: `G.complementaryPrism` is `r`-regular iff `G` is `k`-regular with
`r = k + 1` and `Fintype.card V = 2 * k + 1`. -/
theorem complementaryPrism_isRegularOfDegree_iff {V : Type*} [Nonempty V] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} :
    G.complementaryPrism.IsRegularOfDegree r ↔
      ∃ k : ℕ, G.IsRegularOfDegree k ∧ r = k + 1 ∧ Fintype.card V = 2 * k + 1 := by
  constructor
  · intro hr; obtain ⟨v₀⟩ := ‹Nonempty V›
    have hl := hr (.inl v₀); have hr' := hr (.inr v₀)
    have hlt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
    rw [degree_complementaryPrism_inl] at hl; rw [degree_complementaryPrism_inr_eq_card_sub] at hr'
    refine ⟨G.degree v₀, fun a ↦ ?_, by omega, by omega⟩
    have ha := hr (.inl a); rw [degree_complementaryPrism_inl] at ha; omega
  · rintro ⟨k, hk, rfl, hcard⟩ (a | a)
    · rw [degree_complementaryPrism_inl, hk a]
    · rw [degree_complementaryPrism_inr_eq_card_sub, hk a, hcard]; omega

/-- Explicit isomorphism `(⊤ : SimpleGraph (Fin 2)).complementaryPrism ≃g pathGraph 4` sending
`Sum.inr 0 ↦ 0`, `Sum.inl 0 ↦ 1`, `Sum.inl 1 ↦ 2`, and `Sum.inr 1 ↦ 3`. -/
def topFinTwoComplementaryPrismIsoPathGraphFour :
    (⊤ : SimpleGraph (Fin 2)).complementaryPrism ≃g pathGraph 4 where
  toFun | .inr 0 => 0 | .inl 0 => 1 | .inl 1 => 2 | .inr 1 => 3
  invFun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inl 1 | 3 => .inr 1
  left_inv := by rintro (a | a) <;> fin_cases a <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl
  map_rel_iff' := by rintro (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [pathGraph_adj]

@[simp, grind =] theorem topFinTwoComplementaryPrismIsoPathGraphFour_apply (x : Fin 2 ⊕ Fin 2) :
    topFinTwoComplementaryPrismIsoPathGraphFour x =
      match x with | .inr 0 => 0 | .inl 0 => 1 | .inl 1 => 2 | .inr 1 => 3 := by
  rcases x with a | a <;> fin_cases a <;> rfl

@[simp, grind =] theorem topFinTwoComplementaryPrismIsoPathGraphFour_symm_apply (i : Fin 4) :
    topFinTwoComplementaryPrismIsoPathGraphFour.symm i =
      match i with | 0 => .inr 0 | 1 => .inl 0 | 2 => .inl 1 | 3 => .inr 1 := by
  fin_cases i <;> rfl

end ComplementaryPrism

/-! ### 2. Complement and Complementary-Prism Block Matrix Identities -/

section ComplementAndBlockMatrices

section AdjMatrices
variable {V R : Type*} [DecidableEq V] [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Block-matrix decomposition `A(G G̅) = [A(G), 1; 1, A(Gᶜ)]`. -/
theorem adjMatrix_complementaryPrism :
    G.complementaryPrism.adjMatrix R = Matrix.fromBlocks (G.adjMatrix R) 1 1 (Gᶜ.adjMatrix R) := by
  ext (a | a) (b | b) <;> simp [adjMatrix_apply, Matrix.one_apply]
end AdjMatrices

section LapAndSignlessMatrices
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] (G : SimpleGraph V)
  [DecidableRel G.Adj]

private lemma cast_degree_compl_eq (i : V) :
    (Gᶜ.degree i : R) = (Fintype.card V : R) - 1 - (G.degree i : R) := by
  have hlt : G.degree i < Fintype.card V := G.degree_lt_card_verts i
  have hcast : ((Fintype.card V - 1 - G.degree i : ℕ) : R) + 1 + (G.degree i : R) =
      (Fintype.card V : R) := by
    simpa [Nat.cast_add] using congrArg (Nat.cast (R := R))
      (by omega : Fintype.card V - 1 - G.degree i + 1 + G.degree i = Fintype.card V)
  rw [G.degree_compl, ← hcast]; ring

/-- Over any commutative ring `R`, `Q(Gᶜ) = (|V| - 2) • 1 + J - Q(G)`. -/
theorem signlessLapMatrix_compl : Gᶜ.signlessLapMatrix R =
    ((Fintype.card V : R) - 2) • (1 : Matrix V V R) +
      Matrix.of (fun _ _ : V ↦ (1 : R)) - G.signlessLapMatrix R := by
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [signlessLapMatrix_apply_self, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply, G.cast_degree_compl_eq i]; ring
  · rw [signlessLapMatrix_apply_of_ne _ hij, Matrix.sub_apply, Matrix.add_apply,
      signlessLapMatrix_apply_of_ne _ hij]
    by_cases hadj : G.Adj i j <;>
      simp [adjMatrix_apply, compl_adj, hij, hadj, Matrix.one_apply_ne]

/-- Block-matrix decomposition `L(G G̅) = [L(G) + 1, -1; -1, L(Gᶜ) + 1]`. -/
theorem lapMatrix_complementaryPrism : G.complementaryPrism.lapMatrix R =
    Matrix.fromBlocks (G.lapMatrix R + 1) (-1) (-1) (Gᶜ.lapMatrix R + 1) := by
  ext (a | a) (b | b)
  · by_cases hab : a = b
    · subst hab; simp [lapMatrix, degMatrix, adjMatrix_apply]
    · simp [lapMatrix, degMatrix, hab, adjMatrix_apply, Matrix.one_apply_ne]
  · simp [lapMatrix, degMatrix, adjMatrix_apply, Matrix.one_apply]
  · simp [lapMatrix, degMatrix, adjMatrix_apply, Matrix.one_apply]
  · by_cases hab : a = b
    · subst hab; simp [lapMatrix, degMatrix, adjMatrix_apply]
    · simp [lapMatrix, degMatrix, hab, adjMatrix_apply, Matrix.one_apply_ne]

/-- Block-matrix decomposition `Q(G G̅) = [Q(G) + 1, 1; 1, Q(Gᶜ) + 1]`. -/
theorem signlessLapMatrix_complementaryPrism : G.complementaryPrism.signlessLapMatrix R =
    Matrix.fromBlocks (G.signlessLapMatrix R + 1) 1 1 (Gᶜ.signlessLapMatrix R + 1) := by
  ext (a | a) (b | b)
  · by_cases hab : a = b
    · subst hab; simp [signlessLapMatrix_apply_self]
    · rw [signlessLapMatrix_apply_of_ne _ (by simp [hab])]
      simp [signlessLapMatrix_apply_of_ne _ hab, adjMatrix_apply, Matrix.one_apply_ne hab]
  · rw [signlessLapMatrix_apply_of_ne _ (by simp)]; simp [adjMatrix_apply, Matrix.one_apply]
  · rw [signlessLapMatrix_apply_of_ne _ (by simp)]; simp [adjMatrix_apply, Matrix.one_apply]
  · by_cases hab : a = b
    · subst hab; simp [signlessLapMatrix_apply_self]
    · rw [signlessLapMatrix_apply_of_ne _ (by simp [hab])]
      simp [signlessLapMatrix_apply_of_ne _ hab, adjMatrix_apply, Matrix.one_apply_ne hab]

end LapAndSignlessMatrices

section ComplementMulVec

private lemma onesMatrix_mulVec_of_dotProduct_ones_eq_zero {V : Type*} [Fintype V] {u : V → ℝ}
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ u = 0 := by
  ext i; have hsum : ∑ j : V, u j = 0 := by simpa [dotProduct] using hu1
  simpa [Matrix.mulVec, dotProduct] using hsum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `u ⬝ᵥ 1 = 0` and `A(G) *ᵥ u = θ • u`, then `A(Gᶜ) *ᵥ u = (-1 - θ) • u`. -/
theorem adjMatrix_compl_mulVec_of_dotProduct_ones_eq_zero {u : V → ℝ} {θ : ℝ}
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) (hu : G.adjMatrix ℝ *ᵥ u = θ • u) :
    Gᶜ.adjMatrix ℝ *ᵥ u = (-1 - θ) • u := by
  rw [adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix (R := ℝ), Matrix.sub_mulVec,
    Matrix.sub_mulVec, show Matrix.of (1 : V → V → ℝ) = Matrix.of (fun _ _ : V ↦ (1 : ℝ)) from rfl,
    onesMatrix_mulVec_of_dotProduct_ones_eq_zero hu1, Matrix.one_mulVec, hu]; ext i; simp; ring

/-- If `u ⬝ᵥ 1 = 0` and `L(G) *ᵥ u = θ • u`, then `L(Gᶜ) *ᵥ u = (|V| - θ) • u`. -/
theorem lapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero {u : V → ℝ} {θ : ℝ}
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) (hu : G.lapMatrix ℝ *ᵥ u = θ • u) :
    Gᶜ.lapMatrix ℝ *ᵥ u = ((Fintype.card V : ℝ) - θ) • u := by
  rw [G.lapMatrix_compl ℝ, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, onesMatrix_mulVec_of_dotProduct_ones_eq_zero hu1, hu]; ext i; simp; ring

/-- If `u ⬝ᵥ 1 = 0` and `Q(G) *ᵥ u = θ • u`, then `Q(Gᶜ) *ᵥ u = (|V| - 2 - θ) • u`. -/
theorem signlessLapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero {u : V → ℝ} {θ : ℝ}
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) (hu : G.signlessLapMatrix ℝ *ᵥ u = θ • u) :
    Gᶜ.signlessLapMatrix ℝ *ᵥ u = ((Fintype.card V : ℝ) - 2 - θ) • u := by
  rw [G.signlessLapMatrix_compl (R := ℝ), Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, onesMatrix_mulVec_of_dotProduct_ones_eq_zero hu1, hu]
  ext i; simp; ring

end ComplementMulVec

end ComplementAndBlockMatrices

/-! ### 3. Cardoso–Carvalho–de Freitas–Vinagre Eigenvalues, Eigenvectors, and Multiset Spectra -/

section EigenvalueFunctions

/-- Upper adjacency eigenvalue branch `(-1 + √((2θ + 1)^2 + 4)) / 2`. -/
noncomputable def prismAdjAlphaPos (θ : ℝ) : ℝ := (-1 + Real.sqrt ((2 * θ + 1) ^ 2 + 4)) / 2

theorem prismAdjAlphaPos_def (θ : ℝ) :
    prismAdjAlphaPos θ = (-1 + Real.sqrt ((2 * θ + 1) ^ 2 + 4)) / 2 := by rfl

/-- Lower adjacency eigenvalue branch `(-1 - √((2θ + 1)^2 + 4)) / 2`. -/
noncomputable def prismAdjAlphaNeg (θ : ℝ) : ℝ := (-1 - Real.sqrt ((2 * θ + 1) ^ 2 + 4)) / 2

theorem prismAdjAlphaNeg_def (θ : ℝ) :
    prismAdjAlphaNeg θ = (-1 - Real.sqrt ((2 * θ + 1) ^ 2 + 4)) / 2 := by rfl

/-- Upper all-ones-plane adjacency eigenvalue `(n - 1 + √((n - 1 - 2k)^2 + 4)) / 2`. -/
noncomputable def prismAdjBetaPos (n k : ℕ) : ℝ :=
  ((n : ℝ) - 1 + Real.sqrt (((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 4)) / 2

theorem prismAdjBetaPos_def (n k : ℕ) : prismAdjBetaPos n k =
    ((n : ℝ) - 1 + Real.sqrt (((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 4)) / 2 := by rfl

/-- Lower all-ones-plane adjacency eigenvalue `(n - 1 - √((n - 1 - 2k)^2 + 4)) / 2`. -/
noncomputable def prismAdjBetaNeg (n k : ℕ) : ℝ :=
  ((n : ℝ) - 1 - Real.sqrt (((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 4)) / 2

theorem prismAdjBetaNeg_def (n k : ℕ) : prismAdjBetaNeg n k =
    ((n : ℝ) - 1 - Real.sqrt (((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 4)) / 2 := by rfl

/-- Upper Laplacian eigenvalue branch `(n + 2 + √((n - 2θ)^2 + 4)) / 2`. -/
noncomputable def prismLapAlphaPos (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) + 2 + Real.sqrt (((n : ℝ) - 2 * θ) ^ 2 + 4)) / 2

theorem prismLapAlphaPos_def (n : ℕ) (θ : ℝ) :
    prismLapAlphaPos n θ = ((n : ℝ) + 2 + Real.sqrt (((n : ℝ) - 2 * θ) ^ 2 + 4)) / 2 := by rfl

/-- Lower Laplacian eigenvalue branch `(n + 2 - √((n - 2θ)^2 + 4)) / 2`. -/
noncomputable def prismLapAlphaNeg (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) + 2 - Real.sqrt (((n : ℝ) - 2 * θ) ^ 2 + 4)) / 2

theorem prismLapAlphaNeg_def (n : ℕ) (θ : ℝ) :
    prismLapAlphaNeg n θ = ((n : ℝ) + 2 - Real.sqrt (((n : ℝ) - 2 * θ) ^ 2 + 4)) / 2 := by rfl

/-- Upper signless Laplacian eigenvalue branch `(n + √((n - 2(θ + 1))^2 + 4)) / 2`. -/
noncomputable def prismSignlessAlphaPos (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) + Real.sqrt (((n : ℝ) - 2 * (θ + 1)) ^ 2 + 4)) / 2

theorem prismSignlessAlphaPos_def (n : ℕ) (θ : ℝ) : prismSignlessAlphaPos n θ =
    ((n : ℝ) + Real.sqrt (((n : ℝ) - 2 * (θ + 1)) ^ 2 + 4)) / 2 := by rfl

/-- Lower signless Laplacian eigenvalue branch `(n - √((n - 2(θ + 1))^2 + 4)) / 2`. -/
noncomputable def prismSignlessAlphaNeg (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) - Real.sqrt (((n : ℝ) - 2 * (θ + 1)) ^ 2 + 4)) / 2

theorem prismSignlessAlphaNeg_def (n : ℕ) (θ : ℝ) : prismSignlessAlphaNeg n θ =
    ((n : ℝ) - Real.sqrt (((n : ℝ) - 2 * (θ + 1)) ^ 2 + 4)) / 2 := by rfl

/-- Upper all-ones-plane signless Laplacian eigenvalue `n + √((n - 1 - 2k)^2 + 1)`. -/
noncomputable def prismSignlessBetaPos (n k : ℕ) : ℝ :=
  (n : ℝ) + Real.sqrt (((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 1)

theorem prismSignlessBetaPos_def (n k : ℕ) :
    prismSignlessBetaPos n k = (n : ℝ) + Real.sqrt (((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 1) := by rfl

/-- Lower all-ones-plane signless Laplacian eigenvalue `n - √((n - 1 - 2k)^2 + 1)`. -/
noncomputable def prismSignlessBetaNeg (n k : ℕ) : ℝ :=
  (n : ℝ) - Real.sqrt (((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 1)

theorem prismSignlessBetaNeg_def (n k : ℕ) :
    prismSignlessBetaNeg n k = (n : ℝ) - Real.sqrt (((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 1) := by rfl

/-- Strict separation `prismAdjAlphaNeg θ < prismAdjAlphaPos θ`. -/
theorem prismAdjAlphaNeg_lt_prismAdjAlphaPos (θ : ℝ) : prismAdjAlphaNeg θ < prismAdjAlphaPos θ := by
  linarith [prismAdjAlphaNeg_def θ, prismAdjAlphaPos_def θ,
    Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (2 * θ + 1) ^ 2 + 4)]

/-- `prismAdjAlphaPos θ` is strictly positive. -/
theorem prismAdjAlphaPos_pos (θ : ℝ) : 0 < prismAdjAlphaPos θ := by
  linarith [prismAdjAlphaPos_def θ,
    Real.le_sqrt_of_sq_le (by nlinarith : (2 : ℝ) ^ 2 ≤ (2 * θ + 1) ^ 2 + 4)]

/-- `prismAdjAlphaNeg θ` is strictly less than `-1`. -/
theorem prismAdjAlphaNeg_lt_neg_one (θ : ℝ) : prismAdjAlphaNeg θ < -1 := by
  linarith [prismAdjAlphaNeg_def θ,
    Real.le_sqrt_of_sq_le (by nlinarith : (2 : ℝ) ^ 2 ≤ (2 * θ + 1) ^ 2 + 4)]

/-- Strict separation `prismAdjBetaNeg n k < prismAdjBetaPos n k`. -/
theorem prismAdjBetaNeg_lt_prismAdjBetaPos (n k : ℕ) :
    prismAdjBetaNeg n k < prismAdjBetaPos n k := by
  linarith [prismAdjBetaNeg_def n k, prismAdjBetaPos_def n k,
    Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 4)]

/-- Strict separation `prismLapAlphaNeg n θ < prismLapAlphaPos n θ`. -/
theorem prismLapAlphaNeg_lt_prismLapAlphaPos (n : ℕ) (θ : ℝ) :
    prismLapAlphaNeg n θ < prismLapAlphaPos n θ := by
  linarith [prismLapAlphaNeg_def n θ, prismLapAlphaPos_def n θ,
    Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((n : ℝ) - 2 * θ) ^ 2 + 4)]

/-- Strict separation `prismSignlessAlphaNeg n θ < prismSignlessAlphaPos n θ`. -/
theorem prismSignlessAlphaNeg_lt_prismSignlessAlphaPos (n : ℕ) (θ : ℝ) :
    prismSignlessAlphaNeg n θ < prismSignlessAlphaPos n θ := by
  linarith [prismSignlessAlphaNeg_def n θ, prismSignlessAlphaPos_def n θ,
    Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((n : ℝ) - 2 * (θ + 1)) ^ 2 + 4)]

/-- Strict separation `prismSignlessBetaNeg n k < prismSignlessBetaPos n k`. -/
theorem prismSignlessBetaNeg_lt_prismSignlessBetaPos (n k : ℕ) :
    prismSignlessBetaNeg n k < prismSignlessBetaPos n k := by
  linarith [prismSignlessBetaNeg_def n k, prismSignlessBetaPos_def n k,
    Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 1)]
end EigenvalueFunctions

/-! #### Shared Orthogonal Block-Plane Diagonalization Helpers -/

section BlockPlaneEngine

private noncomputable def blockRootPos (p q : ℝ) : ℝ := (p + q + Real.sqrt ((p - q) ^ 2 + 4)) / 2

private noncomputable def blockRootNeg (p q : ℝ) : ℝ := (p + q - Real.sqrt ((p - q) ^ 2 + 4)) / 2

private lemma blockRoot_sub_mul_sub (p q : ℝ) :
    (blockRootPos p q - p) * (blockRootPos p q - q) = 1 ∧
      (blockRootNeg p q - p) * (blockRootNeg p q - q) = 1 := by
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ (p - q) ^ 2 + 4)
  dsimp [blockRootPos, blockRootNeg]; exact ⟨by nlinarith, by nlinarith⟩

private lemma blockMul_mul_eq_neg_one {ζ : ℝ} (hζ : ζ ^ 2 = 1) (p q : ℝ) :
    (ζ * (blockRootPos p q - p)) * (ζ * (blockRootNeg p q - p)) = -1 := by
  dsimp [blockRootPos, blockRootNeg]
  have hsq : Real.sqrt ((p - q) ^ 2 + 4) ^ 2 = (p - q) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  calc (ζ * ((p + q + Real.sqrt ((p - q) ^ 2 + 4)) / 2 - p)) *
        (ζ * ((p + q - Real.sqrt ((p - q) ^ 2 + 4)) / 2 - p))
      = ζ ^ 2 * (((q - p) ^ 2 - Real.sqrt ((p - q) ^ 2 + 4) ^ 2) / 4) := by ring
    _ = -1 := by rw [hζ, hsq]; ring

private lemma fromBlocks_smul_one_mulVec_sumElim {V : Type*} [Fintype V] [DecidableEq V]
    (M₁ M₂ : Matrix V V ℝ) (ζ : ℝ) (x y : V → ℝ) :
    Matrix.fromBlocks M₁ (ζ • (1 : Matrix V V ℝ)) (ζ • (1 : Matrix V V ℝ)) M₂ *ᵥ Sum.elim x y =
      Sum.elim (M₁ *ᵥ x + ζ • y) (ζ • x + M₂ *ᵥ y) := by
  ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

private lemma fromBlocks_smul_one_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {M₁ M₂ : Matrix V V ℝ} {ζ p q r : ℝ} (hζ : ζ ^ 2 = 1) {u : V → ℝ}
    (h₁ : M₁ *ᵥ u = p • u) (h₂ : M₂ *ᵥ u = q • u) (hr : (r - p) * (r - q) = 1) :
    Matrix.fromBlocks M₁ (ζ • (1 : Matrix V V ℝ)) (ζ • (1 : Matrix V V ℝ)) M₂ *ᵥ
        Sum.elim u ((ζ * (r - p)) • u) = r • Sum.elim u ((ζ * (r - p)) • u) := by
  rw [fromBlocks_smul_one_mulVec_sumElim, h₁, Matrix.mulVec_smul, h₂]
  have htop : p + ζ * (ζ * (r - p)) = r := by linear_combination (r - p) * hζ
  have hbot : ζ + (ζ * (r - p)) * q = r * (ζ * (r - p)) := by linear_combination -ζ * hr
  ext (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination u i * htop
  · linear_combination u i * hbot

private lemma sumElim_dotProduct_ones_eq_zero {V : Type*} [Fintype V] {u : V → ℝ}
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) (c : ℝ) : Sum.elim u (c • u) ⬝ᵥ (1 : V ⊕ V → ℝ) = 0 := by
  have hsum : ∑ i : V, u i = 0 := by simpa [dotProduct] using hu1
  simp [dotProduct, ← Finset.mul_sum, hsum]

private lemma repr_eq_zero_of_mulVec_ne {W κ : Type*} [Fintype W] [Fintype κ]
    {M : Matrix W W ℝ} (hSymm : M.IsSymm) (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ W))
    (μ : κ → ℝ) (heig : ∀ j : κ, M *ᵥ ⇑(b j) = μ j • ⇑(b j))
    {x : W → ℝ} {r : ℝ} (hx : M *ᵥ x = r • x) {j : κ} (hne : μ j ≠ r) :
    b.repr (WithLp.toLp 2 x) j = 0 := by
  have h1 : ⇑(b j) ⬝ᵥ (M *ᵥ x) = μ j * b.repr (WithLp.toLp 2 x) j := by
    rw [b.repr_apply_apply, ← hSymm.dotProduct_mulVec_comm, heig j, dotProduct_smul, smul_eq_mul]
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  have h2 : ⇑(b j) ⬝ᵥ (M *ᵥ x) = r * b.repr (WithLp.toLp 2 x) j := by
    rw [hx, dotProduct_smul, smul_eq_mul, b.repr_apply_apply]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h2] at h1; by_contra h0; exact hne (mul_right_cancel₀ h0 h1.symm)

private lemma roots_charpoly_eq_map_of_orthonormalBasis {W κ : Type*} [Fintype W] [DecidableEq W]
    [Fintype κ] {M : Matrix W W ℝ} (hM : M.IsHermitian)
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ W)) (μ : κ → ℝ)
    (heig : ∀ j : κ, M *ᵥ ⇑(b j) = μ j • ⇑(b j)) :
    M.charpoly.roots = Multiset.map μ Finset.univ.val := by
  classical
  have hSymm : M.IsSymm := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hM
  have hspan (θ : ℝ) : Module.End.eigenspace (Matrix.toEuclideanLin M) θ =
      Submodule.span ℝ {x : EuclideanSpace ℝ W | ∃ j : κ, μ j = θ ∧ b j = x} := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · have hMx : M *ᵥ ⇑x = θ • ⇑x := by
        simpa [Matrix.toLpLin_apply] using
          congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp hx)
      rw [← b.sum_repr' x]; refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : μ j = θ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [← b.repr_apply_apply, show b.repr (WithLp.toLp 2 ⇑x) j = 0 from
          repr_eq_zero_of_mulVec_ne hSymm b μ heig hMx hj, zero_smul]
        exact Submodule.zero_mem _
    · rintro x ⟨j, hj, rfl⟩
      refine SetLike.mem_coe.mpr (Module.End.mem_eigenspace_iff.mpr ?_)
      ext w; simpa [Matrix.toLpLin_apply, hj] using congrFun (heig j) w
  have hfinrank (θ : ℝ) : Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) θ) =
      (Finset.univ.filter fun j : κ ↦ μ j = θ).card := by
    rw [hspan θ]
    let v : {j : κ // μ j = θ} → EuclideanSpace ℝ W := fun s ↦ b s.val
    have hv_ortho : Orthonormal ℝ v := b.orthonormal.comp (f := Subtype.val) Subtype.coe_injective
    have hrange : Set.range v = {x : EuclideanSpace ℝ W | ∃ j : κ, μ j = θ ∧ b j = x} := by
      ext x; simp [v]
    rw [← hrange, finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_subtype]
  refine Multiset.ext.mpr fun θ ↦ ?_
  have hcard0 := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).card_filter_eigenvalues_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := W)) θ
  have hcard : (Finset.univ.filter fun i : Fin (Fintype.card W) ↦ hM.eigenvalues₀ i = θ).card =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) θ) := by
    rw [← hcard0]; congr 1
  have hroots0 : M.charpoly.roots = Multiset.map hM.eigenvalues₀ Finset.univ.val := by
    simpa [RCLike.ofReal_real_eq_id] using hM.roots_charpoly_eq_eigenvalues₀
  have hfl : (Finset.univ.val.filter fun i : Fin (Fintype.card W) ↦ θ = hM.eigenvalues₀ i).card =
      (Finset.univ.filter fun i : Fin (Fintype.card W) ↦ hM.eigenvalues₀ i = θ).card := by
    simpa [Finset.card_def, Finset.filter_val] using
      congrArg Multiset.card (Multiset.filter_congr (fun _ _ ↦ eq_comm))
  have hfr : (Finset.univ.val.filter fun j : κ ↦ θ = μ j).card =
      (Finset.univ.filter fun j : κ ↦ μ j = θ).card := by
    simpa [Finset.card_def, Finset.filter_val] using
      congrArg Multiset.card (Multiset.filter_congr (fun _ _ ↦ eq_comm))
  rw [hroots0, Multiset.count_map, Multiset.count_map, hfl, hfr, ← hfinrank θ, ← hcard]

private noncomputable def coupledBlockBasis {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq κ] (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ V)) (p q : κ → ℝ) (ζ : ℝ)
    (hζ : ζ ^ 2 = 1) : OrthonormalBasis (κ × Bool) ℝ (EuclideanSpace ℝ (V ⊕ V)) :=
  let c : κ × Bool → ℝ := fun ⟨j, s⟩ ↦
    if s then ζ * (blockRootPos (p j) (q j) - p j) else ζ * (blockRootNeg (p j) (q j) - p j)
  let raw : κ × Bool → EuclideanSpace ℝ (V ⊕ V) := fun idx ↦
    WithLp.toLp 2 (Sum.elim ⇑(b idx.1) (c idx • ⇑(b idx.1)))
  let v : κ × Bool → EuclideanSpace ℝ (V ⊕ V) := fun idx ↦
    (1 / Real.sqrt (1 + c idx ^ 2)) • raw idx
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩
    have hb_dot : ⇑(b j₁) ⬝ᵥ ⇑(b j₂) = if j₁ = j₂ then 1 else 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        orthonormal_iff_ite.mp b.orthonormal j₁ j₂
    have hraw_dot : ⇑(raw (j₁, s₁)) ⬝ᵥ ⇑(raw (j₂, s₂)) =
        (1 + c (j₁, s₁) * c (j₂, s₂)) * (⇑(b j₁) ⬝ᵥ ⇑(b j₂)) := by
      simp only [raw, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change b j₁ i * b j₂ i + c (j₁, s₁) * b j₁ i * (c (j₂, s₂) * b j₂ i) =
        (1 + c (j₁, s₁) * c (j₂, s₂)) * (b j₁ i * b j₂ i); ring
    dsimp [v]
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hraw_dot, hb_dot]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte, mul_one, Prod.mk.injEq, true_and]
      by_cases hs : s₁ = s₂
      · subst hs; simp only [↓reduceIte, ← sq]
        have hpos : 0 < 1 + c (j₁, s₁) ^ 2 := by positivity
        rw [← mul_assoc, one_div_mul_one_div, Real.mul_self_sqrt hpos.le,
          one_div_mul_cancel hpos.ne']
      · simp only [hs, ↓reduceIte]
        have hmul : c (j₁, s₁) * c (j₁, s₂) = -1 := by
          cases s₁ <;> cases s₂
          · exact absurd rfl hs
          · dsimp [c]; rw [mul_comm]; exact blockMul_mul_eq_neg_one hζ (p j₁) (q j₁)
          · dsimp [c]; exact blockMul_mul_eq_neg_one hζ (p j₁) (q j₁)
          · exact absurd rfl hs
        rw [hmul]; ring
    · simp only [hj, ↓reduceIte, Prod.mk.injEq, false_and, mul_zero]
  have hcard : Fintype.card (κ × Bool) = Module.finrank ℝ (EuclideanSpace ℝ (V ⊕ V)) := by
    have hκ : Fintype.card κ = Fintype.card V := by
      have h1 := Module.finrank_eq_card_basis b.toBasis
      have h2 := finrank_euclideanSpace (𝕜 := ℝ) (ι := V); omega
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, hκ, mul_two]
  OrthonormalBasis.mk hv_ortho (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge

private lemma coupledBlockBasis_apply {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq κ] (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ V)) (p q : κ → ℝ) (ζ : ℝ)
    (hζ : ζ ^ 2 = 1) (j : κ) (s : Bool) :
    coupledBlockBasis b p q ζ hζ (j, s) =
      (1 / Real.sqrt (1 + (if s then ζ * (blockRootPos (p j) (q j) - p j)
          else ζ * (blockRootNeg (p j) (q j) - p j)) ^ 2)) •
        WithLp.toLp 2 (Sum.elim ⇑(b j) ((if s then ζ * (blockRootPos (p j) (q j) - p j)
          else ζ * (blockRootNeg (p j) (q j) - p j)) • ⇑(b j))) := by
  dsimp [coupledBlockBasis]; rw [OrthonormalBasis.coe_mk]

private lemma mulVec_coupledBlockBasis {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] {M₁ M₂ : Matrix V V ℝ} {ζ : ℝ} (hζ : ζ ^ 2 = 1)
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ V)) (p q : κ → ℝ)
    (hp : ∀ j, M₁ *ᵥ ⇑(b j) = p j • ⇑(b j)) (hq : ∀ j, M₂ *ᵥ ⇑(b j) = q j • ⇑(b j))
    (idx : κ × Bool) :
    Matrix.fromBlocks M₁ (ζ • (1 : Matrix V V ℝ)) (ζ • (1 : Matrix V V ℝ)) M₂ *ᵥ
        ⇑(coupledBlockBasis b p q ζ hζ idx) =
      (if idx.2 then blockRootPos (p idx.1) (q idx.1) else blockRootNeg (p idx.1) (q idx.1)) •
        ⇑(coupledBlockBasis b p q ζ hζ idx) := by
  rcases idx with ⟨j, s⟩; rw [coupledBlockBasis_apply]
  change _ *ᵥ (_ • Sum.elim _ _) = _ • (_ • Sum.elim _ _)
  rw [Matrix.mulVec_smul, smul_comm]; congr 1
  cases s
  · simpa using fromBlocks_smul_one_eigenvector hζ (hp j) (hq j) (blockRoot_sub_mul_sub _ _).2
  · simpa using fromBlocks_smul_one_eigenvector hζ (hp j) (hq j) (blockRoot_sub_mul_sub _ _).1

private lemma exists_ones_orthogonal_eigenbasis {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {μ₀ : ℝ}
    (h1 : M *ᵥ (1 : V → ℝ) = μ₀ • (1 : V → ℝ)) :
    ∃ (m : ℕ) (b : OrthonormalBasis (Unit ⊕ Fin m) ℝ (EuclideanSpace ℝ V)) (θ : Fin m → ℝ),
      b (.inl ()) = (1 / Real.sqrt (Fintype.card V : ℝ)) • WithLp.toLp 2 (1 : V → ℝ) ∧
      (∀ i : Fin m, ⇑(b (.inr i)) ⬝ᵥ (1 : V → ℝ) = 0) ∧
      (∀ i : Fin m, M *ᵥ ⇑(b (.inr i)) = θ i • ⇑(b (.inr i))) ∧
      M.charpoly.roots.erase μ₀ = Multiset.map θ Finset.univ.val := by
  let oneE : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u₀ : EuclideanSpace ℝ V := (1 / Real.sqrt (Fintype.card V : ℝ)) • oneE
  have hu₀_inner : inner ℝ u₀ u₀ = 1 := by
    simp only [u₀, oneE, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.one_apply, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hu₀_inner; norm_num at hu₀_inner
  let S : Submodule ℝ (EuclideanSpace ℝ V) := ℝ ∙ u₀
  let K : Submodule ℝ (EuclideanSpace ℝ V) := Sᗮ
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin M
  have hT_symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hTu₀ : T u₀ = μ₀ • u₀ := by
    have hTone : T oneE = μ₀ • oneE := by
      ext v; simpa [T, oneE, Matrix.toLpLin_apply] using congrFun h1 v
    rw [show u₀ = (1 / Real.sqrt (Fintype.card V : ℝ)) • oneE from rfl, map_smul, hTone, smul_comm]
  have hinv : ∀ x ∈ K, T x ∈ K := fun x hx y hy ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_left, starRingEnd_apply, star_trivial, ← hT_symm u₀ x, hTu₀, inner_smul_left,
      starRingEnd_apply, star_trivial, hx u₀ (Submodule.mem_span_singleton_self u₀), mul_zero,
      mul_zero]
  let TK : Module.End ℝ K := T.restrict hinv
  have hTK_symm : TK.IsSymmetric := fun x y ↦ hT_symm x.val y.val
  let m : ℕ := Module.finrank ℝ K
  let eK : OrthonormalBasis (Fin m) ℝ K := hTK_symm.eigenvectorBasis rfl
  let θ : Fin m → ℝ := hTK_symm.eigenvalues rfl
  let v : Unit ⊕ Fin m → EuclideanSpace ℝ V | .inl _ => u₀ | .inr i => (eK i).val
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; rintro (u | i) (u' | j)
    · cases u; cases u'; simpa [v] using hu₀_inner
    · simpa [v] using (eK j).property u₀ (Submodule.mem_span_singleton_self u₀)
    · rw [real_inner_comm]; simpa [v] using (eK i).property u₀
        (Submodule.mem_span_singleton_self u₀)
    · simpa [v, Sum.inr.injEq] using orthonormal_iff_ite.mp eK.orthonormal i j
  have hcard : Fintype.card (Unit ⊕ Fin m) = Module.finrank ℝ (EuclideanSpace ℝ V) := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      ← Submodule.finrank_add_finrank_orthogonal S, finrank_span_singleton hu₀_ne]
  let b : OrthonormalBasis (Unit ⊕ Fin m) ℝ (EuclideanSpace ℝ V) := OrthonormalBasis.mk hv_ortho
    (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hb_inl : b (.inl ()) = u₀ := by dsimp [b]; rw [OrthonormalBasis.coe_mk]
  have hb_inr : ∀ i : Fin m, b (.inr i) = (eK i).val := fun i ↦ by
    dsimp [b]; rw [OrthonormalBasis.coe_mk]
  have heig_inr : ∀ i : Fin m, M *ᵥ ⇑(b (.inr i)) = θ i • ⇑(b (.inr i)) := fun i ↦ by
    rw [hb_inr i]
    exact congrArg WithLp.ofLp (congrArg Subtype.val (hTK_symm.apply_eigenvectorBasis rfl i))
  have hortho_one : ∀ i : Fin m, ⇑(b (.inr i)) ⬝ᵥ (1 : V → ℝ) = 0 := fun i ↦ by
    rw [hb_inr i]
    have h0 : inner ℝ u₀ (eK i).val = 0 := (eK i).property u₀ (Submodule.mem_span_singleton_self u₀)
    rw [show u₀ = (1 / Real.sqrt (Fintype.card V : ℝ)) • oneE from rfl, inner_smul_left,
      starRingEnd_apply, star_trivial] at h0
    simpa [oneE, EuclideanSpace.inner_eq_star_dotProduct] using
      (mul_eq_zero.mp h0).resolve_left (by positivity)
  have heig_all : ∀ x : Unit ⊕ Fin m,
      M *ᵥ ⇑(b x) = (Sum.elim (fun _ ↦ μ₀) θ x) • ⇑(b x) := by
    rintro (u | i)
    · cases u; rw [hb_inl]
      change M *ᵥ ((1 / Real.sqrt (Fintype.card V : ℝ)) • (1 : V → ℝ)) = μ₀ • _
      rw [Matrix.mulVec_smul, h1, smul_comm]; rfl
    · exact heig_inr i
  have hroots := roots_charpoly_eq_map_of_orthonormalBasis hM b (Sum.elim (fun _ ↦ μ₀) θ) heig_all
  have huniv : (Finset.univ : Finset (Unit ⊕ Fin m)).val =
      .inl () ::ₘ Multiset.map Sum.inr (Finset.univ : Finset (Fin m)).val := by
    ext (u | i) <;> [cases u; skip] <;> simp [Finset.filter_eq']
  rw [huniv, Multiset.map_cons, Multiset.map_map] at hroots
  exact ⟨m, b, θ, hb_inl, hortho_one, heig_inr, hroots ▸ Multiset.erase_cons_head μ₀ _⟩

private lemma roots_and_mainSet_fromBlocks {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    {M M₁ M₂ : Matrix V V ℝ} (hM : M.IsHermitian) (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    {ζ μ₀ p₀ q₀ : ℝ} (hζ : ζ ^ 2 = 1) (P Q : ℝ → ℝ)
    (h1 : M *ᵥ (1 : V → ℝ) = μ₀ • (1 : V → ℝ)) (hp₀ : M₁ *ᵥ (1 : V → ℝ) = p₀ • (1 : V → ℝ))
    (hq₀ : M₂ *ᵥ (1 : V → ℝ) = q₀ • (1 : V → ℝ))
    (hPQ : ∀ (u : V → ℝ) (θ : ℝ), u ⬝ᵥ (1 : V → ℝ) = 0 → M *ᵥ u = θ • u →
      M₁ *ᵥ u = P θ • u ∧ M₂ *ᵥ u = Q θ • u) :
    (Matrix.fromBlocks M₁ (ζ • (1 : Matrix V V ℝ)) (ζ • (1 : Matrix V V ℝ)) M₂).charpoly.roots =
        {blockRootPos p₀ q₀, blockRootNeg p₀ q₀} +
          ((M.charpoly.roots.erase μ₀).bind fun θ ↦
            {blockRootPos (P θ) (Q θ), blockRootNeg (P θ) (Q θ)}) ∧
      (1 + ζ * (blockRootPos p₀ q₀ - p₀) ≠ 0 → 1 + ζ * (blockRootNeg p₀ q₀ - p₀) ≠ 0 →
        {r : ℝ | ∃ x : V ⊕ V → ℝ,
          Matrix.fromBlocks M₁ (ζ • (1 : Matrix V V ℝ)) (ζ • (1 : Matrix V V ℝ)) M₂ *ᵥ x = r • x ∧
            ∑ z : V ⊕ V, x z ≠ 0} = {blockRootPos p₀ q₀, blockRootNeg p₀ q₀}) := by
  let B := Matrix.fromBlocks M₁ (ζ • (1 : Matrix V V ℝ)) (ζ • (1 : Matrix V V ℝ)) M₂
  obtain ⟨m, b, θ, hb_inl, hortho, heig, herase⟩ := exists_ones_orthogonal_eigenbasis hM h1
  let p : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ p₀) (fun i ↦ P (θ i))
  let q : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ q₀) (fun i ↦ Q (θ i))
  have hp : ∀ j, M₁ *ᵥ ⇑(b j) = p j • ⇑(b j) := by
    rintro (u | i)
    · cases u; rw [hb_inl]
      change M₁ *ᵥ ((1 / Real.sqrt (Fintype.card V : ℝ)) • (1 : V → ℝ)) = p₀ • _
      rw [Matrix.mulVec_smul, hp₀, smul_comm]; rfl
    · exact (hPQ _ (θ i) (hortho i) (heig i)).1
  have hq : ∀ j, M₂ *ᵥ ⇑(b j) = q j • ⇑(b j) := by
    rintro (u | i)
    · cases u; rw [hb_inl]
      change M₂ *ᵥ ((1 / Real.sqrt (Fintype.card V : ℝ)) • (1 : V → ℝ)) = q₀ • _
      rw [Matrix.mulVec_smul, hq₀, smul_comm]; rfl
    · exact (hPQ _ (θ i) (hortho i) (heig i)).2
  have hB : B.IsHermitian := by
    dsimp only [B]; rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hM₁.eq, hM₂.eq]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  let cb := coupledBlockBasis b p q ζ hζ
  let μ : (Unit ⊕ Fin m) × Bool → ℝ := fun idx ↦
    if idx.2 then blockRootPos (p idx.1) (q idx.1) else blockRootNeg (p idx.1) (q idx.1)
  have hcb_eig := mulVec_coupledBlockBasis hζ b p q hp hq
  refine ⟨?_, fun hcPos hcNeg ↦ Set.ext fun r ↦ ⟨fun ⟨x, hx, hsum⟩ ↦ ?_, ?_⟩⟩
  · have hroots := roots_charpoly_eq_map_of_orthonormalBasis hB cb μ hcb_eig
    have hprod : (Finset.univ : Finset ((Unit ⊕ Fin m) × Bool)).val =
        (Finset.univ : Finset (Unit ⊕ Fin m)).val.bind fun j ↦ {(j, true), (j, false)} := by
      have heq : (Finset.univ : Finset ((Unit ⊕ Fin m) × Bool)) =
          Finset.univ ×ˢ ({true, false} : Finset Bool) := by ext ⟨j, s⟩; cases s <;> simp
      rw [heq, Finset.product_val]; rfl
    have huniv : (Finset.univ : Finset (Unit ⊕ Fin m)).val =
        .inl () ::ₘ Multiset.map Sum.inr (Finset.univ : Finset (Fin m)).val := by
      ext (u | i) <;> [cases u; skip] <;> simp [Finset.filter_eq']
    rw [hroots, herase, hprod, Multiset.map_bind, huniv, Multiset.cons_bind, Multiset.bind_map,
      Multiset.bind_map]; simp [μ, p, q]
  · have hBSymm : B.IsSymm := by
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hB
    have hsum_inr : ∀ (i : Fin m) (s : Bool), ∑ z : V ⊕ V, cb (.inr i, s) z = 0 := fun i s ↦ by
      rw [coupledBlockBasis_apply]
      set c := if s then ζ * (blockRootPos (p (.inr i)) (q (.inr i)) - p (.inr i))
        else ζ * (blockRootNeg (p (.inr i)) (q (.inr i)) - p (.inr i))
      have h0 : ∑ z : V ⊕ V, Sum.elim ⇑(b (.inr i)) (c • ⇑(b (.inr i))) z = 0 := by
        simpa [dotProduct] using sumElim_dotProduct_ones_eq_zero (hortho i) c
      simp [← Finset.mul_sum, h0]
    have hexp : ∑ z : V ⊕ V, x z = ∑ idx : (Unit ⊕ Fin m) × Bool,
        cb.repr (WithLp.toLp 2 x) idx * (∑ z : V ⊕ V, cb idx z) := by
      have hrepr := congrArg WithLp.ofLp (cb.sum_repr (WithLp.toLp 2 x))
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hrepr; conv_lhs => rw [← hrepr]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hexp] at hsum
    obtain ⟨⟨j, s⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hμr : μ (j, s) = r := by
      by_contra hne
      exact hterm (by rw [repr_eq_zero_of_mulVec_ne hBSymm cb μ hcb_eig hx hne, zero_mul])
    rcases j with u | i
    · cases u; cases s <;> [exact Or.inr (by simpa [μ, p, q] using hμr.symm);
        exact Or.inl (by simpa [μ, p, q] using hμr.symm)]
    · exact False.elim (hterm (by rw [hsum_inr i s, mul_zero]))
  · have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hsum_chk : ∀ {c : ℝ}, 1 + ζ * c ≠ 0 →
        ∑ z : V ⊕ V, Sum.elim (1 : V → ℝ) ((ζ * c) • (1 : V → ℝ)) z ≠ 0 := fun hc h0 ↦ by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.smul_apply,
        smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
      exact hc (mul_left_cancel₀ hn_ne (by linarith))
    rintro (rfl | rfl)
    · exact ⟨_, fromBlocks_smul_one_eigenvector hζ hp₀ hq₀ (blockRoot_sub_mul_sub p₀ q₀).1,
        hsum_chk hcPos⟩
    · exact ⟨_, fromBlocks_smul_one_eigenvector hζ hp₀ hq₀ (blockRoot_sub_mul_sub p₀ q₀).2,
        hsum_chk hcNeg⟩

end BlockPlaneEngine

/-! #### Adjacency Eigenvectors and Full Multiset Spectrum -/

section AdjacencySpectrum

private lemma adjMatrix_mulVec_one_of_regular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (k : ℝ) • (1 : V → ℝ) := by
  ext v; simp [adjMatrix_mulVec_apply, card_neighborFinset_eq_degree, hreg v]

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma blockRoot_adj_alpha (θ : ℝ) :
    blockRootPos θ (-1 - θ) = prismAdjAlphaPos θ ∧
      blockRootNeg θ (-1 - θ) = prismAdjAlphaNeg θ := by
  have hsq : (θ - (-1 - θ)) ^ 2 = (2 * θ + 1) ^ 2 := by ring
  dsimp [blockRootPos, blockRootNeg, prismAdjAlphaPos, prismAdjAlphaNeg]
  rw [hsq]; exact ⟨by ring, by ring⟩

private lemma blockRoot_adj_beta (n k : ℕ) :
    blockRootPos (k : ℝ) ((n : ℝ) - 1 - (k : ℝ)) = prismAdjBetaPos n k ∧
      blockRootNeg (k : ℝ) ((n : ℝ) - 1 - (k : ℝ)) = prismAdjBetaNeg n k := by
  have hsq : ((k : ℝ) - ((n : ℝ) - 1 - (k : ℝ))) ^ 2 = ((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 := by ring
  dsimp [blockRootPos, blockRootNeg, prismAdjBetaPos, prismAdjBetaNeg]
  rw [hsq]; exact ⟨by ring, by ring⟩

private lemma adjMatrix_compl_mulVec_one_of_regular {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    Gᶜ.adjMatrix ℝ *ᵥ (1 : V → ℝ) = ((Fintype.card V : ℝ) - 1 - (k : ℝ)) • (1 : V → ℝ) := by
  ext v
  have hv : (Gᶜ.degree v : ℝ) = (Fintype.card V : ℝ) - 1 - (k : ℝ) := by
    rw [G.cast_degree_compl_eq (R := ℝ) v, hreg v]
  simp [adjMatrix_mulVec_apply, card_neighborFinset_eq_degree, hv]

/-- For `u ⬝ᵥ 1 = 0` and `A(G) *ᵥ u = θ • u`, `Sum.elim u ((prismAdjAlphaPos θ - θ) • u)` is an
eigenvector of `G.complementaryPrism.adjMatrix ℝ` for `prismAdjAlphaPos θ`. -/
theorem adjMatrix_complementaryPrism_mulVec_prismAdjAlphaPos (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V → ℝ} {θ : ℝ} (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0)
    (hu : G.adjMatrix ℝ *ᵥ u = θ • u) :
    G.complementaryPrism.adjMatrix ℝ *ᵥ Sum.elim u ((prismAdjAlphaPos θ - θ) • u) =
      prismAdjAlphaPos θ • Sum.elim u ((prismAdjAlphaPos θ - θ) • u) := by
  rw [G.adjMatrix_complementaryPrism (R := ℝ), ← one_smul ℝ (1 : Matrix V V ℝ),
    ← (blockRoot_adj_alpha θ).1]
  simpa using fromBlocks_smul_one_eigenvector (ζ := 1) (by norm_num) hu
    (G.adjMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hu) (blockRoot_sub_mul_sub _ _).1

/-- For `u ⬝ᵥ 1 = 0` and `A(G) *ᵥ u = θ • u`, `Sum.elim u ((prismAdjAlphaNeg θ - θ) • u)` is an
eigenvector of `G.complementaryPrism.adjMatrix ℝ` for `prismAdjAlphaNeg θ`. -/
theorem adjMatrix_complementaryPrism_mulVec_prismAdjAlphaNeg (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V → ℝ} {θ : ℝ} (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0)
    (hu : G.adjMatrix ℝ *ᵥ u = θ • u) :
    G.complementaryPrism.adjMatrix ℝ *ᵥ Sum.elim u ((prismAdjAlphaNeg θ - θ) • u) =
      prismAdjAlphaNeg θ • Sum.elim u ((prismAdjAlphaNeg θ - θ) • u) := by
  rw [G.adjMatrix_complementaryPrism (R := ℝ), ← one_smul ℝ (1 : Matrix V V ℝ),
    ← (blockRoot_adj_alpha θ).2]
  simpa using fromBlocks_smul_one_eigenvector (ζ := 1) (by norm_num) hu
    (G.adjMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hu) (blockRoot_sub_mul_sub _ _).2

/-- For `k`-regular `G`, `Sum.elim 1 ((prismAdjBetaPos |V| k - k) • 1)` is an eigenvector of
`G.complementaryPrism.adjMatrix ℝ` for `prismAdjBetaPos |V| k`. -/
theorem IsRegularOfDegree.adjMatrix_complementaryPrism_mulVec_prismAdjBetaPos {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.complementaryPrism.adjMatrix ℝ *ᵥ
        Sum.elim (1 : V → ℝ) ((prismAdjBetaPos (Fintype.card V) k - (k : ℝ)) • (1 : V → ℝ)) =
      prismAdjBetaPos (Fintype.card V) k •
        Sum.elim (1 : V → ℝ) ((prismAdjBetaPos (Fintype.card V) k - (k : ℝ)) • (1 : V → ℝ)) := by
  rw [G.adjMatrix_complementaryPrism (R := ℝ), ← one_smul ℝ (1 : Matrix V V ℝ),
    ← (blockRoot_adj_beta (Fintype.card V) k).1]
  simpa using fromBlocks_smul_one_eigenvector (ζ := 1) (by norm_num)
    (adjMatrix_mulVec_one_of_regular hreg) (adjMatrix_compl_mulVec_one_of_regular hreg)
    (blockRoot_sub_mul_sub _ _).1

/-- For `k`-regular `G`, `Sum.elim 1 ((prismAdjBetaNeg |V| k - k) • 1)` is an eigenvector of
`G.complementaryPrism.adjMatrix ℝ` for `prismAdjBetaNeg |V| k`. -/
theorem IsRegularOfDegree.adjMatrix_complementaryPrism_mulVec_prismAdjBetaNeg {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.complementaryPrism.adjMatrix ℝ *ᵥ
        Sum.elim (1 : V → ℝ) ((prismAdjBetaNeg (Fintype.card V) k - (k : ℝ)) • (1 : V → ℝ)) =
      prismAdjBetaNeg (Fintype.card V) k •
        Sum.elim (1 : V → ℝ) ((prismAdjBetaNeg (Fintype.card V) k - (k : ℝ)) • (1 : V → ℝ)) := by
  rw [G.adjMatrix_complementaryPrism (R := ℝ), ← one_smul ℝ (1 : Matrix V V ℝ),
    ← (blockRoot_adj_beta (Fintype.card V) k).2]
  simpa using fromBlocks_smul_one_eigenvector (ζ := 1) (by norm_num)
    (adjMatrix_mulVec_one_of_regular hreg) (adjMatrix_compl_mulVec_one_of_regular hreg)
    (blockRoot_sub_mul_sub _ _).2

/-- **Cardoso–Carvalho–de Freitas–Vinagre adjacency spectrum of complementary prisms**: for
connected `k`-regular `G`, `G.complementaryPrism.adjSpectrum` decomposes into
`{β_+(|V|, k), β_-(|V|, k)}` plus `{α_+(θ), α_-(θ)}` over `θ ∈ G.adjSpectrum.erase k`. -/
theorem adjSpectrum_complementaryPrism {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) :
    G.complementaryPrism.adjSpectrum =
      {prismAdjBetaPos (Fintype.card V) k, prismAdjBetaNeg (Fintype.card V) k} +
        ((G.adjSpectrum.erase (k : ℝ)).bind fun θ ↦
          {prismAdjAlphaPos θ, prismAdjAlphaNeg θ}) := by
  have _ : Nonempty V := hconn.nonempty
  rw [adjSpectrum_eq_roots_charpoly, adjSpectrum_eq_roots_charpoly,
    G.adjMatrix_complementaryPrism (R := ℝ), ← one_smul ℝ (1 : Matrix V V ℝ)]
  have h := (roots_and_mainSet_fromBlocks
    G.isHermitian_adjMatrix_real G.isHermitian_adjMatrix_real Gᶜ.isHermitian_adjMatrix_real
    (ζ := 1) (by norm_num) (fun θ ↦ θ) (fun θ ↦ -1 - θ)
    (adjMatrix_mulVec_one_of_regular hreg) (adjMatrix_mulVec_one_of_regular hreg)
    (adjMatrix_compl_mulVec_one_of_regular hreg)
    fun u θ hu1 hu ↦ ⟨hu, G.adjMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hu⟩).1
  simpa only [(blockRoot_adj_beta _ _).1, (blockRoot_adj_beta _ _).2,
    (blockRoot_adj_alpha _).1, (blockRoot_adj_alpha _).2] using h

private lemma prismAdjAlpha_sq_eq {θ₁ θ₂ : ℝ}
    (hsqrt : Real.sqrt ((2 * θ₁ + 1) ^ 2 + 4) = Real.sqrt ((2 * θ₂ + 1) ^ 2 + 4)) :
    θ₁ = θ₂ ∨ θ₁ = -1 - θ₂ := by
  have h1 := congrArg (· ^ 2) hsqrt
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (by linarith : (2 * θ₁ + 1) ^ 2 = (2 * θ₂ + 1) ^ 2) with h | h <;>
    [exact Or.inl (by linarith); exact Or.inr (by linarith)]

private lemma sum_map_ite_eq_count (s : Multiset ℝ) (θ : ℝ) :
    (Multiset.map (fun x ↦ if x = θ then (1 : ℕ) else 0) s).sum = s.count θ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases ha : a = θ
    · subst ha; simp [Nat.add_comm]
    · simp [ha, Ne.symm ha]

private lemma count_bind_alpha_eq (s : Multiset ℝ) (f g : ℝ → ℝ) (θ : ℝ)
    (hfg : ∀ x, f θ ≠ g x) (hiff : ∀ x ∈ s, f θ = f x ↔ x = θ) :
    Multiset.count (f θ) (s.bind fun x ↦ ({f x, g x} : Multiset ℝ)) = s.count θ := by
  have hterm : ∀ x ∈ s,
      Multiset.count (f θ) ({f x, g x} : Multiset ℝ) = if x = θ then 1 else 0 := fun x hx ↦ by
    rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    simp only [show (f θ = g x) = False from eq_false (hfg x), ↓reduceIte, zero_add]
    exact if_congr (hiff x hx) rfl rfl
  rw [Multiset.count_bind, Multiset.map_congr rfl hterm, sum_map_ite_eq_count]

private lemma count_adjSpectrum_prismAdjAlpha_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {θ : ℝ} (hθk : θ ≠ (k : ℝ)) (f g : ℝ → ℝ) (hfg : ∀ x, f θ ≠ g x)
    (hiff : ∀ x ∈ G.adjSpectrum.erase (k : ℝ), f θ = f x ↔ x = θ)
    (hβp : f θ ≠ prismAdjBetaPos (Fintype.card V) k)
    (hβn : f θ ≠ prismAdjBetaNeg (Fintype.card V) k)
    (hspec : G.complementaryPrism.adjSpectrum =
      {prismAdjBetaPos (Fintype.card V) k, prismAdjBetaNeg (Fintype.card V) k} +
        ((G.adjSpectrum.erase (k : ℝ)).bind fun x ↦ {f x, g x})) :
    Multiset.count (f θ) G.complementaryPrism.adjSpectrum = Multiset.count θ G.adjSpectrum := by
  rw [hspec, Multiset.count_add, Multiset.count_eq_zero.mpr (by simp [hβp, hβn]), zero_add,
    count_bind_alpha_eq _ f g θ hfg hiff, Multiset.count_erase_of_ne hθk]

/-- Non-colliding multiplicity formula for `prismAdjAlphaPos θ`. -/
theorem count_adjSpectrum_complementaryPrism_prismAdjAlphaPos {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) {θ : ℝ}
    (hθk : θ ≠ (k : ℝ)) (hsym : -1 - θ ∉ G.adjSpectrum.erase (k : ℝ))
    (hβp : prismAdjAlphaPos θ ≠ prismAdjBetaPos (Fintype.card V) k)
    (hβn : prismAdjAlphaPos θ ≠ prismAdjBetaNeg (Fintype.card V) k) :
    Multiset.count (prismAdjAlphaPos θ) G.complementaryPrism.adjSpectrum =
      Multiset.count θ G.adjSpectrum :=
  count_adjSpectrum_prismAdjAlpha_aux hθk prismAdjAlphaPos prismAdjAlphaNeg
    (fun x ↦ ne_of_gt ((prismAdjAlphaNeg_lt_neg_one x).trans
      (by linarith [prismAdjAlphaPos_pos θ])))
    (fun x hx ↦ ⟨fun h ↦ (prismAdjAlpha_sq_eq
      (by linarith [prismAdjAlphaPos_def θ, prismAdjAlphaPos_def x])).elim Eq.symm fun _ ↦
      False.elim (hsym ((by linarith : x = -1 - θ) ▸ hx)), fun h ↦ h ▸ rfl⟩)
    hβp hβn (adjSpectrum_complementaryPrism hconn hreg)

/-- Non-colliding multiplicity formula for `prismAdjAlphaNeg θ`. -/
theorem count_adjSpectrum_complementaryPrism_prismAdjAlphaNeg {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) {θ : ℝ}
    (hθk : θ ≠ (k : ℝ)) (hsym : -1 - θ ∉ G.adjSpectrum.erase (k : ℝ))
    (hβp : prismAdjAlphaNeg θ ≠ prismAdjBetaPos (Fintype.card V) k)
    (hβn : prismAdjAlphaNeg θ ≠ prismAdjBetaNeg (Fintype.card V) k) :
    Multiset.count (prismAdjAlphaNeg θ) G.complementaryPrism.adjSpectrum =
      Multiset.count θ G.adjSpectrum :=
  count_adjSpectrum_prismAdjAlpha_aux hθk prismAdjAlphaNeg prismAdjAlphaPos
    (fun x ↦ ne_of_lt ((prismAdjAlphaNeg_lt_neg_one θ).trans
      (by linarith [prismAdjAlphaPos_pos x])))
    (fun x hx ↦ ⟨fun h ↦ (prismAdjAlpha_sq_eq
      (by linarith [prismAdjAlphaNeg_def θ, prismAdjAlphaNeg_def x])).elim Eq.symm fun _ ↦
      False.elim (hsym ((by linarith : x = -1 - θ) ▸ hx)), fun h ↦ h ▸ rfl⟩)
    hβp hβn (by
      rw [adjSpectrum_complementaryPrism hconn hreg]
      congr 1; exact Multiset.bind_congr fun _ _ ↦ Multiset.pair_comm _ _)

end AdjacencySpectrum

/-! #### Laplacian Eigenvectors and Full Multiset Spectrum -/

section LaplacianSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma blockRoot_lap_alpha (n : ℕ) (θ : ℝ) :
    blockRootPos (θ + 1) ((n : ℝ) - θ + 1) = prismLapAlphaPos n θ ∧
      blockRootNeg (θ + 1) ((n : ℝ) - θ + 1) = prismLapAlphaNeg n θ := by
  have hsq : ((θ + 1) - ((n : ℝ) - θ + 1)) ^ 2 = ((n : ℝ) - 2 * θ) ^ 2 := by ring
  dsimp [blockRootPos, blockRootNeg, prismLapAlphaPos, prismLapAlphaNeg]
  rw [hsq]; exact ⟨by ring, by ring⟩

private lemma lap_blocks_mulVec {u : V → ℝ} {θ : ℝ} (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0)
    (hu : G.lapMatrix ℝ *ᵥ u = θ • u) :
    (G.lapMatrix ℝ + 1) *ᵥ u = (θ + 1) • u ∧
      (Gᶜ.lapMatrix ℝ + 1) *ᵥ u = ((Fintype.card V : ℝ) - θ + 1) • u :=
  ⟨by rw [Matrix.add_mulVec, hu, Matrix.one_mulVec, add_smul, one_smul],
   by rw [Matrix.add_mulVec, G.lapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hu,
        Matrix.one_mulVec, add_smul, one_smul]⟩

/-- Any eigenvector `u` of `G.lapMatrix ℝ` with `θ ≠ 0` satisfies `u ⬝ᵥ 1 = 0`. -/
theorem lapMatrix_dotProduct_ones_eq_zero_of_ne_zero {u : V → ℝ} {θ : ℝ}
    (hu : G.lapMatrix ℝ *ᵥ u = θ • u) (hθ : θ ≠ 0) : u ⬝ᵥ (1 : V → ℝ) = 0 := by
  have hsymm : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = 0 := by
    rw [(G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm, G.lapMatrix_mulVec_one_eq_zero ℝ,
      dotProduct_zero]
  rw [hu, dotProduct_smul, smul_eq_mul, dotProduct_comm] at hsymm
  exact (mul_eq_zero.mp hsymm).resolve_left hθ

/-- For `u ⬝ᵥ 1 = 0` and `L(G) *ᵥ u = θ • u`, `Sum.elim u ((θ + 1 - prismLapAlphaPos |V| θ) • u)`
is an eigenvector of `G.complementaryPrism.lapMatrix ℝ` for `prismLapAlphaPos |V| θ`. -/
theorem lapMatrix_complementaryPrism_mulVec_prismLapAlphaPos {u : V → ℝ} {θ : ℝ}
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) (hu : G.lapMatrix ℝ *ᵥ u = θ • u) :
    G.complementaryPrism.lapMatrix ℝ *ᵥ
        Sum.elim u ((θ + 1 - prismLapAlphaPos (Fintype.card V) θ) • u) =
      prismLapAlphaPos (Fintype.card V) θ •
        Sum.elim u ((θ + 1 - prismLapAlphaPos (Fintype.card V) θ) • u) := by
  obtain ⟨h1, h2⟩ := G.lap_blocks_mulVec hu1 hu
  rw [G.lapMatrix_complementaryPrism (R := ℝ), ← neg_one_smul ℝ (1 : Matrix V V ℝ),
    ← (blockRoot_lap_alpha (Fintype.card V) θ).1]
  simpa [show (-1 : ℝ) * (blockRootPos (θ + 1) ((Fintype.card V : ℝ) - θ + 1) - (θ + 1)) =
      θ + 1 - blockRootPos (θ + 1) ((Fintype.card V : ℝ) - θ + 1) by ring] using
    fromBlocks_smul_one_eigenvector (ζ := -1) (by norm_num) h1 h2 (blockRoot_sub_mul_sub _ _).1

/-- For `u ⬝ᵥ 1 = 0` and `L(G) *ᵥ u = θ • u`, `Sum.elim u ((θ + 1 - prismLapAlphaNeg |V| θ) • u)`
is an eigenvector of `G.complementaryPrism.lapMatrix ℝ` for `prismLapAlphaNeg |V| θ`. -/
theorem lapMatrix_complementaryPrism_mulVec_prismLapAlphaNeg {u : V → ℝ} {θ : ℝ}
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) (hu : G.lapMatrix ℝ *ᵥ u = θ • u) :
    G.complementaryPrism.lapMatrix ℝ *ᵥ
        Sum.elim u ((θ + 1 - prismLapAlphaNeg (Fintype.card V) θ) • u) =
      prismLapAlphaNeg (Fintype.card V) θ •
        Sum.elim u ((θ + 1 - prismLapAlphaNeg (Fintype.card V) θ) • u) := by
  obtain ⟨h1, h2⟩ := G.lap_blocks_mulVec hu1 hu
  rw [G.lapMatrix_complementaryPrism (R := ℝ), ← neg_one_smul ℝ (1 : Matrix V V ℝ),
    ← (blockRoot_lap_alpha (Fintype.card V) θ).2]
  simpa [show (-1 : ℝ) * (blockRootNeg (θ + 1) ((Fintype.card V : ℝ) - θ + 1) - (θ + 1)) =
      θ + 1 - blockRootNeg (θ + 1) ((Fintype.card V : ℝ) - θ + 1) by ring] using
    fromBlocks_smul_one_eigenvector (ζ := -1) (by norm_num) h1 h2 (blockRoot_sub_mul_sub _ _).2

/-- For `L(G) *ᵥ u = θ • u` with `θ ≠ 0`, `Sum.elim u ((θ + 1 - prismLapAlphaPos |V| θ) • u)` is an
eigenvector of `G.complementaryPrism.lapMatrix ℝ` for `prismLapAlphaPos |V| θ` orthogonal to `1`. -/
theorem lapMatrix_complementaryPrism_mulVec_prismLapAlphaPos_of_ne_zero {u : V → ℝ} {θ : ℝ}
    (hu : G.lapMatrix ℝ *ᵥ u = θ • u) (hθ : θ ≠ 0) :
    G.complementaryPrism.lapMatrix ℝ *ᵥ
        Sum.elim u ((θ + 1 - prismLapAlphaPos (Fintype.card V) θ) • u) =
      prismLapAlphaPos (Fintype.card V) θ •
        Sum.elim u ((θ + 1 - prismLapAlphaPos (Fintype.card V) θ) • u) ∧
      Sum.elim u ((θ + 1 - prismLapAlphaPos (Fintype.card V) θ) • u) ⬝ᵥ (1 : V ⊕ V → ℝ) = 0 := by
  have hu1 := G.lapMatrix_dotProduct_ones_eq_zero_of_ne_zero hu hθ
  exact ⟨G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaPos hu1 hu,
    sumElim_dotProduct_ones_eq_zero hu1 _⟩

/-- For `L(G) *ᵥ u = θ • u` with `θ ≠ 0`, `Sum.elim u ((θ + 1 - prismLapAlphaNeg |V| θ) • u)` is an
eigenvector of `G.complementaryPrism.lapMatrix ℝ` for `prismLapAlphaNeg |V| θ` orthogonal to `1`. -/
theorem lapMatrix_complementaryPrism_mulVec_prismLapAlphaNeg_of_ne_zero {u : V → ℝ} {θ : ℝ}
    (hu : G.lapMatrix ℝ *ᵥ u = θ • u) (hθ : θ ≠ 0) :
    G.complementaryPrism.lapMatrix ℝ *ᵥ
        Sum.elim u ((θ + 1 - prismLapAlphaNeg (Fintype.card V) θ) • u) =
      prismLapAlphaNeg (Fintype.card V) θ •
        Sum.elim u ((θ + 1 - prismLapAlphaNeg (Fintype.card V) θ) • u) ∧
      Sum.elim u ((θ + 1 - prismLapAlphaNeg (Fintype.card V) θ) • u) ⬝ᵥ (1 : V ⊕ V → ℝ) = 0 := by
  have hu1 := G.lapMatrix_dotProduct_ones_eq_zero_of_ne_zero hu hθ
  exact ⟨G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaNeg hu1 hu,
    sumElim_dotProduct_ones_eq_zero hu1 _⟩

/-- `Sum.elim 1 (-1)` is an eigenvector of `G.complementaryPrism.lapMatrix ℝ` for `2`. -/
theorem lapMatrix_complementaryPrism_mulVec_two :
    G.complementaryPrism.lapMatrix ℝ *ᵥ Sum.elim (1 : V → ℝ) (-1 : V → ℝ) =
      (2 : ℝ) • Sum.elim (1 : V → ℝ) (-1 : V → ℝ) := by
  rw [G.lapMatrix_complementaryPrism (R := ℝ), ← neg_one_smul ℝ (1 : Matrix V V ℝ),
    fromBlocks_smul_one_mulVec_sumElim]
  simp only [Matrix.add_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ, Matrix.one_mulVec, zero_add,
    Matrix.mulVec_neg, Gᶜ.lapMatrix_mulVec_one_eq_zero ℝ]
  ext (i | i) <;> simp <;> ring

/-- `Sum.elim 1 1` lies in the kernel of `G.complementaryPrism.lapMatrix ℝ` (eigenvalue `0`). -/
theorem lapMatrix_complementaryPrism_mulVec_zero :
    G.complementaryPrism.lapMatrix ℝ *ᵥ Sum.elim (1 : V → ℝ) (1 : V → ℝ) = 0 := by
  have h1 : (Sum.elim (1 : V → ℝ) (1 : V → ℝ)) = (1 : V ⊕ V → ℝ) := by ext (i | i) <;> rfl
  rw [h1, G.complementaryPrism.lapMatrix_mulVec_one_eq_zero ℝ]

/-- **Cardoso–Carvalho–de Freitas–Vinagre Laplacian spectrum of complementary prisms**: for any
simple graph `G` on a nonempty finite vertex type `V` (connected or disconnected),
`(G.complementaryPrism.lapMatrix ℝ).charpoly.roots` decomposes into `{2, 0}` plus
`{prismLapAlphaPos |V| θ, prismLapAlphaNeg |V| θ}` over `θ ∈ (L(G)).charpoly.roots.erase 0`. -/
theorem roots_charpoly_lapMatrix_complementaryPrism [Nonempty V] :
    (G.complementaryPrism.lapMatrix ℝ).charpoly.roots =
      {2, 0} +
        (((G.lapMatrix ℝ).charpoly.roots.erase 0).bind fun θ ↦
          {prismLapAlphaPos (Fintype.card V) θ, prismLapAlphaNeg (Fintype.card V) θ}) := by
  rw [G.lapMatrix_complementaryPrism (R := ℝ), ← neg_one_smul ℝ (1 : Matrix V V ℝ)]
  have hM := G.isHermitian_lapMatrix ℝ
  have hp₀ : (G.lapMatrix ℝ + 1) *ᵥ (1 : V → ℝ) = (1 : ℝ) • (1 : V → ℝ) := by
    rw [Matrix.add_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ, zero_add, Matrix.one_mulVec, one_smul]
  have hq₀ : (Gᶜ.lapMatrix ℝ + 1) *ᵥ (1 : V → ℝ) = (1 : ℝ) • (1 : V → ℝ) := by
    rw [Matrix.add_mulVec, Gᶜ.lapMatrix_mulVec_one_eq_zero ℝ, zero_add, Matrix.one_mulVec, one_smul]
  have h := (roots_and_mainSet_fromBlocks hM (hM.add Matrix.isHermitian_one)
    ((Gᶜ.isHermitian_lapMatrix ℝ).add Matrix.isHermitian_one) (ζ := -1) (by norm_num)
    (fun θ ↦ θ + 1) (fun θ ↦ (Fintype.card V : ℝ) - θ + 1)
    (by rw [G.lapMatrix_mulVec_one_eq_zero ℝ, zero_smul]) hp₀ hq₀
    fun _ _ hu1 hu ↦ G.lap_blocks_mulVec hu1 hu).1
  have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr : blockRootPos 1 1 = 2 ∧ blockRootNeg 1 1 = 0 :=
    ⟨by dsimp [blockRootPos]; norm_num; rw [hs4]; norm_num,
     by dsimp [blockRootNeg]; norm_num; rw [hs4]; norm_num⟩
  simpa only [hr.1, hr.2, (blockRoot_lap_alpha _ _).1, (blockRoot_lap_alpha _ _).2] using h
end LaplacianSpectrum

/-! #### Signless Laplacian Eigenvectors and Full Multiset Spectrum -/
section SignlessLaplacianSpectrum
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma blockRoot_signless_alpha (n : ℕ) (θ : ℝ) :
    blockRootPos (θ + 1) ((n : ℝ) - 1 - θ) = prismSignlessAlphaPos n θ ∧
      blockRootNeg (θ + 1) ((n : ℝ) - 1 - θ) = prismSignlessAlphaNeg n θ := by
  have hsq : ((θ + 1) - ((n : ℝ) - 1 - θ)) ^ 2 = ((n : ℝ) - 2 * (θ + 1)) ^ 2 := by ring
  dsimp [blockRootPos, blockRootNeg, prismSignlessAlphaPos, prismSignlessAlphaNeg]
  rw [hsq]; exact ⟨by ring, by ring⟩

private lemma blockRoot_signless_beta (n k : ℕ) :
    blockRootPos (2 * (k : ℝ) + 1) (2 * (n : ℝ) - 2 * (k : ℝ) - 1) = prismSignlessBetaPos n k ∧
      blockRootNeg (2 * (k : ℝ) + 1) (2 * (n : ℝ) - 2 * (k : ℝ) - 1) =
        prismSignlessBetaNeg n k := by
  have hrad : (2 * (k : ℝ) + 1 - (2 * (n : ℝ) - 2 * (k : ℝ) - 1)) ^ 2 + 4 =
      (2 : ℝ) ^ 2 * (((n : ℝ) - 1 - 2 * (k : ℝ)) ^ 2 + 1) := by ring
  dsimp [blockRootPos, blockRootNeg, prismSignlessBetaPos, prismSignlessBetaNeg]
  rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  exact ⟨by ring, by ring⟩

private lemma signless_blocks_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} {θ : ℝ}
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) (hu : G.signlessLapMatrix ℝ *ᵥ u = θ • u) :
    (G.signlessLapMatrix ℝ + 1) *ᵥ u = (θ + 1) • u ∧
      (Gᶜ.signlessLapMatrix ℝ + 1) *ᵥ u = ((Fintype.card V : ℝ) - 1 - θ) • u :=
  ⟨by rw [Matrix.add_mulVec, hu, Matrix.one_mulVec, add_smul, one_smul],
   by rw [Matrix.add_mulVec, G.signlessLapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hu,
        Matrix.one_mulVec]; ext i; simp; ring⟩

/-- For `u ⬝ᵥ 1 = 0` and `Q(G) *ᵥ u = θ • u`,
`Sum.elim u ((prismSignlessAlphaPos |V| θ - (θ + 1)) • u)` is an eigenvector of
`G.complementaryPrism.signlessLapMatrix ℝ` for `prismSignlessAlphaPos |V| θ`. -/
theorem signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaPos (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V → ℝ} {θ : ℝ} (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0)
    (hu : G.signlessLapMatrix ℝ *ᵥ u = θ • u) :
    G.complementaryPrism.signlessLapMatrix ℝ *ᵥ
        Sum.elim u ((prismSignlessAlphaPos (Fintype.card V) θ - (θ + 1)) • u) =
      prismSignlessAlphaPos (Fintype.card V) θ •
        Sum.elim u ((prismSignlessAlphaPos (Fintype.card V) θ - (θ + 1)) • u) := by
  obtain ⟨h1, h2⟩ := G.signless_blocks_mulVec hu1 hu
  rw [G.signlessLapMatrix_complementaryPrism (R := ℝ), ← one_smul ℝ (1 : Matrix V V ℝ),
    ← (blockRoot_signless_alpha (Fintype.card V) θ).1]
  simpa using fromBlocks_smul_one_eigenvector (ζ := 1) (by norm_num) h1 h2
    (blockRoot_sub_mul_sub _ _).1

/-- For `u ⬝ᵥ 1 = 0` and `Q(G) *ᵥ u = θ • u`,
`Sum.elim u ((prismSignlessAlphaNeg |V| θ - (θ + 1)) • u)` is an eigenvector of
`G.complementaryPrism.signlessLapMatrix ℝ` for `prismSignlessAlphaNeg |V| θ`. -/
theorem signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaNeg (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V → ℝ} {θ : ℝ} (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0)
    (hu : G.signlessLapMatrix ℝ *ᵥ u = θ • u) :
    G.complementaryPrism.signlessLapMatrix ℝ *ᵥ
        Sum.elim u ((prismSignlessAlphaNeg (Fintype.card V) θ - (θ + 1)) • u) =
      prismSignlessAlphaNeg (Fintype.card V) θ •
        Sum.elim u ((prismSignlessAlphaNeg (Fintype.card V) θ - (θ + 1)) • u) := by
  obtain ⟨h1, h2⟩ := G.signless_blocks_mulVec hu1 hu
  rw [G.signlessLapMatrix_complementaryPrism (R := ℝ), ← one_smul ℝ (1 : Matrix V V ℝ),
    ← (blockRoot_signless_alpha (Fintype.card V) θ).2]
  simpa using fromBlocks_smul_one_eigenvector (ζ := 1) (by norm_num) h1 h2
    (blockRoot_sub_mul_sub _ _).2

private lemma signlessLapMatrix_dotProduct_ones_eq_zero_of_ne {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) {u : V → ℝ} {θ : ℝ}
    (hu : G.signlessLapMatrix ℝ *ᵥ u = θ • u) (hθ : θ ≠ 2 * (k : ℝ)) :
    u ⬝ᵥ (1 : V → ℝ) = 0 := by
  have hsymm : (1 : V → ℝ) ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ u) = 2 * (k : ℝ) * (u ⬝ᵥ 1) := by
    rw [(G.isSymm_signlessLapMatrix ℝ).dotProduct_mulVec_comm, hreg.signlessLapMatrix_mulVec_one ℝ,
      dotProduct_smul, smul_eq_mul, dotProduct_comm]
  rw [hu, dotProduct_smul, smul_eq_mul, dotProduct_comm] at hsymm
  exact (mul_eq_zero.mp (by linarith : (θ - 2 * (k : ℝ)) * (u ⬝ᵥ 1) = 0)).resolve_left
    (sub_ne_zero.mpr hθ)

/-- For `k`-regular `G` and `Q(G) *ᵥ u = θ • u` (`θ ≠ 2k`),
`Sum.elim u ((prismSignlessAlphaPos |V| θ - (θ + 1)) • u)` is an eigenvector orthogonal to `1`. -/
theorem IsRegularOfDegree.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaPos_of_ne
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {u : V → ℝ} {θ : ℝ} (hu : G.signlessLapMatrix ℝ *ᵥ u = θ • u) (hθ : θ ≠ 2 * (k : ℝ)) :
    G.complementaryPrism.signlessLapMatrix ℝ *ᵥ
        Sum.elim u ((prismSignlessAlphaPos (Fintype.card V) θ - (θ + 1)) • u) =
      prismSignlessAlphaPos (Fintype.card V) θ •
        Sum.elim u ((prismSignlessAlphaPos (Fintype.card V) θ - (θ + 1)) • u) ∧
      Sum.elim u ((prismSignlessAlphaPos (Fintype.card V) θ - (θ + 1)) • u) ⬝ᵥ (1 : V ⊕ V → ℝ) =
        0 := by
  have hu1 := signlessLapMatrix_dotProduct_ones_eq_zero_of_ne hreg hu hθ
  exact ⟨G.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaPos hu1 hu,
    sumElim_dotProduct_ones_eq_zero hu1 _⟩

/-- For `k`-regular `G` and `Q(G) *ᵥ u = θ • u` (`θ ≠ 2k`),
`Sum.elim u ((prismSignlessAlphaNeg |V| θ - (θ + 1)) • u)` is an eigenvector orthogonal to `1`. -/
theorem IsRegularOfDegree.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaNeg_of_ne
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {u : V → ℝ} {θ : ℝ} (hu : G.signlessLapMatrix ℝ *ᵥ u = θ • u) (hθ : θ ≠ 2 * (k : ℝ)) :
    G.complementaryPrism.signlessLapMatrix ℝ *ᵥ
        Sum.elim u ((prismSignlessAlphaNeg (Fintype.card V) θ - (θ + 1)) • u) =
      prismSignlessAlphaNeg (Fintype.card V) θ •
        Sum.elim u ((prismSignlessAlphaNeg (Fintype.card V) θ - (θ + 1)) • u) ∧
      Sum.elim u ((prismSignlessAlphaNeg (Fintype.card V) θ - (θ + 1)) • u) ⬝ᵥ (1 : V ⊕ V → ℝ) =
        0 := by
  have hu1 := signlessLapMatrix_dotProduct_ones_eq_zero_of_ne hreg hu hθ
  exact ⟨G.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaNeg hu1 hu,
    sumElim_dotProduct_ones_eq_zero hu1 _⟩

private lemma signlessLapMatrix_add_one_mulVec_one_of_regular {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (G.signlessLapMatrix ℝ + 1) *ᵥ (1 : V → ℝ) = (2 * (k : ℝ) + 1) • (1 : V → ℝ) := by
  rw [Matrix.add_mulVec, hreg.signlessLapMatrix_mulVec_one ℝ, Matrix.one_mulVec, add_smul, one_smul]

private lemma signlessLapMatrix_compl_add_one_mulVec_one_of_regular {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (Gᶜ.signlessLapMatrix ℝ + 1) *ᵥ (1 : V → ℝ) =
      (2 * (Fintype.card V : ℝ) - 2 * (k : ℝ) - 1) • (1 : V → ℝ) := by
  ext v
  have hv : (Gᶜ.degree v : ℝ) = (Fintype.card V : ℝ) - 1 - (k : ℝ) := by
    rw [G.cast_degree_compl_eq (R := ℝ) v, hreg v]
  simp only [Matrix.add_mulVec, Pi.add_apply, signlessLapMatrix_mulVec_apply, Pi.one_apply,
    mul_one, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, hv]; ring

/-- For `k`-regular `G`, `Sum.elim 1 ((prismSignlessBetaPos |V| k - 2k - 1) • 1)` is an eigenvector
of `G.complementaryPrism.signlessLapMatrix ℝ` for `prismSignlessBetaPos |V| k`. -/
theorem IsRegularOfDegree.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessBetaPos
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.complementaryPrism.signlessLapMatrix ℝ *ᵥ
        Sum.elim (1 : V → ℝ)
          ((prismSignlessBetaPos (Fintype.card V) k - 2 * (k : ℝ) - 1) • (1 : V → ℝ)) =
      prismSignlessBetaPos (Fintype.card V) k •
        Sum.elim (1 : V → ℝ)
          ((prismSignlessBetaPos (Fintype.card V) k - 2 * (k : ℝ) - 1) • (1 : V → ℝ)) := by
  rw [G.signlessLapMatrix_complementaryPrism (R := ℝ), ← one_smul ℝ (1 : Matrix V V ℝ),
    ← (blockRoot_signless_beta (Fintype.card V) k).1]
  simpa [sub_sub] using fromBlocks_smul_one_eigenvector (ζ := 1) (by norm_num)
    (signlessLapMatrix_add_one_mulVec_one_of_regular hreg)
    (signlessLapMatrix_compl_add_one_mulVec_one_of_regular hreg) (blockRoot_sub_mul_sub _ _).1

/-- For `k`-regular `G`, `Sum.elim 1 ((prismSignlessBetaNeg |V| k - 2k - 1) • 1)` is an eigenvector
of `G.complementaryPrism.signlessLapMatrix ℝ` for `prismSignlessBetaNeg |V| k`. -/
theorem IsRegularOfDegree.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessBetaNeg
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.complementaryPrism.signlessLapMatrix ℝ *ᵥ
        Sum.elim (1 : V → ℝ)
          ((prismSignlessBetaNeg (Fintype.card V) k - 2 * (k : ℝ) - 1) • (1 : V → ℝ)) =
      prismSignlessBetaNeg (Fintype.card V) k •
        Sum.elim (1 : V → ℝ)
          ((prismSignlessBetaNeg (Fintype.card V) k - 2 * (k : ℝ) - 1) • (1 : V → ℝ)) := by
  rw [G.signlessLapMatrix_complementaryPrism (R := ℝ), ← one_smul ℝ (1 : Matrix V V ℝ),
    ← (blockRoot_signless_beta (Fintype.card V) k).2]
  simpa [sub_sub] using fromBlocks_smul_one_eigenvector (ζ := 1) (by norm_num)
    (signlessLapMatrix_add_one_mulVec_one_of_regular hreg)
    (signlessLapMatrix_compl_add_one_mulVec_one_of_regular hreg) (blockRoot_sub_mul_sub _ _).2

/-- **Cardoso–Carvalho–de Freitas–Vinagre signless Laplacian spectrum of complementary prisms**: for
connected `k`-regular `G`, `(G.complementaryPrism.signlessLapMatrix ℝ).charpoly.roots` decomposes as
`{β_+^Q(|V|, k), β_-^Q(|V|, k)}` plus `{α_+^Q(|V|, θ), α_-^Q(|V|, θ)}` over
`θ ∈ (G.signlessLapMatrix ℝ).charpoly.roots.erase (2k)`. -/
theorem roots_charpoly_signlessLapMatrix_complementaryPrism {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) :
    (G.complementaryPrism.signlessLapMatrix ℝ).charpoly.roots =
      {prismSignlessBetaPos (Fintype.card V) k, prismSignlessBetaNeg (Fintype.card V) k} +
        (((G.signlessLapMatrix ℝ).charpoly.roots.erase (2 * (k : ℝ))).bind fun θ ↦
          {prismSignlessAlphaPos (Fintype.card V) θ,
            prismSignlessAlphaNeg (Fintype.card V) θ}) := by
  have _ : Nonempty V := hconn.nonempty
  rw [G.signlessLapMatrix_complementaryPrism (R := ℝ),
    show Matrix.fromBlocks (G.signlessLapMatrix ℝ + 1) 1 1 (Gᶜ.signlessLapMatrix ℝ + 1) =
      Matrix.fromBlocks (G.signlessLapMatrix ℝ + 1) ((1 : ℝ) • 1) ((1 : ℝ) • 1)
        (Gᶜ.signlessLapMatrix ℝ + 1) by simp]
  have h := (roots_and_mainSet_fromBlocks (G.isHermitian_signlessLapMatrix ℝ)
    ((G.isHermitian_signlessLapMatrix ℝ).add Matrix.isHermitian_one)
    ((Gᶜ.isHermitian_signlessLapMatrix ℝ).add Matrix.isHermitian_one) (ζ := 1) (by norm_num)
    (fun θ ↦ θ + 1) (fun θ ↦ (Fintype.card V : ℝ) - 1 - θ)
    (hreg.signlessLapMatrix_mulVec_one ℝ)
    (signlessLapMatrix_add_one_mulVec_one_of_regular hreg)
    (signlessLapMatrix_compl_add_one_mulVec_one_of_regular hreg)
    fun _ _ hu1 hu ↦ G.signless_blocks_mulVec hu1 hu).1
  simpa only [(blockRoot_signless_beta _ _).1, (blockRoot_signless_beta _ _).2,
    (blockRoot_signless_alpha _ _).1, (blockRoot_signless_alpha _ _).2] using h
end SignlessLaplacianSpectrum

/-! ### 4. Main Eigenvalues and the Petersen Graph Collision Witness -/

section MainEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A real number `μ` is a *signless Laplacian main eigenvalue* of `G` if `G.signlessLapMatrix ℝ`
admits a nonzero real eigenvector `x` for `μ` with `∑ v, x v ≠ 0`. -/
def IsSignlessMainEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) : Prop :=
  ∃ x : V → ℝ, x ≠ 0 ∧ G.signlessLapMatrix ℝ *ᵥ x = μ • x ∧ ∑ v : V, x v ≠ 0

theorem isSignlessMainEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    G.IsSignlessMainEigenvalue μ ↔
      ∃ x : V → ℝ, x ≠ 0 ∧ G.signlessLapMatrix ℝ *ᵥ x = μ • x ∧ ∑ v : V, x v ≠ 0 := by rfl

@[simp, grind =] theorem isSignlessMainEigenvalue_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) : G.IsSignlessMainEigenvalue μ ↔
      ∃ x : V → ℝ, G.signlessLapMatrix ℝ *ᵥ x = μ • x ∧ ∑ v : V, x v ≠ 0 :=
  ⟨fun ⟨x, _, hm, hs⟩ ↦ ⟨x, hm, hs⟩,
   fun ⟨x, hm, hs⟩ ↦ ⟨x, fun hx0 ↦ hs (by simp [hx0]), hm, hs⟩⟩

/-- The set of real signless Laplacian main eigenvalues of `G`. -/
def signlessMainEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℝ :=
  {μ | G.IsSignlessMainEigenvalue μ}

@[simp, grind =] theorem mem_signlessMainEigenvalues_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) : μ ∈ G.signlessMainEigenvalues ↔ G.IsSignlessMainEigenvalue μ := by rfl

private lemma one_add_blockRoot_sub_ne_zero_of_card_ne {n k : ℕ} (hne : n ≠ 2 * k + 1) {r : ℝ}
    (hr : (r - (k : ℝ)) * (r - ((n : ℝ) - 1 - (k : ℝ))) = 1) : 1 + 1 * (r - (k : ℝ)) ≠ 0 := by
  intro h0; rw [show r = (k : ℝ) - 1 by linarith] at hr
  exact hne (by exact_mod_cast (by linarith : (n : ℝ) = 2 * (k : ℝ) + 1))

private lemma one_add_signlessBlockRoot_sub_ne_zero_of_card_ne {n k : ℕ} (hne : n ≠ 2 * k + 1)
    {r : ℝ} (hr : (r - (2 * (k : ℝ) + 1)) * (r - (2 * (n : ℝ) - 2 * (k : ℝ) - 1)) = 1) :
    1 + 1 * (r - (2 * (k : ℝ) + 1)) ≠ 0 := by
  intro h0; rw [show r = 2 * (k : ℝ) by linarith] at hr
  exact hne (by exact_mod_cast (by linarith : (n : ℝ) = 2 * (k : ℝ) + 1))

/-- Main adjacency eigenvalues of `G.complementaryPrism` when `Fintype.card V ≠ 2 * k + 1`. -/
theorem mainEigenvalues_complementaryPrism_of_card_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hne : Fintype.card V ≠ 2 * k + 1) :
    G.complementaryPrism.mainEigenvalues =
      {prismAdjBetaPos (Fintype.card V) k, prismAdjBetaNeg (Fintype.card V) k} := by
  have _ : Nonempty V := hconn.nonempty
  have hmain := (roots_and_mainSet_fromBlocks
    G.isHermitian_adjMatrix_real G.isHermitian_adjMatrix_real Gᶜ.isHermitian_adjMatrix_real
    (ζ := 1) (by norm_num) (fun θ ↦ θ) (fun θ ↦ -1 - θ)
    (adjMatrix_mulVec_one_of_regular hreg) (adjMatrix_mulVec_one_of_regular hreg)
    (adjMatrix_compl_mulVec_one_of_regular hreg)
    fun u θ hu1 hu ↦ ⟨hu, G.adjMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hu⟩).2
    (one_add_blockRoot_sub_ne_zero_of_card_ne hne (blockRoot_sub_mul_sub _ _).1)
    (one_add_blockRoot_sub_ne_zero_of_card_ne hne (blockRoot_sub_mul_sub _ _).2)
  ext μ
  rw [mem_mainEigenvalues_iff, isMainEigenvalue_iff, G.adjMatrix_complementaryPrism (R := ℝ),
    ← one_smul ℝ (1 : Matrix V V ℝ)]
  simpa only [Set.mem_ofPred_eq, (blockRoot_adj_beta _ _).1, (blockRoot_adj_beta _ _).2] using
    Set.ext_iff.mp hmain μ

/-- **Cardoso–Carvalho–de Freitas–Vinagre adjacency main eigenvalues of complementary prisms**: if
`G` is connected and `k`-regular and `G.complementaryPrism` is non-regular, then
`G.complementaryPrism.mainEigenvalues = {prismAdjBetaPos |V| k, prismAdjBetaNeg |V| k}`. -/
theorem mainEigenvalues_complementaryPrism {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hnreg : ¬ ∃ r, G.complementaryPrism.IsRegularOfDegree r) :
    G.complementaryPrism.mainEigenvalues =
      {prismAdjBetaPos (Fintype.card V) k, prismAdjBetaNeg (Fintype.card V) k} := by
  have _ : Nonempty V := hconn.nonempty
  exact mainEigenvalues_complementaryPrism_of_card_ne hconn hreg fun hcard ↦
    hnreg ⟨k + 1, (G.complementaryPrism_isRegularOfDegree_iff).mpr ⟨k, hreg, rfl, hcard⟩⟩

/-- Signless Laplacian main eigenvalues of `G.complementaryPrism` when `|V| ≠ 2 * k + 1`. -/
theorem signlessMainEigenvalues_complementaryPrism_of_card_ne {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hne : Fintype.card V ≠ 2 * k + 1) :
    G.complementaryPrism.signlessMainEigenvalues =
      {prismSignlessBetaPos (Fintype.card V) k, prismSignlessBetaNeg (Fintype.card V) k} := by
  have _ : Nonempty V := hconn.nonempty
  have hmain := (roots_and_mainSet_fromBlocks (G.isHermitian_signlessLapMatrix ℝ)
    ((G.isHermitian_signlessLapMatrix ℝ).add Matrix.isHermitian_one)
    ((Gᶜ.isHermitian_signlessLapMatrix ℝ).add Matrix.isHermitian_one) (ζ := 1) (by norm_num)
    (fun θ ↦ θ + 1) (fun θ ↦ (Fintype.card V : ℝ) - 1 - θ)
    (hreg.signlessLapMatrix_mulVec_one ℝ)
    (signlessLapMatrix_add_one_mulVec_one_of_regular hreg)
    (signlessLapMatrix_compl_add_one_mulVec_one_of_regular hreg)
    fun _ _ hu1 hu ↦ G.signless_blocks_mulVec hu1 hu).2
    (one_add_signlessBlockRoot_sub_ne_zero_of_card_ne hne (blockRoot_sub_mul_sub _ _).1)
    (one_add_signlessBlockRoot_sub_ne_zero_of_card_ne hne (blockRoot_sub_mul_sub _ _).2)
  ext μ
  rw [mem_signlessMainEigenvalues_iff, isSignlessMainEigenvalue_iff,
    G.signlessLapMatrix_complementaryPrism (R := ℝ),
    show Matrix.fromBlocks (G.signlessLapMatrix ℝ + 1) 1 1 (Gᶜ.signlessLapMatrix ℝ + 1) =
      Matrix.fromBlocks (G.signlessLapMatrix ℝ + 1) ((1 : ℝ) • 1) ((1 : ℝ) • 1)
        (Gᶜ.signlessLapMatrix ℝ + 1) by simp]
  simpa only [Set.mem_ofPred_eq, (blockRoot_signless_beta _ _).1,
    (blockRoot_signless_beta _ _).2] using Set.ext_iff.mp hmain μ

/-- **Cardoso–Carvalho–de Freitas–Vinagre signless Laplacian main eigenvalues of complementary
prisms**: if `G` is connected and `k`-regular and `G.complementaryPrism` is non-regular, then
`G.complementaryPrism.signlessMainEigenvalues =`
`{prismSignlessBetaPos |V| k, prismSignlessBetaNeg |V| k}`. -/
theorem signlessMainEigenvalues_complementaryPrism {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hnreg : ¬ ∃ r, G.complementaryPrism.IsRegularOfDegree r) :
    G.complementaryPrism.signlessMainEigenvalues =
      {prismSignlessBetaPos (Fintype.card V) k, prismSignlessBetaNeg (Fintype.card V) k} := by
  have _ : Nonempty V := hconn.nonempty
  exact signlessMainEigenvalues_complementaryPrism_of_card_ne hconn hreg fun hcard ↦
    hnreg ⟨k + 1, (G.complementaryPrism_isRegularOfDegree_iff).mpr ⟨k, hreg, rfl, hcard⟩⟩

end MainEigenvalues

/-! #### Petersen Graph Collision Witness `(cycleGraph 5).complementaryPrism` -/

section PetersenWitness

/-- The `5`-cycle `cycleGraph 5` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph_five : (cycleGraph 5).IsRegularOfDegree 2 :=
  isRegularOfDegree_cycleGraph (by omega)

/-- The Petersen graph `(cycleGraph 5).complementaryPrism` on `10` vertices is `3`-regular. -/
theorem isRegularOfDegree_complementaryPrism_cycleGraph_five :
    (cycleGraph 5).complementaryPrism.IsRegularOfDegree 3 :=
  (complementaryPrism_isRegularOfDegree_iff (cycleGraph 5)).mpr
    ⟨2, isRegularOfDegree_cycleGraph_five, rfl, by simp⟩

private lemma cycleFive_cos_sq_identities :
    let c₁ : ℝ := Real.cos (2 * Real.pi * 1 / 5)
    let c₂ : ℝ := Real.cos (2 * Real.pi * 2 / 5)
    (2 * (2 * c₁) + 1) ^ 2 = 5 ∧ (2 * (2 * c₂) + 1) ^ 2 = 5 := by
  intro c₁ c₂
  have hdot := dotProduct_cycleCosVec (n := 5) (j := 0) (k := 1) (by omega) (by omega) (by omega)
  simp only [Nat.reduceEqDiff, ↓reduceIte, dotProduct, Fin.sum_univ_five, cycleCosVec_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5).val : ℝ) = 3 by norm_num,
    show ((4 : Fin 5).val : ℝ) = 4 by norm_num, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    mul_zero, zero_mul, zero_div, Real.cos_zero, one_mul, mul_one] at hdot
  have hc4 : Real.cos (2 * Real.pi * 4 / 5) = c₁ := by
    dsimp [c₁]
    rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi * 1 / 5 by ring, Real.cos_two_pi_sub]
  have hc3 : Real.cos (2 * Real.pi * 3 / 5) = c₂ := by
    dsimp [c₂]
    rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 2 * Real.pi * 2 / 5 by ring, Real.cos_two_pi_sub]
  have hc1 : Real.cos (2 * Real.pi / 5) = c₁ := by dsimp [c₁]; ring_nf
  have hsum : 1 + 2 * c₁ + 2 * c₂ = 0 := by linarith
  have hdbl : c₂ = 2 * c₁ ^ 2 - 1 := by
    dsimp [c₁, c₂]
    rw [show 2 * Real.pi * 2 / 5 = 2 * (2 * Real.pi * 1 / 5) by ring, Real.cos_two_mul]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact real adjacency spectrum `{3, 1⁵, (-2)⁴}` of `(cycleGraph 5).complementaryPrism`. -/
theorem adjSpectrum_complementaryPrism_cycleGraph_five :
    (cycleGraph 5).complementaryPrism.adjSpectrum =
      {3, 1, 1, 1, 1, 1, -2, -2, -2, -2} := by
  have heigB : ∀ k : Fin 5,
      (cycleGraph 5).adjMatrix ℝ *ᵥ ⇑(cycleFourierBasis 5 k) =
        (2 * Real.cos (2 * Real.pi * (cycleFourierFreq 5 k : ℝ) / 5)) •
          ⇑(cycleFourierBasis 5 k) := fun k ↦ by
    rw [cycleFourierBasis_apply]; split_ifs <;>
      · rw [WithLp.ofLp_smul, Matrix.mulVec_smul,
          adjMatrix_mulVec_cycleFourierVec (by omega : 3 ≤ 5) k, smul_comm]; norm_num
  have hC5 : (cycleGraph 5).adjSpectrum =
      Multiset.map (fun k : Fin 5 ↦ 2 * Real.cos (2 * Real.pi * (cycleFourierFreq 5 k : ℝ) / 5))
        (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ {4}) := by
    rw [adjSpectrum_eq_roots_charpoly]
    exact roots_charpoly_eq_map_of_orthonormalBasis (cycleGraph 5).isHermitian_adjMatrix_real
      (cycleFourierBasis 5) _ heigB
  set c₁ : ℝ := Real.cos (2 * Real.pi * 1 / 5)
  set c₂ : ℝ := Real.cos (2 * Real.pi * 2 / 5)
  obtain ⟨hsq₁, hsq₂⟩ := cycleFive_cos_sq_identities
  have hf : cycleFourierFreq 5 0 = 0 ∧ cycleFourierFreq 5 1 = 1 ∧ cycleFourierFreq 5 2 = 2 ∧
      cycleFourierFreq 5 3 = 2 ∧ cycleFourierFreq 5 4 = 1 := by decide
  rcases hf with ⟨hf0, hf1, hf2, hf3, hf4⟩
  simp only [Multiset.map_cons, Multiset.map_singleton, hf0, hf1, hf2, hf3, hf4, Nat.cast_zero,
    mul_zero, zero_div, Real.cos_zero, mul_one, Nat.cast_one, Nat.cast_ofNat] at hC5
  have hc1 : 2 * Real.cos (2 * Real.pi / 5) = 2 * c₁ := by dsimp [c₁]; ring_nf
  have hc2 : 2 * Real.cos (2 * Real.pi * 2 / 5) = 2 * c₂ := rfl
  rw [hc1, hc2] at hC5
  have hα : ∀ {x : ℝ}, (2 * x + 1) ^ 2 = 5 → prismAdjAlphaPos x = 1 ∧ prismAdjAlphaNeg x = -2 :=
    fun hx ↦ ⟨by rw [prismAdjAlphaPos_def, hx, show (5 : ℝ) + 4 = (3 : ℝ) ^ 2 by norm_num,
                    Real.sqrt_sq (by positivity)]; norm_num,
              by rw [prismAdjAlphaNeg_def, hx, show (5 : ℝ) + 4 = (3 : ℝ) ^ 2 by norm_num,
                    Real.sqrt_sq (by positivity)]; norm_num⟩
  have hβ : prismAdjBetaPos 5 2 = 3 ∧ prismAdjBetaNeg 5 2 = 1 := by
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact ⟨by rw [prismAdjBetaPos_def]; norm_num; rw [hs4]; norm_num,
      by rw [prismAdjBetaNeg_def]; norm_num; rw [hs4]; norm_num⟩
  rw [adjSpectrum_complementaryPrism (connected_cycleGraph_add_one (n := 4))
    isRegularOfDegree_cycleGraph_five, Fintype.card_fin, hC5, Nat.cast_ofNat,
    Multiset.erase_cons_head, hβ.1, hβ.2, Multiset.cons_bind, Multiset.cons_bind,
    Multiset.cons_bind, Multiset.singleton_bind, (hα hsq₁).1, (hα hsq₁).2, (hα hsq₂).1,
    (hα hsq₂).2]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

/-- Spectral collision witness on `(cycleGraph 5).complementaryPrism`: eigenvalue `1` has
multiplicity `5`. -/
theorem count_adjSpectrum_complementaryPrism_cycleGraph_five_one :
    Multiset.count (1 : ℝ) (cycleGraph 5).complementaryPrism.adjSpectrum = 5 := by
  rw [adjSpectrum_complementaryPrism_cycleGraph_five]; norm_num

/-- Sharpness witness for `mainEigenvalues_complementaryPrism`: on the `3`-regular Petersen graph
`(cycleGraph 5).complementaryPrism`, `mainEigenvalues = {3}`. -/
theorem mainEigenvalues_complementaryPrism_cycleGraph_five :
    (cycleGraph 5).complementaryPrism.mainEigenvalues = {3} := by
  ext μ; rw [mem_mainEigenvalues_iff, isMainEigenvalue_iff]
  refine ⟨fun ⟨x, hx, hsum⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · have hdot : (1 : Fin 5 ⊕ Fin 5 → ℝ) ⬝ᵥ
        ((cycleGraph 5).complementaryPrism.adjMatrix ℝ *ᵥ x) = 3 * ∑ v, x v := by
      rw [((cycleGraph 5).complementaryPrism.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
        adjMatrix_mulVec_one_of_regular isRegularOfDegree_complementaryPrism_cycleGraph_five,
        dotProduct_smul, smul_eq_mul, dotProduct_comm]; simp [dotProduct]
    rw [hx, dotProduct_smul, smul_eq_mul] at hdot
    simp only [dotProduct, Pi.one_apply, one_mul] at hdot
    exact Set.mem_singleton_iff.mpr (mul_right_cancel₀ hsum hdot)
  · rw [Set.mem_singleton_iff.mp hμ]
    exact ⟨1, adjMatrix_mulVec_one_of_regular isRegularOfDegree_complementaryPrism_cycleGraph_five,
      by simp⟩

end PetersenWitness

end SimpleGraph
