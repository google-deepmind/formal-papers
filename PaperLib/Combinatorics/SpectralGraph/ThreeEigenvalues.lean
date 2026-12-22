/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import PaperLib.Combinatorics.AssociationScheme.Defs
import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Graphs with Three Distinct Eigenvalues

Spectral theory of connected finite simple graphs with three distinct adjacency eigenvalues:

1. **Connected graphs with three eigenvalues (`SimpleGraph.HasThreeEigenvalues`)**: Perron
   simplicity, exact characteristic polynomial, multiplicity sum, trace identity, and isomorphism
   invariance.
2. **Rank-one Perron characterization**: `A ^ 2 - (θ₁ + θ₂) • A + (θ₁ * θ₂) • 1 = vecMulVec α α`,
   `(α x) ^ 2 = G.degree x + θ₁ * θ₂`, `0 ≤ θ₁`, `θ₂ ≤ -√2`, and the converse characterization.
3. **Van Dam's equitable degree-partition theorem**: graphs in `HasThreeEigenvalues` with at most
   three distinct degrees have an equitable degree partition whose quotient captures `θ₀`.
4. **Cheng–Gavrilyuk–Greaves–Koolen biregular restrictions**: integrality of `θ₀, θ₁, θ₂`,
   quotient spectrum `{θ₀, θ}`, `√(k₁ + θ₁ θ₂) * √(k₂ + θ₁ θ₂) = -θ * (θ' + 1)`, and the
   empty-part criterion `θ = θ₂`.
5. **Concrete `[Nontrivial]` witnesses**: `pathGraph 3` and `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.HasThreeEigenvalues`,
  `SimpleGraph.Connected.eigenvalueMultiplicity_adjSpectralRadius`,
  `SimpleGraph.HasThreeEigenvalues.adjSpectralRadius_eq`,
  `SimpleGraph.HasThreeEigenvalues.eigenvalueMultiplicity_θ₀`,
  `SimpleGraph.HasThreeEigenvalues.eigenvalueMultiplicity_θ₁_pos`,
  `SimpleGraph.HasThreeEigenvalues.eigenvalueMultiplicity_θ₂_pos`,
  `SimpleGraph.HasThreeEigenvalues.sum_eigenvalueMultiplicity`,
  `SimpleGraph.HasThreeEigenvalues.charpoly_eq`, `SimpleGraph.HasThreeEigenvalues.trace_eq`,
  `SimpleGraph.Iso.hasThreeEigenvalues_iff`.
- `SimpleGraph.HasThreeEigenvalues.exists_perron_rank_one`,
  `SimpleGraph.HasThreeEigenvalues.zero_le_θ₁`,
  `SimpleGraph.HasThreeEigenvalues.θ₂_le_neg_sqrt_two`,
  `SimpleGraph.hasThreeEigenvalues_of_rank_one`.
- `SimpleGraph.degreeSet`, `SimpleGraph.degreeSet_def`, `SimpleGraph.mem_degreeSet_iff`,
  `SimpleGraph.HasThreeEigenvalues.isEquitablePartition_degree`.
- `SimpleGraph.IsBiregular`, `SimpleGraph.isBiregular_def`, `SimpleGraph.isBiregular_iff`,
  `SimpleGraph.HasThreeEigenvalues.exists_biregular_quotient`,
  `SimpleGraph.HasThreeEigenvalues.biregular_quotient_spec`.
- `SimpleGraph.hasThreeEigenvalues_pathGraph_three`, `SimpleGraph.isBiregular_pathGraph_three`,
  `SimpleGraph.not_hasThreeEigenvalues_top_fin_three`,
  `SimpleGraph.not_isBiregular_top_fin_three`.

## References

* Gary Greaves, Jose Yip, *Graphs with three eigenvalues from group divisible designs*,
  arXiv:2610.21724 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Connected Graphs with Three Distinct Eigenvalues -/

section BasicThreeEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` belongs to the class of connected graphs with three distinct real
adjacency eigenvalues `θ₀ > θ₁ > θ₂`. -/
structure HasThreeEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] (θ₀ θ₁ θ₂ : ℝ) : Prop where
  connected : G.Connected
  lt_left : θ₂ < θ₁
  lt_right : θ₁ < θ₀
  mem_spectrum_imp : ∀ θ ∈ G.spectrumMultiset, θ = θ₀ ∨ θ = θ₁ ∨ θ = θ₂
  mem_θ₀ : θ₀ ∈ G.spectrumMultiset
  mem_θ₁ : θ₁ ∈ G.spectrumMultiset
  mem_θ₂ : θ₂ ∈ G.spectrumMultiset

/-- For any connected finite simple graph `G`, `G.adjSpectralRadius` is a simple eigenvalue. -/
theorem Connected.eigenvalueMultiplicity_adjSpectralRadius {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) : G.eigenvalueMultiplicity G.adjSpectralRadius = 1 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_pos, hv1, hv_eig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hspan : G.eigenspace G.adjSpectralRadius = Submodule.span ℝ {v} := by
    refine le_antisymm (fun w hw ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ((G.mem_eigenspace_iff _ _).mpr hv_eig))
    let s : Finset ℝ := Finset.univ.image fun x ↦ w x / v x
    obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp (s.min'_mem (Finset.univ_nonempty.image _))
    set c : ℝ := s.min' (Finset.univ_nonempty.image _)
    let u : V → ℝ := w - c • v
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ by
      simpa [u, sub_nonneg] using (le_div_iff₀ (hv_pos x)).mp
        (Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    have hu_eig : G.adjMatrix ℝ *ᵥ u = G.adjSpectralRadius • u := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, (G.mem_eigenspace_iff _ _).mp hw, hv_eig,
        smul_comm, smul_sub]
    have hu0 : u = 0 := by
      by_contra hne
      exact (hG.pos_of_adjMatrix_mulVec_eq_smul hu_nn hne hu_eig x₀).ne'
        (by simp [u, ← hx₀, div_mul_cancel₀ _ (hv_pos x₀).ne'])
    rw [sub_eq_zero.mp hu0]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v))
  rw [← G.finrank_eigenspace_eq_eigenvalueMultiplicity, hspan, finrank_span_singleton hv_ne]

omit [DecidableEq V] in
private lemma sum_adjMatrix_row {G : SimpleGraph V} [DecidableRel G.Adj] (x : V) :
    ∑ y : V, G.adjMatrix ℝ x y = (G.degree x : ℝ) := by
  rw [← G.card_neighborFinset_eq_degree,
    show (G.neighborFinset x).card = (Finset.univ.filter fun y ↦ G.Adj x y).card from
      congrArg Finset.card (by ext y; simp), ← Finset.sum_boole]
  simp [adjMatrix_apply]

private lemma adjMatrix_sq_apply_self {G : SimpleGraph V} [DecidableRel G.Adj] (x : V) :
    ((G.adjMatrix ℝ) ^ 2) x x = (G.degree x : ℝ) := by
  rw [sq, Matrix.mul_apply, ← sum_adjMatrix_row]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : G.Adj x y <;> simp [adjMatrix_apply, hxy, adj_comm]

private lemma le_adjSpectralRadius_of_mem_spectrumMultiset {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : ℝ} (hθ : θ ∈ G.spectrumMultiset) : θ ≤ G.adjSpectralRadius := by
  obtain ⟨v, hv_ne, hv_mem⟩ := (G.mem_spectrumMultiset_iff_exists_eigenvector θ).mp hθ
  exact (le_abs_self θ).trans (by
    simpa [adjSpectralRadius_def] using Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne
      ((G.mem_eigenspace_iff θ v).mp hv_mem))

variable {G : SimpleGraph V} [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ}

/-- The principal eigenvalue `θ₀` of a graph in `HasThreeEigenvalues` equals `G.adjSpectralRadius`.
-/
theorem HasThreeEigenvalues.adjSpectralRadius_eq (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    G.adjSpectralRadius = θ₀ := by
  have : Nonempty V := h.connected.nonempty
  obtain ⟨v, _, hv1, hv_eig⟩ := h.connected.exists_pos_unit_eigenvector_adjSpectralRadius
  have hρ : G.adjSpectralRadius ∈ G.spectrumMultiset :=
    (G.mem_spectrumMultiset_iff_exists_eigenvector _).mpr
      ⟨v, fun h0 ↦ by simp [h0] at hv1, (G.mem_eigenspace_iff _ _).mpr hv_eig⟩
  have hle : θ₀ ≤ G.adjSpectralRadius := le_adjSpectralRadius_of_mem_spectrumMultiset h.mem_θ₀
  rcases h.mem_spectrum_imp _ hρ with h0 | h1 | h2 <;> [exact h0; linarith [h.lt_right];
    linarith [h.lt_left, h.lt_right]]

/-- The principal eigenvalue `θ₀` has algebraic multiplicity `1`. -/
theorem HasThreeEigenvalues.eigenvalueMultiplicity_θ₀ (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    G.eigenvalueMultiplicity θ₀ = 1 :=
  h.adjSpectralRadius_eq ▸ h.connected.eigenvalueMultiplicity_adjSpectralRadius

/-- The middle eigenvalue `θ₁` has positive multiplicity. -/
theorem HasThreeEigenvalues.eigenvalueMultiplicity_θ₁_pos (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    0 < G.eigenvalueMultiplicity θ₁ :=
  (G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity θ₁).mp h.mem_θ₁

/-- The smallest eigenvalue `θ₂` has positive multiplicity. -/
theorem HasThreeEigenvalues.eigenvalueMultiplicity_θ₂_pos (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    0 < G.eigenvalueMultiplicity θ₂ :=
  (G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity θ₂).mp h.mem_θ₂

private lemma HasThreeEigenvalues.roots_toFinset (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    ((G.adjMatrix ℝ).charpoly).roots.toFinset = {θ₀, θ₁, θ₂} := by
  rw [← G.spectrumMultiset_def]; ext θ
  simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨h.mem_spectrum_imp θ, fun hθ ↦ by
    rcases hθ with rfl | rfl | rfl <;> [exact h.mem_θ₀; exact h.mem_θ₁; exact h.mem_θ₂]⟩

private lemma HasThreeEigenvalues.spectrumMultiset_eq (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    G.spectrumMultiset =
      Multiset.replicate 1 θ₀ + Multiset.replicate (G.eigenvalueMultiplicity θ₁) θ₁ +
        Multiset.replicate (G.eigenvalueMultiplicity θ₂) θ₂ := by
  have h01 : θ₀ ≠ θ₁ := h.lt_right.ne'
  have h02 : θ₀ ≠ θ₂ := (h.lt_left.trans h.lt_right).ne'
  have h12 : θ₁ ≠ θ₂ := h.lt_left.ne'
  ext θ; simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h0 : θ = θ₀
  · subst h0; simp [h.eigenvalueMultiplicity_θ₀, h01.symm, h02.symm]
  · by_cases h1 : θ = θ₁
    · subst h1; simp [h01, h12.symm]
    · by_cases h2 : θ = θ₂
      · subst h2; simp [h02, h12]
      · have hnot : θ ∉ G.spectrumMultiset := fun hm ↦ by
          rcases h.mem_spectrum_imp θ hm with rfl | rfl | rfl <;> contradiction
        simp [Multiset.count_eq_zero.mpr hnot, Ne.symm h0, Ne.symm h1, Ne.symm h2]

/-- The multiplicities of `θ₀, θ₁, θ₂` sum to `Fintype.card V`. -/
theorem HasThreeEigenvalues.sum_eigenvalueMultiplicity (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    1 + G.eigenvalueMultiplicity θ₁ + G.eigenvalueMultiplicity θ₂ = Fintype.card V := by
  have hcard := congrArg Multiset.card h.spectrumMultiset_eq
  rw [G.card_spectrumMultiset] at hcard
  simp only [Multiset.card_add, Multiset.card_replicate] at hcard; omega

/-- Exact factorization of the real adjacency characteristic polynomial of a graph in
`HasThreeEigenvalues`. -/
theorem HasThreeEigenvalues.charpoly_eq (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    (G.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C θ₀) *
        (Polynomial.X - Polynomial.C θ₁) ^ G.eigenvalueMultiplicity θ₁ *
        (Polynomial.X - Polynomial.C θ₂) ^ G.eigenvalueMultiplicity θ₂ := by
  have hprod : (G.adjMatrix ℝ).charpoly =
      (G.spectrumMultiset.map fun θ ↦ Polynomial.X - Polynomial.C θ).prod := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map,
      G.charpoly_adjMatrix_real_eq_prod]; rfl
  rw [hprod, h.spectrumMultiset_eq]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    pow_one]

/-- The trace identity `θ₀ + m₁ θ₁ + m₂ θ₂ = 0` for a graph in `HasThreeEigenvalues`. -/
theorem HasThreeEigenvalues.trace_eq (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    θ₀ + (G.eigenvalueMultiplicity θ₁ : ℝ) * θ₁ + (G.eigenvalueMultiplicity θ₂ : ℝ) * θ₂ = 0 := by
  have hsum0 : G.spectrumMultiset.sum = 0 := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues]; exact G.sum_adjEigenvalues_eq_zero
  rw [h.spectrumMultiset_eq] at hsum0
  simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_one, one_mul] at hsum0
  linarith

private lemma hasThreeEigenvalues_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H)
    (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) : H.HasThreeEigenvalues θ₀ θ₁ θ₂ := by
  have : Nonempty W := h.connected.nonempty.map e
  refine ⟨⟨fun x y ↦ let ⟨w⟩ := h.connected (e.symm x) (e.symm y); ⟨by simpa using w.map e.toHom⟩⟩,
    h.lt_left, h.lt_right, by simpa [← e.spectrumMultiset_eq] using h.mem_spectrum_imp,
    e.spectrumMultiset_eq ▸ h.mem_θ₀, e.spectrumMultiset_eq ▸ h.mem_θ₁,
    e.spectrumMultiset_eq ▸ h.mem_θ₂⟩

/-- Graph-isomorphism invariance of `SimpleGraph.HasThreeEigenvalues`. -/
theorem Iso.hasThreeEigenvalues_iff {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) :
    G.HasThreeEigenvalues θ₀ θ₁ θ₂ ↔ H.HasThreeEigenvalues θ₀ θ₁ θ₂ :=
  ⟨hasThreeEigenvalues_of_iso e, hasThreeEigenvalues_of_iso e.symm⟩

end BasicThreeEigenvalues

/-! ### 2. Rank-One Perron Characterization and Eigenvalue Bounds -/

section RankOneCharacterization

private lemma exists_nonadj_of_ne_top {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h; push Not at h
  exact hG (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)

private lemma exists_induced_path_three_of_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {n : ℕ} {a b : V} (p : G.Walk a b), p.length = n → a ≠ b → ¬ G.Adj a b →
      ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b p hlen hab hnab
    cases p with
    | nil => exact absurd rfl hab
    | cons h1 q =>
      rename_i v; cases q with
      | nil => exact absurd h1 hnab
      | cons h2 r =>
        rename_i c
        by_cases hac : a = c
        · subst hac; exact ih r.length (by simp [← hlen]) r rfl hab hnab
        · by_cases hadj : G.Adj a c
          · exact ih (r.length + 1) (by simp [← hlen]) (.cons hadj r) rfl hab hnab
          · exact ⟨a, v, c, h1.ne, h2.ne, hac, h1, h2, hadj⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma not_hasThreeEigenvalues_top {θ₀ θ₁ θ₂ : ℝ} [DecidableRel (⊤ : SimpleGraph V).Adj] :
    ¬ (⊤ : SimpleGraph V).HasThreeEigenvalues θ₀ θ₁ θ₂ := by
  intro h
  have hne : ∀ θ ∈ (⊤ : SimpleGraph V).spectrumMultiset,
      θ = (Fintype.card V : ℝ) - 1 ∨ θ = -1 := by
    intro θ hθ
    obtain ⟨v, hv_ne, hv_mem⟩ :=
      ((⊤ : SimpleGraph V).mem_spectrumMultiset_iff_exists_eigenvector θ).mp hθ
    have htopA : (⊤ : SimpleGraph V).adjMatrix ℝ = AssociationScheme.allOnes V ℝ - 1 := by
      ext x y; by_cases hxy : x = y <;> simp [adjMatrix_apply, hxy, AssociationScheme.allOnes_apply]
    have hrow : ∀ x : V, (∑ y : V, v y) - v x = θ * v x := fun x ↦ by
      have hx := congrFun (((⊤ : SimpleGraph V).mem_eigenspace_iff θ v).mp hv_mem) x
      rw [htopA, Matrix.sub_mulVec, Matrix.one_mulVec] at hx
      simpa [Matrix.mulVec, dotProduct, AssociationScheme.allOnes_apply] using hx
    by_cases hsum : ∑ y : V, v y = 0
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne
      exact Or.inr (mul_right_cancel₀ hx (by linarith [hrow x]))
    · have htot := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hrow x
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum] at htot
      exact Or.inl (mul_right_cancel₀ hsum (by linarith))
  rcases hne θ₀ h.mem_θ₀ with h0 | h0 <;> rcases hne θ₁ h.mem_θ₁ with h1 | h1 <;>
    rcases hne θ₂ h.mem_θ₂ with h2 | h2 <;> linarith [h.lt_left, h.lt_right]

private lemma HasThreeEigenvalues.ne_top {G : SimpleGraph V} [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ}
    (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) : G ≠ ⊤ := by
  intro htop; subst htop; exact not_hasThreeEigenvalues_top h

private lemma aeval_quad_factor {G : SimpleGraph V} [DecidableRel G.Adj] (θ₁ θ₂ : ℝ) :
    Polynomial.aeval (G.adjMatrix ℝ)
      ((Polynomial.X - Polynomial.C θ₁) * (Polynomial.X - Polynomial.C θ₂)) =
      (G.adjMatrix ℝ) ^ 2 - (θ₁ + θ₂) • G.adjMatrix ℝ + (θ₁ * θ₂) • 1 := by
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, smul_smul, ← sq, Polynomial.aeval_X_pow]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma HasThreeEigenvalues.dotProduct_adjMatrix_mulVec_decomp {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ} (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) (z : V → ℝ) :
    z ⬝ᵥ z = (G.spectralProj θ₀ *ᵥ z) ⬝ᵥ (G.spectralProj θ₀ *ᵥ z) +
        (G.spectralProj θ₁ *ᵥ z) ⬝ᵥ (G.spectralProj θ₁ *ᵥ z) +
        (G.spectralProj θ₂ *ᵥ z) ⬝ᵥ (G.spectralProj θ₂ *ᵥ z) ∧
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) =
        θ₀ * ((G.spectralProj θ₀ *ᵥ z) ⬝ᵥ (G.spectralProj θ₀ *ᵥ z)) +
        θ₁ * ((G.spectralProj θ₁ *ᵥ z) ⬝ᵥ (G.spectralProj θ₁ *ᵥ z)) +
        θ₂ * ((G.spectralProj θ₂ *ᵥ z) ⬝ᵥ (G.spectralProj θ₂ *ᵥ z)) := by
  have h01 : θ₀ ≠ θ₁ := h.lt_right.ne'
  have h02 : θ₀ ≠ θ₂ := (h.lt_left.trans h.lt_right).ne'
  have h12 : θ₁ ≠ θ₂ := h.lt_left.ne'
  have hsum1 := G.sum_spectralProj_eq_one
  have hsumA := G.sum_smul_spectralProj_eq_adjMatrix
  rw [h.roots_toFinset, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton] at hsum1 hsumA
  have hdot : ∀ μ : ℝ, z ⬝ᵥ (G.spectralProj μ *ᵥ z) =
      (G.spectralProj μ *ᵥ z) ⬝ᵥ (G.spectralProj μ *ᵥ z) := fun μ ↦ by
    conv_lhs =>
      rw [← G.spectralProj_mul_self μ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← G.spectralProj_transpose μ, Matrix.vecMul_transpose, G.spectralProj_transpose μ]
  exact ⟨by simpa only [add_assoc, Matrix.one_mulVec, Matrix.add_mulVec, dotProduct_add, hdot]
      using congrArg (fun M ↦ z ⬝ᵥ (M *ᵥ z)) hsum1.symm,
    by simpa only [add_assoc, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hdot] using congrArg (fun M ↦ z ⬝ᵥ (M *ᵥ z)) hsumA.symm⟩

private lemma spectralProj_mulVec_zero_of_dot {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : ℝ} {v w : V → ℝ} (hmult : G.eigenvalueMultiplicity θ = 1)
    (hv : v ≠ 0) (heig : G.adjMatrix ℝ *ᵥ v = θ • v) (hdot : v ⬝ᵥ w = 0) :
    G.spectralProj θ *ᵥ w = 0 := by
  have hcnt : ((G.adjMatrix ℝ).charpoly).roots.count θ = 1 := by
    rwa [← G.spectrumMultiset_def, ← G.eigenvalueMultiplicity_def]
  ext x; rw [Matrix.mulVec, dotProduct]
  simp_rw [G.spectralProj_apply_of_count_roots_eq_one hcnt hv heig x, div_eq_mul_inv]
  have hrew : ∑ y : V, v x * v y * (v ⬝ᵥ v)⁻¹ * w y = (v x * (v ⬝ᵥ v)⁻¹) * (v ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hrew, hdot, mul_zero]; rfl

/-- **Rank-one Perron characterization**: if `G` has three distinct eigenvalues `θ₀ > θ₁ > θ₂`,
then there exists a strictly positive `θ₀`-eigenvector `α` satisfying
`A ^ 2 - (θ₁ + θ₂) • A + (θ₁ * θ₂) • 1 = Matrix.vecMulVec α α` and
`(α x) ^ 2 = G.degree x + θ₁ * θ₂` for every vertex `x`, together with `0 ≤ θ₁` and
`θ₂ ≤ -Real.sqrt 2`. -/
theorem HasThreeEigenvalues.exists_perron_rank_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ₀ θ₁ θ₂ : ℝ} (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    (∃ α : V → ℝ, (∀ x, 0 < α x) ∧ G.adjMatrix ℝ *ᵥ α = θ₀ • α ∧
      (G.adjMatrix ℝ) ^ 2 - (θ₁ + θ₂) • G.adjMatrix ℝ + (θ₁ * θ₂) • 1 = Matrix.vecMulVec α α ∧
      (∀ x, (α x) ^ 2 = (G.degree x : ℝ) + θ₁ * θ₂)) ∧
    0 ≤ θ₁ ∧ θ₂ ≤ -Real.sqrt 2 := by
  have h01 : θ₀ ≠ θ₁ := h.lt_right.ne'
  have h02 : θ₀ ≠ θ₂ := (h.lt_left.trans h.lt_right).ne'
  have h12 : θ₁ ≠ θ₂ := h.lt_left.ne'
  obtain ⟨u, hu_pos, hu1, hu_eig⟩ := h.connected.exists_pos_unit_eigenvector_adjSpectralRadius
  rw [h.adjSpectralRadius_eq] at hu_eig
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  have hprod_pos : 0 < (θ₀ - θ₁) * (θ₀ - θ₂) :=
    mul_pos (sub_pos.mpr h.lt_right) (sub_pos.mpr (h.lt_left.trans h.lt_right))
  let α : V → ℝ := Real.sqrt ((θ₀ - θ₁) * (θ₀ - θ₂)) • u
  have hα_pos : ∀ x, 0 < α x := fun x ↦ mul_pos (Real.sqrt_pos.mpr hprod_pos) (hu_pos x)
  have hα_ne : α ≠ 0 := let ⟨x₀⟩ := h.connected.nonempty; fun h0 ↦ (hα_pos x₀).ne' (congrFun h0 x₀)
  have hα_eig : G.adjMatrix ℝ *ᵥ α = θ₀ • α := by rw [Matrix.mulVec_smul, hu_eig, smul_comm]
  have hcnt0 : ((G.adjMatrix ℝ).charpoly).roots.count θ₀ = 1 := by
    simpa [eigenvalueMultiplicity_def, spectrumMultiset_def] using h.eigenvalueMultiplicity_θ₀
  have hrank : (G.adjMatrix ℝ) ^ 2 - (θ₁ + θ₂) • G.adjMatrix ℝ + (θ₁ * θ₂) • 1 =
      Matrix.vecMulVec α α := by
    rw [← aeval_quad_factor θ₁ θ₂, G.aeval_eq_sum_eval_smul_spectralProj, h.roots_toFinset,
      Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul, mul_zero, zero_smul, add_zero]
    ext x y
    rw [Matrix.smul_apply, smul_eq_mul,
      G.spectralProj_apply_of_count_roots_eq_one hcnt0 hu_ne hu_eig, hu1, div_one,
      Matrix.vecMulVec_apply]
    simp only [α, Pi.smul_apply, smul_eq_mul]
    have hsq := Real.mul_self_sqrt hprod_pos.le
    linear_combination (u x * u y) * hsq.symm
  have hdeg : ∀ x, (α x) ^ 2 = (G.degree x : ℝ) + θ₁ * θ₂ := fun x ↦ by
    have hxx := congrArg (fun M : Matrix V V ℝ ↦ M x x) hrank
    have hdiag0 : G.adjMatrix ℝ x x = 0 := by simp [adjMatrix_apply]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      adjMatrix_sq_apply_self, hdiag0, mul_zero, sub_zero, Matrix.one_apply_eq, mul_one,
      Matrix.vecMulVec_apply, ← sq] at hxx
    exact hxx.symm
  have hdot_nn : ∀ v : V → ℝ, 0 ≤ v ⬝ᵥ v := fun v ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hθ₁ : 0 ≤ θ₁ := by
    obtain ⟨a, b, hab, hnab⟩ := exists_nonadj_of_ne_top h.ne_top
    let y : V → ℝ := α b • Pi.single a 1 - α a • Pi.single b 1
    have hy_pos : 0 < y ⬝ᵥ y := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y)).mpr
        (fun h0 ↦ (hα_pos b).ne' (by simpa [y, hab.symm] using congrFun h0 a))
    have hE0y : G.spectralProj θ₀ *ᵥ y = 0 :=
      spectralProj_mulVec_zero_of_dot h.eigenvalueMultiplicity_θ₀ hα_ne hα_eig
        (by simp [y, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_comm])
    have ⟨hy_norm, hy_quad⟩ := h.dotProduct_adjMatrix_mulVec_decomp y
    simp only [hE0y, dotProduct_zero, zero_add, mul_zero] at hy_norm hy_quad
    have hquad0 : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 0 := by
      have hba : ¬ G.Adj b a := fun h' ↦ hnab h'.symm
      simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one,
        sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        single_dotProduct, Matrix.col_apply, adjMatrix_apply, hnab, hba,
        SimpleGraph.irrefl, ↓reduceIte, mul_zero, sub_self]
    exact nonneg_of_mul_nonneg_left
      (by rw [← hquad0, hy_quad, hy_norm]; nlinarith [h.lt_left, hdot_nn (G.spectralProj θ₂ *ᵥ y)])
      hy_pos
  have hθ₂ : θ₂ ≤ -Real.sqrt 2 := by
    obtain ⟨u₀, v₀, huv₀, hnuv₀⟩ := exists_nonadj_of_ne_top h.ne_top
    obtain ⟨p⟩ := h.connected u₀ v₀
    obtain ⟨a, b, d, hab, hbd, had, h1, h2, hnad⟩ :=
      exists_induced_path_three_of_walk p rfl huv₀ hnuv₀
    let z : V → ℝ := Pi.single a 1 - Real.sqrt 2 • Pi.single b 1 + Pi.single d 1
    have hz_norm : z ⬝ᵥ z = 4 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      simp only [z, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct,
        one_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hbd,
        Pi.single_eq_of_ne hbd.symm, Pi.single_eq_of_ne had, Pi.single_eq_of_ne had.symm]; linarith
    have hz_quad : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = -4 * Real.sqrt 2 := by
      have hda : ¬ G.Adj d a := fun h' ↦ hnad h'.symm
      simp only [z, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct,
        one_mul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.col_apply, adjMatrix_apply, h1, h1.symm,
        h2, h2.symm, hnad, hda, SimpleGraph.irrefl, ↓reduceIte]; ring
    have ⟨hz1, hz2⟩ := h.dotProduct_adjMatrix_mulVec_decomp z
    have hge : θ₂ * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) := by
      rw [hz1, hz2]
      nlinarith [h.lt_left, h.lt_right, hdot_nn (G.spectralProj θ₀ *ᵥ z),
        hdot_nn (G.spectralProj θ₁ *ᵥ z)]
    rw [hz_norm, hz_quad] at hge; linarith
  exact ⟨⟨α, hα_pos, hα_eig, hrank, hdeg⟩, hθ₁, hθ₂⟩

/-- Every graph with three distinct eigenvalues `θ₀ > θ₁ > θ₂` satisfies `0 ≤ θ₁`. -/
theorem HasThreeEigenvalues.zero_le_θ₁ {G : SimpleGraph V} [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ}
    (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) : 0 ≤ θ₁ := h.exists_perron_rank_one.2.1

/-- Every graph with three distinct eigenvalues `θ₀ > θ₁ > θ₂` satisfies `θ₂ ≤ -Real.sqrt 2`. -/
theorem HasThreeEigenvalues.θ₂_le_neg_sqrt_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ₀ θ₁ θ₂ : ℝ} (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) : θ₂ ≤ -Real.sqrt 2 :=
  h.exists_perron_rank_one.2.2

/-- **Converse rank-one characterization**: if `G` is connected and not complete, `θ₂ < θ₁`, and
there is a strictly positive vector `α : V → ℝ` such that
`(G.adjMatrix ℝ) ^ 2 - (θ₁ + θ₂) • G.adjMatrix ℝ + (θ₁ * θ₂) • 1 = Matrix.vecMulVec α α`,
then `G` has three distinct eigenvalues `θ₀ > θ₁ > θ₂` with `G.adjMatrix ℝ *ᵥ α = θ₀ • α` and
`(θ₀ - θ₁) * (θ₀ - θ₂) = α ⬝ᵥ α`. -/
theorem hasThreeEigenvalues_of_rank_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hntop : G ≠ ⊤) {θ₁ θ₂ : ℝ} (hlt : θ₂ < θ₁) {α : V → ℝ}
    (hpos : ∀ x, 0 < α x)
    (heq : (G.adjMatrix ℝ) ^ 2 - (θ₁ + θ₂) • G.adjMatrix ℝ + (θ₁ * θ₂) • 1 =
      Matrix.vecMulVec α α) :
    ∃ θ₀ : ℝ, G.HasThreeEigenvalues θ₀ θ₁ θ₂ ∧
      G.adjMatrix ℝ *ᵥ α = θ₀ • α ∧ (θ₀ - θ₁) * (θ₀ - θ₂) = α ⬝ᵥ α := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨x₀⟩ := hconn.nonempty
  have hα_ne : α ≠ 0 := fun h0 ↦ (hpos x₀).ne' (congrFun h0 x₀)
  have hα_dot_pos : 0 < α ⬝ᵥ α := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := α)).mpr hα_ne
  have hvecMul : ∀ v : V → ℝ, Matrix.vecMulVec α α *ᵥ v = (α ⬝ᵥ v) • α := fun v ↦ by
    ext x; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  set θ₀ : ℝ := (α ⬝ᵥ (G.adjMatrix ℝ *ᵥ α)) / (α ⬝ᵥ α)
  have hα_eig : G.adjMatrix ℝ *ᵥ α = θ₀ • α := by
    have hcomm : G.adjMatrix ℝ * Matrix.vecMulVec α α = Matrix.vecMulVec α α * G.adjMatrix ℝ := by
      rw [← heq]; simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, sq, Matrix.mul_assoc]
    have h1 := congrArg (fun M ↦ (α ⬝ᵥ α)⁻¹ • (M *ᵥ α)) hcomm
    simp only [← Matrix.mulVec_mulVec, hvecMul, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hα_dot_pos.ne', one_smul] at h1
    simpa [θ₀, div_eq_inv_mul] using h1
  have hρ : θ₀ = G.adjSpectralRadius :=
    hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul (fun x ↦ (hpos x).le) hα_ne hα_eig
  have hquad_α : (θ₀ - θ₁) * (θ₀ - θ₂) = α ⬝ᵥ α := by
    have hx := congrFun (congrArg (fun M ↦ M *ᵥ α) heq) x₀
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, sq, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hα_eig, Matrix.mulVec_smul, hα_eig, hvecMul] at hx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
    exact mul_right_cancel₀ (hpos x₀).ne' (by linarith)
  have hmem_θ₀ : θ₀ ∈ G.spectrumMultiset :=
    (G.mem_spectrumMultiset_iff_exists_eigenvector θ₀).mpr
      ⟨α, hα_ne, (G.mem_eigenspace_iff θ₀ α).mpr hα_eig⟩
  have hmem_imp : ∀ θ ∈ G.spectrumMultiset, θ = θ₀ ∨ θ = θ₁ ∨ θ = θ₂ := fun θ hθ ↦ by
    by_cases h0 : θ = θ₀
    · exact Or.inl h0
    · right
      obtain ⟨v, hv_ne, hv_mem⟩ := (G.mem_spectrumMultiset_iff_exists_eigenvector θ).mp hθ
      have hv_eig := (G.mem_eigenspace_iff θ v).mp hv_mem
      have horth : α ⬝ᵥ v = 0 := by
        have h1 : θ₀ * (α ⬝ᵥ v) = (G.adjMatrix ℝ *ᵥ α) ⬝ᵥ v := by
          rw [hα_eig, smul_dotProduct, smul_eq_mul]
        have h2 : (G.adjMatrix ℝ *ᵥ α) ⬝ᵥ v = θ * (α ⬝ᵥ v) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← transpose_adjMatrix,
            Matrix.vecMul_transpose, hv_eig, smul_dotProduct, smul_eq_mul, dotProduct_comm]
        exact (mul_eq_zero.mp (by linarith : (θ₀ - θ) * (α ⬝ᵥ v) = 0)).resolve_left
          (sub_ne_zero.mpr (Ne.symm h0))
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hv_ne
      have hy0 := congrFun (congrArg (fun M ↦ M *ᵥ v) heq) y
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, sq, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, Matrix.mulVec_smul, hv_eig, hvecMul,
        horth, zero_smul] at hy0
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy0
      rcases mul_eq_zero.mp (mul_right_cancel₀ hy
          (by linarith : ((θ - θ₁) * (θ - θ₂)) * v y = 0 * v y)) with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
  have hboth : ∀ μ ∈ ({θ₁, θ₂} : Finset ℝ), μ ∈ G.spectrumMultiset := fun μ hμ ↦ by
    by_contra hnot
    let ν : ℝ := if μ = θ₁ then θ₂ else θ₁
    have hsub : ((G.adjMatrix ℝ).charpoly).roots.toFinset ⊆ {θ₀, ν} := fun θ hθ ↦ by
      rw [← G.spectrumMultiset_def, Multiset.mem_toFinset] at hθ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hμ ⊢
      rcases hmem_imp θ hθ with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hμ with rfl | rfl
        · exact absurd hθ hnot
        · exact Or.inr (by simp [ν, hlt.ne])
      · rcases hμ with rfl | rfl
        · exact Or.inr (by simp [ν])
        · exact absurd hθ hnot
    have hlin : G.adjMatrix ℝ - ν • 1 = (θ₀ - ν) • G.spectralProj θ₀ := by
      have haev := G.aeval_eq_sum_eval_smul_spectralProj (Polynomial.X - Polynomial.C ν)
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at haev
      rw [haev, Finset.sum_subset hsub fun θ _ hn ↦ by
        rw [G.spectralProj_eq_zero_of_notMem hn, smul_zero]]
      by_cases h0ν : θ₀ = ν
      · rw [h0ν]; simp
      · rw [Finset.sum_insert (by simp [h0ν]), Finset.sum_singleton]; simp
    have hmult0 : ((G.adjMatrix ℝ).charpoly).roots.count θ₀ = 1 := by
      simpa [eigenvalueMultiplicity_def, spectrumMultiset_def, ← hρ] using
        hconn.eigenvalueMultiplicity_adjSpectralRadius
    have hne0ν : θ₀ - ν ≠ 0 := fun h0 ↦ by
      have h0' : θ₀ = ν := sub_eq_zero.mp h0
      have : (θ₀ - θ₁) * (θ₀ - θ₂) = 0 := by
        by_cases hμ1 : μ = θ₁ <;> simp [ν, hμ1] at h0' <;> simp [h0']
      linarith
    obtain ⟨u, v, huv, hnuv⟩ := exists_nonadj_of_ne_top hntop
    have hent := congrArg (fun M : Matrix V V ℝ ↦ M u v) hlin
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, adjMatrix_apply, hnuv,
      ↓reduceIte, Matrix.one_apply_ne huv, mul_zero, sub_zero] at hent
    rw [G.spectralProj_apply_of_count_roots_eq_one hmult0 hα_ne hα_eig] at hent
    exact mul_ne_zero hne0ν (div_ne_zero (mul_ne_zero (hpos u).ne' (hpos v).ne') hα_dot_pos.ne')
      hent.symm
  have hmem_θ₁ : θ₁ ∈ G.spectrumMultiset := hboth θ₁ (by simp)
  have hlt_right : θ₁ < θ₀ :=
    lt_of_le_of_ne (hρ ▸ le_adjSpectralRadius_of_mem_spectrumMultiset hmem_θ₁) fun heq1 ↦ by
      rw [← heq1, sub_self, zero_mul] at hquad_α; linarith
  exact ⟨θ₀, ⟨hconn, hlt, hlt_right, hmem_imp, hmem_θ₀, hmem_θ₁, hboth θ₂ (by simp)⟩,
    hα_eig, hquad_α⟩

end RankOneCharacterization

/-! ### 3. Van Dam's Equitable Degree-Partition Theorem -/

section EquitableDegreePartition

variable {V : Type*} [Fintype V]

/-- The finite set of vertex degrees occurring in a finite simple graph `G`. -/
def degreeSet (G : SimpleGraph V) [DecidableRel G.Adj] : Finset ℕ :=
  Finset.univ.image fun x ↦ G.degree x

/-- Definitional unfolding of `SimpleGraph.degreeSet`. -/
theorem degreeSet_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreeSet = Finset.univ.image fun x ↦ G.degree x := rfl

/-- Membership characterization for `SimpleGraph.degreeSet`. -/
@[simp, grind =]
theorem mem_degreeSet_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    d ∈ G.degreeSet ↔ ∃ x : V, G.degree x = d := by
  simp [degreeSet_def]

private lemma eval_charpoly_eq_det {k : Type*} [Fintype k] [DecidableEq k]
    (Q : Matrix k k ℝ) (r : ℝ) :
    Q.charpoly.eval r = (r • (1 : Matrix k k ℝ) - Q).det := by
  change (Polynomial.evalRingHom r) Q.charmatrix.det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · simp [Matrix.charmatrix_apply_ne, hij]

private lemma isRoot_charpoly_of_mulVec_eq_smul {k : Type*} [Fintype k] [DecidableEq k]
    {Q : Matrix k k ℝ} {r : ℝ} {v : k → ℝ} (hv : v ≠ 0) (heig : Q *ᵥ v = r • v) :
    Q.charpoly.IsRoot r := by
  rw [Polynomial.IsRoot.def, eval_charpoly_eq_det]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]⟩

/-- **Van Dam's equitable degree-partition theorem**: if `G` is a connected graph with three
distinct eigenvalues `θ₀ > θ₁ > θ₂` and at most three distinct vertex degrees, then the degree
partition of `G` is equitable with nonnegative integer quotient matrix `Q`, and `θ₀` is an
eigenvalue of `Q`. -/
theorem HasThreeEigenvalues.isEquitablePartition_degree [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ} (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂)
    (hcard : G.degreeSet.card ≤ 3) :
    ∃ Q : Matrix G.degreeSet G.degreeSet ℝ,
      (∀ i j, ∃ n : ℕ, Q i j = n) ∧
      Matrix.IsEquitablePartition
        (fun x ↦ (⟨G.degree x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ : G.degreeSet))
        Q (G.adjMatrix ℝ) ∧
      Q.charpoly.IsRoot θ₀ := by
  obtain ⟨⟨α, hα_pos, hα_eig, hrank, hα_deg⟩, _, _⟩ := h.exists_perron_rank_one
  let π : V → G.degreeSet :=
    fun x ↦ ⟨G.degree x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  have hπ_surj : Function.Surjective π := fun ⟨d, hd⟩ ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hd; exact ⟨x, Subtype.ext hx⟩
  let a : G.degreeSet → ℝ := fun d ↦ Real.sqrt ((d.val : ℝ) + θ₁ * θ₂)
  have hα_eq : ∀ x, α x = a (π x) := fun x ↦ by rw [← Real.sqrt_sq (hα_pos x).le, hα_deg x]
  have ha_sq : ∀ d : G.degreeSet, (a d) ^ 2 = (d.val : ℝ) + θ₁ * θ₂ := fun d ↦ by
    obtain ⟨x, rfl⟩ := hπ_surj d; rw [← hα_eq x, hα_deg x]
  have ha_inj : Function.Injective a := fun d₁ d₂ hEq ↦ by
    have hsq : (a d₁) ^ 2 = (a d₂) ^ 2 := by rw [hEq]
    rw [ha_sq, ha_sq] at hsq
    exact Subtype.ext (Nat.cast_injective (by linarith : (d₁.val : ℝ) = (d₂.val : ℝ)))
  let N : V → G.degreeSet → ℕ :=
    fun x d ↦ (Finset.univ.filter fun y ↦ G.Adj x y ∧ π y = d).card
  have hN_sum : ∀ x d, ∑ y ∈ Finset.univ.filter (fun y ↦ π y = d), G.adjMatrix ℝ x y =
      (N x d : ℝ) := fun x d ↦ by
    simp only [N, adjMatrix_apply]; rw [Finset.sum_boole, Finset.filter_filter]
    exact congrArg (fun s : Finset V ↦ (s.card : ℝ)) (by ext y; simp [and_comm])
  have hN_w : ∀ (f : G.degreeSet → ℝ) (x : V),
      ∑ d : G.degreeSet, f d * (N x d : ℝ) = ∑ y : V, G.adjMatrix ℝ x y * f (π y) := fun f x ↦ by
    simp_rw [← hN_sum x, Finset.mul_sum]
    calc ∑ d : G.degreeSet, ∑ y ∈ Finset.univ.filter (fun y ↦ π y = d), f d * G.adjMatrix ℝ x y
        = ∑ d : G.degreeSet, ∑ y ∈ Finset.univ.filter (fun y ↦ π y = d),
            G.adjMatrix ℝ x y * f (π y) :=
          Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun y hy ↦ by
            rw [(Finset.mem_filter.mp hy).2, mul_comm]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun y _ ↦ Finset.mem_univ (π y)) _
  have hN_deg : ∀ x, ∑ d : G.degreeSet, (N x d : ℝ) = (G.degree x : ℝ) := fun x ↦ by
    have h1 := hN_w (fun _ ↦ 1) x; simp only [one_mul, mul_one] at h1; rw [h1, sum_adjMatrix_row]
  have hN_lin : ∀ x, ∑ d : G.degreeSet, a d * (N x d : ℝ) = θ₀ * a (π x) := fun x ↦ by
    rw [hN_w a x]; simp_rw [← hα_eq]
    simpa [Matrix.mulVec, dotProduct, hα_eq x] using congrFun hα_eig x
  have hN_quad : ∀ x, ∑ d : G.degreeSet, (a d) ^ 2 * (N x d : ℝ) =
      ((θ₁ + θ₂ + θ₁ * θ₂) * (G.degree x : ℝ) - θ₁ * θ₂) + a (π x) * ∑ y : V, α y := fun x ↦ by
    rw [hN_w (fun d ↦ (a d) ^ 2) x]; simp_rw [ha_sq]
    have hrank_one := congrFun (congrArg (fun M ↦ M *ᵥ Function.const V (1 : ℝ)) hrank) x
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply,
      adjMatrix_mulVec_const_apply, mul_one] at hrank_one
    have hA2 : ((G.adjMatrix ℝ) ^ 2 *ᵥ Function.const V (1 : ℝ)) x =
        ∑ y : V, G.adjMatrix ℝ x y * (G.degree y : ℝ) := by
      rw [sq, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one, sum_adjMatrix_row]
    have hvec1 : (Matrix.vecMulVec α α *ᵥ Function.const V (1 : ℝ)) x =
        a (π x) * ∑ y : V, α y := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Function.const_apply, mul_one,
        ← Finset.mul_sum, hα_eq x]
    rw [hvec1, hA2] at hrank_one
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_adjMatrix_row]; linarith
  have hN_dep : ∀ x x' : V, π x = π x' → ∀ d : G.degreeSet, N x d = N x' d := by
    intro x x' hxx' d₀
    have hdeg_eq : G.degree x = G.degree x' := congrArg Subtype.val hxx'
    let c : G.degreeSet → ℝ := fun d ↦ (N x d : ℝ) - (N x' d : ℝ)
    have hc0 : ∑ d, c d = 0 := by
      simp only [c, Finset.sum_sub_distrib, hN_deg, hdeg_eq, sub_self]
    have hc1 : ∑ d, a d * c d = 0 := by
      simp only [c, mul_sub, Finset.sum_sub_distrib, hN_lin, hxx', sub_self]
    have hc2 : ∑ d, (a d) ^ 2 * c d = 0 := by
      simp only [c, mul_sub, Finset.sum_sub_distrib, hN_quad, hdeg_eq, hxx', sub_self]
    let p : ℝ[X] := ∏ d ∈ Finset.univ.erase d₀, (Polynomial.X - Polynomial.C (a d))
    have hp_deg : p.natDegree ≤ 2 := by
      have hSc : (Finset.univ.erase d₀).card ≤ 2 := by simp; omega
      exact (Polynomial.natDegree_prod_le _ _).trans
        (by simpa [Polynomial.natDegree_X_sub_C] using hSc)
    have hsum_p : ∑ d : G.degreeSet, p.eval (a d) * c d = 0 := by
      have hp_eval : ∀ t, p.eval t = p.coeff 0 + p.coeff 1 * t + p.coeff 2 * t ^ 2 := fun t ↦ by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg)]; simp [Finset.sum_range_succ]
      simp_rw [hp_eval]
      have hrew : ∑ d, (p.coeff 0 + p.coeff 1 * a d + p.coeff 2 * (a d) ^ 2) * c d =
          p.coeff 0 * (∑ d, c d) + p.coeff 1 * (∑ d, a d * c d) +
            p.coeff 2 * (∑ d, (a d) ^ 2 * c d) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hrew, hc0, hc1, hc2]; ring
    rw [Finset.sum_eq_single d₀ (fun d _ hd ↦ by
        rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩)
          (by simp), zero_mul]) (fun hnot ↦ absurd (Finset.mem_univ d₀) hnot)] at hsum_p
    have hp_ne : p.eval (a d₀) ≠ 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun d hd ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        exact fun heq ↦ (Finset.mem_erase.mp hd).1 (ha_inj heq).symm
    exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsum_p).resolve_left hp_ne))
  let rep : G.degreeSet → V := fun d ↦ Classical.choose (hπ_surj d)
  let Q : Matrix G.degreeSet G.degreeSet ℝ := Matrix.of fun i j ↦ (N (rep i) j : ℝ)
  have hEq : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ) := fun x j ↦ by
    rw [hN_sum x j]
    exact congrArg Nat.cast (hN_dep x (rep (π x)) (Classical.choose_spec (hπ_surj (π x))).symm j)
  have hQa : Q *ᵥ a = θ₀ • a := by
    ext d; obtain ⟨x, rfl⟩ := hπ_surj d
    have h1 := congrFun (hEq.mulVec_comp a) x
    rw [show a ∘ π = α from funext fun y ↦ (hα_eq y).symm, hα_eig] at h1
    simpa [Function.comp_apply, hα_eq x] using h1.symm
  have ha_ne : a ≠ 0 := let ⟨x₀⟩ := h.connected.nonempty
    fun h0 ↦ (hα_pos x₀).ne' (by rw [hα_eq x₀]; exact congrFun h0 (π x₀))
  exact ⟨Q, fun i j ↦ ⟨N (rep i) j, rfl⟩, hEq, isRoot_charpoly_of_mulVec_eq_smul ha_ne hQa⟩

end EquitableDegreePartition

/-! ### 4. Biregular Graphs with Three Distinct Eigenvalues -/

section BiregularThreeEigenvalues

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` is **biregular** if it has exactly two distinct vertex degrees. -/
def IsBiregular (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.degreeSet.card = 2

/-- Definitional unfolding of `SimpleGraph.IsBiregular`. -/
theorem isBiregular_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBiregular = (G.degreeSet.card = 2) := rfl

/-- Characterization of `SimpleGraph.IsBiregular` in terms of `G.degreeSet.card`. -/
@[simp, grind =]
theorem isBiregular_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBiregular ↔ G.degreeSet.card = 2 := Iff.rfl

/-- Every biregular graph in `HasThreeEigenvalues` with degree set `{k₁, k₂}` (`k₁ ≠ k₂`) admits a
`2 × 2` nonnegative integer equitable quotient matrix for the degree partition. -/
theorem HasThreeEigenvalues.exists_biregular_quotient [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ} (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂)
    {k₁ k₂ : ℕ} (hkne : k₁ ≠ k₂) (hdeg : G.degreeSet = {k₁, k₂}) :
    ∃ k₁₁ k₁₂ k₂₁ k₂₂ : ℕ,
      Matrix.IsEquitablePartition (fun x ↦ if G.degree x = k₁ then (0 : Fin 2) else 1)
        ![![(k₁₁ : ℝ), (k₁₂ : ℝ)], ![(k₂₁ : ℝ), (k₂₂ : ℝ)]] (G.adjMatrix ℝ) := by
  obtain ⟨Q, hQnat, hQeq, _⟩ :=
    h.isEquitablePartition_degree (by rw [hdeg, Finset.card_pair hkne]; norm_num)
  let d₁ : G.degreeSet := ⟨k₁, by rw [hdeg]; simp⟩
  let d₂ : G.degreeSet := ⟨k₂, by rw [hdeg]; simp⟩
  obtain ⟨k₁₁, hk₁₁⟩ := hQnat d₁ d₁; obtain ⟨k₁₂, hk₁₂⟩ := hQnat d₁ d₂
  obtain ⟨k₂₁, hk₂₁⟩ := hQnat d₂ d₁; obtain ⟨k₂₂, hk₂₂⟩ := hQnat d₂ d₂
  refine ⟨k₁₁, k₁₂, k₂₁, k₂₂, fun x b ↦ ?_⟩
  let π₀ : V → G.degreeSet := fun y ↦ ⟨G.degree y, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
  have hmem : ∀ y : V, G.degree y = k₁ ∨ G.degree y = k₂ := fun y ↦ by
    have hy : G.degree y ∈ G.degreeSet := Finset.mem_image_of_mem _ (Finset.mem_univ y)
    rwa [hdeg, Finset.mem_insert, Finset.mem_singleton] at hy
  have hfilt : (Finset.univ.filter fun y ↦ (if G.degree y = k₁ then (0 : Fin 2) else 1) = b) =
      Finset.univ.filter fun y ↦ π₀ y = if b = 0 then d₁ else d₂ := by
    ext y; fin_cases b <;> rcases hmem y with hy | hy <;>
      simp [π₀, d₁, d₂, Subtype.ext_iff, hy, hkne, hkne.symm]
  rw [hfilt, hQeq x (if b = 0 then d₁ else d₂)]
  change Q (π₀ x) (if b = 0 then d₁ else d₂) = _
  fin_cases b <;> rcases hmem x with hx | hx
  · rw [show π₀ x = d₁ from Subtype.ext hx]; simp [hx, hk₁₁]
  · rw [show π₀ x = d₂ from Subtype.ext hx]; simp [hx, hkne.symm, hk₂₁]
  · rw [show π₀ x = d₁ from Subtype.ext hx]; simp [hx, hk₁₂]
  · rw [show π₀ x = d₂ from Subtype.ext hx]; simp [hx, hkne.symm, hk₂₂]

private lemma charpoly_fin_two {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.charpoly (![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) R) =
      Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c) := by
  let M : Matrix (Fin 2) (Fin 2) R := ![![a, b], ![c, d]]
  change M.charmatrix.det = _
  rw [Matrix.det_fin_two, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne M 0 1 (by decide), Matrix.charmatrix_apply_ne M 1 0 (by decide)]
  simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul]; ring

omit [Fintype V] in
private lemma map_adjMatrix_eq {R S : Type*} [Semiring R] [Semiring S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : R →+* S) :
    (G.adjMatrix R).map f = G.adjMatrix S := by
  ext i j; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp

private lemma isInteger_of_isRoot_charpoly_adjMatrix [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℚ} (hq : ((G.adjMatrix ℝ).charpoly).IsRoot (q : ℝ)) :
    ∃ z : ℤ, (q : ℝ) = (z : ℝ) := by
  have hmap : ((G.adjMatrix ℤ).charpoly).map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map, map_adjMatrix_eq]
  have haev_Q : Polynomial.aeval q ((G.adjMatrix ℤ).charpoly) = 0 := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_zero, ← (hmap ▸ hq.eq_zero : Polynomial.eval (q : ℝ) _ = 0)]
    simp only [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, eq_intCast]
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic (Matrix.charpoly_monic _) haev_Q
  exact ⟨z, by rw [← hz]; simp⟩

private lemma quotient_offdiag_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {π : V → Fin 2} (hπ : Function.Surjective π)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (heq : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ))
    {i j : Fin 2} (hij : i ≠ j) : 0 < Q i j := by
  have hnn : 0 ≤ Q i j := by
    obtain ⟨x, hx⟩ := hπ i; rw [← hx, ← heq x j]
    exact Finset.sum_nonneg fun y _ ↦ by simp only [adjMatrix_apply]; split_ifs <;> norm_num
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hstep : ∀ u v : V, π u = i → G.Adj u v → π v = i := fun u v hu huv ↦ by
    by_contra hvi
    have hvj : π v = j := by
      rcases Fin.exists_fin_two.mp ⟨π v, rfl⟩ with h' | h' <;>
        fin_cases i <;> fin_cases j <;> simp_all
    have hsum := heq u j; rw [hu, ← h0] at hsum
    have hge : (1 : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ π y = j), G.adjMatrix ℝ u y :=
      calc (1 : ℝ) = G.adjMatrix ℝ u v := by simp [adjMatrix_apply, huv]
        _ ≤ _ := Finset.single_le_sum (fun y _ ↦ by
            simp only [adjMatrix_apply]; split_ifs <;> norm_num)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvj⟩)
    linarith
  have hwalk : ∀ {u v : V}, G.Walk u v → π u = i → π v = i := by
    intro u v w; induction w with
    | nil => exact id
    | cons hadj _ ih => intro hu; exact ih (hstep _ _ hu hadj)
  obtain ⟨xi, hxi⟩ := hπ i; obtain ⟨xj, hxj⟩ := hπ j; obtain ⟨w⟩ := hconn xi xj
  exact hij.symm (hxj ▸ hwalk w hxi)

private lemma biregular_quotient_charpoly_and_prod [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ} (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂)
    {k₁ k₂ : ℕ} (hkne : k₁ ≠ k₂) (hdeg : G.degreeSet = {k₁, k₂}) {k₁₁ k₁₂ k₂₁ k₂₂ : ℕ}
    (heq : Matrix.IsEquitablePartition (fun x ↦ if G.degree x = k₁ then (0 : Fin 2) else 1)
      ![![(k₁₁ : ℝ), (k₁₂ : ℝ)], ![(k₂₁ : ℝ), (k₂₂ : ℝ)]] (G.adjMatrix ℝ)) :
    Function.Surjective (fun x ↦ if G.degree x = k₁ then (0 : Fin 2) else 1) ∧
      (0 : ℝ) < (k₁₂ : ℝ) ∧ ∃ θ θ' : ℝ, ((θ = θ₁ ∧ θ' = θ₂) ∨ (θ = θ₂ ∧ θ' = θ₁)) ∧
      Matrix.charpoly
        (![![(k₁₁ : ℝ), (k₁₂ : ℝ)], ![(k₂₁ : ℝ), (k₂₂ : ℝ)]] : Matrix (Fin 2) (Fin 2) ℝ) =
        (Polynomial.X - Polynomial.C θ₀) * (Polynomial.X - Polynomial.C θ) ∧
      Real.sqrt ((k₁ : ℝ) + θ₁ * θ₂) * Real.sqrt ((k₂ : ℝ) + θ₁ * θ₂) = -θ * (θ' + 1) ∧
      ((k₁₁ = 0 ∨ k₂₂ = 0) → θ = θ₂) ∧ (k₁₁ : ℝ) + (k₂₂ : ℝ) = θ₀ + θ := by
  let π : V → Fin 2 := fun x ↦ if G.degree x = k₁ then 0 else 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![(k₁₁ : ℝ), (k₁₂ : ℝ)], ![(k₂₁ : ℝ), (k₂₂ : ℝ)]]
  have hmem_deg : ∀ x : V, G.degree x = k₁ ∨ G.degree x = k₂ := fun x ↦ by
    have hx : G.degree x ∈ G.degreeSet := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    rwa [hdeg, Finset.mem_insert, Finset.mem_singleton] at hx
  have hπ0 : ∀ x : V, π x = 0 ↔ G.degree x = k₁ := fun x ↦ by simp [π]
  have hπ1 : ∀ x : V, π x = 1 ↔ G.degree x = k₂ := fun x ↦ by
    rcases hmem_deg x with hx | hx <;> simp [π, hx, hkne, hkne.symm]
  have hπ_surj : Function.Surjective π := fun b ↦ by
    fin_cases b
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (show k₁ ∈ G.degreeSet by rw [hdeg]; simp)
      exact ⟨x, (hπ0 x).mpr hx⟩
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (show k₂ ∈ G.degreeSet by rw [hdeg]; simp)
      exact ⟨x, (hπ1 x).mpr hx⟩
  obtain ⟨x₁, hx₁⟩ := hπ_surj 0; obtain ⟨x₂, hx₂⟩ := hπ_surj 1
  have hrow_sum : ∀ x : V, (G.degree x : ℝ) = Q (π x) 0 + Q (π x) 1 := fun x ↦ by
    rw [← sum_adjMatrix_row x, ← Finset.sum_fiberwise_of_maps_to
      (t := (Finset.univ : Finset (Fin 2))) (fun y _ ↦ Finset.mem_univ (π y)),
      Fin.sum_univ_two, heq x 0, heq x 1]
  have hk1_sum : (k₁ : ℝ) = (k₁₁ : ℝ) + (k₁₂ : ℝ) := by
    have h1 := hrow_sum x₁; rw [hx₁, (hπ0 x₁).mp hx₁] at h1; simpa [Q] using h1
  have hk2_sum : (k₂ : ℝ) = (k₂₁ : ℝ) + (k₂₂ : ℝ) := by
    have h2 := hrow_sum x₂; rw [hx₂, (hπ1 x₂).mp hx₂] at h2; simpa [Q] using h2
  have hk12_pos : (0 : ℝ) < (k₁₂ : ℝ) :=
    quotient_offdiag_pos h.connected hπ_surj heq (by decide : (0 : Fin 2) ≠ 1)
  have hk21_pos : (0 : ℝ) < (k₂₁ : ℝ) :=
    quotient_offdiag_pos h.connected hπ_surj heq (by decide : (1 : Fin 2) ≠ 0)
  obtain ⟨⟨α, hα_pos, hα_eig, _, hα_deg⟩, hθ₁_nn, _⟩ := h.exists_perron_rank_one
  set α₁ : ℝ := Real.sqrt ((k₁ : ℝ) + θ₁ * θ₂)
  set α₂ : ℝ := Real.sqrt ((k₂ : ℝ) + θ₁ * θ₂)
  have hα_val : ∀ x : V, α x = (![α₁, α₂] : Fin 2 → ℝ) (π x) := fun x ↦ by
    rw [← Real.sqrt_sq (hα_pos x).le, hα_deg x]
    rcases hmem_deg x with hx | hx <;> simp [π, hx, hkne.symm, α₁, α₂]
  have hα1_sq : α₁ ^ 2 = (k₁ : ℝ) + θ₁ * θ₂ := by
    have h1 := hα_val x₁; rw [hx₁] at h1; simpa [h1, (hπ0 x₁).mp hx₁] using hα_deg x₁
  have hα2_sq : α₂ ^ 2 = (k₂ : ℝ) + θ₁ * θ₂ := by
    have h2 := hα_val x₂; rw [hx₂] at h2; simpa [h2, (hπ1 x₂).mp hx₂] using hα_deg x₂
  have hQα : Q *ᵥ ![α₁, α₂] = θ₀ • ![α₁, α₂] := by
    ext i; obtain ⟨x, rfl⟩ := hπ_surj i
    have h1 := congrFun (heq.mulVec_comp ![α₁, α₂]) x
    rw [show (![α₁, α₂] : Fin 2 → ℝ) ∘ π = α from funext fun y ↦ (hα_val y).symm, hα_eig] at h1
    simpa [Function.comp_apply, hα_val x] using h1.symm
  have hroot0 : Q.charpoly.IsRoot θ₀ := isRoot_charpoly_of_mulVec_eq_smul
    (fun h0 ↦ (hα_pos x₁).ne' (by rw [hα_val x₁, hx₁]; exact congrFun h0 0)) hQα
  have hsplits : Q.charpoly.Splits := heq.splits_charpoly hπ_surj G.isHermitian_adjMatrix_real
  have hroots_le : Q.charpoly.roots ≤ G.spectrumMultiset := by
    rw [spectrumMultiset_def]; exact heq.roots_charpoly_le hπ_surj
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem
    ((Polynomial.mem_roots Q.charpoly_monic.ne_zero).mpr hroot0.eq_zero)
  have hs_card : s.card = 1 := by
    have hc := Polynomial.splits_iff_card_roots.mp hsplits
    rw [hs, Multiset.card_cons] at hc; simp at hc; omega
  obtain ⟨θ, rfl⟩ := Multiset.card_eq_one.mp hs_card
  have hQ_charpoly : Q.charpoly = (Polynomial.X - Polynomial.C θ₀) *
      (Polynomial.X - Polynomial.C θ) := by
    rw [hsplits.eq_prod_roots_of_monic Q.charpoly_monic, hs, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
  have hθ_ne_θ₀ : θ ≠ θ₀ := fun heq0 ↦ by
    rw [heq0] at hs; have hle := Multiset.count_le_of_le θ₀ hroots_le; rw [hs] at hle
    have hcnt : G.spectrumMultiset.count θ₀ = 1 := by
      rw [← G.eigenvalueMultiplicity_def]; exact h.eigenvalueMultiplicity_θ₀
    simp [hcnt] at hle
  have hθ_cases : θ = θ₁ ∨ θ = θ₂ := (h.mem_spectrum_imp θ
    (Multiset.subset_of_le hroots_le (by rw [hs]; simp))).resolve_left hθ_ne_θ₀
  let θ' : ℝ := if θ = θ₁ then θ₂ else θ₁
  have hpair : (θ = θ₁ ∧ θ' = θ₂) ∨ (θ = θ₂ ∧ θ' = θ₁) := by
    rcases hθ_cases with h1 | h2
    · exact Or.inl ⟨h1, by simp [θ', h1]⟩
    · exact Or.inr ⟨h2, by simp [θ', h2, h.lt_left.ne]⟩
  have hprod_eq : θ * θ' = θ₁ * θ₂ := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; ring
  have htr_det : (k₁₁ : ℝ) + (k₂₂ : ℝ) = θ₀ + θ ∧
      (k₁₁ : ℝ) * (k₂₂ : ℝ) - (k₁₂ : ℝ) * (k₂₁ : ℝ) = θ₀ * θ := by
    have hp : Polynomial.X ^ 2 - Polynomial.C ((k₁₁ : ℝ) + (k₂₂ : ℝ)) * Polynomial.X +
        Polynomial.C ((k₁₁ : ℝ) * (k₂₂ : ℝ) - (k₁₂ : ℝ) * (k₂₁ : ℝ)) =
        (Polynomial.X - Polynomial.C θ₀) * (Polynomial.X - Polynomial.C θ) := by
      rw [← charpoly_fin_two, hQ_charpoly]
    have he0 := congrArg (Polynomial.eval 0) hp; have he1 := congrArg (Polynomial.eval 1) hp
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at he0 he1
    exact ⟨by linarith, by linarith⟩
  have hα_prod : α₁ * α₂ = -θ * (θ' + 1) := by
    have hQ0 := congrFun hQα 0; have hQ1 := congrFun hQα 1
    simp only [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at hQ0 hQ1
    have hne : α₁ - α₂ ≠ 0 := fun hsub ↦ by
      have hsq : α₁ ^ 2 = α₂ ^ 2 := by rw [sub_eq_zero.mp hsub]
      rw [hα1_sq, hα2_sq] at hsq
      exact hkne (Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ)))
    have hmul : (α₁ * α₂ - (-θ * (θ' + 1))) * (α₁ - α₂) = 0 := by
      have hk12_eq : (k₁₂ : ℝ) * α₂ = ((k₂₂ : ℝ) - θ) * α₁ := by
        linear_combination hQ0 - α₁ * htr_det.1
      have hk21_eq : (k₂₁ : ℝ) * α₁ = ((k₁₁ : ℝ) - θ) * α₂ := by
        linear_combination hQ1 - α₂ * htr_det.1
      have he1 : α₁ ^ 2 * α₂ = ((k₁₁ : ℝ) + θ * θ') * α₂ + ((k₂₂ : ℝ) - θ) * α₁ := by
        rw [hα1_sq, hk1_sum, ← hprod_eq]; linarith
      have he2 : α₂ ^ 2 * α₁ = ((k₂₂ : ℝ) + θ * θ') * α₁ + ((k₁₁ : ℝ) - θ) * α₂ := by
        rw [hα2_sq, hk2_sum, ← hprod_eq]; linarith
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
  have hzero_diag : (k₁₁ = 0 ∨ k₂₂ = 0) → θ = θ₂ := fun h0 ↦ by
    have hneg : θ₀ * θ < 0 := by
      rcases h0 with h11 | h22 <;> [rw [← htr_det.2, h11]; rw [← htr_det.2, h22]] <;>
        simp [mul_pos hk12_pos hk21_pos]
    have hθ_neg : θ < 0 := by nlinarith [lt_of_le_of_lt hθ₁_nn h.lt_right]
    rcases hθ_cases with rfl | rfl <;> [linarith; rfl]
  exact ⟨hπ_surj, hk12_pos, θ, θ', hpair, hQ_charpoly, hα_prod, hzero_diag, htr_det.1⟩

private lemma biregular_eigenvalueMultiplicity_ne_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ} (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂)
    (hnb : ¬ G.Colorable 2) {π : V → Fin 2} (hπ_surj : Function.Surjective π)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (heq : Matrix.IsEquitablePartition π Q (G.adjMatrix ℝ))
    (hQ01 : 0 < Q 0 1) {θ θ' : ℝ} (hpair : (θ = θ₁ ∧ θ' = θ₂) ∨ (θ = θ₂ ∧ θ' = θ₁))
    (hQ_charpoly : Q.charpoly =
      (Polynomial.X - Polynomial.C θ₀) * (Polynomial.X - Polynomial.C θ)) :
    G.eigenvalueMultiplicity θ ≠ 1 := by
  intro hm1
  have hlifting : ∀ μ : ℝ, Q.charpoly.IsRoot μ →
      ∃ w : Fin 2 → ℝ, w ∘ π ≠ 0 ∧ G.adjMatrix ℝ *ᵥ (w ∘ π) = μ • (w ∘ π) := fun μ hμ ↦ by
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (by rw [← eval_charpoly_eq_det]; exact hμ.eq_zero : (μ • 1 - Q).det = 0)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw0
    exact ⟨w, fun h0 ↦ hw_ne (funext fun b ↦ let ⟨x, hx⟩ := hπ_surj b; hx ▸ congrFun h0 x),
      by rw [heq.mulVec_comp w, ← hw0]; rfl⟩
  obtain ⟨u₀, hu₀_lift_ne, hu₀_lift_eig⟩ := hlifting θ₀ (by rw [hQ_charpoly]; simp)
  obtain ⟨v, hv_lift_ne, hv_lift_eig⟩ := hlifting θ (by rw [hQ_charpoly]; simp)
  have ⟨hθ_ne_θ₀, h0θ', hθθ'⟩ : θ ≠ θ₀ ∧ θ₀ ≠ θ' ∧ θ ≠ θ' := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h.lt_right.ne, (h.lt_left.trans h.lt_right).ne', h.lt_left.ne'⟩
    · exact ⟨(h.lt_left.trans h.lt_right).ne, h.lt_right.ne', h.lt_left.ne⟩
  have horth_eig : ∀ w : V → ℝ, (∀ u : Fin 2 → ℝ, (u ∘ π) ⬝ᵥ w = 0) →
      G.adjMatrix ℝ *ᵥ w = θ' • w := fun w hw ↦ by
    have hE0 : G.spectralProj θ₀ *ᵥ w = 0 := spectralProj_mulVec_zero_of_dot
      h.eigenvalueMultiplicity_θ₀ hu₀_lift_ne hu₀_lift_eig (hw u₀)
    have hEθ : G.spectralProj θ *ᵥ w = 0 :=
      spectralProj_mulVec_zero_of_dot hm1 hv_lift_ne hv_lift_eig (hw v)
    have hfin : ((G.adjMatrix ℝ).charpoly).roots.toFinset = {θ₀, θ, θ'} := by
      rw [h.roots_toFinset]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; (ext t; simp [or_comm])]
    have hsum1 := congrArg (fun M ↦ M *ᵥ w) G.sum_spectralProj_eq_one
    have hsumA := congrArg (fun M ↦ M *ᵥ w) G.sum_smul_spectralProj_eq_adjMatrix
    rw [hfin, Finset.sum_insert (by simp [hθ_ne_θ₀.symm, h0θ']),
      Finset.sum_insert (by simp [hθθ']), Finset.sum_singleton] at hsum1 hsumA
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hE0, hEθ, smul_zero,
      zero_add] at hsum1 hsumA
    rw [← hsumA, hsum1]
  have hsame : ∀ x y : V, x ≠ y → π x = π y →
      G.adjMatrix ℝ x y = -θ' ∧ ∀ z : V, π z ≠ π x → G.adjMatrix ℝ z x = G.adjMatrix ℝ z y := by
    intro x y hxy hπxy
    have heig_w := horth_eig (Pi.single x 1 - Pi.single y 1)
      fun u ↦ by simp [dotProduct_sub, dotProduct_single, hπxy]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · have hx := congrFun heig_w x
      simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply,
        adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, zero_sub, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne hxy, sub_zero, mul_one] at hx
      simpa [adjMatrix_apply] using neg_eq_iff_eq_neg.mp hx
    · have hze := congrFun heig_w z
      simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply,
        Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (show z ≠ x from fun h0 ↦ hz (congrArg π h0)),
        Pi.single_eq_of_ne (show z ≠ y from fun h0 ↦ hz (by rw [h0, hπxy])),
        sub_self, mul_zero] at hze
      exact sub_eq_zero.mp hze
  have hcard_gt : Fintype.card (Fin 2) < Fintype.card V := by
    have := h.sum_eigenvalueMultiplicity; have := h.eigenvalueMultiplicity_θ₁_pos
    have := h.eigenvalueMultiplicity_θ₂_pos; rw [Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hπab⟩ := Fintype.exists_ne_map_eq_of_card_lt π hcard_gt
  have hab_val := (hsame a b hab hπab).1
  by_cases hadj_ab : G.Adj a b
  · have hθ'_eq : θ' = -1 := by simp [adjMatrix_apply, hadj_ab] at hab_val; linarith
    obtain ⟨x₁, hx₁⟩ := hπ_surj 0
    obtain ⟨v₀, hv₀, huv₀⟩ : ∃ v₀ : V, π v₀ = 1 ∧ G.Adj x₁ v₀ := by
      have hsum : ∑ y ∈ Finset.univ.filter (fun y ↦ π y = 1), G.adjMatrix ℝ x₁ y = Q 0 1 :=
        hx₁ ▸ heq x₁ 1
      by_contra hnone; push Not at hnone
      have h0 : ∑ y ∈ Finset.univ.filter (fun y ↦ π y = 1), G.adjMatrix ℝ x₁ y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by simp [adjMatrix_apply, hnone y (Finset.mem_filter.mp hy).2]
      rw [h0] at hsum; linarith
    refine h.ne_top (by
      ext u v; simp only [top_adj]; refine ⟨fun h' ↦ h'.ne, fun huv ↦ ?_⟩
      by_cases hπuv : π u = π v
      · have hv := (hsame u v huv hπuv).1; rw [hθ'_eq, neg_neg] at hv
        by_contra hn; simp [adjMatrix_apply, hn] at hv
      · have hstep : ∀ p q : V, π p = 0 → π q = 1 → G.Adj p q := fun p q hp hq ↦ by
          have h1 : G.adjMatrix ℝ v₀ p = G.adjMatrix ℝ v₀ x₁ :=
            if hpx : p = x₁ then by rw [hpx]
            else (hsame p x₁ hpx (hp.trans hx₁.symm)).2 v₀ (by rw [hv₀, hp]; decide)
          have h2 : G.adjMatrix ℝ p q = G.adjMatrix ℝ p v₀ :=
            if hqv : q = v₀ then by rw [hqv]
            else (hsame q v₀ hqv (hq.trans hv₀.symm)).2 p (by rw [hp, hq]; decide)
          have hval : G.adjMatrix ℝ p q = 1 := by
            rw [h2, ← transpose_adjMatrix, Matrix.transpose_apply, h1]
            simp [adjMatrix_apply, huv₀.symm]
          by_contra hn; simp [adjMatrix_apply, hn] at hval
        match hpu : π u, hpv : π v with
        | 0, 0 | 1, 1 => exact absurd (hpu.trans hpv.symm) hπuv
        | 0, 1 => exact hstep u v hpu hpv
        | 1, 0 => exact (hstep v u hpv hpu).symm)
  · have hθ'_eq : θ' = 0 := by simp [adjMatrix_apply, hadj_ab] at hab_val; linarith
    exact hnb ⟨⟨π, fun {u v} huv hπuv ↦ by
      have hv := (hsame u v huv.ne hπuv).1; rw [hθ'_eq, neg_zero] at hv
      simp [adjMatrix_apply, huv] at hv⟩⟩

private lemma biregular_eigenvalues_int_of_mult_ne_one [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ} (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂)
    {π : V → Fin 2} (hπ_surj : Function.Surjective π) {k₁₁ k₁₂ k₂₁ k₂₂ : ℕ}
    (heq : Matrix.IsEquitablePartition π
      ![![(k₁₁ : ℝ), (k₁₂ : ℝ)], ![(k₂₁ : ℝ), (k₂₂ : ℝ)]] (G.adjMatrix ℝ))
    {θ θ' : ℝ} (hpair : (θ = θ₁ ∧ θ' = θ₂) ∨ (θ = θ₂ ∧ θ' = θ₁))
    (hQ_charpoly : Matrix.charpoly
      (![![(k₁₁ : ℝ), (k₁₂ : ℝ)], ![(k₂₁ : ℝ), (k₂₂ : ℝ)]] : Matrix (Fin 2) (Fin 2) ℝ) =
      (Polynomial.X - Polynomial.C θ₀) * (Polynomial.X - Polynomial.C θ))
    (htr : (k₁₁ : ℝ) + (k₂₂ : ℝ) = θ₀ + θ) (hm1 : G.eigenvalueMultiplicity θ ≠ 1) :
    ∃ z₀ z₁ z₂ : ℤ, θ₀ = z₀ ∧ θ₁ = z₁ ∧ θ₂ = z₂ := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![(k₁₁ : ℝ), (k₁₂ : ℝ)], ![(k₂₁ : ℝ), (k₂₂ : ℝ)]]
  let Q_Q : Matrix (Fin 2) (Fin 2) ℚ := ![![(k₁₁ : ℚ), (k₁₂ : ℚ)], ![(k₂₁ : ℚ), (k₂₂ : ℚ)]]
  have hQ_map : Q_Q.map (Rat.castHom ℝ) = Q := by
    ext i j; rw [Matrix.map_apply]; fin_cases i <;> fin_cases j <;> simp [Q_Q, Q]
  have heq_Q : Matrix.IsEquitablePartition π Q_Q (G.adjMatrix ℚ) := fun x b ↦ by
    apply Rat.cast_injective (α := ℝ); rw [Rat.cast_sum]
    have h1 : (Q_Q (π x) b : ℝ) = Q (π x) b := by rw [← hQ_map, Matrix.map_apply]; rfl
    have h2 : ∑ y ∈ Finset.univ.filter (fun y ↦ π y = b), G.adjMatrix ℝ x y = Q (π x) b := heq x b
    rw [h1, ← h2]
    exact Finset.sum_congr rfl fun y _ ↦ by simp only [adjMatrix_apply]; split_ifs <;> simp
  obtain ⟨R_Q, hR_Q⟩ := heq_Q.charpoly_dvd hπ_surj
  have hq_map : Q_Q.charpoly.map (Rat.castHom ℝ) = Q.charpoly := by
    rw [← Matrix.charpoly_map, hQ_map]
  have hm_pos : 0 < G.eigenvalueMultiplicity θ :=
    hpair.elim (fun ⟨h1, _⟩ ↦ h1 ▸ h.eigenvalueMultiplicity_θ₁_pos)
      (fun ⟨h1, _⟩ ↦ h1 ▸ h.eigenvalueMultiplicity_θ₂_pos)
  have hR_real : R_Q.map (Rat.castHom ℝ) =
      (Polynomial.X - Polynomial.C θ) ^ (G.eigenvalueMultiplicity θ - 1) *
        (Polynomial.X - Polynomial.C θ') ^ G.eigenvalueMultiplicity θ' := by
    have hmul : Q.charpoly * (R_Q.map (Rat.castHom ℝ)) = (G.adjMatrix ℝ).charpoly := by
      rw [← hq_map, ← Polynomial.map_mul, ← hR_Q, ← Matrix.charpoly_map, map_adjMatrix_eq]
    have hchar : (G.adjMatrix ℝ).charpoly = (Polynomial.X - Polynomial.C θ₀) *
        (Polynomial.X - Polynomial.C θ) ^ G.eigenvalueMultiplicity θ *
        (Polynomial.X - Polynomial.C θ') ^ G.eigenvalueMultiplicity θ' := by
      rw [h.charpoly_eq]; rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; ring
    have hsplit : (Polynomial.X - Polynomial.C θ) ^ G.eigenvalueMultiplicity θ =
        (Polynomial.X - Polynomial.C θ) *
          (Polynomial.X - Polynomial.C θ) ^ (G.eigenvalueMultiplicity θ - 1) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hm_pos, pow_add, pow_one]
    rw [hQ_charpoly, hchar, hsplit] at hmul
    exact mul_left_cancel₀ (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)) (by rw [hmul]; ring)
  let r_Q : ℚ[X] := R_Q %ₘ Q_Q.charpoly
  have hdeg_q : Q_Q.charpoly.natDegree = 2 := by simp
  have hr_deg : r_Q.natDegree < 2 := hdeg_q ▸ Polynomial.natDegree_modByMonic_lt R_Q
    Q_Q.charpoly_monic fun h1 ↦ by rw [h1, Polynomial.natDegree_one] at hdeg_q; omega
  have hr_lin : r_Q = Polynomial.C (r_Q.coeff 1) * Polynomial.X + Polynomial.C (r_Q.coeff 0) := by
    ext n; rcases n with _ | _ | n
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r_Q.natDegree < n + 2)]
  have hR_eval : ∀ t : ℝ, Q.charpoly.eval t = 0 →
      (R_Q.map (Rat.castHom ℝ)).eval t = (r_Q.coeff 1 : ℝ) * t + (r_Q.coeff 0 : ℝ) := fun t ht ↦ by
    have hev := congrArg (fun p ↦ (p.map (Rat.castHom ℝ)).eval t)
      (Polynomial.modByMonic_add_div R_Q Q_Q.charpoly)
    rw [show R_Q %ₘ Q_Q.charpoly = r_Q from rfl, Polynomial.map_add, Polynomial.map_mul, hq_map,
      hr_lin, Polynomial.eval_add, Polynomial.eval_mul, ht, zero_mul, add_zero] at hev
    simpa using hev.symm
  have hev_θ : (r_Q.coeff 1 : ℝ) * θ + (r_Q.coeff 0 : ℝ) = 0 := by
    rw [← hR_eval θ (by rw [hQ_charpoly]; simp), hR_real]
    simp [zero_pow (by omega : G.eigenvalueMultiplicity θ - 1 ≠ 0)]
  have hev_θ₀ : (r_Q.coeff 1 : ℝ) * θ₀ + (r_Q.coeff 0 : ℝ) ≠ 0 := by
    rw [← hR_eval θ₀ (by rw [hQ_charpoly]; simp), hR_real]
    have ⟨hθ_ne_θ₀, h0θ'⟩ : θ ≠ θ₀ ∧ θ₀ ≠ θ' :=
      hpair.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h.lt_right.ne, h2 ▸ (h.lt_left.trans h.lt_right).ne'⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ (h.lt_left.trans h.lt_right).ne, h2 ▸ h.lt_right.ne'⟩)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hθ_ne_θ₀.symm))
      (pow_ne_zero _ (sub_ne_zero.mpr h0θ'))
  have hu_ne : r_Q.coeff 1 ≠ 0 := fun hu0 ↦ by
    rw [hu0, Rat.cast_zero, zero_mul, zero_add] at hev_θ hev_θ₀; exact hev_θ₀ hev_θ
  let qθ : ℚ := -(r_Q.coeff 0) / (r_Q.coeff 1)
  have hqθ : θ = (qθ : ℝ) := by
    simp only [qθ, Rat.cast_div, Rat.cast_neg]
    exact eq_div_of_mul_eq (Rat.cast_ne_zero.mpr hu_ne) (by linarith)
  let q₀ : ℚ := (k₁₁ : ℚ) + (k₂₂ : ℚ) - qθ
  have hq₀ : θ₀ = (q₀ : ℝ) := by
    simp only [q₀, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast, ← hqθ]; linarith
  have hm'_pos : 0 < G.eigenvalueMultiplicity θ' :=
    hpair.elim (fun ⟨_, h2⟩ ↦ h2 ▸ h.eigenvalueMultiplicity_θ₂_pos)
      (fun ⟨_, h2⟩ ↦ h2 ▸ h.eigenvalueMultiplicity_θ₁_pos)
  have htr' : θ₀ + (G.eigenvalueMultiplicity θ : ℝ) * θ +
      (G.eigenvalueMultiplicity θ' : ℝ) * θ' = 0 := by
    have htr_G := h.trace_eq; rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> linarith
  let q' : ℚ := -(q₀ + (G.eigenvalueMultiplicity θ : ℚ) * qθ) /
    (G.eigenvalueMultiplicity θ' : ℚ)
  have hq' : θ' = (q' : ℝ) := by
    simp only [q', Rat.cast_div, Rat.cast_neg, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      ← hq₀, ← hqθ]
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hm'_pos.ne') (by linarith)
  have hroot : ∀ r ∈ G.spectrumMultiset, ((G.adjMatrix ℝ).charpoly).IsRoot r := fun r hr ↦
    (G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero r).mp hr
  have hθ_mem : θ ∈ G.spectrumMultiset :=
    by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact h.mem_θ₁; exact h.mem_θ₂]
  have hθ'_mem : θ' ∈ G.spectrumMultiset :=
    by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact h.mem_θ₂; exact h.mem_θ₁]
  obtain ⟨z₀, hz₀⟩ := isInteger_of_isRoot_charpoly_adjMatrix (hq₀ ▸ hroot θ₀ h.mem_θ₀)
  obtain ⟨zθ, hzθ⟩ := isInteger_of_isRoot_charpoly_adjMatrix (hqθ ▸ hroot θ hθ_mem)
  obtain ⟨z', hz'⟩ := isInteger_of_isRoot_charpoly_adjMatrix (hq' ▸ hroot θ' hθ'_mem)
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨z₀, zθ, z', hq₀.trans hz₀, h1 ▸ hqθ.trans hzθ, h2 ▸ hq'.trans hz'⟩
  · exact ⟨z₀, z', zθ, hq₀.trans hz₀, h2 ▸ hq'.trans hz', h1 ▸ hqθ.trans hzθ⟩

/-- **Cheng–Gavrilyuk–Greaves–Koolen theorem**: let `G` be a non-bipartite biregular graph with
three distinct eigenvalues `θ₀ > θ₁ > θ₂`, distinct degrees `k₁ ≠ k₂`, and `2 × 2` equitable
degree-quotient matrix `Q = ![![k₁₁, k₁₂], ![k₂₁, k₂₂]]`. Then:
1. `θ₀, θ₁, θ₂` are integers;
2. `Q` has eigenvalues `θ₀` and `θ ∈ {θ₁, θ₂}`;
3. letting `θ'` be the complementary eigenvalue in `{θ₁, θ₂}`,
   `√(k₁ + θ₁ θ₂) * √(k₂ + θ₁ θ₂) = -θ * (θ' + 1)`;
4. if `k₁₁ = 0` or `k₂₂ = 0`, then `θ = θ₂`. -/
theorem HasThreeEigenvalues.biregular_quotient_spec [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ} (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂)
    (hnb : ¬ G.Colorable 2) {k₁ k₂ : ℕ} (hkne : k₁ ≠ k₂) (hdeg : G.degreeSet = {k₁, k₂})
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℕ}
    (heq : Matrix.IsEquitablePartition (fun x ↦ if G.degree x = k₁ then (0 : Fin 2) else 1)
      ![![(k₁₁ : ℝ), (k₁₂ : ℝ)], ![(k₂₁ : ℝ), (k₂₂ : ℝ)]] (G.adjMatrix ℝ)) :
    (∃ z₀ z₁ z₂ : ℤ, θ₀ = z₀ ∧ θ₁ = z₁ ∧ θ₂ = z₂) ∧
    ∃ θ θ' : ℝ, ((θ = θ₁ ∧ θ' = θ₂) ∨ (θ = θ₂ ∧ θ' = θ₁)) ∧
      Matrix.charpoly (![![(k₁₁ : ℝ), (k₁₂ : ℝ)], ![(k₂₁ : ℝ), (k₂₂ : ℝ)]] :
        Matrix (Fin 2) (Fin 2) ℝ) =
        (Polynomial.X - Polynomial.C θ₀) * (Polynomial.X - Polynomial.C θ) ∧
      Real.sqrt ((k₁ : ℝ) + θ₁ * θ₂) * Real.sqrt ((k₂ : ℝ) + θ₁ * θ₂) = -θ * (θ' + 1) ∧
      ((k₁₁ = 0 ∨ k₂₂ = 0) → θ = θ₂) := by
  obtain ⟨hπ_surj, hk12_pos, θ, θ', hpair, hQ_charpoly, hα_prod, hzero_diag, htr⟩ :=
    biregular_quotient_charpoly_and_prod h hkne hdeg heq
  have hm1 : G.eigenvalueMultiplicity θ ≠ 1 := biregular_eigenvalueMultiplicity_ne_one h hnb
    hπ_surj heq (by simpa using hk12_pos) hpair hQ_charpoly
  exact ⟨biregular_eigenvalues_int_of_mult_ne_one h hπ_surj heq hpair hQ_charpoly htr hm1,
    θ, θ', hpair, hQ_charpoly, hα_prod, hzero_diag⟩

end BiregularThreeEigenvalues

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma spectrumMultiset_pathGraph_three :
    (pathGraph 3).spectrumMultiset = {Real.sqrt 2, 0, -Real.sqrt 2} := by
  have hpoly : ((pathGraph 3).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
        ((Polynomial.X - Polynomial.C (0 : ℝ)) *
          (Polynomial.X - Polynomial.C (-Real.sqrt 2))) := by
    rw [charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly, Fintype.card_fin]
    have hs : (pathGraph 3).signedAdjCharpoly ℝ = -Polynomial.X ^ 3 + 2 * Polynomial.X := by
      simpa [signedAdjCharpoly_map] using
        congrArg (Polynomial.map (Int.castRingHom ℝ)) signedAdjCharpoly_pathGraph_three
    have h2 : Polynomial.C (Real.sqrt 2) ^ 2 = (2 : ℝ[X]) := by
      rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
    rw [hs]; simp only [map_zero, map_neg, sub_zero, sub_neg_eq_add]
    calc (-1 : ℝ[X]) ^ 3 * (-Polynomial.X ^ 3 + 2 * Polynomial.X)
        = Polynomial.X ^ 3 - Polynomial.C (Real.sqrt 2) ^ 2 * Polynomial.X := by rw [h2]; ring
      _ = _ := by ring
  rw [spectrumMultiset_def, hpoly,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

/-- Positive witness: `pathGraph 3` is connected with three distinct eigenvalues `√2 > 0 > -√2`. -/
theorem hasThreeEigenvalues_pathGraph_three :
    (pathGraph 3).HasThreeEigenvalues (Real.sqrt 2) 0 (-Real.sqrt 2) := by
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hconn : (pathGraph 3).Connected := ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact Reachable.refl _ | exact h01.reachable | exact h12.reachable
            | exact h01.symm.reachable | exact h12.symm.reachable
            | exact h01.reachable.trans h12.reachable
            | exact h12.symm.reachable.trans h01.symm.reachable⟩
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hconn, neg_lt_zero.mpr hpos, hpos, ?_, ?_, ?_, ?_⟩ <;>
    simp [spectrumMultiset_pathGraph_three]

/-- Positive witness: `pathGraph 3` is biregular (with vertex degrees `1` and `2`). -/
theorem isBiregular_pathGraph_three : (pathGraph 3).IsBiregular := by
  rw [isBiregular_iff, degreeSet_def]; decide

/-- Negative witness: `K₃` (`⊤ : SimpleGraph (Fin 3)`) does not have three distinct eigenvalues. -/
theorem not_hasThreeEigenvalues_top_fin_three (θ₀ θ₁ θ₂ : ℝ) :
    ¬ (⊤ : SimpleGraph (Fin 3)).HasThreeEigenvalues θ₀ θ₁ θ₂ :=
  not_hasThreeEigenvalues_top

/-- Negative witness: `K₃` (`⊤ : SimpleGraph (Fin 3)`) is not biregular. -/
theorem not_isBiregular_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsBiregular := by
  rw [isBiregular_iff, degreeSet_def]; decide

end Witnesses

end SimpleGraph
