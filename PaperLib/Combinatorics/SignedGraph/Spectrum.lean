/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Simple
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Spectral Theory, Switching Invariants, and Spectral Symmetry of Signed Simple Graphs

This module develops the real adjacency spectral theory, switching-isomorphism invariants,
negation identities, parity characterizations of spectral symmetry, bipartite sign-symmetry, and
disjoint-sum spectra of finite signed simple graphs `SimpleGraph.SignedGraph V`, following the
classical framework of Harary (1954), Zaslavsky (1982), and Brouwer–Haemers (2012).

## Main declarations

* **Real spectral splitting & eigenvalues**: `SimpleGraph.SignedGraph.splits_charpoly`,
  `SimpleGraph.SignedGraph.spectrumMultiset_eq_eigenvalues₀`,
  `SimpleGraph.SignedGraph.charpoly_eq_prod_spectrumMultiset`,
  `SimpleGraph.SignedGraph.card_spectrumMultiset`.
* **Cospectrality characterizations**: `SimpleGraph.SignedGraph.AreCospectral.refl`,
  `SimpleGraph.SignedGraph.AreCospectral.symm`, `SimpleGraph.SignedGraph.AreCospectral.trans`,
  `SimpleGraph.SignedGraph.AreCospectral.card_eq`,
  `SimpleGraph.SignedGraph.areCospectral_iff_charpoly_eq`,
  `SimpleGraph.SignedGraph.areCospectral_iff_charpolyRing_int`,
  `SimpleGraph.SignedGraph.areCospectral_toAllPos_iff`.
* **Switching invariance, induced restriction & negative-triangle degrees**:
  `SimpleGraph.SignedGraph.SignedIso.charpolyRing_eq`,
  `SimpleGraph.SignedGraph.SignedIso.charpoly_eq`,
  `SimpleGraph.SignedGraph.SignedIso.areCospectral`,
  `SimpleGraph.SignedGraph.IsSignedIso.charpoly_eq`,
  `SimpleGraph.SignedGraph.IsSignedIso.areCospectral`,
  `SimpleGraph.SignedGraph.charpolyRing_switchBy`, `SimpleGraph.SignedGraph.charpoly_switchBy`,
  `SimpleGraph.SignedGraph.IsSwitchingEquiv.charpoly_eq`,
  `SimpleGraph.SignedGraph.IsSwitchingEquiv.areCospectral`,
  `SimpleGraph.SignedGraph.IsSwitchingIso.charpoly_eq`,
  `SimpleGraph.SignedGraph.IsSwitchingIso.areCospectral`,
  `SimpleGraph.SignedGraph.IsSwitchingIso.spectrumMultiset_eq`,
  `SimpleGraph.SignedGraph.IsSwitchingIso.hasSymmetricSpectrum_iff`,
  `SimpleGraph.SignedGraph.SignedIso.induce`,
  `SimpleGraph.SignedGraph.IsSwitchingIso.exists_iso_and_induce`,
  `SimpleGraph.SignedGraph.negTriangleDegree`,
  `SimpleGraph.SignedGraph.SignedIso.negTriangleDegree_eq`,
  `SimpleGraph.SignedGraph.negTriangleDegree_switchBy`,
  `SimpleGraph.SignedGraph.IsSwitchingEquiv.negTriangleDegree_eq`,
  `SimpleGraph.SignedGraph.IsSwitchingIso.exists_equiv_negTriangleDegree_eq`.
* **Negation, polynomial parity, sign-symmetry, bipartiteness & disjoint sums**:
  `SimpleGraph.SignedGraph.charpoly_neg`, `SimpleGraph.SignedGraph.spectrumMultiset_neg`,
  `SimpleGraph.SignedGraph.hasSymmetricSpectrum_iff_areCospectral_neg`,
  `SimpleGraph.SignedGraph.hasSymmetricSpectrum_iff_charpoly_comp_neg`,
  `SimpleGraph.SignedGraph.hasSymmetricSpectrum_iff_coeff_eq_zero`,
  `SimpleGraph.SignedGraph.IsSignSymmetric.hasSymmetricSpectrum`,
  `SimpleGraph.SignedGraph.isSwitchingEquiv_neg_of_isBipartite`,
  `SimpleGraph.SignedGraph.isSignSymmetric_of_isBipartite`,
  `SimpleGraph.SignedGraph.hasSymmetricSpectrum_of_isBipartite`,
  `SimpleGraph.SignedGraph.hasSymmetricSpectrum_toAllPos_iff_isBipartite`,
  `SimpleGraph.SignedGraph.charpoly_sum`, `SimpleGraph.SignedGraph.spectrumMultiset_sum`,
  `SimpleGraph.SignedGraph.hasSymmetricSpectrum_toAllPos_cycleGraph_four`,
  `SimpleGraph.SignedGraph.not_hasSymmetricSpectrum_toAllPos_top_fin_three`.

## References

* Farzaneh Ramezani, *Some non-sign-symmetric signed graphs with symmetric spectrum*,
  arXiv:1909.06821 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

namespace SignedGraph

/-! ### 1. Real Spectral Splitting, Eigenvalues, and Cospectrality Characterizations -/

section RealSpectrumAndCospectrality

variable {V W X : Type*}

private theorem roots_prod_map_X_sub_C (M : Multiset ℝ) :
    ((M.map fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ).prod).roots = M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have hmonic : ((M.map fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ).prod).Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun μ _ ↦ Polynomial.monic_X_sub_C μ
    rw [Multiset.map_cons, Multiset.prod_cons,
      Polynomial.roots_mul (((Polynomial.monic_X_sub_C a).mul hmonic).ne_zero),
      Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

/-- The real characteristic polynomial of any finite signed simple graph splits into linear
factors over `ℝ`. -/
theorem splits_charpoly (S : SignedGraph V) [Fintype V] : S.charpoly.Splits := by
  classical
  rw [S.charpoly_eq_charpoly, S.isHermitian_adjMatrix_real.charpoly_eq]
  exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C _

/-- The real spectrum multiset of `S` coincides with the multiset of sorted Hermitian eigenvalues
`S.isHermitian_adjMatrix_real.eigenvalues₀`. -/
theorem spectrumMultiset_eq_eigenvalues₀ (S : SignedGraph V) [Fintype V] [DecidableEq V] :
    S.spectrumMultiset = Finset.univ.val.map S.isHermitian_adjMatrix_real.eigenvalues₀ := by
  rw [spectrumMultiset_def, S.charpoly_eq_charpoly]
  simpa using S.isHermitian_adjMatrix_real.roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `S.charpoly` over `ℝ` into linear factors over `S.spectrumMultiset`. -/
theorem charpoly_eq_prod_spectrumMultiset (S : SignedGraph V) [Fintype V] :
    S.charpoly = (S.spectrumMultiset.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
  have hlead := S.splits_charpoly.eq_prod_roots
  rw [S.monic_charpoly.leadingCoeff, map_one, one_mul, ← spectrumMultiset_def] at hlead
  exact hlead

/-- A finite signed simple graph on `V` has exactly `Fintype.card V` real eigenvalues counted with
multiplicity. -/
@[simp, grind =]
theorem card_spectrumMultiset (S : SignedGraph V) [Fintype V] :
    S.spectrumMultiset.card = Fintype.card V := by
  classical
  rw [spectrumMultiset_eq_eigenvalues₀, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin]

/-- Cospectrality of finite signed simple graphs is reflexive. -/
@[refl]
theorem AreCospectral.refl (S : SignedGraph V) [Fintype V] : S.AreCospectral S :=
  (areCospectral_def S S).mpr rfl

/-- Cospectrality of finite signed simple graphs is symmetric. -/
@[symm]
theorem AreCospectral.symm {S₁ : SignedGraph V} {S₂ : SignedGraph W} [Fintype V] [Fintype W]
    (h : S₁.AreCospectral S₂) : S₂.AreCospectral S₁ :=
  (areCospectral_def S₂ S₁).mpr ((areCospectral_def S₁ S₂).mp h).symm

/-- Cospectrality of finite signed simple graphs is transitive. -/
@[trans]
theorem AreCospectral.trans {S₁ : SignedGraph V} {S₂ : SignedGraph W} {S₃ : SignedGraph X}
    [Fintype V] [Fintype W] [Fintype X] (h₁₂ : S₁.AreCospectral S₂)
    (h₂₃ : S₂.AreCospectral S₃) : S₁.AreCospectral S₃ :=
  (areCospectral_def S₁ S₃).mpr (((areCospectral_def S₁ S₂).mp h₁₂).trans
    ((areCospectral_def S₂ S₃).mp h₂₃))

/-- Cospectral finite signed simple graphs have the same number of vertices. -/
theorem AreCospectral.card_eq {S₁ : SignedGraph V} {S₂ : SignedGraph W} [Fintype V] [Fintype W]
    (h : S₁.AreCospectral S₂) : Fintype.card V = Fintype.card W := by
  simpa only [card_spectrumMultiset] using congrArg Multiset.card ((areCospectral_def S₁ S₂).mp h)

/-- Two finite signed simple graphs are cospectral if and only if their real characteristic
polynomials coincide. -/
theorem areCospectral_iff_charpoly_eq {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] :
    S₁.AreCospectral S₂ ↔ S₁.charpoly = S₂.charpoly := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [areCospectral_def, spectrumMultiset_def,
    spectrumMultiset_def, h]⟩
  rw [S₁.charpoly_eq_prod_spectrumMultiset, S₂.charpoly_eq_prod_spectrumMultiset,
    (areCospectral_def S₁ S₂).mp h]

/-- Two finite signed simple graphs are cospectral if and only if their integer characteristic
polynomials coincide. -/
theorem areCospectral_iff_charpolyRing_int {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] :
    S₁.AreCospectral S₂ ↔ S₁.charpolyRing ℤ = S₂.charpolyRing ℤ := by
  rw [areCospectral_iff_charpoly_eq, charpoly_def, charpoly_def,
    ← S₁.charpolyRing_map (Int.castRingHom ℝ), ← S₂.charpolyRing_map (Int.castRingHom ℝ)]
  exact (Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective).eq_iff

/-- On an all-positive signed graph `G.toAllPos`, `SignedGraph.spectrumMultiset` agrees with
`SimpleGraph.spectrumMultiset`. -/
@[simp, grind =]
theorem spectrumMultiset_toAllPos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.toAllPos.spectrumMultiset = G.spectrumMultiset := by
  rw [spectrumMultiset_def, charpoly_toAllPos G, SimpleGraph.spectrumMultiset_def]

/-- All-positive signed graphs `G.toAllPos` and `H.toAllPos` are cospectral as signed graphs if and
only if `G` and `H` are cospectral as unsigned simple graphs. -/
@[simp, grind =]
theorem areCospectral_toAllPos_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.toAllPos.AreCospectral H.toAllPos ↔ G.AreCospectral H := by
  rw [areCospectral_iff_charpoly_eq, charpoly_toAllPos G, charpoly_toAllPos H,
    SimpleGraph.areCospectral_def]

end RealSpectrumAndCospectrality

/-! ### 2. Switching Invariance, Induced Restriction, and Negative-Triangle Degrees -/

section SwitchingInvariants

variable {V W : Type*}

private theorem SignedIso.reindex_adjMatrix {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    (φ : SignedIso S₁ S₂) (R : Type*) [Ring R] :
    (S₁.adjMatrix R).reindex φ.toIso.toEquiv φ.toIso.toEquiv = S₂.adjMatrix R := by
  ext w₁ w₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases h : S₂.ground.Adj w₁ w₂
  · have h' : S₁.ground.Adj (φ.symm w₁) (φ.symm w₂) := φ.symm.map_adj_iff.mpr h
    change S₁.adjMatrix R (φ.symm w₁) (φ.symm w₂) = S₂.adjMatrix R w₁ w₂
    rw [S₁.adjMatrix_apply_of_adj R h', S₂.adjMatrix_apply_of_adj R h, φ.symm.map_edgeSign h]
  · have h' : ¬S₁.ground.Adj (φ.symm w₁) (φ.symm w₂) :=
      fun hadj ↦ h (φ.symm.map_adj_iff.mp hadj)
    change S₁.adjMatrix R (φ.symm w₁) (φ.symm w₂) = S₂.adjMatrix R w₁ w₂
    rw [S₁.adjMatrix_apply_of_not_adj R h', S₂.adjMatrix_apply_of_not_adj R h]

/-- A signed isomorphism preserves the characteristic polynomial over every commutative ring `R`. -/
theorem SignedIso.charpolyRing_eq {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] (φ : SignedIso S₁ S₂) (R : Type*) [CommRing R] :
    S₁.charpolyRing R = S₂.charpolyRing R := by
  classical
  rw [S₁.charpolyRing_eq_charpoly R, S₂.charpolyRing_eq_charpoly R, ← φ.reindex_adjMatrix R,
    Matrix.charpoly_reindex]

/-- A signed isomorphism preserves the real characteristic polynomial. -/
theorem SignedIso.charpoly_eq {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] (φ : SignedIso S₁ S₂) :
    S₁.charpoly = S₂.charpoly :=
  φ.charpolyRing_eq ℝ

/-- Signed-isomorphic finite signed simple graphs are cospectral. -/
theorem SignedIso.areCospectral {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] (φ : SignedIso S₁ S₂) :
    S₁.AreCospectral S₂ :=
  areCospectral_iff_charpoly_eq.mpr φ.charpoly_eq

/-- Existence of a signed isomorphism implies equality of real characteristic polynomials. -/
theorem IsSignedIso.charpoly_eq {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] (h : S₁.IsSignedIso S₂) :
    S₁.charpoly = S₂.charpoly :=
  let ⟨φ⟩ := h; φ.charpoly_eq

/-- Signed-isomorphic finite signed simple graphs are cospectral. -/
theorem IsSignedIso.areCospectral {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] (h : S₁.IsSignedIso S₂) :
    S₁.AreCospectral S₂ :=
  let ⟨φ⟩ := h; φ.areCospectral

/-- Potential switching preserves `charpolyRing R` over every commutative ring `R`. -/
@[simp, grind =]
theorem charpolyRing_switchBy (S : SignedGraph V) (η : V → ℤˣ) (R : Type*) [CommRing R]
    [Fintype V] :
    (S.switchBy η).charpolyRing R = S.charpolyRing R := by
  classical
  rw [charpolyRing_eq_charpoly, charpolyRing_eq_charpoly, S.adjMatrix_switchBy η R,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun x : V ↦ (η x : R) * (η x : R)) = fun _ ↦ 1 := by
    funext x
    have hsq := congrArg (Int.cast (R := R) ∘ Units.val) (Int.units_mul_self (η x))
    simpa only [Function.comp_apply, Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one]
      using hsq
  rw [hdiag, Matrix.diagonal_one, Matrix.one_mul]

/-- Potential switching preserves the real characteristic polynomial `charpoly`. -/
@[simp, grind =]
theorem charpoly_switchBy (S : SignedGraph V) (η : V → ℤˣ) [Fintype V] :
    (S.switchBy η).charpoly = S.charpoly :=
  S.charpolyRing_switchBy η ℝ

/-- Switching-equivalent finite signed simple graphs have equal real characteristic polynomials. -/
theorem IsSwitchingEquiv.charpoly_eq {S₁ S₂ : SignedGraph V} [Fintype V]
    (h : S₁.IsSwitchingEquiv S₂) :
    S₁.charpoly = S₂.charpoly := by
  obtain ⟨η, rfl⟩ := h.exists_switchBy
  exact (S₁.charpoly_switchBy η).symm

/-- Switching-equivalent finite signed simple graphs are cospectral. -/
theorem IsSwitchingEquiv.areCospectral {S₁ S₂ : SignedGraph V} [Fintype V]
    (h : S₁.IsSwitchingEquiv S₂) :
    S₁.AreCospectral S₂ :=
  areCospectral_iff_charpoly_eq.mpr h.charpoly_eq

/-- Switching-isomorphic finite signed simple graphs have equal real characteristic polynomials. -/
theorem IsSwitchingIso.charpoly_eq {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] (h : S₁.IsSwitchingIso S₂) :
    S₁.charpoly = S₂.charpoly := by
  obtain ⟨_, hiso, hsw⟩ := h
  exact hiso.charpoly_eq.trans hsw.charpoly_eq

/-- Switching-isomorphic finite signed simple graphs are cospectral. -/
theorem IsSwitchingIso.areCospectral {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] (h : S₁.IsSwitchingIso S₂) :
    S₁.AreCospectral S₂ :=
  areCospectral_iff_charpoly_eq.mpr h.charpoly_eq

/-- Switching-isomorphic finite signed simple graphs have identical real spectrum multisets. -/
theorem IsSwitchingIso.spectrumMultiset_eq {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] (h : S₁.IsSwitchingIso S₂) :
    S₁.spectrumMultiset = S₂.spectrumMultiset :=
  (areCospectral_def S₁ S₂).mp h.areCospectral

/-- Spectral symmetry is invariant under switching isomorphism. -/
theorem IsSwitchingIso.hasSymmetricSpectrum_iff {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] (h : S₁.IsSwitchingIso S₂) :
    S₁.HasSymmetricSpectrum ↔ S₂.HasSymmetricSpectrum := by
  rw [hasSymmetricSpectrum_def, hasSymmetricSpectrum_def, h.spectrumMultiset_eq]

/-- Restrict a signed isomorphism `φ : SignedIso S₁ S₂` to induced signed subgraphs on vertex sets
`s : Set V` and `t : Set W` satisfying `∀ v, v ∈ s ↔ φ v ∈ t`. -/
@[expose] def SignedIso.induce {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂)
    (s : Set V) (t : Set W) (hst : ∀ v, v ∈ s ↔ φ v ∈ t) :
    SignedIso (S₁.induce s) (S₂.induce t) where
  toIso :=
    { toFun := fun u ↦ ⟨φ u.val, (hst u.val).mp u.property⟩
      invFun := fun w ↦ ⟨φ.symm w.val, (hst (φ.symm w.val)).mpr (by simp)⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.val)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.val)
      map_rel_iff' := φ.map_adj_iff }
  map_edgeSign' h := φ.map_edgeSign h

theorem SignedIso.induce_def {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂)
    (s : Set V) (t : Set W) (hst : ∀ v, v ∈ s ↔ φ v ∈ t) :
    φ.induce s t hst =
      { toIso :=
          { toFun := fun u ↦ ⟨φ u.val, (hst u.val).mp u.property⟩
            invFun := fun w ↦ ⟨φ.symm w.val, (hst (φ.symm w.val)).mpr (by simp)⟩
            left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.val)
            right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.val)
            map_rel_iff' := φ.map_adj_iff }
        map_edgeSign' := fun h ↦ φ.map_edgeSign h } :=
  rfl

@[simp, grind =]
theorem SignedIso.induce_apply {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂)
    (s : Set V) (t : Set W) (hst : ∀ v, v ∈ s ↔ φ v ∈ t) (u : s) :
    φ.induce s t hst u = ⟨φ u.val, (hst u.val).mp u.property⟩ :=
  rfl

/-- Any switching isomorphism between `S₁` and `S₂` yields an underlying ground-graph isomorphism
`e : S₁.ground ≃g S₂.ground` along which every pair of corresponding subsets `s` and `t` induces
switching-isomorphic signed subgraphs. -/
theorem IsSwitchingIso.exists_iso_and_induce {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    (h : S₁.IsSwitchingIso S₂) :
    ∃ e : S₁.ground ≃g S₂.ground, ∀ (s : Set V) (t : Set W),
      (∀ v, v ∈ s ↔ e v ∈ t) → (S₁.induce s).IsSwitchingIso (S₂.induce t) := by
  obtain ⟨T, ⟨φ⟩, hsw⟩ := h
  let e : S₁.ground ≃g S₂.ground :=
    { toEquiv := φ.toIso.toEquiv
      map_rel_iff' := fun {u v} ↦ by rw [← hsw.ground_eq]; exact φ.toIso.map_rel_iff }
  exact ⟨e, fun s t hst ↦ ⟨T.induce t, ⟨φ.induce s t hst⟩, hsw.induce t⟩⟩

/-- Ordered negative-triangle degree of a vertex `v` in a finite signed simple graph `S`, counting
ordered pairs `(u, w) : V × V` that form a triangle `(v, u, w)` of negative sign product `-1`
(twice the number of unordered negative triangles incident to `v`). -/
@[expose] noncomputable def negTriangleDegree (S : SignedGraph V) [Fintype V] (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : V × V ↦
    ∃ (huv : S.ground.Adj v p.1) (huw : S.ground.Adj p.1 p.2) (hwv : S.ground.Adj p.2 v),
      S.edgeSign huv * S.edgeSign huw * S.edgeSign hwv = -1).card

theorem negTriangleDegree_def (S : SignedGraph V) [Fintype V] (v : V) :
    S.negTriangleDegree v = by
      classical
      exact (Finset.univ.filter fun p : V × V ↦
        ∃ (huv : S.ground.Adj v p.1) (huw : S.ground.Adj p.1 p.2) (hwv : S.ground.Adj p.2 v),
          S.edgeSign huv * S.edgeSign huw * S.edgeSign hwv = -1).card :=
  rfl

/-- A signed isomorphism preserves negative-triangle degrees of corresponding vertices. -/
@[simp, grind =]
theorem SignedIso.negTriangleDegree_eq {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    [Fintype V] [Fintype W] (φ : SignedIso S₁ S₂) (v : V) :
    S₂.negTriangleDegree (φ v) = S₁.negTriangleDegree v := by
  classical
  rw [negTriangleDegree_def, negTriangleDegree_def]
  symm
  refine Finset.card_equiv (Equiv.prodCongr φ.toIso.toEquiv φ.toIso.toEquiv) fun p ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply,
    RelIso.coe_fn_toEquiv, SignedIso.coe_toIso]
  constructor
  · rintro ⟨huv, huw, hwv, hprod⟩
    refine ⟨φ.map_adj_iff.mpr huv, φ.map_adj_iff.mpr huw, φ.map_adj_iff.mpr hwv, ?_⟩
    rw [φ.map_edgeSign huv, φ.map_edgeSign huw, φ.map_edgeSign hwv, hprod]
  · rintro ⟨huv, huw, hwv, hprod⟩
    refine ⟨φ.map_adj_iff.mp huv, φ.map_adj_iff.mp huw, φ.map_adj_iff.mp hwv, ?_⟩
    rwa [φ.edgeSign_map huv, φ.edgeSign_map huw, φ.edgeSign_map hwv] at hprod

/-- Potential switching preserves the negative-triangle degree of every vertex. -/
@[simp, grind =]
theorem negTriangleDegree_switchBy (S : SignedGraph V) [Fintype V] (η : V → ℤˣ) (v : V) :
    (S.switchBy η).negTriangleDegree v = S.negTriangleDegree v := by
  classical
  rw [negTriangleDegree_def, negTriangleDegree_def]
  congr 1; ext ⟨u, w⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ground_switchBy, edgeSign_switchBy]
  refine exists_congr fun huv ↦ exists_congr fun huw ↦ exists_congr fun hwv ↦ ?_
  have hcancel :
      (η v * S.edgeSign huv * η u) * (η u * S.edgeSign huw * η w) *
        (η w * S.edgeSign hwv * η v) =
      S.edgeSign huv * S.edgeSign huw * S.edgeSign hwv := by
    calc (η v * S.edgeSign huv * η u) * (η u * S.edgeSign huw * η w) *
          (η w * S.edgeSign hwv * η v)
      _ = (η v * η v) * (η u * η u) * (η w * η w) *
            (S.edgeSign huv * S.edgeSign huw * S.edgeSign hwv) := by ac_rfl
      _ = S.edgeSign huv * S.edgeSign huw * S.edgeSign hwv := by simp [Int.units_mul_self]
  rw [hcancel]

/-- Resigning at any vertex preserves the negative-triangle degree of every vertex. -/
@[simp, grind =]
theorem negTriangleDegree_resign (S : SignedGraph V) [Fintype V] (u v : V) :
    (S.resign u).negTriangleDegree v = S.negTriangleDegree v := by
  rw [resign_def, negTriangleDegree_switchBy]

/-- In an all-positive signed simple graph, every vertex has negative-triangle degree `0`. -/
@[simp, grind =]
theorem negTriangleDegree_toAllPos (G : SimpleGraph V) [Fintype V] (v : V) :
    G.toAllPos.negTriangleDegree v = 0 := by
  classical
  rw [negTriangleDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨u, w⟩ _ ⟨huv, huw, hwv, hprod⟩
  dsimp only [ground_toAllPos] at huv huw hwv
  rw [edgeSign_toAllPos G huv, edgeSign_toAllPos G huw, edgeSign_toAllPos G hwv] at hprod
  exact absurd (congrArg Units.val hprod) (by decide)

/-- Switching-equivalent finite signed simple graphs have identical negative-triangle degrees at
every vertex. -/
theorem IsSwitchingEquiv.negTriangleDegree_eq {S₁ S₂ : SignedGraph V} [Fintype V]
    (h : S₁.IsSwitchingEquiv S₂) (v : V) :
    S₁.negTriangleDegree v = S₂.negTriangleDegree v := by
  obtain ⟨η, rfl⟩ := h.exists_switchBy
  exact (S₁.negTriangleDegree_switchBy η v).symm

/-- Any switching isomorphism between finite signed simple graphs `S₁` and `S₂` induces a bijection
between vertices preserving negative-triangle degrees. -/
theorem IsSwitchingIso.exists_equiv_negTriangleDegree_eq {S₁ : SignedGraph V}
    {S₂ : SignedGraph W} [Fintype V] [Fintype W] (h : S₁.IsSwitchingIso S₂) :
    ∃ e : V ≃ W, ∀ v, S₂.negTriangleDegree (e v) = S₁.negTriangleDegree v := by
  obtain ⟨_, ⟨φ⟩, hsw⟩ := h
  exact ⟨φ.toIso.toEquiv, fun v ↦ (hsw.negTriangleDegree_eq (φ v)).symm.trans
    (φ.negTriangleDegree_eq v)⟩

end SwitchingInvariants

/-! ### 3. Sign Negation, Polynomial Parity, Sign-Symmetry, Bipartiteness, and Disjoint Sums -/

section NegationBipartiteAndSum

variable {V W : Type*}

private theorem neg_one_pow_mul_prod_comp_neg_X (M : Multiset ℝ) :
    (-1 : ℝ[X]) ^ M.card *
      ((M.map fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ).prod).comp (-Polynomial.X) =
      ((M.map Neg.neg).map fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    calc (-1 : ℝ[X]) ^ M.card * (-1) *
          ((-Polynomial.X - Polynomial.C a) *
            ((M.map fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ).prod).comp (-Polynomial.X))
      _ = ((-1 : ℝ[X]) * (-Polynomial.X - Polynomial.C a)) *
            ((-1 : ℝ[X]) ^ M.card *
              ((M.map fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ).prod).comp (-Polynomial.X)) := by
          ring
      _ = (Polynomial.X - Polynomial.C (-a)) *
            ((M.map Neg.neg).map fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ).prod := by
          rw [ih, map_neg]; ring
      _ = (((a ::ₘ M).map Neg.neg).map fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ).prod := by
          simp

/-- Characteristic polynomial of the global negation `-S`:
`(-S).charpoly = (-1) ^ |V| * S.charpoly(-X)`. -/
theorem charpoly_neg (S : SignedGraph V) [Fintype V] :
    (-S).charpoly = (-1) ^ Fintype.card V * S.charpoly.comp (-Polynomial.X) := by
  classical
  rw [charpoly_eq_charpoly, charpoly_eq_charpoly, adjMatrix_neg, Matrix.charpoly_neg]

/-- Global sign negation negates every eigenvalue in `S.spectrumMultiset`. -/
@[simp, grind =]
theorem spectrumMultiset_neg (S : SignedGraph V) [Fintype V] :
    (-S).spectrumMultiset = S.spectrumMultiset.map Neg.neg := by
  rw [spectrumMultiset_def, S.charpoly_neg, ← S.card_spectrumMultiset,
    S.charpoly_eq_prod_spectrumMultiset, neg_one_pow_mul_prod_comp_neg_X, roots_prod_map_X_sub_C]

/-- A finite signed simple graph has symmetric spectrum if and only if it is cospectral with its
global negation `-S`. -/
theorem hasSymmetricSpectrum_iff_areCospectral_neg (S : SignedGraph V) [Fintype V] :
    S.HasSymmetricSpectrum ↔ S.AreCospectral (-S) := by
  rw [hasSymmetricSpectrum_iff_map_neg, areCospectral_def, spectrumMultiset_neg, eq_comm]

/-- Polynomial sign-involution criterion for spectral symmetry: `S` has symmetric spectrum if and
only if `S.charpoly(-X) = (-1) ^ |V| * S.charpoly(X)`. -/
theorem hasSymmetricSpectrum_iff_charpoly_comp_neg (S : SignedGraph V) [Fintype V] :
    S.HasSymmetricSpectrum ↔
      S.charpoly.comp (-Polynomial.X) = (-1) ^ Fintype.card V * S.charpoly := by
  rw [hasSymmetricSpectrum_iff_areCospectral_neg, areCospectral_iff_charpoly_eq, charpoly_neg]
  have hinv : (-1 : ℝ[X]) ^ Fintype.card V * (-1 : ℝ[X]) ^ Fintype.card V = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc S.charpoly.comp (-Polynomial.X)
      _ = 1 * S.charpoly.comp (-Polynomial.X) := (one_mul _).symm
      _ = (-1) ^ Fintype.card V * ((-1) ^ Fintype.card V * S.charpoly.comp (-Polynomial.X)) := by
          rw [← mul_assoc, hinv]
      _ = (-1) ^ Fintype.card V * S.charpoly := by rw [← h]
  · rw [h, ← mul_assoc, hinv, one_mul]

/-- Coefficient-vanishing criterion for spectral symmetry: `S` has symmetric spectrum if and only
if `S.charpoly.coeff k = 0` whenever `Fintype.card V + k` is odd. -/
theorem hasSymmetricSpectrum_iff_coeff_eq_zero (S : SignedGraph V) [Fintype V] :
    S.HasSymmetricSpectrum ↔
      ∀ k : ℕ, ¬Even (Fintype.card V + k) → S.charpoly.coeff k = 0 := by
  rw [hasSymmetricSpectrum_iff_charpoly_comp_neg, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  refine forall_congr' fun k ↦ ?_
  have hrhs : ((-1 : ℝ[X]) ^ Fintype.card V * S.charpoly).coeff k =
      (-1 : ℝ) ^ Fintype.card V * S.charpoly.coeff k := by
    rw [show (-1 : ℝ[X]) ^ Fintype.card V = Polynomial.C ((-1 : ℝ) ^ Fintype.card V) by simp,
      Polynomial.coeff_C_mul]
  rw [Polynomial.comp_neg_X_coeff, hrhs]
  set c : ℝ := S.charpoly.coeff k
  rcases Nat.even_or_odd (Fintype.card V + k) with hpar | hpar
  · simp only [hpar, not_true_eq_false, IsEmpty.forall_iff, iff_true]
    rcases (Nat.even_add.mp hpar) with ⟨he₁, he₂⟩
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow, (he₂ hk).neg_one_pow]
    · have hn : Odd (Fintype.card V) :=
        Nat.not_even_iff_odd.mp fun hne ↦ Nat.not_even_iff_odd.mpr hk (he₁ hne)
      rw [hk.neg_one_pow, hn.neg_one_pow]
  · simp only [Nat.not_even_iff_odd.mpr hpar, not_false_eq_true, forall_true_left]
    have hmul : (-1 : ℝ) ^ Fintype.card V * (-1 : ℝ) ^ k = -1 := by
      rw [← pow_add, hpar.neg_one_pow]
    constructor
    · intro h
      have h' := congrArg ((-1 : ℝ) ^ Fintype.card V * ·) h
      have hsq : (-1 : ℝ) ^ Fintype.card V * (-1 : ℝ) ^ Fintype.card V = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [← mul_assoc, hmul, ← mul_assoc, hsq] at h'
      linarith
    · intro hc; simp [hc]

/-- Every finite sign-symmetric signed simple graph has a symmetric spectrum. -/
theorem IsSignSymmetric.hasSymmetricSpectrum {S : SignedGraph V} [Fintype V]
    (h : S.IsSignSymmetric) : S.HasSymmetricSpectrum :=
  (hasSymmetricSpectrum_iff_areCospectral_neg S).mpr h.areCospectral

/-- On a finite bipartite ground graph, every signed simple graph `S` is switching-equivalent to
its global negation `-S`. -/
theorem isSwitchingEquiv_neg_of_isBipartite {S : SignedGraph V} [Finite V]
    (h : S.ground.IsBipartite) : S.IsSwitchingEquiv (-S) := by
  obtain ⟨c⟩ := h
  let η : V → ℤˣ := fun v ↦ if c v = 0 then 1 else -1
  have hswitch : S.switchBy η = -S := by
    refine ext_edgeSign rfl fun u v h₁ _ ↦ ?_
    rw [S.edgeSign_switchBy η h₁, S.edgeSign_neg h₁]
    have hne : c u ≠ c v := c.valid h₁
    have hη : η u * η v = -1 := by
      dsimp only [η]
      rcases eq_or_ne (c u) 0 with hu | hu <;> rcases eq_or_ne (c v) 0 with hv | hv
      · exact absurd (hu.trans hv.symm) hne
      · simp [hu, hv]
      · simp [hu, hv]
      · exact absurd (by omega : c u = c v) hne
    calc η u * S.edgeSign h₁ * η v
      _ = (η u * η v) * S.edgeSign h₁ := by ac_rfl
      _ = -S.edgeSign h₁ := by rw [hη, neg_one_mul]
  rw [← hswitch]
  exact S.isSwitchingEquiv_of_switchBy η

/-- Every finite signed simple graph with a bipartite ground graph is sign-symmetric. -/
theorem isSignSymmetric_of_isBipartite {S : SignedGraph V} [Finite V]
    (h : S.ground.IsBipartite) : S.IsSignSymmetric :=
  (isSwitchingEquiv_neg_of_isBipartite h).isSwitchingIso

/-- Every finite signed simple graph with a bipartite ground graph has a symmetric spectrum. -/
theorem hasSymmetricSpectrum_of_isBipartite {S : SignedGraph V} [Fintype V]
    (h : S.ground.IsBipartite) : S.HasSymmetricSpectrum :=
  (isSignSymmetric_of_isBipartite h).hasSymmetricSpectrum

/-- An unsigned finite simple graph `G` has symmetric spectrum as `G.toAllPos` if and only if `G`
is bipartite (Sachs / Coulson–Rushbrooke theorem). -/
theorem hasSymmetricSpectrum_toAllPos_iff_isBipartite (G : SimpleGraph V) [Fintype V] :
    G.toAllPos.HasSymmetricSpectrum ↔ G.IsBipartite := by
  refine ⟨fun h ↦ ?_, fun h ↦ hasSymmetricSpectrum_of_isBipartite h⟩
  classical
  rw [G.isBipartite_iff_forall_trace_adjMatrix_odd_eq_zero]
  intro k hk
  have hcast : (((G.adjMatrix ℕ) ^ k).trace : ℝ) = ((G.adjMatrix ℝ) ^ k).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hmap : ((G.adjMatrix ℕ) ^ k).map (Nat.castRingHom ℝ) = (G.adjMatrix ℝ) ^ k := by
      rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
      congr 1
      ext a b
      by_cases hab : G.Adj a b <;> simp [hab]
    simpa using congrArg (fun M : Matrix V V ℝ ↦ M u u) hmap
  have hcount : ∀ μ : ℝ, G.eigenvalueMultiplicity (-μ) = G.eigenvalueMultiplicity μ := by
    intro μ
    have hm := (hasSymmetricSpectrum_def G.toAllPos).mp h μ
    rw [spectrumMultiset_toAllPos] at hm
    rw [SimpleGraph.eigenvalueMultiplicity_def, SimpleGraph.eigenvalueMultiplicity_def]
    exact hm.symm
  have htr : ((G.adjMatrix ℝ) ^ k).trace = 0 := by
    rw [G.trace_adjMatrix_pow_eq_sum_eigenvalueMultiplicity k]
    set s := ∑ μ ∈ G.spectrumMultiset.toFinset, μ ^ k * (G.eigenvalueMultiplicity μ : ℝ)
    have hneg : -s = s := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_equiv (Equiv.neg ℝ) (fun μ ↦ ?_) (fun μ _ ↦ ?_)
      · simp only [Multiset.mem_toFinset, Equiv.neg_apply,
          SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity, hcount μ]
      · simp only [Equiv.neg_apply, hk.neg_pow, hcount μ, neg_mul]
    linarith
  exact Nat.cast_eq_zero.mp (hcast.trans htr)

private theorem adjMatrix_sum (S₁ : SignedGraph V) (S₂ : SignedGraph W) (R : Type*) [Ring R] :
    (S₁.sum S₂).adjMatrix R = Matrix.fromBlocks (S₁.adjMatrix R) 0 0 (S₂.adjMatrix R) := by
  ext (u₁ | w₁) (u₂ | w₂)
  · by_cases h : S₁.ground.Adj u₁ u₂
    · have hs : (S₁.sum S₂).ground.Adj (.inl u₁) (.inl u₂) := sum_adj_inl.mpr h
      rw [(S₁.sum S₂).adjMatrix_apply_of_adj R hs, Matrix.fromBlocks_apply₁₁,
        S₁.adjMatrix_apply_of_adj R h]
      exact congrArg (Int.cast (R := R) ∘ Units.val) (edgeSign_sum_inl S₁ S₂ h)
    · have hs : ¬(S₁.sum S₂).ground.Adj (.inl u₁) (.inl u₂) := fun hadj ↦ h (sum_adj_inl.mp hadj)
      rw [(S₁.sum S₂).adjMatrix_apply_of_not_adj R hs, Matrix.fromBlocks_apply₁₁,
        S₁.adjMatrix_apply_of_not_adj R h]
  · rw [(S₁.sum S₂).adjMatrix_apply_of_not_adj R (not_adj_sum_inl_inr u₁ w₂),
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · rw [(S₁.sum S₂).adjMatrix_apply_of_not_adj R (fun hadj ↦ not_adj_sum_inl_inr u₂ w₁ hadj.symm),
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · by_cases h : S₂.ground.Adj w₁ w₂
    · have hs : (S₁.sum S₂).ground.Adj (.inr w₁) (.inr w₂) := sum_adj_inr.mpr h
      rw [(S₁.sum S₂).adjMatrix_apply_of_adj R hs, Matrix.fromBlocks_apply₂₂,
        S₂.adjMatrix_apply_of_adj R h]
      exact congrArg (Int.cast (R := R) ∘ Units.val) (edgeSign_sum_inr S₁ S₂ h)
    · have hs : ¬(S₁.sum S₂).ground.Adj (.inr w₁) (.inr w₂) := fun hadj ↦ h (sum_adj_inr.mp hadj)
      rw [(S₁.sum S₂).adjMatrix_apply_of_not_adj R hs, Matrix.fromBlocks_apply₂₂,
        S₂.adjMatrix_apply_of_not_adj R h]

/-- The real characteristic polynomial of a disjoint union `S₁.sum S₂` factors as the product of
the characteristic polynomials of `S₁` and `S₂`. -/
@[simp, grind =]
theorem charpoly_sum (S₁ : SignedGraph V) (S₂ : SignedGraph W) [Fintype V] [Fintype W] :
    (S₁.sum S₂).charpoly = S₁.charpoly * S₂.charpoly := by
  classical
  rw [(S₁.sum S₂).charpoly_eq_charpoly, S₁.charpoly_eq_charpoly, S₂.charpoly_eq_charpoly,
    adjMatrix_sum, Matrix.charpoly_fromBlocks_zero₁₂]

/-- The real spectrum multiset of a disjoint union `S₁.sum S₂` is the multiset sum of the spectra
of `S₁` and `S₂`. -/
@[simp, grind =]
theorem spectrumMultiset_sum (S₁ : SignedGraph V) (S₂ : SignedGraph W) [Fintype V] [Fintype W] :
    (S₁.sum S₂).spectrumMultiset = S₁.spectrumMultiset + S₂.spectrumMultiset := by
  rw [spectrumMultiset_def, charpoly_sum,
    Polynomial.roots_mul ((S₁.monic_charpoly.mul S₂.monic_charpoly).ne_zero),
    ← spectrumMultiset_def, ← spectrumMultiset_def]

/-! ### 4. Concrete Sanity Witnesses -/

/-- Sanity witness: the all-positive `4`-cycle `(cycleGraph 4).toAllPos` has a symmetric
spectrum. -/
theorem hasSymmetricSpectrum_toAllPos_cycleGraph_four :
    (cycleGraph 4).toAllPos.HasSymmetricSpectrum := by
  rw [hasSymmetricSpectrum_toAllPos_iff_isBipartite]
  exact ⟨(cycleGraph 4).recolorOfEquiv
    (Fintype.equivOfCardEq (by decide : Fintype.card Bool = Fintype.card (Fin 2)))
    (cycleGraph.bicoloring_of_even 4 (by decide))⟩

/-- Sanity witness: the all-positive triangle `+K₃` on `Fin 3` does not have a symmetric
spectrum. -/
theorem not_hasSymmetricSpectrum_toAllPos_top_fin_three :
    ¬((⊤ : SimpleGraph (Fin 3)).toAllPos).HasSymmetricSpectrum := by
  rw [hasSymmetricSpectrum_toAllPos_iff_isBipartite]
  exact not_colorable_two_top_fin_three

/-- Sanity witness: in the all-negative triangle `-K₃` on `Fin 3`, every vertex has ordered
negative-triangle degree `2`. -/
theorem negTriangleDegree_toAllNeg_top_fin_three (v : Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)).toAllNeg).negTriangleDegree v = 2 := by
  let S : SignedGraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).toAllNeg
  have hdec (u w : Fin 3) :
      (∃ (huv : S.ground.Adj v u) (huw : S.ground.Adj u w) (hwv : S.ground.Adj w v),
        S.edgeSign huv * S.edgeSign huw * S.edgeSign hwv = -1) ↔
        (v ≠ u ∧ u ≠ w ∧ w ≠ v) := by
    refine ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1.ne, h2.ne, h3.ne⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
    have huv : (⊤ : SimpleGraph (Fin 3)).Adj v u := h1
    have huw : (⊤ : SimpleGraph (Fin 3)).Adj u w := h2
    have hwv : (⊤ : SimpleGraph (Fin 3)).Adj w v := h3
    refine ⟨huv, huw, hwv, ?_⟩
    change ((⊤ : SimpleGraph (Fin 3)).toAllNeg).edgeSign huv *
      ((⊤ : SimpleGraph (Fin 3)).toAllNeg).edgeSign huw *
      ((⊤ : SimpleGraph (Fin 3)).toAllNeg).edgeSign hwv = -1
    rw [edgeSign_toAllNeg _ huv, edgeSign_toAllNeg _ huw, edgeSign_toAllNeg _ hwv]
    decide
  change S.negTriangleDegree v = 2
  rw [negTriangleDegree_def]
  have hcard :
      (by
        classical
        exact (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
          ∃ (huv : S.ground.Adj v p.1) (huw : S.ground.Adj p.1 p.2) (hwv : S.ground.Adj p.2 v),
            S.edgeSign huv * S.edgeSign huw * S.edgeSign hwv = -1).card) =
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ v ≠ p.1 ∧ p.1 ≠ p.2 ∧ p.2 ≠ v).card := by
    classical
    congr 1; ext ⟨u, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hdec u w
  rw [hcard]
  fin_cases v <;> decide

end NegationBipartiteAndSum

end SignedGraph

end SimpleGraph
