module

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Walk Generating Series, Johnson–Newman Theorem, and Generalized Cospectrality

Cospectrality, generalized cospectrality, spectral determination (DS/DGS), walk generating series,
main-angle weights, the Johnson–Newman characterization, disjoint-union component cancellation, and
generalized spectral invariants (traces, edge count, bipartiteness, bipartite `2K₂`-freeness).

## Main declarations

- `SimpleGraph.AreCospectral`, `SimpleGraph.AreGeneralizedCospectral`,
  `SimpleGraph.IsGeneralizedCospectralMate`, `SimpleGraph.IsDeterminedBySpectrum`,
  `SimpleGraph.IsDeterminedByGeneralizedSpectrum`.
- `SimpleGraph.adjWalkCount`, `SimpleGraph.walkGenSeries`, `SimpleGraph.mainAngleWeight`,
  `SimpleGraph.mainAngleWeight_ne_zero_iff_isMainEigenvalue`,
  `SimpleGraph.adjWalkCount_cast_eq_sum_mainAngleWeight`.
- `SimpleGraph.eval_charpoly_compl_eq_mul_one_add_sum_mainAngleWeight`,
  `SimpleGraph.AreCospectral.tfae_areGeneralizedCospectral`,
  `SimpleGraph.AreGeneralizedCospectral.mainEigenvalues_eq`,
  `SimpleGraph.AreGeneralizedCospectral.sum`, `SimpleGraph.AreGeneralizedCospectral.of_sum_left`.
- `SimpleGraph.isBipartite_iff_forall_trace_adjMatrix_odd_eq_zero`,
  `SimpleGraph.IsBipartite.isEmpty_twoK2Graph_embedding_iff`,
  `SimpleGraph.isDeterminedBySpectrum_bot`, `SimpleGraph.isDeterminedBySpectrum_top`,
  `SimpleGraph.not_areGeneralizedCospectral_completeBipartiteGraph_one_four`.
-/

public section
open scoped Matrix Polynomial PowerSeries
namespace SimpleGraph

private lemma map_adjMatrix_ringHom {V R S : Type*} [Semiring R] [Semiring S] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : R →+* S) : (G.adjMatrix R).map f = G.adjMatrix S := by
  ext i j; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp

private lemma map_adjMatrix_pow_ringHom {V R S : Type*} [Fintype V] [DecidableEq V] [Semiring R]
    [Semiring S] (G : SimpleGraph V) [DecidableRel G.Adj] (f : R →+* S) (k : ℕ) :
    ((G.adjMatrix R) ^ k).map f = (G.adjMatrix S) ^ k := by
  rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, map_adjMatrix_ringHom]

private lemma charpoly_adjMatrix_map {V R S : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [CommRing S] (G : SimpleGraph V) [DecidableRel G.Adj] (f : R →+* S) :
    (G.adjMatrix R).charpoly.map f = (G.adjMatrix S).charpoly := by
  rw [← Matrix.charpoly_map, map_adjMatrix_ringHom]

private lemma fromBlocks_diag_pow {V W R : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Semiring R] (A : Matrix V V R) (B : Matrix W W R) (k : ℕ) :
    (Matrix.fromBlocks A 0 0 B) ^ k = Matrix.fromBlocks (A ^ k) 0 0 (B ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

private def isoCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Gᶜ ≃g Hᶜ :=
  { toEquiv := e.toEquiv, map_rel_iff' := by simp [compl_adj, e.map_rel_iff] }

section Cospectrality
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

/-- Two finite simple graphs are **cospectral** if their real adjacency charpolys coincide. -/
def AreCospectral (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : Prop := (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly

theorem areCospectral_def (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    G.AreCospectral H ↔ (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := Iff.rfl

theorem AreCospectral.refl (G : SimpleGraph V) [DecidableRel G.Adj] : G.AreCospectral G := by
  rw [areCospectral_def]

@[symm] theorem AreCospectral.symm {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G.AreCospectral H) : H.AreCospectral G := by
  rw [areCospectral_def] at h ⊢; exact h.symm

@[trans] theorem AreCospectral.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hGH : G.AreCospectral H) (hHK : H.AreCospectral K) : G.AreCospectral K := by
  rw [areCospectral_def] at hGH hHK ⊢; exact hGH.trans hHK

theorem Iso.areCospectral {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) : G.AreCospectral H := e.charpoly_adjMatrix_eq ℝ

/-- Cospectrality is equivalent to equality of integer adjacency characteristic polynomials. -/
theorem areCospectral_iff_charpoly_int (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.AreCospectral H ↔ (G.adjMatrix ℤ).charpoly = (H.adjMatrix ℤ).charpoly := by
  rw [areCospectral_def, ← charpoly_adjMatrix_map G (Int.castRingHom ℝ),
    ← charpoly_adjMatrix_map H (Int.castRingHom ℝ)]
  exact (Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective).eq_iff

/-- Cospectrality is equivalent to equality of rational adjacency characteristic polynomials. -/
theorem areCospectral_iff_charpoly_rat (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.AreCospectral H ↔ (G.adjMatrix ℚ).charpoly = (H.adjMatrix ℚ).charpoly := by
  rw [areCospectral_def, ← charpoly_adjMatrix_map G (Rat.castHom ℝ),
    ← charpoly_adjMatrix_map H (Rat.castHom ℝ)]
  exact (Polynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective).eq_iff

/-- Cospectrality is equivalent to equality of real spectrum multisets. -/
theorem areCospectral_iff_spectrumMultiset_eq (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.AreCospectral H ↔ G.spectrumMultiset = H.spectrumMultiset := by
  refine ⟨fun h ↦ by rw [spectrumMultiset_def, spectrumMultiset_def, h], fun h ↦ ?_⟩
  rw [areCospectral_def]
  calc (G.adjMatrix ℝ).charpoly
      = (G.spectrumMultiset.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
          rw [G.charpoly_adjMatrix_real_eq_prod, G.spectrumMultiset_eq_map_adjEigenvalues,
            Multiset.map_map]; rfl
    _ = (H.spectrumMultiset.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by rw [h]
    _ = (H.adjMatrix ℝ).charpoly := by
          rw [H.charpoly_adjMatrix_real_eq_prod, H.spectrumMultiset_eq_map_adjEigenvalues,
            Multiset.map_map]; rfl

/-- Cospectral finite simple graphs have the same number of vertices. -/
theorem AreCospectral.card_eq {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G.AreCospectral H) : Fintype.card V = Fintype.card W := by
  simpa [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h

/-- Cospectral finite simple graphs have equal eigenvalue multiplicities at every `μ : ℝ`. -/
theorem AreCospectral.eigenvalueMultiplicity_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreCospectral H) (μ : ℝ) :
    G.eigenvalueMultiplicity μ = H.eigenvalueMultiplicity μ := by
  rw [eigenvalueMultiplicity_def, eigenvalueMultiplicity_def,
    (areCospectral_iff_spectrumMultiset_eq G H).mp h]

section CospectralSum
variable {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
/-- Disjoint unions preserve cospectrality. -/
theorem AreCospectral.sum (h₁ : G₁.AreCospectral H₁) (h₂ : G₂.AreCospectral H₂) :
    (G₁ ⊕g G₂).AreCospectral (H₁ ⊕g H₂) := by
  rw [areCospectral_def, charpoly_adjMatrix_sum, charpoly_adjMatrix_sum]
  rw [areCospectral_def] at h₁ h₂; rw [h₁, h₂]

/-- Left cancellation of a cospectral summand in a disjoint union. -/
theorem AreCospectral.of_sum_left (hsum : (G₁ ⊕g G₂).AreCospectral (H₁ ⊕g H₂))
    (h₁ : G₁.AreCospectral H₁) : G₂.AreCospectral H₂ := by
  rw [areCospectral_def] at h₁ ⊢
  rw [areCospectral_def, charpoly_adjMatrix_sum, charpoly_adjMatrix_sum, h₁] at hsum
  exact mul_left_cancel₀ (Matrix.charpoly_monic _).ne_zero hsum

/-- Right cancellation of a cospectral summand in a disjoint union. -/
theorem AreCospectral.of_sum_right (hsum : (G₁ ⊕g G₂).AreCospectral (H₁ ⊕g H₂))
    (h₂ : G₂.AreCospectral H₂) : G₁.AreCospectral H₁ := by
  rw [areCospectral_def] at h₂ ⊢
  rw [areCospectral_def, charpoly_adjMatrix_sum, charpoly_adjMatrix_sum, h₂] at hsum
  exact mul_right_cancel₀ (Matrix.charpoly_monic _).ne_zero hsum
end CospectralSum

/-- `G` and `H` are **generalized cospectral** if both `G, H` and `Gᶜ, Hᶜ` are cospectral. -/
def AreGeneralizedCospectral (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : Prop := G.AreCospectral H ∧ Gᶜ.AreCospectral Hᶜ

theorem areGeneralizedCospectral_def (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    G.AreGeneralizedCospectral H ↔ G.AreCospectral H ∧ Gᶜ.AreCospectral Hᶜ := Iff.rfl

@[grind =] theorem areGeneralizedCospectral_iff (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.AreGeneralizedCospectral H ↔ G.AreCospectral H ∧ Gᶜ.AreCospectral Hᶜ := Iff.rfl

theorem AreGeneralizedCospectral.areCospectral {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreGeneralizedCospectral H) :
    G.AreCospectral H := h.1

theorem AreGeneralizedCospectral.compl {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreGeneralizedCospectral H) :
    Gᶜ.AreGeneralizedCospectral Hᶜ := ⟨h.2, by simpa [compl_compl] using h.1⟩

/-- Complements `Gᶜ, Hᶜ` are generalized cospectral if and only if `G, H` are. -/
@[simp, grind =] theorem areGeneralizedCospectral_compl_iff (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Gᶜ.AreGeneralizedCospectral Hᶜ ↔ G.AreGeneralizedCospectral H :=
  ⟨fun h ↦ by simpa [compl_compl] using h.compl, AreGeneralizedCospectral.compl⟩

theorem AreGeneralizedCospectral.refl (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.AreGeneralizedCospectral G := ⟨.refl G, .refl Gᶜ⟩

@[symm] theorem AreGeneralizedCospectral.symm {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreGeneralizedCospectral H) :
    H.AreGeneralizedCospectral G := ⟨h.1.symm, h.2.symm⟩

@[trans] theorem AreGeneralizedCospectral.trans {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hGH : G.AreGeneralizedCospectral H) (hHK : H.AreGeneralizedCospectral K) :
    G.AreGeneralizedCospectral K := ⟨hGH.1.trans hHK.1, hGH.2.trans hHK.2⟩

/-- Isomorphic finite simple graphs are generalized cospectral. -/
theorem Iso.areGeneralizedCospectral {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    G.AreGeneralizedCospectral H := ⟨e.areCospectral, (isoCompl e).areCospectral⟩

/-- `H` is a **generalized cospectral mate** of `G` if `G, H` are generalized cospectral and `≇`. -/
def IsGeneralizedCospectralMate (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : Prop := G.AreGeneralizedCospectral H ∧ IsEmpty (G ≃g H)

theorem isGeneralizedCospectralMate_def (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.IsGeneralizedCospectralMate H ↔ G.AreGeneralizedCospectral H ∧ IsEmpty (G ≃g H) := Iff.rfl

@[grind =] theorem isGeneralizedCospectralMate_iff (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.IsGeneralizedCospectralMate H ↔ G.AreGeneralizedCospectral H ∧ IsEmpty (G ≃g H) := Iff.rfl

theorem IsGeneralizedCospectralMate.symm {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.IsGeneralizedCospectralMate H) :
    H.IsGeneralizedCospectralMate G := ⟨h.1.symm, ⟨fun e ↦ h.2.false e.symm⟩⟩

theorem IsGeneralizedCospectralMate.compl {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.IsGeneralizedCospectralMate H) :
    Gᶜ.IsGeneralizedCospectralMate Hᶜ :=
  ⟨h.1.compl, ⟨fun e ↦ h.2.false (by simpa [compl_compl] using isoCompl e)⟩⟩

/-- `G` is **determined by its spectrum** (DS) over canonical finite carriers `Fin m`. -/
def IsDeterminedBySpectrum (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ ⦃m : ℕ⦄ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], G.AreCospectral H → Nonempty (G ≃g H)

theorem isDeterminedBySpectrum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsDeterminedBySpectrum ↔ ∀ ⦃m : ℕ⦄ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      G.AreCospectral H → Nonempty (G ≃g H) := Iff.rfl

theorem IsDeterminedBySpectrum.nonempty_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.IsDeterminedBySpectrum)
    (h : G.AreCospectral H) : Nonempty (G ≃g H) := by
  classical
  have iso := H.overFinIso (rfl : Fintype.card W = Fintype.card W)
  exact ⟨(hG _ (h.trans iso.areCospectral)).some.trans iso.symm⟩

/-- Spectral determination (DS) is invariant under graph isomorphism. -/
theorem Iso.isDeterminedBySpectrum_iff {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) : G.IsDeterminedBySpectrum ↔ H.IsDeterminedBySpectrum :=
  ⟨fun hG _ K _ hHK ↦ ⟨e.symm.trans (hG K (e.areCospectral.trans hHK)).some⟩,
   fun hH _ K _ hGK ↦ ⟨e.trans (hH K (e.symm.areCospectral.trans hGK)).some⟩⟩

/-- `G` is **determined by its generalized spectrum** (DGS) over canonical carriers `Fin m`. -/
def IsDeterminedByGeneralizedSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ ⦃m : ℕ⦄ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    G.AreGeneralizedCospectral H → Nonempty (G ≃g H)

theorem isDeterminedByGeneralizedSpectrum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsDeterminedByGeneralizedSpectrum ↔ ∀ ⦃m : ℕ⦄ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      G.AreGeneralizedCospectral H → Nonempty (G ≃g H) := Iff.rfl

theorem IsDeterminedByGeneralizedSpectrum.nonempty_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.IsDeterminedByGeneralizedSpectrum)
    (h : G.AreGeneralizedCospectral H) : Nonempty (G ≃g H) := by
  classical
  have iso := H.overFinIso (rfl : Fintype.card W = Fintype.card W)
  exact ⟨(hG _ (h.trans iso.areGeneralizedCospectral)).some.trans iso.symm⟩

/-- Every graph determined by its spectrum is determined by its generalized spectrum. -/
theorem IsDeterminedBySpectrum.isDeterminedByGeneralizedSpectrum {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsDeterminedBySpectrum) :
    G.IsDeterminedByGeneralizedSpectrum := fun _ H _ hgcos ↦ hG H hgcos.1

/-- `Gᶜ` is determined by its generalized spectrum if and only if `G` is. -/
@[simp, grind =] theorem isDeterminedByGeneralizedSpectrum_compl_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Gᶜ.IsDeterminedByGeneralizedSpectrum ↔ G.IsDeterminedByGeneralizedSpectrum :=
  ⟨fun hGc _ H _ hgcos ↦ ⟨by simpa [compl_compl] using isoCompl (hGc Hᶜ hgcos.compl).some⟩,
   fun hG _ H _ hgcos ↦ ⟨by
     simpa [compl_compl] using isoCompl (hG Hᶜ (by simpa [compl_compl] using hgcos.compl)).some⟩⟩

/-- Generalized spectral determination (DGS) is invariant under graph isomorphism. -/
theorem Iso.isDeterminedByGeneralizedSpectrum_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.IsDeterminedByGeneralizedSpectrum ↔ H.IsDeterminedByGeneralizedSpectrum :=
  ⟨fun hG _ K _ hHK ↦ ⟨e.symm.trans (hG K (e.areGeneralizedCospectral.trans hHK)).some⟩,
   fun hH _ K _ hGK ↦ ⟨e.trans (hH K (e.symm.areGeneralizedCospectral.trans hGK)).some⟩⟩
end Cospectrality

section UniversePolymorphicDetermination
universe u w
variable {V : Type u} [Fintype V] [DecidableEq V]
/-- Universe-polymorphic characterization of `IsDeterminedBySpectrum` across any universe `w`. -/
theorem isDeterminedBySpectrum_iff_forall (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsDeterminedBySpectrum ↔
      ∀ ⦃W : Type w⦄ [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        G.AreCospectral H → Nonempty (G ≃g H) := by
  refine ⟨fun hG W _ _ H _ h ↦ hG.nonempty_iso h, fun h m H _ hcos ↦ ?_⟩; classical
  have iso := Iso.comap Equiv.ulift.{w} H
  exact ⟨(h _ (hcos.trans iso.symm.areCospectral)).some.trans iso⟩

/-- Universe-polymorphic characterization of `IsDeterminedByGeneralizedSpectrum` across `w`. -/
theorem isDeterminedByGeneralizedSpectrum_iff_forall (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsDeterminedByGeneralizedSpectrum ↔
      ∀ ⦃W : Type w⦄ [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        G.AreGeneralizedCospectral H → Nonempty (G ≃g H) := by
  refine ⟨fun hG W _ _ H _ h ↦ hG.nonempty_iso h, fun h m H _ hcos ↦ ?_⟩; classical
  have iso := Iso.comap Equiv.ulift.{w} H
  exact ⟨(h _ (hcos.trans iso.symm.areGeneralizedCospectral)).some.trans iso⟩

/-- `G` is DGS if and only if `G` admits no generalized cospectral mate in universe `w`. -/
theorem isDeterminedByGeneralizedSpectrum_iff_forall_not_mate (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.IsDeterminedByGeneralizedSpectrum ↔
      ∀ ⦃W : Type w⦄ [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
        ¬ G.IsGeneralizedCospectralMate H := by
  rw [isDeterminedByGeneralizedSpectrum_iff_forall.{u, w}]
  refine ⟨fun h W _ _ H _ hmate ↦ hmate.2.elim (h H hmate.1).some, fun h W _ _ H _ hgcos ↦ ?_⟩
  by_contra hne; exact h H ⟨hgcos, not_nonempty_iff.mp hne⟩
end UniversePolymorphicDetermination

section WalkSeries
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The total number `N_k(G)` of walks of length `k` in a finite simple graph `G`. -/
def adjWalkCount (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  ∑ u : V, ∑ v : V, ((G.adjMatrix ℕ) ^ k) u v

theorem adjWalkCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.adjWalkCount k = ∑ u : V, ∑ v : V, ((G.adjMatrix ℕ) ^ k) u v := by rfl

/-- Over any semiring `R`, `(G.adjWalkCount k : R)` equals `1 ⬝ᵥ ((G.adjMatrix R ^ k) *ᵥ 1)`. -/
@[simp] theorem adjWalkCount_cast_eq_dotProduct (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] (k : ℕ) :
    (G.adjWalkCount k : R) = (1 : V → R) ⬝ᵥ ((G.adjMatrix R ^ k) *ᵥ (1 : V → R)) := by
  rw [adjWalkCount_def, Nat.cast_sum]
  simp only [Nat.cast_sum, dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simpa using congrArg (fun M : Matrix V V R ↦ M u v)
    (map_adjMatrix_pow_ringHom G (Nat.castRingHom R) k)

/-- The `0`-walk count equals the number of vertices. -/
@[simp, grind =] theorem adjWalkCount_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjWalkCount 0 = Fintype.card V := by simp [adjWalkCount_def, pow_zero, Matrix.one_apply]

/-- The `1`-walk count equals twice the number of edges. -/
@[simp, grind =] theorem adjWalkCount_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjWalkCount 1 = 2 * G.edgeFinset.card := by
  rw [adjWalkCount_def, pow_one, ← G.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [adjMatrix_apply, ← G.card_neighborFinset_eq_degree, neighborFinset]

/-- The `2`-walk count equals the sum of squared vertex degrees. -/
theorem adjWalkCount_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjWalkCount 2 = ∑ v : V, G.degree v ^ 2 := by
  rw [adjWalkCount_def, sq]; simp only [Matrix.mul_apply]
  have hswap : ∑ u : V, ∑ v : V, ∑ w : V, G.adjMatrix ℕ u w * G.adjMatrix ℕ w v =
      ∑ w : V, (∑ u : V, G.adjMatrix ℕ u w) * (∑ v : V, G.adjMatrix ℕ w v) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hrow : ∑ v : V, G.adjMatrix ℕ w v = G.degree w := by
    simp [adjMatrix_apply, ← G.card_neighborFinset_eq_degree, neighborFinset]
  rw [show ∑ u : V, G.adjMatrix ℕ u w = G.degree w by simpa [adjMatrix_apply, adj_comm] using hrow,
    hrow, sq]

/-- Isomorphic finite simple graphs have the same `k`-walk counts for every `k`. -/
theorem Iso.adjWalkCount_eq {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) : G.adjWalkCount k = H.adjWalkCount k := by
  have hpow : ∀ u v : V, ((G.adjMatrix ℕ) ^ k) u v = ((H.adjMatrix ℕ) ^ k) (e u) (e v) := by
    induction k with
    | zero => intro u v; simp [Matrix.one_apply]
    | succ k ih =>
      intro u v; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv e.toEquiv _ _ fun w ↦ by
        rw [ih u w]; simp [adjMatrix_apply, e.map_rel_iff]
  rw [adjWalkCount_def, adjWalkCount_def]
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦ Fintype.sum_equiv e.toEquiv _ _ fun v ↦ hpow u v

/-- Walk counts are additive across disjoint unions of finite simple graphs. -/
@[simp, grind =] theorem adjWalkCount_sum (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (k : ℕ) :
    (G₁ ⊕g G₂).adjWalkCount k = G₁.adjWalkCount k + G₂.adjWalkCount k := by
  rw [adjWalkCount_def, adjWalkCount_def, adjWalkCount_def, adjMatrix_sum, fromBlocks_diag_pow]
  simp [Fintype.sum_sum_type]

/-- The formal walk generating series `W_G(z) = ∑_{k=0}^∞ N_k(G) z^k ∈ ℝ⟦X⟧` of `G`. -/
def walkGenSeries (G : SimpleGraph V) [DecidableRel G.Adj] : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ (G.adjWalkCount k : ℝ)

theorem walkGenSeries_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.walkGenSeries = PowerSeries.mk fun k ↦ (G.adjWalkCount k : ℝ) := by rfl

/-- The `k`-th coefficient of `G.walkGenSeries` is `(G.adjWalkCount k : ℝ)`. -/
@[simp, grind =] theorem coeff_walkGenSeries (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    PowerSeries.coeff k G.walkGenSeries = (G.adjWalkCount k : ℝ) := PowerSeries.coeff_mk k _

theorem walkGenSeries_eq_iff (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    G.walkGenSeries = H.walkGenSeries ↔ ∀ k : ℕ, G.adjWalkCount k = H.adjWalkCount k := by
  rw [PowerSeries.ext_iff]
  exact forall_congr' fun k ↦ by rw [coeff_walkGenSeries, coeff_walkGenSeries, Nat.cast_inj]

theorem Iso.walkGenSeries_eq {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) : G.walkGenSeries = H.walkGenSeries :=
  (walkGenSeries_eq_iff G H).mpr e.adjWalkCount_eq

/-- Walk generating series are additive across disjoint unions of finite simple graphs. -/
@[simp, grind =] theorem walkGenSeries_sum (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (G₁ ⊕g G₂).walkGenSeries = G₁.walkGenSeries + G₂.walkGenSeries := by
  ext k; rw [map_add, coeff_walkGenSeries, coeff_walkGenSeries, coeff_walkGenSeries,
    adjWalkCount_sum, Nat.cast_add]

/-- The **main-angle weight** `w_G(μ) = 1ᵀ E_μ 1` of a finite simple graph `G` at `μ : ℝ`. -/
noncomputable def mainAngleWeight (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) : ℝ :=
  (1 : V → ℝ) ⬝ᵥ (G.spectralProj μ *ᵥ (1 : V → ℝ))

theorem mainAngleWeight_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    G.mainAngleWeight μ = (1 : V → ℝ) ⬝ᵥ (G.spectralProj μ *ᵥ (1 : V → ℝ)) := by rfl

/-- `G.mainAngleWeight μ` equals the squared Euclidean norm `(E_μ 1) ⬝ᵥ (E_μ 1)`. -/
theorem mainAngleWeight_eq_dotProduct_self (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    G.mainAngleWeight μ =
      (G.spectralProj μ *ᵥ (1 : V → ℝ)) ⬝ᵥ (G.spectralProj μ *ᵥ (1 : V → ℝ)) := by
  conv_lhs => rw [mainAngleWeight_def, ← G.spectralProj_mul_self μ, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.spectralProj_transpose]

/-- Every main-angle weight `G.mainAngleWeight μ` is nonnegative. -/
theorem mainAngleWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    0 ≤ G.mainAngleWeight μ := by
  rw [mainAngleWeight_eq_dotProduct_self, dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem mainAngleWeight_eq_zero_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hμ : μ ∉ G.spectrumMultiset) : G.mainAngleWeight μ = 0 := by
  rw [mainAngleWeight_def,
    G.spectralProj_eq_zero_of_notMem (by simpa [spectrumMultiset_def] using hμ),
    Matrix.zero_mulVec, dotProduct_zero]

theorem mainAngleWeight_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    G.mainAngleWeight μ = 0 ↔ G.spectralProj μ *ᵥ (1 : V → ℝ) = 0 := by
  rw [mainAngleWeight_eq_dotProduct_self, dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)]
  exact ⟨fun h ↦ funext fun v ↦ mul_self_eq_zero.mp (h v (Finset.mem_univ v)),
    fun h v _ ↦ by rw [h, Pi.zero_apply, mul_zero]⟩

/-- `μ` has nonzero main-angle weight in `G` if and only if `μ` is a main eigenvalue of `G`. -/
theorem mainAngleWeight_ne_zero_iff_isMainEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) : G.mainAngleWeight μ ≠ 0 ↔ G.IsMainEigenvalue μ := by
  rw [isMainEigenvalue_iff]
  refine ⟨fun hne ↦ ⟨G.spectralProj μ *ᵥ (1 : V → ℝ), G.spectralProj_mulVec_eq_smul μ 1,
    by simpa [mainAngleWeight_def, dotProduct] using hne⟩, fun ⟨x, hmul, hsum⟩ hzero ↦ hsum ?_⟩
  have hdot : (1 : V → ℝ) ⬝ᵥ x = 0 := by
    rw [← G.spectralProj_mulVec_eq_self hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      G.spectralProj_transpose, (G.mainAngleWeight_eq_zero_iff μ).mp hzero, zero_dotProduct]
  simpa [dotProduct] using hdot

/-- `μ` has positive main-angle weight in `G` if and only if `μ` is a main eigenvalue of `G`. -/
theorem mainAngleWeight_pos_iff_isMainEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    0 < G.mainAngleWeight μ ↔ G.IsMainEigenvalue μ := by
  rw [← G.mainAngleWeight_ne_zero_iff_isMainEigenvalue]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (G.mainAngleWeight_nonneg μ) h.symm⟩

/-- The main-angle weights over all distinct eigenvalues of `G` sum to `Fintype.card V`. -/
theorem sum_mainAngleWeight_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ μ ∈ G.spectrumMultiset.toFinset, G.mainAngleWeight μ = (Fintype.card V : ℝ) := by
  have hsum : (1 : V → ℝ) ⬝ᵥ ((∑ μ ∈ G.spectrumMultiset.toFinset, G.spectralProj μ) *ᵥ
      (1 : V → ℝ)) = (Fintype.card V : ℝ) := by
    rw [spectrumMultiset_def, G.sum_spectralProj_eq_one, Matrix.one_mulVec]; simp [dotProduct]
  rw [← hsum, Matrix.sum_mulVec, dotProduct_sum]; rfl

/-- Spectral moment expansion of walk counts in terms of `mainAngleWeight`. -/
theorem adjWalkCount_cast_eq_sum_mainAngleWeight (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (G.adjWalkCount k : ℝ) = ∑ μ ∈ G.spectrumMultiset.toFinset, G.mainAngleWeight μ * μ ^ k := by
  rw [G.adjWalkCount_cast_eq_dotProduct ℝ k, ← G.sum_pow_smul_spectralProj_eq_adjMatrix_pow k,
    Matrix.sum_mulVec, dotProduct_sum, spectrumMultiset_def]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm, mainAngleWeight_def]

/-- Isomorphic finite simple graphs have equal main-angle weights at every real scalar. -/
theorem Iso.mainAngleWeight_eq {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (μ : ℝ) : G.mainAngleWeight μ = H.mainAngleWeight μ := by
  simp only [mainAngleWeight_def, dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one]
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦ (e.spectralProj_apply μ u v).symm
end WalkSeries

section JohnsonNewman
private lemma adjMatrix_compl_real {X : Type*} [DecidableEq X] (G : SimpleGraph X)
    [DecidableRel G.Adj] : Gᶜ.adjMatrix ℝ =
      Matrix.replicateCol Unit (1 : X → ℝ) * Matrix.replicateRow Unit (1 : X → ℝ) -
        (1 : Matrix X X ℝ) - G.adjMatrix ℝ := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Pi.one_apply, mul_one, Matrix.one_apply, adjMatrix_apply, compl_adj]
  by_cases huv : u = v; · subst huv; simp
  · by_cases hadj : G.Adj u v <;> simp [huv, hadj]

private lemma eq_zero_of_sum_mul_prod_erase_eq_zero (S : Finset ℝ) (c : ℝ → ℝ) {μ₀ : ℝ}
    (hμ₀ : μ₀ ∈ S) (h0 : ∑ μ ∈ S, c μ * ∏ ν ∈ S.erase μ, (μ₀ - ν) = 0) : c μ₀ = 0 := by
  rw [Finset.sum_eq_single μ₀] at h0
  · exact (mul_eq_zero.mp h0).resolve_right <|
      Finset.prod_ne_zero_iff.mpr fun ν hν ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hν).symm
  · intro μ _ hne
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hμ₀⟩) (sub_self μ₀), mul_zero]
  · exact fun hnot ↦ absurd hμ₀ hnot

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private lemma eval_charpoly_eq_det_sub {R : Type*} [CommRing R] (M : Matrix V V R) (y : R) :
    M.charpoly.eval y = (y • (1 : Matrix V V R) - M).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1; ext u v
  by_cases huv : u = v; · subst huv; simp [Matrix.charmatrix_apply_eq]
  · simp [Matrix.charmatrix_apply_ne, huv]

/-- **Complement characteristic polynomial formula** for `y ∉ G.spectrumMultiset`. -/
theorem eval_charpoly_compl_eq_mul_one_add_sum_mainAngleWeight (G : SimpleGraph V)
    [DecidableRel G.Adj] {y : ℝ} (hy : y ∉ G.spectrumMultiset) :
    (-1 : ℝ) ^ Fintype.card V * (Gᶜ.adjMatrix ℝ).charpoly.eval (-y - 1) =
      (G.adjMatrix ℝ).charpoly.eval y *
        (1 + ∑ μ ∈ G.spectrumMultiset.toFinset, G.mainAngleWeight μ / (y - μ)) := by
  let S := G.spectrumMultiset.toFinset
  let D : Matrix V V ℝ := y • 1 - G.adjMatrix ℝ
  let R : Matrix V V ℝ := ∑ μ ∈ S, (y - μ)⁻¹ • G.spectralProj μ
  have hne : ∀ μ ∈ S, y - μ ≠ 0 := fun μ hμ ↦
    sub_ne_zero.mpr fun h ↦ hy (h ▸ Multiset.mem_toFinset.mp hμ)
  have hDR : D * R = 1 := by
    rw [Matrix.mul_sum, Finset.sum_congr rfl fun μ hμ ↦ by
      rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        G.adjMatrix_mul_spectralProj, ← sub_smul, smul_smul, inv_mul_cancel₀ (hne μ hμ), one_smul]]
    simpa [S, spectrumMultiset_def] using G.sum_spectralProj_eq_one
  have hRD : R * D = 1 := by
    rw [Matrix.sum_mul, Finset.sum_congr rfl fun μ hμ ↦ by
      rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        G.spectralProj_mul_adjMatrix, ← sub_smul, smul_smul, inv_mul_cancel₀ (hne μ hμ), one_smul]]
    simpa [S, spectrumMultiset_def] using G.sum_spectralProj_eq_one
  let _ : Invertible D := ⟨R, hRD, hDR⟩
  let u : Matrix V Unit ℝ := Matrix.replicateCol Unit 1
  let v : Matrix Unit V ℝ := Matrix.replicateRow Unit 1
  let B : Matrix (Unit ⊕ V) (Unit ⊕ V) ℝ := Matrix.fromBlocks 1 v (-u) D
  have hB1 : B.det = (D + u * v).det := by
    simp [B, Matrix.det_fromBlocks_one₁₁, Matrix.neg_mul, sub_neg_eq_add]
  have hB2 : B.det = D.det * (1 + ∑ μ ∈ S, G.mainAngleWeight μ / (y - μ)) := by
    rw [show B.det = D.det * (1 - v * ⅟D * (-u)).det from Matrix.det_fromBlocks₂₂ 1 v (-u) D]
    congr 1; rw [Matrix.det_unique, show ⅟D = R from rfl, Matrix.mul_neg, sub_neg_eq_add,
      Matrix.add_apply, Matrix.one_apply_eq]; congr 1
    rw [show (v * R * u) () () = (1 : V → ℝ) ⬝ᵥ (R *ᵥ (1 : V → ℝ)) by
      simp only [v, u, Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
        Pi.one_apply, one_mul, mul_one, Matrix.mulVec, dotProduct]; exact Finset.sum_comm]
    simp only [R, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul, mainAngleWeight_def]
  have hcompl : (-y - 1) • (1 : Matrix V V ℝ) - Gᶜ.adjMatrix ℝ = -(D + u * v) := by
    rw [adjMatrix_compl_real]; ext i j
    simp only [D, u, v, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  rw [eval_charpoly_eq_det_sub, hcompl, Matrix.det_neg, ← mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul, ← hB1, hB2, eval_charpoly_eq_det_sub]

/-- **Johnson–Newman Theorem (weight form)**: cospectral graphs are generalized cospectral if and
only if they have equal main-angle weights at every real scalar. -/
theorem AreCospectral.areGeneralizedCospectral_iff_forall_mainAngleWeight_eq {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (hcos : G.AreCospectral H) :
    G.AreGeneralizedCospectral H ↔ ∀ μ : ℝ, G.mainAngleWeight μ = H.mainAngleWeight μ := by
  have hspec := (areCospectral_iff_spectrumMultiset_eq G H).mp hcos
  set S : Finset ℝ := G.spectrumMultiset.toFinset
  have hS : H.spectrumMultiset.toFinset = S := by rw [← hspec]
  constructor
  · intro hgcos μ₀
    by_cases hμ₀ : μ₀ ∈ S
    · let Q : ℝ[X] := ∑ μ ∈ S, Polynomial.C (G.mainAngleWeight μ - H.mainAngleWeight μ) *
          ∏ ν ∈ S.erase μ, (Polynomial.X - Polynomial.C ν)
      have hQ0 : Q = 0 := Polynomial.eq_of_infinite_eval_eq Q 0 <|
        S.finite_toSet.infinite_compl.mono fun y hy ↦ by
          have hyG : y ∉ G.spectrumMultiset := by
            simpa [S, Set.mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset] using hy
          have heqG := G.eval_charpoly_compl_eq_mul_one_add_sum_mainAngleWeight hyG
          have heqH := H.eval_charpoly_compl_eq_mul_one_add_sum_mainAngleWeight (hspec ▸ hyG)
          have hχne := mt (G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero y).mpr hyG
          have hg2 : (Gᶜ.adjMatrix ℝ).charpoly = (Hᶜ.adjMatrix ℝ).charpoly := hgcos.2
          have hc1 : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := hcos
          have h1 : (G.adjMatrix ℝ).charpoly.eval y * (1 + ∑ μ ∈ S, G.mainAngleWeight μ / (y - μ)) =
              (G.adjMatrix ℝ).charpoly.eval y * (1 + ∑ μ ∈ S, H.mainAngleWeight μ / (y - μ)) := by
            rw [← heqG, hcos.card_eq, hg2, heqH, hc1, hS]
          have hsum : ∑ μ ∈ S, (G.mainAngleWeight μ - H.mainAngleWeight μ) / (y - μ) = 0 := by
            simp_rw [sub_div]; rw [Finset.sum_sub_distrib]; linarith [mul_left_cancel₀ hχne h1]
          have hQe : Q.eval y = (∏ ν ∈ S, (y - ν)) *
              ∑ μ ∈ S, (G.mainAngleWeight μ - H.mainAngleWeight μ) / (y - μ) := by
            rw [Finset.mul_sum]; simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
            refine Finset.sum_congr rfl fun μ hμ ↦ ?_
            have hne : y - μ ≠ 0 := sub_ne_zero.mpr fun h ↦ hy (h ▸ Finset.mem_coe.mpr hμ)
            rw [← Finset.mul_prod_erase S (fun ν ↦ y - ν) hμ]; field_simp [hne]
          simp [hQe, hsum]
      have heval : Q.eval μ₀ = 0 := by rw [hQ0, Polynomial.eval_zero]
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at heval
      exact sub_eq_zero.mp (eq_zero_of_sum_mul_prod_erase_eq_zero S
        (fun μ ↦ G.mainAngleWeight μ - H.mainAngleWeight μ) hμ₀ heval)
    · have hnotG : μ₀ ∉ G.spectrumMultiset := by simpa [S, Multiset.mem_toFinset] using hμ₀
      rw [G.mainAngleWeight_eq_zero_of_notMem hnotG,
        H.mainAngleWeight_eq_zero_of_notMem (hspec ▸ hnotG)]
  · intro hw; refine ⟨hcos, Polynomial.eq_of_infinite_eval_eq _ _ ?_⟩
    refine (S.finite_toSet.infinite_compl.image fun _ _ _ _ hab ↦ by linarith
      : (Set.image (fun y : ℝ ↦ -y - 1) (S : Set ℝ)ᶜ).Infinite).mono ?_
    rintro x ⟨y, hy, rfl⟩
    have hyG : y ∉ G.spectrumMultiset := by
      simpa [S, Set.mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset] using hy
    have hc1 : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := hcos
    apply mul_left_cancel₀ (pow_ne_zero (Fintype.card V) (by norm_num : (-1 : ℝ) ≠ 0))
    rw [G.eval_charpoly_compl_eq_mul_one_add_sum_mainAngleWeight hyG, hc1, hcos.card_eq,
      H.eval_charpoly_compl_eq_mul_one_add_sum_mainAngleWeight (hspec ▸ hyG), hS]
    congr 2; exact Finset.sum_congr rfl fun μ _ ↦ by rw [hw μ]

/-- **Johnson–Newman Theorem (walk-count form)**: cospectral graphs are generalized cospectral if
and only if they have equal `k`-walk counts for every `k`. -/
theorem AreCospectral.areGeneralizedCospectral_iff_forall_adjWalkCount_eq {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (hcos : G.AreCospectral H) :
    G.AreGeneralizedCospectral H ↔ ∀ k : ℕ, G.adjWalkCount k = H.adjWalkCount k := by
  have hspec := (areCospectral_iff_spectrumMultiset_eq G H).mp hcos
  set S : Finset ℝ := G.spectrumMultiset.toFinset
  rw [hcos.areGeneralizedCospectral_iff_forall_mainAngleWeight_eq]
  refine ⟨fun hw k ↦ Nat.cast_injective (R := ℝ) ?_, fun hwalk μ₀ ↦ ?_⟩
  · rw [G.adjWalkCount_cast_eq_sum_mainAngleWeight k,
      H.adjWalkCount_cast_eq_sum_mainAngleWeight k, ← hspec]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [hw μ]
  · by_cases hμ₀ : μ₀ ∈ S
    · have hpoly : ∀ p : ℝ[X],
          ∑ μ ∈ S, (G.mainAngleWeight μ - H.mainAngleWeight μ) * p.eval μ = 0 := fun p ↦ by
        induction p using Polynomial.induction_on' with
        | add p q ihp ihq =>
          simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, ihp, ihq, add_zero]
        | monomial k a =>
          simp only [Polynomial.eval_monomial]
          have hwk : ∑ μ ∈ S, (G.mainAngleWeight μ - H.mainAngleWeight μ) * μ ^ k = 0 := by
            simp_rw [sub_mul]; rw [Finset.sum_sub_distrib,
              ← G.adjWalkCount_cast_eq_sum_mainAngleWeight k,
              show S = H.spectrumMultiset.toFinset by rw [← hspec],
              ← H.adjWalkCount_cast_eq_sum_mainAngleWeight k, hwalk k, sub_self]
          rw [show (∑ μ ∈ S, (G.mainAngleWeight μ - H.mainAngleWeight μ) * (a * μ ^ k)) =
            a * ∑ μ ∈ S, (G.mainAngleWeight μ - H.mainAngleWeight μ) * μ ^ k by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hwk, mul_zero]
      have hp0 := hpoly (∏ ν ∈ S.erase μ₀, (Polynomial.X - Polynomial.C ν))
      rw [Finset.sum_eq_single μ₀] at hp0
      · exact sub_eq_zero.mp <| (mul_eq_zero.mp hp0).resolve_right <| by
          simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          exact Finset.prod_ne_zero_iff.mpr fun ν hν ↦
            sub_ne_zero.mpr (Finset.ne_of_mem_erase hν).symm
      · intro μ hμS hne
        simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hμS⟩) (sub_self μ), mul_zero]
      · exact fun hnot ↦ absurd hμ₀ hnot
    · have hnotG : μ₀ ∉ G.spectrumMultiset := by simpa [S, Multiset.mem_toFinset] using hμ₀
      rw [G.mainAngleWeight_eq_zero_of_notMem hnotG,
        H.mainAngleWeight_eq_zero_of_notMem (hspec ▸ hnotG)]

/-- **Johnson–Newman Theorem (generating-series form)**: cospectral graphs are generalized
cospectral if and only if they have equal walk generating series. -/
theorem AreCospectral.areGeneralizedCospectral_iff_walkGenSeries_eq {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (hcos : G.AreCospectral H) :
    G.AreGeneralizedCospectral H ↔ G.walkGenSeries = H.walkGenSeries := by
  rw [hcos.areGeneralizedCospectral_iff_forall_adjWalkCount_eq, walkGenSeries_eq_iff]

/-- **Johnson–Newman Theorem (four-way equivalence)** for cospectral graphs `G` and `H`. -/
theorem AreCospectral.tfae_areGeneralizedCospectral {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hcos : G.AreCospectral H) :
    List.TFAE [G.AreGeneralizedCospectral H, ∀ k : ℕ, G.adjWalkCount k = H.adjWalkCount k,
      G.walkGenSeries = H.walkGenSeries, ∀ μ : ℝ, G.mainAngleWeight μ = H.mainAngleWeight μ] := by
  tfae_have 1 ↔ 2 := hcos.areGeneralizedCospectral_iff_forall_adjWalkCount_eq
  tfae_have 1 ↔ 3 := hcos.areGeneralizedCospectral_iff_walkGenSeries_eq
  tfae_have 1 ↔ 4 := hcos.areGeneralizedCospectral_iff_forall_mainAngleWeight_eq
  tfae_finish

theorem AreGeneralizedCospectral.mainAngleWeight_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreGeneralizedCospectral H) (μ : ℝ) :
    G.mainAngleWeight μ = H.mainAngleWeight μ :=
  (h.1.areGeneralizedCospectral_iff_forall_mainAngleWeight_eq.mp h) μ

theorem AreGeneralizedCospectral.adjWalkCount_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreGeneralizedCospectral H) (k : ℕ) :
    G.adjWalkCount k = H.adjWalkCount k :=
  (h.1.areGeneralizedCospectral_iff_forall_adjWalkCount_eq.mp h) k

theorem AreGeneralizedCospectral.walkGenSeries_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreGeneralizedCospectral H) :
    G.walkGenSeries = H.walkGenSeries := h.1.areGeneralizedCospectral_iff_walkGenSeries_eq.mp h

/-- Generalized cospectrality preserves the property of being a main eigenvalue. -/
theorem AreGeneralizedCospectral.isMainEigenvalue_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreGeneralizedCospectral H) (μ : ℝ) :
    G.IsMainEigenvalue μ ↔ H.IsMainEigenvalue μ := by
  rw [← G.mainAngleWeight_ne_zero_iff_isMainEigenvalue,
    ← H.mainAngleWeight_ne_zero_iff_isMainEigenvalue, h.mainAngleWeight_eq μ]

/-- Generalized cospectral graphs have the same set of main eigenvalues. -/
theorem AreGeneralizedCospectral.mainEigenvalues_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreGeneralizedCospectral H) :
    G.mainEigenvalues = H.mainEigenvalues := by
  ext μ; rw [mem_mainEigenvalues_iff, mem_mainEigenvalues_iff, h.isMainEigenvalue_iff μ]

section DisjointUnion
variable {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
/-- Disjoint unions preserve generalized cospectrality. -/
theorem AreGeneralizedCospectral.sum (h₁ : G₁.AreGeneralizedCospectral H₁)
    (h₂ : G₂.AreGeneralizedCospectral H₂) : (G₁ ⊕g G₂).AreGeneralizedCospectral (H₁ ⊕g H₂) :=
  (h₁.1.sum h₂.1).areGeneralizedCospectral_iff_forall_adjWalkCount_eq.mpr fun k ↦ by
    rw [adjWalkCount_sum, adjWalkCount_sum, h₁.adjWalkCount_eq k, h₂.adjWalkCount_eq k]

/-- **Component cancellation (left)** for generalized cospectral disjoint unions. -/
theorem AreGeneralizedCospectral.of_sum_left
    (hsum : (G₁ ⊕g G₂).AreGeneralizedCospectral (H₁ ⊕g H₂))
    (h₁ : G₁.AreGeneralizedCospectral H₁) : G₂.AreGeneralizedCospectral H₂ :=
  (hsum.1.of_sum_left h₁.1).areGeneralizedCospectral_iff_forall_adjWalkCount_eq.mpr fun k ↦ by
    have hw := hsum.adjWalkCount_eq k
    rw [adjWalkCount_sum, adjWalkCount_sum, h₁.adjWalkCount_eq k] at hw
    exact Nat.add_left_cancel hw

/-- **Component cancellation (right)** for generalized cospectral disjoint unions. -/
theorem AreGeneralizedCospectral.of_sum_right
    (hsum : (G₁ ⊕g G₂).AreGeneralizedCospectral (H₁ ⊕g H₂))
    (h₂ : G₂.AreGeneralizedCospectral H₂) : G₁.AreGeneralizedCospectral H₁ :=
  (hsum.1.of_sum_right h₂.1).areGeneralizedCospectral_iff_forall_adjWalkCount_eq.mpr fun k ↦ by
    have hw := hsum.adjWalkCount_eq k
    rw [adjWalkCount_sum, adjWalkCount_sum, h₂.adjWalkCount_eq k] at hw
    exact Nat.add_right_cancel hw

/-- Cancelling an isomorphic left summand preserves generalized cospectrality. -/
theorem AreGeneralizedCospectral.of_sum_iso_left
    (hsum : (G₁ ⊕g G₂).AreGeneralizedCospectral (H₁ ⊕g H₂)) (h₁ : Nonempty (G₁ ≃g H₁)) :
    G₂.AreGeneralizedCospectral H₂ := hsum.of_sum_left h₁.some.areGeneralizedCospectral

/-- Cancelling an isomorphic right summand preserves generalized cospectrality. -/
theorem AreGeneralizedCospectral.of_sum_iso_right
    (hsum : (G₁ ⊕g G₂).AreGeneralizedCospectral (H₁ ⊕g H₂)) (h₂ : Nonempty (G₂ ≃g H₂)) :
    G₁.AreGeneralizedCospectral H₁ := hsum.of_sum_right h₂.some.areGeneralizedCospectral
end DisjointUnion
end JohnsonNewman

section SpectralInvariants
private lemma trace_adjMatrix_pow_nat_cast {X : Type*} [Fintype X] [DecidableEq X]
    (K : SimpleGraph X) [DecidableRel K.Adj] (R : Type*) [Semiring R] (k : ℕ) :
    (((K.adjMatrix ℕ) ^ k).trace : R) = ((K.adjMatrix R) ^ k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Nat.cast_sum]; exact Finset.sum_congr rfl fun u _ ↦ by
    simpa using congrArg (fun M : Matrix X X R ↦ M u u)
      (map_adjMatrix_pow_ringHom K (Nat.castRingHom R) k)

private lemma sum_quad_swap13_24 {X : Type*} [Fintype X] (f : X → X → X → X → ℤ) :
    ∑ u₁ : X, ∑ w₁ : X, ∑ u₂ : X, ∑ w₂ : X, f u₁ w₁ u₂ w₂ =
      ∑ u₂ : X, ∑ w₂ : X, ∑ u₁ : X, ∑ w₁ : X, f u₁ w₁ u₂ w₂ :=
  ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
    ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))

private def bipTerm {X : Type*} {G : SimpleGraph X} [DecidableRel G.Adj] (c : G.Coloring Bool)
    (u₁ w₁ u₂ w₂ : X) : ℤ :=
  (if c u₁ = false then 1 else 0) * (1 - if c w₁ = false then 1 else 0) *
    (if c u₂ = false then 1 else 0) * (1 - if c w₂ = false then 1 else 0) *
    G.adjMatrix ℤ u₁ w₁ * G.adjMatrix ℤ u₂ w₂ * (1 - G.adjMatrix ℤ w₁ u₂) *
    (1 - G.adjMatrix ℤ w₂ u₁)

private lemma bipTerm_nonneg {X : Type*} {G : SimpleGraph X} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (u₁ w₁ u₂ w₂ : X) : 0 ≤ bipTerm c u₁ w₁ u₂ w₂ := by
  simp only [bipTerm, adjMatrix_apply]; split_ifs <;> norm_num

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The trace of `(G.adjMatrix ℝ) ^ k` equals `∑ μ, μ ^ k * G.eigenvalueMultiplicity μ`. -/
theorem trace_adjMatrix_pow_eq_sum_eigenvalueMultiplicity (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : ((G.adjMatrix ℝ) ^ k).trace =
      ∑ μ ∈ G.spectrumMultiset.toFinset, μ ^ k * (G.eigenvalueMultiplicity μ : ℝ) := by
  rw [← G.sum_pow_smul_spectralProj_eq_adjMatrix_pow k, Matrix.trace_sum, spectrumMultiset_def]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [Matrix.trace_smul, smul_eq_mul, G.trace_spectralProj_eq_count_roots,
      eigenvalueMultiplicity_def, spectrumMultiset_def]

/-- The trace of `(G.adjMatrix ℕ) ^ 2` equals twice the number of edges. -/
@[simp, grind =] theorem trace_adjMatrix_sq_nat (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℕ) ^ 2).trace = 2 * G.edgeFinset.card := by
  rw [Matrix.trace, ← G.sum_degrees_eq_twice_card_edges]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Matrix.diag_apply, sq, Matrix.mul_apply, adjMatrix_apply,
    ← G.card_neighborFinset_eq_degree, neighborFinset]
  simpa using (Finset.sum_congr rfl fun v _ ↦ by by_cases h : G.Adj u v <;> simp [h, adj_comm] :
    ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) * (if G.Adj v u then 1 else 0) =
      ∑ v : V, if G.Adj u v then (1 : ℕ) else 0)

/-- Cospectral graphs have equal real adjacency power traces for every `k : ℕ`. -/
theorem AreCospectral.trace_adjMatrix_pow_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreCospectral H) (k : ℕ) :
    ((G.adjMatrix ℝ) ^ k).trace = ((H.adjMatrix ℝ) ^ k).trace := by
  rw [G.trace_adjMatrix_pow_eq_sum_eigenvalueMultiplicity k,
    H.trace_adjMatrix_pow_eq_sum_eigenvalueMultiplicity k,
    (areCospectral_iff_spectrumMultiset_eq G H).mp h]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [h.eigenvalueMultiplicity_eq μ]

/-- Cospectral graphs have equal natural-number adjacency power traces for every `k : ℕ`. -/
theorem AreCospectral.trace_adjMatrix_pow_nat_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreCospectral H) (k : ℕ) :
    ((G.adjMatrix ℕ) ^ k).trace = ((H.adjMatrix ℕ) ^ k).trace := by
  apply Nat.cast_injective (R := ℝ)
  rw [trace_adjMatrix_pow_nat_cast G ℝ k, trace_adjMatrix_pow_nat_cast H ℝ k]
  exact h.trace_adjMatrix_pow_eq k

/-- Cospectral finite simple graphs have the same number of edges. -/
theorem AreCospectral.card_edgeFinset_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreCospectral H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have htr := h.trace_adjMatrix_pow_nat_eq 2
  rw [trace_adjMatrix_sq_nat, trace_adjMatrix_sq_nat] at htr; omega

/-- `G` is bipartite if and only if `((G.adjMatrix ℕ) ^ k).trace = 0` for every odd `k`. -/
theorem isBipartite_iff_forall_trace_adjMatrix_odd_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsBipartite ↔ ∀ k : ℕ, Odd k → ((G.adjMatrix ℕ) ^ k).trace = 0 := by
  rw [isBipartite_iff_forall_walk_even_length]
  have htr0 (k : ℕ) :
      ((G.adjMatrix ℕ) ^ k).trace = 0 ↔ ∀ u : V, ∀ w : G.Walk u u, w.length ≠ k := by
    rw [Matrix.trace, Finset.sum_eq_zero_iff]; refine ⟨fun h u w hlen ↦ ?_, fun h u _ ↦ ?_⟩
    · have hu := h u (Finset.mem_univ u)
      rw [Matrix.diag_apply, adjMatrix_pow_apply_eq_card_walk, Nat.cast_id,
        Fintype.card_eq_zero_iff] at hu; exact hu.elim ⟨w, hlen⟩
    · rw [Matrix.diag_apply, adjMatrix_pow_apply_eq_card_walk, Nat.cast_id,
        Fintype.card_eq_zero_iff]; exact ⟨fun ⟨w, hlen⟩ ↦ h u w hlen⟩
  simp_rw [htr0, ← Nat.not_odd_iff_even]
  exact ⟨fun h k hk u w hlen ↦ h u w (hlen ▸ hk), fun h u w ho ↦ h w.length ho u w rfl⟩

/-- Cospectrality preserves and reflects bipartiteness. -/
theorem AreCospectral.isBipartite_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreCospectral H) :
    G.IsBipartite ↔ H.IsBipartite := by
  rw [G.isBipartite_iff_forall_trace_adjMatrix_odd_eq_zero,
    H.isBipartite_iff_forall_trace_adjMatrix_odd_eq_zero]
  exact forall₂_congr fun k _ ↦ by rw [h.trace_adjMatrix_pow_nat_eq k]

private lemma sum_bipTerm_identity {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring Bool) :
    2 * (∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, bipTerm c u₁ w₁ u₂ w₂) =
      2 * (G.edgeFinset.card : ℤ) ^ 2 + (((G.adjMatrix ℕ) ^ 4).trace : ℤ) -
        2 * (G.adjWalkCount 3 : ℤ) := by
  let p : V → ℤ := fun v ↦ if c v = false then 1 else 0
  let q : V → ℤ := fun v ↦ 1 - p v
  let a : V → V → ℤ := fun u v ↦ G.adjMatrix ℤ u v
  have hp_idem (x : V) : p x * p x = p x := by simp only [p]; split_ifs <;> norm_num
  have hq_idem (x : V) : q x * q x = q x := by simp only [q, p]; split_ifs <;> norm_num
  have hpq (x y : V) : p x * a x y = a x y * q y := by
    by_cases hadj : G.Adj x y
    · have hne := c.valid hadj
      cases hx : c x <;> cases hy : c y <;> simp [p, q, a, adjMatrix_apply, hadj, hx, hy] at hne ⊢
    · simp [a, adjMatrix_apply, hadj]
  have hqp (x y : V) : q x * a x y = a x y * p y := by have h := hpq x y; dsimp [q] at h ⊢; linarith
  have ha_symm (x y : V) : a x y = a y x := by simp [a, adjMatrix_apply, adj_comm]
  have hpqa (x y : V) : p x * q y * a x y = p x * a x y := by
    rw [show p x * q y * a x y = (p x * a x y) * q y by ring, hpq x y, mul_assoc, hq_idem, ← hpq]
  have hpart4 (g : V → V → V → V → ℤ) :
      (∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, p u₁ * g u₁ w₁ u₂ w₂) +
        (∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, q u₁ * g u₁ w₁ u₂ w₂) =
        ∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, g u₁ w₁ u₂ w₂ := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [q]; ring
  have hedge : ∑ u : V, ∑ w : V, p u * a u w = (G.edgeFinset.card : ℤ) := by
    have h1 : (G.adjWalkCount 1 : ℤ) = ∑ u : V, ∑ w : V, a u w := by
      simpa [a, dotProduct, Matrix.mulVec, pow_one] using G.adjWalkCount_cast_eq_dotProduct ℤ 1
    have hqw : ∑ u : V, ∑ w : V, q u * a u w = ∑ u : V, ∑ w : V, p u * a u w := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by
        rw [hqp w u, ha_symm w u, mul_comm]
    have hsum : (∑ u : V, ∑ w : V, p u * a u w) + ∑ u : V, ∑ w : V, q u * a u w =
        ∑ u : V, ∑ w : V, a u w := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [q]; ring
    rw [adjWalkCount_one, Nat.cast_mul, Nat.cast_ofNat] at h1; linarith
  set T₂ : ℤ := ∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, p u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂)
  have hwalk3 : 2 * T₂ = (G.adjWalkCount 3 : ℤ) := by
    have hN3 : (G.adjWalkCount 3 : ℤ) =
        ∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, a u₁ w₁ * a w₁ u₂ * a u₂ w₂ := by
      rw [G.adjWalkCount_cast_eq_dotProduct ℤ 3, show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one,
        sq]; simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one,
        Matrix.mul_apply, Finset.mul_sum, a]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hQ3 : ∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V,
        q u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂) = T₂ := by
      have hpull (u₁ w₁ u₂ w₂ : V) : q u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂) =
          p w₂ * (a w₂ u₂ * a u₂ w₁ * a w₁ u₁) := by
        calc q u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂)
            = a u₁ w₁ * (p w₁ * a w₁ u₂) * a u₂ w₂ := by rw [← mul_assoc, ← mul_assoc, hqp]; ring
          _ = a u₁ w₁ * a w₁ u₂ * (q u₂ * a u₂ w₂) := by rw [hpq w₁ u₂]; ring
          _ = p w₂ * (a w₂ u₂ * a u₂ w₁ * a w₁ u₁) := by
                rw [hqp u₂ w₂, ha_symm u₁ w₁, ha_symm w₁ u₂, ha_symm u₂ w₂]; ring
      simp_rw [hpull]; rw [sum_quad_swap13_24, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    linarith [hpart4 fun u₁ w₁ u₂ w₂ ↦ a u₁ w₁ * a w₁ u₂ * a u₂ w₂]
  set T₄ : ℤ := ∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V,
    p u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂ * a w₂ u₁)
  have htrace4 : 2 * T₄ = (((G.adjMatrix ℕ) ^ 4).trace : ℤ) := by
    have htr : (((G.adjMatrix ℕ) ^ 4).trace : ℤ) =
        ∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, a u₁ w₁ * a w₁ u₂ * a u₂ w₂ * a w₂ u₁ := by
      rw [trace_adjMatrix_pow_nat_cast G ℤ 4, Matrix.trace, show (4 : ℕ) = 1 + (1 + 2) from rfl,
        pow_add, pow_add, pow_one, sq]; simp only [Matrix.diag_apply, Matrix.mul_apply,
        Finset.mul_sum, a]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hQ4 : ∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V,
        q u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂ * a w₂ u₁) = T₄ := by
      have hpull (u₁ w₁ u₂ w₂ : V) : q u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂ * a w₂ u₁) =
          p w₁ * (a w₁ u₂ * a u₂ w₂ * a w₂ u₁ * a u₁ w₁) := by
        rw [show q u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂ * a w₂ u₁) =
          (q u₁ * a u₁ w₁) * a w₁ u₂ * a u₂ w₂ * a w₂ u₁ by ring, hqp u₁ w₁]; ring
      simp_rw [hpull]; rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    linarith [hpart4 fun u₁ w₁ u₂ w₂ ↦ a u₁ w₁ * a w₁ u₂ * a u₂ w₂ * a w₂ u₁]
  have hb (x₁ y₁ x₂ y₂ : V) : (p x₁ * a x₁ y₁) * (p x₂ * a x₂ y₂) * a y₁ x₂ =
      p x₁ * (a x₁ y₁ * a y₁ x₂ * a x₂ y₂) := by
    calc (p x₁ * a x₁ y₁) * (p x₂ * a x₂ y₂) * a y₁ x₂
        = a x₁ y₁ * (q y₁ * a y₁ x₂) * p x₂ * a x₂ y₂ := by rw [hpq x₁ y₁]; ring
      _ = a x₁ y₁ * (a y₁ x₂ * p x₂) * p x₂ * a x₂ y₂ := by rw [hqp y₁ x₂]
      _ = a x₁ y₁ * a y₁ x₂ * (p x₂ * p x₂) * a x₂ y₂ := by ring
      _ = a x₁ y₁ * (a y₁ x₂ * p x₂) * a x₂ y₂ := by rw [hp_idem x₂]; ring
      _ = (a x₁ y₁ * q y₁) * a y₁ x₂ * a x₂ y₂ := by rw [← hqp y₁ x₂]; ring
      _ = p x₁ * (a x₁ y₁ * a y₁ x₂ * a x₂ y₂) := by rw [← hpq x₁ y₁]; ring
  have hterm (u₁ w₁ u₂ w₂ : V) : bipTerm c u₁ w₁ u₂ w₂ =
      (p u₁ * a u₁ w₁) * (p u₂ * a u₂ w₂) - p u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂) -
        p u₂ * (a u₂ w₂ * a w₂ u₁ * a u₁ w₁) + p u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂ * a w₂ u₁) := by
    change p u₁ * q w₁ * p u₂ * q w₂ * a u₁ w₁ * a u₂ w₂ * (1 - a w₁ u₂) * (1 - a w₂ u₁) = _
    have hbase : p u₁ * q w₁ * p u₂ * q w₂ * a u₁ w₁ * a u₂ w₂ =
        (p u₁ * a u₁ w₁) * (p u₂ * a u₂ w₂) := by
      rw [show p u₁ * q w₁ * p u₂ * q w₂ * a u₁ w₁ * a u₂ w₂ =
        (p u₁ * q w₁ * a u₁ w₁) * (p u₂ * q w₂ * a u₂ w₂) by ring, hpqa u₁ w₁, hpqa u₂ w₂]
    have hb4 : ((p u₁ * a u₁ w₁) * (p u₂ * a u₂ w₂) * a w₁ u₂) * a w₂ u₁ =
        p u₁ * (a u₁ w₁ * a w₁ u₂ * a u₂ w₂ * a w₂ u₁) := by rw [hb u₁ w₁ u₂ w₂]; ring
    rw [hbase, show (p u₁ * a u₁ w₁) * (p u₂ * a u₂ w₂) * (1 - a w₁ u₂) * (1 - a w₂ u₁) =
      (p u₁ * a u₁ w₁) * (p u₂ * a u₂ w₂) - (p u₁ * a u₁ w₁) * (p u₂ * a u₂ w₂) * a w₁ u₂ -
        (p u₂ * a u₂ w₂) * (p u₁ * a u₁ w₁) * a w₂ u₁ +
        ((p u₁ * a u₁ w₁) * (p u₂ * a u₂ w₂) * a w₁ u₂) * a w₂ u₁ by ring,
      hb4, hb u₁ w₁ u₂ w₂, hb u₂ w₂ u₁ w₁]
  have hT1 : ∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, (p u₁ * a u₁ w₁) * (p u₂ * a u₂ w₂) =
      (G.edgeFinset.card : ℤ) ^ 2 := by rw [← hedge, sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hexp : ∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, bipTerm c u₁ w₁ u₂ w₂ =
      (G.edgeFinset.card : ℤ) ^ 2 - T₂ - T₂ + T₄ := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hT1, sum_quad_swap13_24 (fun u₁ w₁ u₂ w₂ ↦ p u₂ * (a u₂ w₂ * a w₂ u₁ * a u₁ w₁))]
  rw [hexp]; linarith

/-- In any finite bipartite simple graph `G`, `2 * G.adjWalkCount 3` is bounded above by
`2 * G.edgeFinset.card ^ 2 + ((G.adjMatrix ℕ) ^ 4).trace`. -/
theorem IsBipartite.two_mul_adjWalkCount_three_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    2 * G.adjWalkCount 3 ≤ 2 * G.edgeFinset.card ^ 2 + ((G.adjMatrix ℕ) ^ 4).trace := by
  obtain ⟨cFin⟩ := hG
  let c : G.Coloring Bool := G.recolorOfEquiv
    (Fintype.equivOfCardEq (by simp : Fintype.card (Fin 2) = Fintype.card Bool)) cFin
  have hid := sum_bipTerm_identity c
  have hnonneg : 0 ≤ ∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, bipTerm c u₁ w₁ u₂ w₂ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ bipTerm_nonneg c _ _ _ _
  exact_mod_cast (by linarith : (2 * G.adjWalkCount 3 : ℤ) ≤
    2 * (G.edgeFinset.card : ℤ) ^ 2 + (((G.adjMatrix ℕ) ^ 4).trace : ℤ))

/-- **Generalized spectral criterion for `2K₂`-free bipartite graphs**. -/
theorem IsBipartite.isEmpty_twoK2Graph_embedding_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    IsEmpty (twoK2Graph ↪g G) ↔
      2 * G.edgeFinset.card ^ 2 + ((G.adjMatrix ℕ) ^ 4).trace = 2 * G.adjWalkCount 3 := by
  obtain ⟨cFin⟩ := hG
  let c : G.Coloring Bool := G.recolorOfEquiv
    (Fintype.equivOfCardEq (by simp : Fintype.card (Fin 2) = Fintype.card Bool)) cFin
  have hid := sum_bipTerm_identity c
  have hsum_zero_iff : (∑ u₁ : V, ∑ w₁ : V, ∑ u₂ : V, ∑ w₂ : V, bipTerm c u₁ w₁ u₂ w₂ = 0) ↔
      2 * G.edgeFinset.card ^ 2 + ((G.adjMatrix ℕ) ^ 4).trace = 2 * G.adjWalkCount 3 :=
    ⟨fun h0 ↦ by exact_mod_cast (by linarith :
        2 * (G.edgeFinset.card : ℤ) ^ 2 + (((G.adjMatrix ℕ) ^ 4).trace : ℤ) =
          2 * (G.adjWalkCount 3 : ℤ)),
     fun heq ↦ by
      have hZ : 2 * (G.edgeFinset.card : ℤ) ^ 2 + (((G.adjMatrix ℕ) ^ 4).trace : ℤ) =
          2 * (G.adjWalkCount 3 : ℤ) := by exact_mod_cast heq
      linarith⟩
  rw [← hsum_zero_iff]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ bipTerm_nonneg c _ _ _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ bipTerm_nonneg c _ _ _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      bipTerm_nonneg c _ _ _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ bipTerm_nonneg c _ _ _ _), Finset.mem_univ,
    forall_true_left]
  constructor
  · intro hempty u₁ w₁ u₂ w₂; by_contra hne
    have hcu₁ : c u₁ = false := by by_contra h; exact hne (by simp [bipTerm, h])
    have hcw₁ : c w₁ = true := by
      cases hw : c w₁ <;> [exact absurd (by simp [bipTerm, hw]) hne; rfl]
    have hcu₂ : c u₂ = false := by by_contra h; exact hne (by simp [bipTerm, h])
    have hcw₂ : c w₂ = true := by
      cases hw : c w₂ <;> [exact absurd (by simp [bipTerm, hw]) hne; rfl]
    have h1 : G.Adj u₁ w₁ := by by_contra hna; exact hne (by simp [bipTerm, adjMatrix_apply, hna])
    have h2 : G.Adj u₂ w₂ := by by_contra hna; exact hne (by simp [bipTerm, adjMatrix_apply, hna])
    have h3 : ¬ G.Adj w₁ u₂ := fun hadj ↦ hne (by simp [bipTerm, adjMatrix_apply, hadj])
    have h4 : ¬ G.Adj w₂ u₁ := fun hadj ↦ hne (by simp [bipTerm, adjMatrix_apply, hadj])
    have hu12 : u₁ ≠ u₂ := fun heq ↦ h3 (heq ▸ h1.symm)
    have hw12 : w₁ ≠ w₂ := fun heq ↦ h4 (heq ▸ h1.symm)
    let g : Fin 2 ⊕ Fin 2 → V | .inl 0 => u₁ | .inl 1 => w₁ | .inr 0 => u₂ | .inr 1 => w₂
    have hginj : Function.Injective g := by
      rintro (i | i) (j | j) heq <;> fin_cases i <;> fin_cases j <;> simp only [g] at heq
      all_goals first | rfl | exact absurd heq hu12 | exact absurd heq.symm hu12 |
        exact absurd heq hw12 | exact absurd heq.symm hw12 |
        (have hc := congrArg c heq; simp [hcu₁, hcw₁, hcu₂, hcw₂] at hc)
    have huu : ¬ G.Adj u₁ u₂ := fun hadj ↦ c.valid hadj (hcu₁.trans hcu₂.symm)
    have hww : ¬ G.Adj w₁ w₂ := fun hadj ↦ c.valid hadj (hcw₁.trans hcw₂.symm)
    refine hempty.elim ⟨⟨g, hginj⟩, ?_⟩
    intro a b
    rcases a with (i | i) <;> rcases b with (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp only [Function.Embedding.coeFn_mk, g, twoK2Graph_adj_inl, twoK2Graph_adj_inr,
        not_twoK2Graph_adj_inl_inr, not_twoK2Graph_adj_inr_inl]
    · simp
    · exact iff_of_true h1 (by decide)
    · exact iff_of_true h1.symm (by decide)
    · simp
    · exact iff_of_false huu id
    · exact iff_of_false (fun hadj ↦ h4 hadj.symm) id
    · exact iff_of_false h3 id
    · exact iff_of_false hww id
    · exact iff_of_false (fun hadj ↦ huu hadj.symm) id
    · exact iff_of_false (fun hadj ↦ h3 hadj.symm) id
    · exact iff_of_false h4 id
    · exact iff_of_false (fun hadj ↦ hww hadj.symm) id
    · simp
    · exact iff_of_true h2 (by decide)
    · exact iff_of_true h2.symm (by decide)
    · simp
  · intro hall; refine ⟨fun emb ↦ ?_⟩
    have hadj1 : G.Adj (emb (.inl 0)) (emb (.inl 1)) := emb.map_rel_iff.mpr (by simp)
    have hadj2 : G.Adj (emb (.inr 0)) (emb (.inr 1)) := emb.map_rel_iff.mpr (by simp)
    have hno (i j : Fin 2) (h : G.Adj (emb (.inl i)) (emb (.inr j))) : False :=
      (not_twoK2Graph_adj_inl_inr i j) (emb.map_rel_iff.mp h)
    have horient (x y : V) (hxy : G.Adj x y) :
        ∃ u w : V, c u = false ∧ c w = true ∧ G.Adj u w ∧ (u = x ∧ w = y ∨ u = y ∧ w = x) := by
      have hne := c.valid hxy
      cases hx : c x <;> cases hy : c y
      · exact absurd (hx.trans hy.symm) hne
      · exact ⟨x, y, hx, hy, hxy, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨y, x, hy, hx, hxy.symm, Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd (hx.trans hy.symm) hne
    obtain ⟨u₁, w₁, hcu₁, hcw₁, hadj_1, hmem1⟩ := horient _ _ hadj1
    obtain ⟨u₂, w₂, hcu₂, hcw₂, hadj_2, hmem2⟩ := horient _ _ hadj2
    have hna1 : ¬ G.Adj w₁ u₂ := by
      rcases hmem1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hmem2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hno _ _
    have hna2 : ¬ G.Adj w₂ u₁ := by
      rcases hmem1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hmem2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact fun h ↦ hno _ _ h.symm
    have hzero := hall u₁ w₁ u₂ w₂
    simp [bipTerm, hcu₁, hcw₁, hcu₂, hcw₂, adjMatrix_apply, hadj_1, hadj_2, hna1, hna2] at hzero

/-- Among bipartite graphs, `2K₂`-freeness is invariant under generalized cospectrality. -/
theorem AreGeneralizedCospectral.isEmpty_twoK2Graph_embedding_iff_of_isBipartite {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreGeneralizedCospectral H)
    (hG : G.IsBipartite) : IsEmpty (twoK2Graph ↪g G) ↔ IsEmpty (twoK2Graph ↪g H) := by
  rw [hG.isEmpty_twoK2Graph_embedding_iff,
    (h.1.isBipartite_iff.mp hG).isEmpty_twoK2Graph_embedding_iff,
    h.1.card_edgeFinset_eq, h.1.trace_adjMatrix_pow_nat_eq 4, h.adjWalkCount_eq 3]

/-- The class of `2K₂`-free bipartite graphs is closed under generalized cospectrality. -/
theorem AreGeneralizedCospectral.isBipartite_and_isEmpty_twoK2Graph_embedding_iff
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G.AreGeneralizedCospectral H) :
    (G.IsBipartite ∧ IsEmpty (twoK2Graph ↪g G)) ↔
      (H.IsBipartite ∧ IsEmpty (twoK2Graph ↪g H)) :=
  ⟨fun ⟨hG, h2⟩ ↦ ⟨h.1.isBipartite_iff.mp hG,
      (h.isEmpty_twoK2Graph_embedding_iff_of_isBipartite hG).mp h2⟩,
    fun ⟨hH, h2⟩ ↦ ⟨h.1.isBipartite_iff.mpr hH,
      (h.symm.isEmpty_twoK2Graph_embedding_iff_of_isBipartite hH).mp h2⟩⟩
end SpectralInvariants

section Witnesses
/-- Every edgeless finite simple graph is determined by its spectrum (DS). -/
theorem isDeterminedBySpectrum_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).IsDeterminedBySpectrum := by
  intro m H _ hcos
  have htr := hcos.trace_adjMatrix_pow_nat_eq 2
  rw [sq, adjMatrix_bot, zero_mul, Matrix.trace_zero, trace_adjMatrix_sq_nat] at htr
  have hedge : H.edgeFinset.card = 0 := by omega
  have hHbot : H = ⊥ := by
    ext u v; simp only [bot_adj, iff_false]; intro hadj
    exact Finset.card_ne_zero_of_mem ((H.mem_edgeFinset (e := s(u, v))).mpr hadj) hedge
  subst hHbot
  exact ⟨⟨Fintype.equivOfCardEq (by simpa using hcos.card_eq), fun {_ _} ↦ Iff.rfl⟩⟩

/-- Every complete finite simple graph is determined by its spectrum (DS). -/
theorem isDeterminedBySpectrum_top {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).IsDeterminedBySpectrum := by
  intro m H _ hcos
  have htop_iso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin m)) :=
    Iso.completeGraph (Fintype.equivOfCardEq (by simpa using hcos.card_eq))
  have hedge : H.edgeFinset.card = (⊤ : SimpleGraph (Fin m)).edgeFinset.card := by
    rw [← hcos.card_edgeFinset_eq, htop_iso.areCospectral.card_edgeFinset_eq]
  have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset := fun e he ↦ by
    rcases Sym2.mk_surjective e with ⟨⟨u, v⟩, rfl⟩
    rw [mem_edgeFinset] at he ⊢; simp [H.ne_of_adj he]
  have hHtop : H = ⊤ := by
    ext u v; simpa [mem_edgeFinset] using
      congrArg (s(u, v) ∈ ·) (Finset.eq_of_subset_of_card_le hsub hedge.ge)
  subst hHtop; exact ⟨htop_iso⟩

/-- `⊥ : SimpleGraph (Fin 2)` is determined by its spectrum. -/
theorem isDeterminedBySpectrum_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsDeterminedBySpectrum := isDeterminedBySpectrum_bot

/-- `⊥ : SimpleGraph (Fin 2)` is determined by its generalized spectrum. -/
theorem isDeterminedByGeneralizedSpectrum_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsDeterminedByGeneralizedSpectrum :=
  isDeterminedBySpectrum_bot_fin_two.isDeterminedByGeneralizedSpectrum

/-- `⊤ : SimpleGraph (Fin 2)` is determined by its spectrum. -/
theorem isDeterminedBySpectrum_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsDeterminedBySpectrum := isDeterminedBySpectrum_top

/-- `⊤ : SimpleGraph (Fin 2)` is determined by its generalized spectrum. -/
theorem isDeterminedByGeneralizedSpectrum_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsDeterminedByGeneralizedSpectrum :=
  isDeterminedBySpectrum_top_fin_two.isDeterminedByGeneralizedSpectrum

/-- Integer characteristic polynomial of `completeBipartiteGraph (Fin r) (Fin s)` for `r, s ≥ 1`. -/
theorem charpoly_adjMatrix_completeBipartiteGraph_int {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ((completeBipartiteGraph (Fin r) (Fin s)).adjMatrix ℤ).charpoly =
      Polynomial.X ^ (r + s - 2) * (Polynomial.X ^ 2 - Polynomial.C ((r * s : ℕ) : ℤ)) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton (0 : ℤ)).infinite_compl.mono fun x hx ↦ ?_)
  have hxQ : (x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by simpa using hx)
  let D₁ : Matrix (Fin r) (Fin r) ℚ := (x : ℚ) • 1
  let D₂ : Matrix (Fin s) (Fin s) ℚ := (x : ℚ) • 1
  let R₂ : Matrix (Fin s) (Fin s) ℚ := (x : ℚ)⁻¹ • 1
  let _ : Invertible D₂ := ⟨R₂,
    by dsimp [D₂, R₂]; rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
        inv_mul_cancel₀ hxQ, one_smul],
    by dsimp [D₂, R₂]; rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
        mul_inv_cancel₀ hxQ, one_smul]⟩
  let u₁ : Matrix (Fin r) Unit ℚ := Matrix.replicateCol Unit 1
  let v₁ : Matrix Unit (Fin r) ℚ := Matrix.replicateRow Unit 1
  let u₂ : Matrix (Fin s) Unit ℚ := Matrix.replicateCol Unit 1
  let v₂ : Matrix Unit (Fin s) ℚ := Matrix.replicateRow Unit 1
  let P : ℤ[X] := ((completeBipartiteGraph (Fin r) (Fin s)).adjMatrix ℤ).charpoly
  have hevalQ : ((P.eval x : ℤ) : ℚ) =
      (Matrix.fromBlocks D₁ (-(u₁ * v₂)) (-(u₂ * v₁)) D₂).det := by
    have hhom := Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℚ) x
    simp only [Polynomial.eval₂_id, RingHom.comp_id, Int.coe_castRingHom] at hhom
    rw [hhom, ← Polynomial.eval_map, charpoly_adjMatrix_map _ (Int.castRingHom ℚ),
      eval_charpoly_eq_det_sub]; congr 1
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [D₁, adjMatrix_apply]
      · simp [D₁, hij, adjMatrix_apply]
    · simp [u₁, v₂, Matrix.mul_apply, adjMatrix_apply]
    · simp [u₂, v₁, Matrix.mul_apply, adjMatrix_apply]
    · by_cases hij : i = j
      · subst hij; simp [D₂, adjMatrix_apply]
      · simp [D₂, hij, adjMatrix_apply]
  have hdetQ : (Matrix.fromBlocks D₁ (-(u₁ * v₂)) (-(u₂ * v₁)) D₂).det =
      (x : ℚ) ^ (r + s - 2) * ((x : ℚ) ^ 2 - (r : ℚ) * (s : ℚ)) := by
    rw [Matrix.det_fromBlocks₂₂, show D₂.det = (x : ℚ) ^ s by simp [D₂], show ⅟D₂ = R₂ from rfl]
    have hprod : (-(u₁ * v₂)) * R₂ * (-(u₂ * v₁)) = ((s : ℚ) * (x : ℚ)⁻¹) • (u₁ * v₁) := by
      ext i j; simp [u₁, v₁, u₂, v₂, R₂, Matrix.mul_apply, Matrix.smul_apply, mul_comm]
    have hfactor : D₁ - ((s : ℚ) * (x : ℚ)⁻¹) • (u₁ * v₁) =
        (x : ℚ) • (1 - (((s : ℚ) * (x : ℚ)⁻¹ * (x : ℚ)⁻¹) • u₁) * v₁) := by
      ext i j; simp only [D₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_mul, smul_eq_mul]
      field_simp [hxQ]
    rw [hprod, hfactor, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_sub_mul_comm,
      Matrix.det_unique]
    have h1 : ((1 : Matrix Unit Unit ℚ) -
        v₁ * (((s : ℚ) * (x : ℚ)⁻¹ * (x : ℚ)⁻¹) • u₁)) default default =
        1 - (r : ℚ) * (s : ℚ) * (x : ℚ)⁻¹ * (x : ℚ)⁻¹ := by
      simp only [v₁, u₁, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.replicateRow_apply, Matrix.replicateCol_apply, Pi.one_apply, one_mul, smul_eq_mul,
        mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h1]
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [show 1 + r' + (1 + s') - 2 = r' + s' by omega, pow_add, pow_add, pow_add, pow_one]
    field_simp [hxQ]
  apply Int.cast_injective (α := ℚ); rw [hevalQ, hdetQ]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Nat.cast_mul]

private def cycleFourIsoK22 : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv :=
    { toFun := fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
      invFun := fun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide

/-- The star `K_{1,4}` and the disjoint union `C_4 ⊕g K_1` are cospectral. -/
theorem areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot :
    (completeBipartiteGraph (Fin 1) (Fin 4)).AreCospectral
      (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  rw [areCospectral_iff_charpoly_int,
    charpoly_adjMatrix_completeBipartiteGraph_int (by omega) (by omega),
    charpoly_adjMatrix_sum, cycleFourIsoK22.charpoly_adjMatrix_eq ℤ,
    charpoly_adjMatrix_completeBipartiteGraph_int (by omega) (by omega),
    charpoly_adjMatrix_of_unique (⊥ : SimpleGraph (Fin 1)) ℤ]
  norm_num; ring

/-- The star `K_{1,4}` and the disjoint union `C_4 ⊕g K_1` are not isomorphic. -/
theorem isEmpty_iso_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot :
    IsEmpty (completeBipartiteGraph (Fin 1) (Fin 4) ≃g
      (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))) := by
  refine ⟨fun e ↦ ?_⟩
  have hdeg0 : (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).degree (.inr 0) = 0 := by
    rw [degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro (_ | _) hv <;> rw [mem_neighborFinset] at hv
    · exact not_adj_sum_inl_inr _ _ hv.symm
    · exact by have hbot := sum_adj_inr.mp hv; simp at hbot
  have hdeg_pos : 0 < (completeBipartiteGraph (Fin 1) (Fin 4)).degree (e.symm (.inr 0)) := by
    rcases e.symm (.inr 0) with (_ | _)
    · exact Finset.card_pos.mpr ⟨Sum.inr (0 : Fin 4), (mem_neighborFinset ..).mpr (by simp)⟩
    · exact Finset.card_pos.mpr ⟨Sum.inl (0 : Fin 1), (mem_neighborFinset ..).mpr (by simp)⟩
  have heq := e.symm.degree_eq (.inr 0); omega

/-- The star `K_{1,4}` and the disjoint union `C_4 ⊕g K_1` are not generalized cospectral. -/
theorem not_areGeneralizedCospectral_completeBipartiteGraph_one_four :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).AreGeneralizedCospectral
      (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  intro hgcos; have hw2 := hgcos.adjWalkCount_eq 2
  have h1 : (completeBipartiteGraph (Fin 1) (Fin 4)).adjWalkCount 2 = 20 := by
    rw [adjWalkCount_two]; decide
  have h2 : (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).adjWalkCount 2 = 16 := by
    rw [adjWalkCount_sum, adjWalkCount_two, adjWalkCount_two]; decide
  omega

/-- The star `K_{1,4}` is not determined by its spectrum (DS). -/
theorem not_isDeterminedBySpectrum_completeBipartiteGraph_one_four :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).IsDeterminedBySpectrum := fun hds ↦
  isEmpty_iso_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot.elim
    (hds.nonempty_iso areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot).some
end Witnesses

end SimpleGraph
