/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.SimpleGraph.Frucht
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Orthogonal Switching, Regular Orthogonal Matrices, and Real Cospectrality

Matrix-theoretic and graph-theoretic foundations of orthogonal graph switching on `SimpleGraph`:

1. **Real cospectrality (`SimpleGraph.AreRCospectral`)**: equivalence relation, isomorphism and
   complement invariance, orthogonal conjugation (`areRCospectral_of_mul_eq_of_allOnes`), and
   generalized cospectrality.
2. **Regular orthogonal matrices & integral columns**: `Matrix.IsRegularOrthogonal` (`s ^ 2 = 1`,
   column sums, `Qᵀ J Q = J`), `Matrix.HasNoIntegralCols` (`Q ↔ Qᵀ`, block-identity trap
   `not_hasNoIntegralCols_fromBlocks_one`), and `Matrix.AreMatrixEquivalent`.
3. **Respecting vectors & switching graphs**: `Matrix.IsBinaryVec`, `Matrix.IsRespectingVec`,
   `Matrix.respectingVecs` (`binaryVecEquivBool`, `ratRespectingBools`,
   `respectingVecsEquivOfPerm`), `Matrix.switchedAdjMatrix`, `Matrix.IsSwitchingGraph`,
   `Matrix.isRatSwitchingGraph`, complement closure, and `isAdjMatrix_iff_isZeroOneMatrix`.
4. **Host `Q`-switching, `autQ`, and distinguishing**: `SimpleGraph.HasQSwitchingTuple`,
   `HasQSwitchingSet`, `HasQGammaSwitchingTuple`, `switchingMatrix`, `qSwitch`, cospectrality /
   `ℝ`-cospectrality / generalized cospectrality, transpose inversion, complement switching,
   `permVecAct`, `respectingVecsStab`, `autQ`, `IsDistinguishing`, `IsSwitchingDistinguishing`,
   and mate criterion (`isSwitchingDistinguishing_of_exists_cospectralMate_qSwitch`).
5. **GM₄ and sharpness witnesses**: `Matrix.qGM4`, genuine generalized cospectral mate
   `SimpleGraph.gm4MateGraph` (`C₆ ⊔ K₁` → `S(K₁,₃)`), `Matrix.nonRegularOrth`, and
   `Matrix.qReg3x3` sharpness witnesses failing `IsDistinguishing` and `IsSwitchingDistinguishing`.

## References

* Aida Abiad, Nils van de Berg, Robin Simoens, *Counting cospectral graphs obtained via
  switching*, arXiv:2503.08627 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

private lemma charpoly_neg_sub_one {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    (-M - 1).charpoly =
      (-1 : ℝ[X]) ^ Fintype.card V * M.charpoly.comp (-Polynomial.X - 1) := by
  let ψ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X - 1)
  have hψ : ∀ p : ℝ[X], ψ p = p.comp (-Polynomial.X - 1) := fun p ↦ by simp [ψ, Polynomial.comp]
  have hmat : (-M - 1).charmatrix = -(M.charmatrix.map ψ) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp [ψ, Matrix.charmatrix_apply_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    · simp [ψ, hij]
  have hdet : (M.charmatrix.map ψ).det = ψ M.charpoly := by
    rw [Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [Matrix.charpoly, hmat, Matrix.det_neg, hdet, hψ]

private lemma adjMatrix_compl_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Gᶜ.adjMatrix ℝ = AssociationScheme.allOnes V ℝ - 1 - G.adjMatrix ℝ := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj i j <;>
      simp [hij, hadj, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, Matrix.one_apply_ne]

private lemma permMatrix_mulVec_apply {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (σ : Equiv.Perm V) (v : V → R) (i : V) : (σ.permMatrix R *ᵥ v) i = v (σ i) :=
  congrFun (Matrix.permMatrix_mulVec σ) i

private lemma permMatrix_mul_apply {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (σ : Equiv.Perm V) (M : Matrix V V R) (i j : V) : (σ.permMatrix R * M) i j = M (σ i) j :=
  permMatrix_mulVec_apply σ (fun k ↦ M k j) i

private lemma mul_permMatrix_apply {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (σ : Equiv.Perm V) (i j : V) :
    (M * σ.permMatrix R) i j = M i (σ⁻¹ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
  · simp [Equiv.Perm.permMatrix]
  · intro k _ hk
    have hne : σ k ≠ j := fun heq ↦ hk ((heq ▸ Equiv.symm_apply_apply σ k).symm)
    simp [Equiv.Perm.permMatrix, hne]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))

private lemma transpose_permMatrix_mul_permMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (σ : Equiv.Perm V) : (σ.permMatrix R)ᵀ * σ.permMatrix R = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private lemma permMatrix_mul_transpose_permMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (σ : Equiv.Perm V) : σ.permMatrix R * (σ.permMatrix R)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

private lemma permMatrix_mem_orthogonalGroup {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) : σ.permMatrix ℝ ∈ Matrix.orthogonalGroup V ℝ :=
  (Matrix.mem_orthogonalGroup_iff V ℝ).mpr (permMatrix_mul_transpose_permMatrix σ)

private lemma map_adjMatrix_ratCast {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℚ).map (Rat.castHom ℝ) = G.adjMatrix ℝ := by
  ext i j; simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp

private lemma isBinaryVec_ratCast_iff {V : Type*} {v : V → ℚ} :
    (∀ i, (v i : ℝ) = 0 ∨ (v i : ℝ) = 1) ↔ ∀ i, v i = 0 ∨ v i = 1 :=
  forall_congr' fun _ ↦ by
    rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp, show (1 : ℝ) = ((1 : ℚ) : ℝ) by simp,
      Rat.cast_inj, Rat.cast_inj]

/-! ### 1. Real Cospectrality (`SimpleGraph.AreRCospectral`) -/

namespace SimpleGraph
section RCospectral

variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

/-- Two finite simple graphs `G` and `H` are **ℝ-cospectral** if `(A(G) + r J).charpoly` equals
`(A(H) + r J).charpoly` for every `r : ℝ`. -/
def AreRCospectral (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∀ r : ℝ, (G.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ).charpoly =
    (H.adjMatrix ℝ + r • AssociationScheme.allOnes W ℝ).charpoly

@[grind =] lemma areRCospectral_iff (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.AreRCospectral H ↔
      ∀ r : ℝ, (G.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ).charpoly =
        (H.adjMatrix ℝ + r • AssociationScheme.allOnes W ℝ).charpoly := Iff.rfl
theorem AreRCospectral.refl (G : SimpleGraph V) [DecidableRel G.Adj] : G.AreRCospectral G :=
  fun _ ↦ rfl
@[symm] theorem AreRCospectral.symm {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreRCospectral H) : H.AreRCospectral G :=
  fun r ↦ (h r).symm
@[trans] theorem AreRCospectral.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hGH : G.AreRCospectral H) (hHK : H.AreRCospectral K) : G.AreRCospectral K :=
  fun r ↦ (hGH r).trans (hHK r)
theorem Iso.areRCospectral {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : G.AreRCospectral H := fun r ↦ by
  have hsum : (G.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ).reindex e.toEquiv e.toEquiv =
      H.adjMatrix ℝ + r • AssociationScheme.allOnes W ℝ := by
    rw [← e.reindex_adjMatrix ℝ]; ext x y
    simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, AssociationScheme.allOnes_apply]
    rfl
  rw [← hsum, Matrix.charpoly_reindex]
theorem AreRCospectral.areCospectral {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreRCospectral H) : G.AreCospectral H := by
  rw [areCospectral_def]; simpa using h 0
theorem AreRCospectral.card_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreRCospectral H) :
    Fintype.card V = Fintype.card W := h.areCospectral.card_eq

theorem AreRCospectral.compl {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreRCospectral H) :
    Gᶜ.AreRCospectral Hᶜ := fun r ↦ by
  have hG : Gᶜ.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ =
      -(G.adjMatrix ℝ + (-(r + 1)) • AssociationScheme.allOnes V ℝ) - 1 := by
    rw [adjMatrix_compl_eq]; ext i j; simp; ring
  have hH : Hᶜ.adjMatrix ℝ + r • AssociationScheme.allOnes W ℝ =
      -(H.adjMatrix ℝ + (-(r + 1)) • AssociationScheme.allOnes W ℝ) - 1 := by
    rw [adjMatrix_compl_eq]; ext i j; simp; ring
  rw [hG, hH, charpoly_neg_sub_one, charpoly_neg_sub_one, h.card_eq, h (-(r + 1))]
@[simp, grind =] theorem areRCospectral_compl_iff (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Gᶜ.AreRCospectral Hᶜ ↔ G.AreRCospectral H :=
  ⟨fun h ↦ by simpa [compl_compl] using h.compl, AreRCospectral.compl⟩
theorem AreRCospectral.areGeneralizedCospectral {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreRCospectral H) :
    G.AreGeneralizedCospectral H := by
  rw [areGeneralizedCospectral_def]; exact ⟨h.areCospectral, h.compl.areCospectral⟩
theorem areRCospectral_of_mul_eq_of_allOnes {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.orthogonalGroup V ℝ) (hA : Uᵀ * G.adjMatrix ℝ * U = H.adjMatrix ℝ)
    (hJ : Uᵀ * AssociationScheme.allOnes V ℝ * U = AssociationScheme.allOnes V ℝ) :
    G.AreRCospectral H := fun r ↦ by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff V ℝ).mp hU
  have hconj : H.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ =
      Uᵀ * ((G.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ) * U) := by
    calc H.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ
        = Uᵀ * G.adjMatrix ℝ * U + r • (Uᵀ * AssociationScheme.allOnes V ℝ * U) := by rw [hA, hJ]
      _ = Uᵀ * ((G.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ) * U) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
  calc (G.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ).charpoly
      = ((G.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ) * U * Uᵀ).charpoly := by
          rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    _ = (Uᵀ * ((G.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ) * U)).charpoly :=
          Matrix.charpoly_mul_comm _ _
    _ = (H.adjMatrix ℝ + r • AssociationScheme.allOnes V ℝ).charpoly := by rw [← hconj]
end RCospectral
end SimpleGraph

/-! ### 2. Regular Orthogonal Matrices, Integral Columns, and Equivalence -/

namespace Matrix
section RegularOrthogonal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An orthogonal matrix `Q ∈ O(V)` is **regular orthogonal** if it has constant row sum. -/
def IsRegularOrthogonal (Q : Matrix V V ℝ) : Prop :=
  Q ∈ Matrix.orthogonalGroup V ℝ ∧ ∃ s : ℝ, ∀ i : V, ∑ j : V, Q i j = s
@[grind =] lemma isRegularOrthogonal_iff {Q : Matrix V V ℝ} :
    Q.IsRegularOrthogonal ↔
      Q ∈ Matrix.orthogonalGroup V ℝ ∧ ∃ s : ℝ, ∀ i : V, ∑ j : V, Q i j = s := Iff.rfl
theorem IsRegularOrthogonal.mem_orthogonalGroup {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal) :
    Q ∈ Matrix.orthogonalGroup V ℝ := hQ.1
theorem IsRegularOrthogonal.sq_eq_one [Nonempty V] {Q : Matrix V V ℝ}
    (hQ : Q.IsRegularOrthogonal) {s : ℝ} (hs : ∀ i : V, ∑ j : V, Q i j = s) : s ^ 2 = 1 := by
  have hmul : Q *ᵥ (1 : V → ℝ) = s • (1 : V → ℝ) := funext fun i ↦ by
    simp [Matrix.mulVec, dotProduct, hs i]
  have hdot : (Q *ᵥ (1 : V → ℝ)) ⬝ᵥ (Q *ᵥ (1 : V → ℝ)) = (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) := by
    calc (Q *ᵥ (1 : V → ℝ)) ⬝ᵥ (Q *ᵥ (1 : V → ℝ))
        = (1 : V → ℝ) ᵥ* Qᵀ ⬝ᵥ (Q *ᵥ (1 : V → ℝ)) := by rw [Matrix.vecMul_transpose]
      _ = (1 : V → ℝ) ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ (1 : V → ℝ))) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) := by
            rw [Matrix.mulVec_mulVec, (mem_orthogonalGroup_iff' V ℝ).mp hQ.1, Matrix.one_mulVec]
  rw [hmul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hdot
  have hcard : ((1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)) = (Fintype.card V : ℝ) := by simp [dotProduct]
  have hpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard] at hdot
  exact mul_right_cancel₀ hpos (by linarith [hdot] : s ^ 2 * (Fintype.card V : ℝ) = 1 * _)
theorem IsRegularOrthogonal.sum_col_eq {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal) {s : ℝ}
    (hs : ∀ i : V, ∑ j : V, Q i j = s) (j : V) : ∑ i : V, Q i j = s := by
  have : Nonempty V := ⟨j⟩; have hsq := hQ.sq_eq_one hs
  have hmul : Q *ᵥ (1 : V → ℝ) = s • (1 : V → ℝ) := funext fun i ↦ by
    simp [Matrix.mulVec, dotProduct, hs i]
  have h1 := congrArg (Qᵀ *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, (mem_orthogonalGroup_iff' V ℝ).mp hQ.1, Matrix.one_mulVec,
    Matrix.mulVec_smul] at h1
  have h2 := congrArg (s • ·) h1.symm; rw [smul_smul, ← sq, hsq, one_smul] at h2
  simpa [Matrix.mulVec, dotProduct] using (congrFun h2.symm j).symm
theorem IsRegularOrthogonal.transpose {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal) :
    Qᵀ.IsRegularOrthogonal := by
  have hcol := fun {s} hs j ↦ hQ.sum_col_eq (s := s) hs j
  obtain ⟨hO, s, hs⟩ := hQ; exact ⟨transpose_mem_unitaryGroup_iff.mpr hO, s, hcol hs⟩
@[simp, grind =] lemma isRegularOrthogonal_transpose_iff {Q : Matrix V V ℝ} :
    Qᵀ.IsRegularOrthogonal ↔ Q.IsRegularOrthogonal :=
  ⟨fun h ↦ by simpa using h.transpose, IsRegularOrthogonal.transpose⟩
theorem IsRegularOrthogonal.transpose_mul_allOnes_mul {Q : Matrix V V ℝ}
    (hQ : Q.IsRegularOrthogonal) :
    Qᵀ * AssociationScheme.allOnes V ℝ * Q = AssociationScheme.allOnes V ℝ := by
  ext i j; have : Nonempty V := ⟨i⟩
  have hsq : ∀ {s}, (∀ k, ∑ l : V, Q k l = s) → s ^ 2 = 1 := fun hs ↦ hQ.sq_eq_one hs
  have hcol : ∀ {s}, (∀ k, ∑ l : V, Q k l = s) → ∀ k, ∑ l : V, Q l k = s :=
    fun hs ↦ hQ.sum_col_eq hs
  obtain ⟨_, s, hs⟩ := hQ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, AssociationScheme.allOnes_apply, mul_one]
  calc ∑ k : V, (∑ l : V, Q l i) * Q k j
      = ∑ k : V, s * Q k j := Finset.sum_congr rfl fun k _ ↦ by rw [hcol hs i]
    _ = s * ∑ k : V, Q k j := (Finset.mul_sum _ _ _).symm
    _ = 1 := by rw [hcol hs j, ← sq, hsq hs]
theorem IsRegularOrthogonal.mul_allOnes_mul_transpose {Q : Matrix V V ℝ}
    (hQ : Q.IsRegularOrthogonal) :
    Q * AssociationScheme.allOnes V ℝ * Qᵀ = AssociationScheme.allOnes V ℝ := by
  simpa using hQ.transpose.transpose_mul_allOnes_mul
theorem isRegularOrthogonal_one : (1 : Matrix V V ℝ).IsRegularOrthogonal :=
  ⟨Submonoid.one_mem _, 1, fun i ↦ by simp [Matrix.one_apply]⟩
theorem IsRegularOrthogonal.mul {Q₁ Q₂ : Matrix V V ℝ}
    (h₁ : Q₁.IsRegularOrthogonal) (h₂ : Q₂.IsRegularOrthogonal) :
    (Q₁ * Q₂).IsRegularOrthogonal := by
  obtain ⟨hO₁, s₁, hs₁⟩ := h₁; obtain ⟨hO₂, s₂, hs₂⟩ := h₂
  refine ⟨Submonoid.mul_mem _ hO₁ hO₂, s₁ * s₂, fun i ↦ ?_⟩
  simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hs₂, ← Finset.sum_mul, hs₁]
theorem isRegularOrthogonal_permMatrix (σ : Equiv.Perm V) :
    (σ.permMatrix ℝ).IsRegularOrthogonal :=
  ⟨permMatrix_mem_orthogonalGroup σ, 1, fun i ↦ by
    have h1 : (σ.permMatrix ℝ *ᵥ (1 : V → ℝ)) i = ∑ j : V, σ.permMatrix ℝ i j := by
      simp [Matrix.mulVec, dotProduct]
    rw [← h1, permMatrix_mulVec_apply]; rfl⟩
end RegularOrthogonal

section IntegralColsAndEquiv

/-- A real matrix `Q` has **no integral columns** if no column consists solely of integers. -/
def HasNoIntegralCols {V : Type*} (Q : Matrix V V ℝ) : Prop :=
  ∀ j : V, ¬ ∀ i : V, ∃ z : ℤ, Q i j = (z : ℝ)
@[grind =] lemma hasNoIntegralCols_iff {V : Type*} {Q : Matrix V V ℝ} :
    Q.HasNoIntegralCols ↔ ∀ j : V, ¬ ∀ i : V, ∃ z : ℤ, Q i j = (z : ℝ) := Iff.rfl
private lemma mem_orthogonalGroup_exists_single_of_forall_int {V : Type*} [Fintype V]
    [DecidableEq V] {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ) {j : V}
    (hint : ∀ i : V, ∃ z : ℤ, Q i j = (z : ℝ)) :
    ∃ i₀ : V, (Q i₀ j = 1 ∨ Q i₀ j = -1) ∧ ∀ i ≠ i₀, Q i j = 0 := by
  choose z hz using hint
  have hsum_real : ∑ i : V, ((z i : ℤ) : ℝ) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, hz, sq] using
      congrFun (congrFun ((mem_orthogonalGroup_iff' V ℝ).mp hQ) j) j
  have hZ : ∑ i : V, (z i) ^ 2 = 1 := by exact_mod_cast hsum_real
  have hsum_nat : ∑ i : V, (z i).natAbs ^ 2 = 1 := (Nat.cast_inj (R := ℤ)).mp <| by
    rw [Nat.cast_sum]; simp_rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]; exact hZ
  obtain ⟨i₀, _, hpos⟩ : ∃ i ∈ Finset.univ, 0 < (z i).natAbs := by
    by_contra h; push Not at h
    have h0 : ∑ i : V, (z i).natAbs ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Nat.le_zero.mp (h i (Finset.mem_univ i))]
    omega
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ (z i).natAbs ^ 2) (Finset.mem_univ i₀)
  have hge1 : 1 ≤ (z i₀).natAbs ^ 2 := Nat.one_le_pow 2 _ hpos
  have hrem0 : ∑ i ∈ Finset.univ.erase i₀, (z i).natAbs ^ 2 = 0 := by omega
  have hpm : z i₀ = 1 ∨ z i₀ = -1 := Int.natAbs_eq_iff.mp (by nlinarith)
  refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
  · rcases hpm with h | h <;> [exact Or.inl (by rw [hz i₀, h]; norm_num);
      exact Or.inr (by rw [hz i₀, h]; norm_num)]
  · have hzi0 : (z i).natAbs ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff.mp hrem0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    rw [hz i, Int.natAbs_eq_zero.mp (Nat.pow_eq_zero.mp hzi0).1, Int.cast_zero]
private lemma mem_orthogonalGroup_row_zero_of_sq_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ) {i₀ j : V} (hsq : Q i₀ j ^ 2 = 1) :
    ∀ k ≠ j, Q i₀ k = 0 := by
  have hsum : ∑ k : V, Q i₀ k ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using
      congrFun (congrFun ((mem_orthogonalGroup_iff V ℝ).mp hQ) i₀) i₀
  have hsum_erase : ∑ k ∈ Finset.univ.erase j, Q i₀ k ^ 2 = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun k ↦ Q i₀ k ^ 2) (Finset.mem_univ j); linarith
  intro k hkj
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_erase
    k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩))
theorem hasNoIntegralCols_iff_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ) :
    Q.HasNoIntegralCols ↔ Qᵀ.HasNoIntegralCols := by
  have haux : ∀ {A : Matrix V V ℝ}, A ∈ Matrix.orthogonalGroup V ℝ →
      Aᵀ.HasNoIntegralCols → A.HasNoIntegralCols := by
    intro A hA hAt j hj
    obtain ⟨i₀, hpm, _⟩ := mem_orthogonalGroup_exists_single_of_forall_int hA hj
    have hrow := mem_orthogonalGroup_row_zero_of_sq_eq_one hA
      (by rcases hpm with h | h <;> rw [h] <;> norm_num)
    refine hAt i₀ fun k ↦ ?_; by_cases hkj : k = j
    · subst hkj; exact hpm.elim (fun h ↦ ⟨1, by simpa using h⟩) (fun h ↦ ⟨-1, by simpa using h⟩)
    · exact ⟨0, by simpa using hrow k hkj⟩
  exact ⟨fun h ↦ haux (transpose_mem_unitaryGroup_iff.mpr hQ) (by simpa), haux hQ⟩
theorem not_hasNoIntegralCols_fromBlocks_one {V W : Type*} [DecidableEq W] [Nonempty W]
    (Q : Matrix V V ℝ) :
    ¬ (Matrix.fromBlocks Q 0 0 (1 : Matrix W W ℝ)).HasNoIntegralCols := by
  intro hno; obtain ⟨w⟩ := ‹Nonempty W›; refine hno (.inr w) fun r ↦ ?_
  rcases r with i | w'
  · exact ⟨0, by simp⟩
  · by_cases hw : w' = w
    · subst hw; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Matrix.one_apply_ne hw]⟩

section Equivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two matrices `U, Q : Matrix V V ℝ` are **permutation equivalent** if `U = Pᵀ Q R`. -/
def AreMatrixEquivalent (U Q : Matrix V V ℝ) : Prop :=
  ∃ p r : Equiv.Perm V, U = (p.permMatrix ℝ)ᵀ * Q * r.permMatrix ℝ
@[grind =] lemma areMatrixEquivalent_iff {U Q : Matrix V V ℝ} :
    AreMatrixEquivalent U Q ↔
      ∃ p r : Equiv.Perm V, U = (p.permMatrix ℝ)ᵀ * Q * r.permMatrix ℝ := Iff.rfl
theorem AreMatrixEquivalent.refl (Q : Matrix V V ℝ) : AreMatrixEquivalent Q Q := ⟨1, 1, by simp⟩
@[symm] theorem AreMatrixEquivalent.symm {U Q : Matrix V V ℝ} (h : AreMatrixEquivalent U Q) :
    AreMatrixEquivalent Q U := by
  obtain ⟨p, r, rfl⟩ := h; refine ⟨p⁻¹, r⁻¹, ?_⟩
  rw [Matrix.transpose_permMatrix, inv_inv]
  calc Q = (p.permMatrix ℝ * (p.permMatrix ℝ)ᵀ) * Q * (r.permMatrix ℝ * (r.permMatrix ℝ)ᵀ) := by
          rw [permMatrix_mul_transpose_permMatrix, permMatrix_mul_transpose_permMatrix,
            Matrix.one_mul, Matrix.mul_one]
    _ = p.permMatrix ℝ * ((p.permMatrix ℝ)ᵀ * Q * r.permMatrix ℝ) * (r⁻¹).permMatrix ℝ := by
          rw [← Matrix.transpose_permMatrix]; simp only [Matrix.mul_assoc]
@[trans] theorem AreMatrixEquivalent.trans {U W Q : Matrix V V ℝ}
    (hUW : AreMatrixEquivalent U W) (hWQ : AreMatrixEquivalent W Q) :
    AreMatrixEquivalent U Q := by
  obtain ⟨p₁, r₁, rfl⟩ := hUW; obtain ⟨p₂, r₂, rfl⟩ := hWQ; refine ⟨p₁ * p₂, r₁ * r₂, ?_⟩
  rw [Matrix.permMatrix_mul, Matrix.permMatrix_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
private lemma transpose_permMatrix_mul_mul_permMatrix_apply (p r : Equiv.Perm V)
    (Q : Matrix V V ℝ) (i j : V) :
    ((p.permMatrix ℝ)ᵀ * Q * r.permMatrix ℝ) i j = Q (p⁻¹ i) (r⁻¹ j) := by
  rw [Matrix.transpose_permMatrix, mul_permMatrix_apply, permMatrix_mul_apply]
theorem AreMatrixEquivalent.mem_orthogonalGroup_iff {U Q : Matrix V V ℝ}
    (h : AreMatrixEquivalent U Q) :
    U ∈ Matrix.orthogonalGroup V ℝ ↔ Q ∈ Matrix.orthogonalGroup V ℝ := by
  suffices key : ∀ {A B : Matrix V V ℝ}, AreMatrixEquivalent A B →
      B ∈ Matrix.orthogonalGroup V ℝ → A ∈ Matrix.orthogonalGroup V ℝ from
    ⟨fun hU ↦ key h.symm hU, fun hQ ↦ key h hQ⟩
  rintro A B ⟨p, r, rfl⟩ hB
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _
    (transpose_mem_unitaryGroup_iff.mpr (permMatrix_mem_orthogonalGroup p)) hB)
    (permMatrix_mem_orthogonalGroup r)
theorem AreMatrixEquivalent.isRegularOrthogonal_iff {U Q : Matrix V V ℝ}
    (h : AreMatrixEquivalent U Q) : U.IsRegularOrthogonal ↔ Q.IsRegularOrthogonal := by
  suffices key : ∀ {A B : Matrix V V ℝ}, AreMatrixEquivalent A B →
      B.IsRegularOrthogonal → A.IsRegularOrthogonal from
    ⟨fun hU ↦ key h.symm hU, fun hQ ↦ key h hQ⟩
  rintro A B ⟨p, r, rfl⟩ ⟨hO, s, hs⟩
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _
    (transpose_mem_unitaryGroup_iff.mpr (permMatrix_mem_orthogonalGroup p)) hO)
    (permMatrix_mem_orthogonalGroup r), s, fun i ↦ ?_⟩
  simp_rw [transpose_permMatrix_mul_mul_permMatrix_apply]
  exact (Equiv.sum_comp (r⁻¹ : Equiv.Perm V) fun j ↦ B (p⁻¹ i) j).trans (hs (p⁻¹ i))
theorem AreMatrixEquivalent.hasNoIntegralCols_iff {U Q : Matrix V V ℝ}
    (h : AreMatrixEquivalent U Q) : U.HasNoIntegralCols ↔ Q.HasNoIntegralCols := by
  suffices key : ∀ {A B : Matrix V V ℝ}, AreMatrixEquivalent A B →
      B.HasNoIntegralCols → A.HasNoIntegralCols from
    ⟨fun hU ↦ key h.symm hU, fun hQ ↦ key h hQ⟩
  rintro A B ⟨p, r, rfl⟩ hB j hj; refine hB (r⁻¹ j) fun i ↦ ?_
  have hpi := hj (p i); rw [transpose_permMatrix_mul_mul_permMatrix_apply] at hpi; simpa using hpi
end Equivalence
end IntegralColsAndEquiv

/-! ### 3. Respecting Vectors and Switching Graphs -/

section RespectingVectors

variable {V : Type*}

/-- A real vector `v : V → ℝ` is **binary** (`{0, 1}`-valued) if every entry is `0` or `1`. -/
def IsBinaryVec (v : V → ℝ) : Prop := ∀ i : V, v i = 0 ∨ v i = 1

@[grind =] lemma isBinaryVec_iff {v : V → ℝ} : IsBinaryVec v ↔ ∀ i : V, v i = 0 ∨ v i = 1 := Iff.rfl
@[simp] theorem isBinaryVec_zero : IsBinaryVec (0 : V → ℝ) := fun _ ↦ Or.inl rfl
@[simp] theorem isBinaryVec_one : IsBinaryVec (1 : V → ℝ) := fun _ ↦ Or.inr rfl

theorem IsBinaryVec.one_sub {v : V → ℝ} (hv : IsBinaryVec v) : IsBinaryVec ((1 : V → ℝ) - v) :=
  fun i ↦ by rcases hv i with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]

/-- Canonical equivalence between `{0, 1}`-valued real vectors on `V` and `V → Bool`. -/
noncomputable def binaryVecEquivBool : {v : V → ℝ // IsBinaryVec v} ≃ (V → Bool) where
  toFun v i := @ite Bool (v.val i = 1) (Classical.propDecidable _) true false
  invFun b := ⟨fun i ↦ if b i then 1 else 0, fun i ↦ by cases b i <;> simp⟩
  left_inv v := Subtype.ext (funext fun i ↦ by rcases v.property i with h | h <;> simp [h])
  right_inv b := funext fun i ↦ by cases h : b i <;> simp [h]

@[simp, grind =] lemma binaryVecEquivBool_apply (v : {v : V → ℝ // IsBinaryVec v}) (i : V) :
    binaryVecEquivBool v i = @ite Bool (v.val i = 1) (Classical.propDecidable _) true false := rfl
@[simp, grind =] lemma binaryVecEquivBool_symm_apply (b : V → Bool) (i : V) :
    (binaryVecEquivBool.symm b).val i = if b i then 1 else 0 := rfl

/-- A vector `v : V → ℝ` is **`Q`-respecting** if both `v` and `Qᵀ *ᵥ v` are binary. -/
def IsRespectingVec [Fintype V] (Q : Matrix V V ℝ) (v : V → ℝ) : Prop :=
  IsBinaryVec v ∧ IsBinaryVec (Qᵀ *ᵥ v)
@[grind =] lemma isRespectingVec_iff [Fintype V] {Q : Matrix V V ℝ} {v : V → ℝ} :
    IsRespectingVec Q v ↔ IsBinaryVec v ∧ IsBinaryVec (Qᵀ *ᵥ v) := Iff.rfl

/-- The set `𝒱_Q` of all `Q`-respecting vectors on `V`. -/
def respectingVecs [Fintype V] (Q : Matrix V V ℝ) : Set (V → ℝ) := {v | IsRespectingVec Q v}
lemma respectingVecs_def [Fintype V] (Q : Matrix V V ℝ) :
    respectingVecs Q = {v | IsRespectingVec Q v} := rfl
@[simp, grind =] lemma mem_respectingVecs [Fintype V] (Q : Matrix V V ℝ) (v : V → ℝ) :
    v ∈ respectingVecs Q ↔ IsBinaryVec v ∧ IsBinaryVec (Qᵀ *ᵥ v) := Iff.rfl
theorem zero_mem_respectingVecs [Fintype V] (Q : Matrix V V ℝ) :
    (0 : V → ℝ) ∈ respectingVecs Q :=
  ⟨isBinaryVec_zero, by rw [Matrix.mulVec_zero]; exact isBinaryVec_zero⟩

theorem ones_mem_respectingVecs_iff [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    (hQ : Q.IsRegularOrthogonal) :
    (1 : V → ℝ) ∈ respectingVecs Q ↔ ∀ i : V, ∑ j : V, Q i j = 1 := by
  rw [mem_respectingVecs, and_iff_right isBinaryVec_one]
  refine ⟨fun h i ↦ ?_,
    fun h j ↦ Or.inr (by simpa [Matrix.mulVec, dotProduct] using hQ.sum_col_eq h j)⟩
  have : Nonempty V := ⟨i⟩
  have hsq : ∀ {s}, (∀ k, ∑ l : V, Q k l = s) → s ^ 2 = 1 := fun hs ↦ hQ.sq_eq_one hs
  have hcol : ∀ {s}, (∀ k, ∑ l : V, Q k l = s) → ∑ l : V, Q l i = s :=
    fun hs ↦ hQ.sum_col_eq hs i
  obtain ⟨_, s, hs⟩ := hQ
  have hi : (Qᵀ *ᵥ (1 : V → ℝ)) i = s := by simpa [Matrix.mulVec, dotProduct] using hcol hs
  rcases h i with h0 | h1
  · exfalso; rw [hi] at h0; exact absurd (hsq hs) (by norm_num [h0])
  · rw [hs i, ← h1, hi]

theorem sub_ones_mem_respectingVecs [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    (hQ : Q.IsRegularOrthogonal) (hrow : ∀ i : V, ∑ j : V, Q i j = 1) {v : V → ℝ}
    (hv : v ∈ respectingVecs Q) : (1 : V → ℝ) - v ∈ respectingVecs Q := by
  refine ⟨hv.1.one_sub, ?_⟩
  have h1 : Qᵀ *ᵥ (1 : V → ℝ) = 1 := funext fun j ↦ by
    simpa [Matrix.mulVec, dotProduct] using hQ.sum_col_eq hrow j
  rw [Matrix.mulVec_sub, h1]; exact hv.2.one_sub

instance instFiniteRespectingVecs [Fintype V] (Q : Matrix V V ℝ) : Finite Q.respectingVecs := by
  have : Finite {v : V → ℝ // IsBinaryVec v} := Finite.of_equiv _ binaryVecEquivBool.symm
  exact Finite.of_injective
    (fun v : Q.respectingVecs ↦ (⟨v.val, v.property.1⟩ : {v : V → ℝ // IsBinaryVec v}))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {v : V → ℝ // IsBinaryVec v} ↦ x.val) h)

/-- Computable `Finset (V → Bool)` of respecting `Bool`-vectors for `Q : Matrix V V ℚ`. -/
def ratRespectingBools [Fintype V] [DecidableEq V] (Q : Matrix V V ℚ) : Finset (V → Bool) :=
  Finset.univ.filter fun b ↦
    ∀ j : V, (Qᵀ *ᵥ fun i ↦ if b i then (1 : ℚ) else 0) j = 0 ∨
      (Qᵀ *ᵥ fun i ↦ if b i then (1 : ℚ) else 0) j = 1
lemma ratRespectingBools_def [Fintype V] [DecidableEq V] (Q : Matrix V V ℚ) :
    ratRespectingBools Q = Finset.univ.filter fun b ↦
      ∀ j : V, (Qᵀ *ᵥ fun i ↦ if b i then (1 : ℚ) else 0) j = 0 ∨
        (Qᵀ *ᵥ fun i ↦ if b i then (1 : ℚ) else 0) j = 1 := rfl
@[simp, grind =] lemma mem_ratRespectingBools [Fintype V] [DecidableEq V] (Q : Matrix V V ℚ)
    (b : V → Bool) :
    b ∈ ratRespectingBools Q ↔
      ∀ j : V, (Qᵀ *ᵥ fun i ↦ if b i then (1 : ℚ) else 0) j = 0 ∨
        (Qᵀ *ᵥ fun i ↦ if b i then (1 : ℚ) else 0) j = 1 := by simp [ratRespectingBools_def]

theorem card_respectingVecs_map_ratCast [Fintype V] [DecidableEq V] (Q : Matrix V V ℚ) :
    Nat.card (Q.map (Rat.castHom ℝ)).respectingVecs = (ratRespectingBools Q).card := by
  have heq : ∀ b : V → Bool,
      ((Q.map (Rat.castHom ℝ))ᵀ *ᵥ fun i ↦ if b i then (1 : ℝ) else 0) =
        Rat.cast ∘ (Qᵀ *ᵥ fun i ↦ if b i then (1 : ℚ) else 0) := fun b ↦ by
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Function.comp_apply]
    push_cast; exact Finset.sum_congr rfl fun i _ ↦ by cases b i <;> simp
  let e : (Q.map (Rat.castHom ℝ)).respectingVecs ≃ ratRespectingBools Q :=
    { toFun := fun v ↦ ⟨binaryVecEquivBool ⟨v.val, v.property.1⟩, by
        rw [mem_ratRespectingBools, ← isBinaryVec_ratCast_iff]
        have hcoe : (fun i ↦ if binaryVecEquivBool ⟨v.val, v.property.1⟩ i then
            (1 : ℝ) else 0) = v.val :=
          congrArg (fun x : {x : V → ℝ // IsBinaryVec x} ↦ x.val)
            (binaryVecEquivBool.symm_apply_apply ⟨v.val, v.property.1⟩)
        have hv2 := v.property.2; rw [← hcoe, heq] at hv2; exact hv2⟩
      invFun := fun b ↦
        ⟨(binaryVecEquivBool.symm b.val).val, ⟨(binaryVecEquivBool.symm b.val).property, fun j ↦ by
          have hcoe : (binaryVecEquivBool.symm b.val).val =
              fun i ↦ if b.val i then (1 : ℝ) else 0 := rfl
          rw [hcoe, heq b.val]
          rcases (mem_ratRespectingBools Q b.val).mp b.property j with h0 | h1 <;>
            [exact Or.inl (by simp [h0]); exact Or.inr (by simp [h1])]⟩⟩
      left_inv := fun v ↦ Subtype.ext (congrArg (fun x : {x : V → ℝ // IsBinaryVec x} ↦ x.val)
        (binaryVecEquivBool.symm_apply_apply ⟨v.val, v.property.1⟩))
      right_inv := fun b ↦ Subtype.ext (binaryVecEquivBool.apply_symm_apply b.val) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Permutation equivalence `U = Pᵀ Q R` induces `Q.respectingVecs ≃ U.respectingVecs`. -/
def respectingVecsEquivOfPerm [Fintype V] [DecidableEq V] {U Q : Matrix V V ℝ}
    {p r : Equiv.Perm V} (hU : U = (p.permMatrix ℝ)ᵀ * Q * r.permMatrix ℝ) :
    Q.respectingVecs ≃ U.respectingVecs where
  toFun v := ⟨(p.permMatrix ℝ)ᵀ *ᵥ v.val, ⟨fun i ↦ by
    simpa [Matrix.transpose_permMatrix, permMatrix_mulVec_apply] using v.property.1
        (p⁻¹ i), fun i ↦ by
    have hmul : Uᵀ *ᵥ ((p.permMatrix ℝ)ᵀ *ᵥ v.val) = (r.permMatrix ℝ)ᵀ *ᵥ (Qᵀ *ᵥ v.val) := by
      rw [hU, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      rw [permMatrix_mul_transpose_permMatrix, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [hmul]; simpa [Matrix.transpose_permMatrix, permMatrix_mulVec_apply] using v.property.2
        (r⁻¹ i)⟩⟩
  invFun w := ⟨p.permMatrix ℝ *ᵥ w.val, ⟨fun i ↦ by
    simpa [permMatrix_mulVec_apply] using w.property.1 (p i), fun i ↦ by
    have hQ : Q = p.permMatrix ℝ * U * (r.permMatrix ℝ)ᵀ := by
      rw [hU]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (p.permMatrix ℝ), permMatrix_mul_transpose_permMatrix,
        Matrix.one_mul, permMatrix_mul_transpose_permMatrix, Matrix.mul_one]
    have hmul : Qᵀ *ᵥ (p.permMatrix ℝ *ᵥ w.val) = r.permMatrix ℝ *ᵥ (Uᵀ *ᵥ w.val) := by
      rw [hQ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      rw [transpose_permMatrix_mul_permMatrix, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [hmul]; simpa [permMatrix_mulVec_apply] using w.property.2 (r i)⟩⟩
  left_inv v := Subtype.ext (by
    change p.permMatrix ℝ *ᵥ ((p.permMatrix ℝ)ᵀ *ᵥ v.val) = v.val
    rw [Matrix.mulVec_mulVec, permMatrix_mul_transpose_permMatrix, Matrix.one_mulVec])
  right_inv w := Subtype.ext (by
    change (p.permMatrix ℝ)ᵀ *ᵥ (p.permMatrix ℝ *ᵥ w.val) = w.val
    rw [Matrix.mulVec_mulVec, transpose_permMatrix_mul_permMatrix, Matrix.one_mulVec])
@[simp, grind =] lemma respectingVecsEquivOfPerm_apply [Fintype V] [DecidableEq V]
    {U Q : Matrix V V ℝ} {p r : Equiv.Perm V} (hU : U = (p.permMatrix ℝ)ᵀ * Q * r.permMatrix ℝ)
    (v : Q.respectingVecs) (i : V) : (respectingVecsEquivOfPerm hU v).val i = v.val (p⁻¹ i) := by
  change ((p.permMatrix ℝ)ᵀ *ᵥ v.val) i = v.val (p⁻¹ i)
  rw [Matrix.transpose_permMatrix, permMatrix_mulVec_apply]
@[simp, grind =] lemma respectingVecsEquivOfPerm_symm_apply [Fintype V] [DecidableEq V]
    {U Q : Matrix V V ℝ} {p r : Equiv.Perm V} (hU : U = (p.permMatrix ℝ)ᵀ * Q * r.permMatrix ℝ)
    (w : U.respectingVecs) (i : V) : ((respectingVecsEquivOfPerm hU).symm w).val i =
        w.val (p i) := by
  change (p.permMatrix ℝ *ᵥ w.val) i = w.val (p i); rw [permMatrix_mulVec_apply]
theorem card_respectingVecs_eq_of_areMatrixEquivalent [Fintype V] [DecidableEq V]
    {U Q : Matrix V V ℝ} (h : AreMatrixEquivalent U Q) :
    Nat.card U.respectingVecs = Nat.card Q.respectingVecs := by
  obtain ⟨p, r, hU⟩ := h; exact (Nat.card_congr (respectingVecsEquivOfPerm hU)).symm

end RespectingVectors

section SwitchingGraphs

theorem isAdjMatrix_iff_isZeroOneMatrix {V : Type*} {M : Matrix V V ℝ} :
    M.IsAdjMatrix ↔ M.IsSymm ∧ (∀ i, M i i = 0) ∧ AssociationScheme.IsZeroOneMatrix M :=
  ⟨fun h ↦ ⟨h.symm, h.apply_diag, h.zero_or_one⟩, fun ⟨hsym, hdiag, hzo⟩ ↦ ⟨hzo, hsym, hdiag⟩⟩

variable {V : Type*} [Fintype V]

/-- The switched adjacency matrix `Qᵀ * A(Γ) * Q`. -/
def switchedAdjMatrix (Q : Matrix V V ℝ) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Matrix V V ℝ := Qᵀ * Γ.adjMatrix ℝ * Q
lemma switchedAdjMatrix_def (Q : Matrix V V ℝ) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    switchedAdjMatrix Q Γ = Qᵀ * Γ.adjMatrix ℝ * Q := rfl
theorem isSymm_switchedAdjMatrix (Q : Matrix V V ℝ) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    (switchedAdjMatrix Q Γ).IsSymm := by
  rw [Matrix.IsSymm, switchedAdjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, SimpleGraph.transpose_adjMatrix, Matrix.mul_assoc]
theorem switchedAdjMatrix_compl [DecidableEq V] {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal)
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    switchedAdjMatrix Q Γᶜ = AssociationScheme.allOnes V ℝ - 1 - switchedAdjMatrix Q Γ := by
  rw [switchedAdjMatrix_def, switchedAdjMatrix_def, adjMatrix_compl_eq, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
    (mem_orthogonalGroup_iff' V ℝ).mp hQ.1, hQ.transpose_mul_allOnes_mul]
/-- `Γ` is a **`Q`-switching graph** if `Qᵀ * A(Γ) * Q` satisfies `Matrix.IsAdjMatrix`. -/
def IsSwitchingGraph (Q : Matrix V V ℝ) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] : Prop :=
  (switchedAdjMatrix Q Γ).IsAdjMatrix
@[grind =] lemma isSwitchingGraph_iff {Q : Matrix V V ℝ} {Γ : SimpleGraph V} [DecidableRel Γ.Adj] :
    IsSwitchingGraph Q Γ ↔ (switchedAdjMatrix Q Γ).IsAdjMatrix := Iff.rfl
/-- Computable `Bool`-valued check for whether `Q : Matrix V V ℚ` sends `Γ` to an adjacency matrix.
-/
def isRatSwitchingGraph (Q : Matrix V V ℚ) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] : Bool :=
  decide ((∀ i : V, (Qᵀ * Γ.adjMatrix ℚ * Q) i i = 0) ∧
    ∀ i j : V, (Qᵀ * Γ.adjMatrix ℚ * Q) i j = 0 ∨ (Qᵀ * Γ.adjMatrix ℚ * Q) i j = 1)

theorem isRatSwitchingGraph_eq_true_iff (Q : Matrix V V ℚ) (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] :
    isRatSwitchingGraph Q Γ = true ↔ IsSwitchingGraph (Q.map (Rat.castHom ℝ)) Γ := by
  have hmap : switchedAdjMatrix (Q.map (Rat.castHom ℝ)) Γ =
      (Qᵀ * Γ.adjMatrix ℚ * Q).map (Rat.castHom ℝ) := by
    ext i j; simp only [switchedAdjMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, SimpleGraph.adjMatrix_apply, Rat.coe_castHom, Rat.cast_sum, Rat.cast_mul]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) (Finset.sum_congr rfl fun l _ ↦ ?_)
    split_ifs <;> simp
  rw [isRatSwitchingGraph, decide_eq_true_eq, isSwitchingGraph_iff, isAdjMatrix_iff_isZeroOneMatrix,
    and_iff_right (isSymm_switchedAdjMatrix _ Γ), hmap]
  refine ⟨fun ⟨hdiag, hzo⟩ ↦ ⟨fun i ↦ by simp [hdiag i], fun i j ↦ ?_⟩,
    fun ⟨hdiag, hzo⟩ ↦ ⟨fun i ↦ Rat.cast_injective (α := ℝ) (by simpa using hdiag i), fun i j ↦ ?_⟩⟩
  · rcases hzo i j with h0 | h1 <;> [exact Or.inl (by simp [h0]); exact Or.inr (by simp [h1])]
  · rcases hzo i j with h0 | h1
    · exact Or.inl (Rat.cast_injective (α := ℝ) (by simpa using h0))
    · exact Or.inr (Rat.cast_injective (α := ℝ) (by simpa using h1))

theorem IsSwitchingGraph.compl [DecidableEq V] {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal)
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : IsSwitchingGraph Q Γ) :
    IsSwitchingGraph Q Γᶜ := by
  rw [isSwitchingGraph_iff, switchedAdjMatrix_compl hQ, isAdjMatrix_iff_isZeroOneMatrix]
  refine ⟨?_, fun i ↦ by simp [Matrix.one_apply_eq, hΓ.apply_diag i], fun i j ↦ ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sub,
      AssociationScheme.transpose_allOnes, Matrix.transpose_one, hΓ.symm.eq]
  · by_cases hij : i = j
    · subst hij; left; simp [Matrix.one_apply_eq, hΓ.apply_diag i]
    · rcases hΓ.zero_or_one i j with h0 | h1 <;>
        [exact Or.inr (by simp [Matrix.one_apply_ne hij, h0]);
         exact Or.inl (by simp [Matrix.one_apply_ne hij, h1])]

@[simp, grind =] theorem isSwitchingGraph_compl_iff [DecidableEq V] {Q : Matrix V V ℝ}
    (hQ : Q.IsRegularOrthogonal) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    IsSwitchingGraph Q Γᶜ ↔ IsSwitchingGraph Q Γ :=
  ⟨fun h ↦ by simpa [compl_compl] using h.compl hQ, IsSwitchingGraph.compl hQ⟩

theorem IsSwitchingGraph.toGraph_compl [DecidableEq V] {Q : Matrix V V ℝ}
    (hQ : Q.IsRegularOrthogonal) {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    (hΓ : IsSwitchingGraph Q Γ) : (hΓ.compl hQ).toGraph = hΓ.toGraphᶜ := by
  ext i j
  rw [SimpleGraph.compl_adj, Matrix.IsAdjMatrix.toGraph_adj (hΓ.compl hQ) i j,
    Matrix.IsAdjMatrix.toGraph_adj hΓ i j, switchedAdjMatrix_compl hQ]
  by_cases hij : i = j
  · subst hij; simp [hΓ.apply_diag i]
  · rcases hΓ.zero_or_one i j with h0 | h1
    · simp [Matrix.one_apply_ne hij, hij, h0]
    · simp [Matrix.one_apply_ne hij, hij, h1]

theorem IsSwitchingGraph.areRCospectral [DecidableEq V] {Q : Matrix V V ℝ}
    (hQ : Q.IsRegularOrthogonal) {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    (hΓ : IsSwitchingGraph Q Γ) [DecidableRel hΓ.toGraph.Adj] : Γ.AreRCospectral hΓ.toGraph := by
  have hadj : hΓ.toGraph.adjMatrix ℝ = switchedAdjMatrix Q Γ := by
    ext i j; rw [SimpleGraph.adjMatrix_apply]
    by_cases hadj : hΓ.toGraph.Adj i j
    · simp [hadj, (Matrix.IsAdjMatrix.toGraph_adj hΓ i j).mp hadj]
    · have hne : switchedAdjMatrix Q Γ i j ≠ 1 := fun h1 ↦
        hadj ((Matrix.IsAdjMatrix.toGraph_adj hΓ i j).mpr h1)
      simp [hadj, (hΓ.zero_or_one i j).resolve_right hne]
  exact SimpleGraph.areRCospectral_of_mul_eq_of_allOnes hQ.mem_orthogonalGroup hadj.symm
    hQ.transpose_mul_allOnes_mul

end SwitchingGraphs
end Matrix

/-! ### 4. Host `Q`-Switching, `autQ`, and Distinguishing Conditions -/

namespace SimpleGraph
section QSwitchingHost

variable {V W : Type*} [Fintype V]

/-- `X : V ↪ W` is a **`Q`-switching tuple** of `G` if `G.comap X` is a `Q`-switching graph and
every outside vertex connects to `X` by a `Q`-respecting vector. -/
def HasQSwitchingTuple (G : SimpleGraph W) [DecidableRel G.Adj] (Q : Matrix V V ℝ)
    (X : V ↪ W) : Prop :=
  Matrix.IsSwitchingGraph Q (G.comap X) ∧
    ∀ w : W, w ∉ Set.range X →
      Matrix.IsRespectingVec Q (fun i ↦ if G.Adj (X i) w then 1 else 0)
@[grind =] lemma hasQSwitchingTuple_iff {G : SimpleGraph W} [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} {X : V ↪ W} :
    G.HasQSwitchingTuple Q X ↔ Matrix.IsSwitchingGraph Q (G.comap X) ∧
      ∀ w : W, w ∉ Set.range X →
        Matrix.IsRespectingVec Q (fun i ↦ if G.Adj (X i) w then 1 else 0) := Iff.rfl
/-- `S : Set W` is a **`Q`-switching set** of `G` if `S = Set.range X` for a `Q`-switching tuple.
-/
def HasQSwitchingSet (G : SimpleGraph W) [DecidableRel G.Adj] (Q : Matrix V V ℝ)
    (S : Set W) : Prop := ∃ X : V ↪ W, Set.range X = S ∧ G.HasQSwitchingTuple Q X
lemma hasQSwitchingSet_iff {G : SimpleGraph W} [DecidableRel G.Adj] {Q : Matrix V V ℝ}
    {S : Set W} :
    G.HasQSwitchingSet Q S ↔ ∃ X : V ↪ W, Set.range X = S ∧ G.HasQSwitchingTuple Q X := Iff.rfl
theorem HasQSwitchingTuple.hasQSwitchingSet {G : SimpleGraph W} [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} {X : V ↪ W} (h : G.HasQSwitchingTuple Q X) :
    G.HasQSwitchingSet Q (Set.range X) := ⟨X, rfl, h⟩
/-- `X : V ↪ W` is a **`(Q, Γ)`-switching tuple** of `G` if `G.comap X = Γ` and
`G.HasQSwitchingTuple Q X`. -/
def HasQGammaSwitchingTuple (G : SimpleGraph W) [DecidableRel G.Adj] (Q : Matrix V V ℝ)
    (Γ : SimpleGraph V) (X : V ↪ W) : Prop := G.comap X = Γ ∧ G.HasQSwitchingTuple Q X
@[grind =] lemma hasQGammaSwitchingTuple_iff {G : SimpleGraph W} [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} {Γ : SimpleGraph V} {X : V ↪ W} :
    G.HasQGammaSwitchingTuple Q Γ X ↔ G.comap X = Γ ∧ G.HasQSwitchingTuple Q X := Iff.rfl
theorem HasQGammaSwitchingTuple.isSwitchingGraph {G : SimpleGraph W} [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} {Γ : SimpleGraph V} {X : V ↪ W} [DecidableRel Γ.Adj]
    (h : G.HasQGammaSwitchingTuple Q Γ X) : Matrix.IsSwitchingGraph Q Γ := by
  have hadj : (G.comap X).adjMatrix ℝ = Γ.adjMatrix ℝ := by ext i j; simp [adjMatrix_apply, h.1]
  simpa [Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def, hadj] using h.2.1

omit [Fintype V] in
/-- Canonical splitting equivalence `V ⊕ (Set.range X)ᶜ ≃ W` along an embedding `X : V ↪ W`. -/
noncomputable def splitEquiv (X : V ↪ W) : V ⊕ {w : W // w ∉ Set.range X} ≃ W :=
  ((Equiv.ofInjective X X.injective).sumCongr (Equiv.refl _)).trans
    (@Equiv.Set.sumCompl W (Set.range X) (Classical.decPred _))

omit [Fintype V] in @[simp] lemma splitEquiv_inl (X : V ↪ W) (i : V) :
    splitEquiv X (.inl i) = X i := rfl
omit [Fintype V] in @[simp] lemma splitEquiv_inr (X : V ↪ W) (y : {w : W // w ∉ Set.range X}) :
    splitEquiv X (.inr y) = y.val := rfl
omit [Fintype V] in private lemma splitEquiv_symm_inl (X : V ↪ W) (i : V) :
    (splitEquiv X).symm (X i) = .inl i := by
  rw [← splitEquiv_inl X i]; exact (splitEquiv X).symm_apply_apply (.inl i)
omit [Fintype V] in private lemma splitEquiv_symm_inr (X : V ↪ W) (y : {w : W // w ∉ Set.range X}) :
    (splitEquiv X).symm y.val = .inr y := by
  rw [← splitEquiv_inr X y]; exact (splitEquiv X).symm_apply_apply (.inr y)

omit [Fintype V] in
/-- The block orthogonal matrix `Q ⊕ 1` on `W` acting as `Q` on `X` and `1` outside `Set.range X`.
-/
noncomputable def switchingMatrix [DecidableEq W] (Q : Matrix V V ℝ) (X : V ↪ W) : Matrix W W ℝ :=
  Matrix.reindex (splitEquiv X) (splitEquiv X)
    (Matrix.fromBlocks Q 0 0 (1 : Matrix {w : W // w ∉ Set.range X} {w : W // w ∉ Set.range X} ℝ))

omit [Fintype V] in
lemma switchingMatrix_def [DecidableEq W] (Q : Matrix V V ℝ) (X : V ↪ W) :
    switchingMatrix Q X =
      Matrix.reindex (splitEquiv X) (splitEquiv X) (Matrix.fromBlocks Q 0 0 1) := rfl

theorem switchingMatrix_mem_orthogonalGroup [DecidableEq V] [Fintype W] [DecidableEq W]
    {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ) (X : V ↪ W) :
    switchingMatrix Q X ∈ Matrix.orthogonalGroup W ℝ := by
  classical
  rw [switchingMatrix_def, Matrix.reindex_apply, Matrix.submatrix_equiv_mem_unitary,
    Matrix.mem_orthogonalGroup_iff, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.fromBlocks_multiply]
  simp [(Matrix.mem_orthogonalGroup_iff V ℝ).mp hQ, Matrix.fromBlocks_one]

theorem switchingMatrix_isRegularOrthogonal [DecidableEq V] [Fintype W] [DecidableEq W]
    {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal)
    (hrow : ∀ i : V, ∑ j : V, Q i j = 1) (X : V ↪ W) :
    (switchingMatrix Q X).IsRegularOrthogonal := by
  classical
  refine ⟨switchingMatrix_mem_orthogonalGroup hQ.mem_orthogonalGroup X, 1, fun w ↦ ?_⟩
  rw [← (splitEquiv X).sum_comp]
  rcases hsplit : (splitEquiv X).symm w with i | y
  · have hw : w = X i := by simpa using congrArg (splitEquiv X) hsplit
    subst hw
    simp [switchingMatrix_def, Fintype.sum_sum_type, splitEquiv_symm_inl, hrow i]
  · have hw : w = y.val := by simpa using congrArg (splitEquiv X) hsplit
    subst hw
    simp [switchingMatrix_def, Fintype.sum_sum_type, splitEquiv_symm_inr, Matrix.one_apply]

omit [Fintype V] in
private lemma reindex_adjMatrix_splitEquiv (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : V ↪ W) :
    Matrix.reindex (splitEquiv X).symm (splitEquiv X).symm (G.adjMatrix ℝ) =
      Matrix.fromBlocks ((G.comap X).adjMatrix ℝ)
        (Matrix.of fun i (y : {w : W // w ∉ Set.range X}) ↦
          if G.Adj (X i) y.val then (1 : ℝ) else 0)
        (Matrix.of fun (y : {w : W // w ∉ Set.range X}) i ↦
          if G.Adj y.val (X i) then (1 : ℝ) else 0)
        (Matrix.of fun (y₁ y₂ : {w : W // w ∉ Set.range X}) ↦
          if G.Adj y₁.val y₂.val then (1 : ℝ) else 0) := by
  ext (i | y) (j | z) <;> simp [adjMatrix_apply]

private lemma switchingMatrix_conj_adjMatrix_block [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (Q : Matrix V V ℝ) (X : V ↪ W) :
    Matrix.reindex (splitEquiv X).symm (splitEquiv X).symm
      ((switchingMatrix Q X)ᵀ * G.adjMatrix ℝ * switchingMatrix Q X) =
      Matrix.fromBlocks (Matrix.switchedAdjMatrix Q (G.comap X))
        (Qᵀ * Matrix.of fun i (y : {w : W // w ∉ Set.range X}) ↦
          if G.Adj (X i) y.val then (1 : ℝ) else 0)
        ((Matrix.of fun (y : {w : W // w ∉ Set.range X}) i ↦
          if G.Adj y.val (X i) then (1 : ℝ) else 0) * Q)
        (Matrix.of fun (y₁ y₂ : {w : W // w ∉ Set.range X}) ↦
          if G.Adj y₁.val y₂.val then (1 : ℝ) else 0) := by
  classical
  have hL : Matrix.reindex (splitEquiv X).symm (splitEquiv X).symm (switchingMatrix Q X)ᵀ =
      Matrix.fromBlocks Qᵀ 0 0 1 := by
    ext (i | y) (j | z) <;> simp [switchingMatrix_def, splitEquiv_symm_inl,
      splitEquiv_symm_inr, Matrix.one_apply, eq_comm]
  have hR : Matrix.reindex (splitEquiv X).symm (splitEquiv X).symm (switchingMatrix Q X) =
      Matrix.fromBlocks Q 0 0 1 := by
    ext (i | y) (j | z) <;> simp [switchingMatrix_def, splitEquiv_symm_inl, splitEquiv_symm_inr]
  have hre : ∀ A B : Matrix W W ℝ,
      Matrix.reindex (splitEquiv X).symm (splitEquiv X).symm (A * B) =
        Matrix.reindex (splitEquiv X).symm (splitEquiv X).symm A *
          Matrix.reindex (splitEquiv X).symm (splitEquiv X).symm B := fun A B ↦ by
    simp only [Matrix.reindex_apply, Equiv.symm_symm]
    exact (Matrix.submatrix_mul_equiv A B (splitEquiv X) (splitEquiv X) (splitEquiv X)).symm
  rw [hre, hre, hL, hR, reindex_adjMatrix_splitEquiv, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [Matrix.switchedAdjMatrix_def]

variable [Fintype W] [DecidableEq W]

/-- The **`Q`-switched host graph** `G.qSwitch Q X` on `W` determined by
`(switchingMatrix Q X)ᵀ * A(G) * switchingMatrix Q X`. -/
noncomputable def qSwitch (G : SimpleGraph W) [DecidableRel G.Adj] (Q : Matrix V V ℝ)
    (X : V ↪ W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ ((switchingMatrix Q X)ᵀ * G.adjMatrix ℝ * switchingMatrix Q X) u v = 1
  symm := ⟨fun u v ⟨hne, h1⟩ ↦ ⟨hne.symm, by
    have hsym : ((switchingMatrix Q X)ᵀ * G.adjMatrix ℝ * switchingMatrix Q X).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        transpose_adjMatrix, Matrix.mul_assoc]
    rwa [← hsym.apply u v] at h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
noncomputable instance instDecidableRelQSwitchAdj (G : SimpleGraph W) [DecidableRel G.Adj]
    (Q : Matrix V V ℝ) (X : V ↪ W) : DecidableRel (G.qSwitch Q X).Adj := Classical.decRel _

omit [Fintype V] in
theorem qSwitch_adj_iff (G : SimpleGraph W) [DecidableRel G.Adj] (Q : Matrix V V ℝ)
    (X : V ↪ W) (u v : W) :
    (G.qSwitch Q X).Adj u v ↔
      u ≠ v ∧ ((switchingMatrix Q X)ᵀ * G.adjMatrix ℝ * switchingMatrix Q X) u v = 1 := Iff.rfl

theorem comap_qSwitch_adj_iff (G : SimpleGraph W) [DecidableRel G.Adj] (Q : Matrix V V ℝ)
    (X : V ↪ W) (i j : V) :
    ((G.qSwitch Q X).comap X).Adj i j ↔
      i ≠ j ∧ Matrix.switchedAdjMatrix Q (G.comap X) i j = 1 := by
  have h := congrFun (congrFun (switchingMatrix_conj_adjMatrix_block G Q X) (.inl i)) (.inl j)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, splitEquiv_inl,
    Matrix.fromBlocks_apply₁₁] at h
  simp [qSwitch_adj_iff, X.injective.ne_iff, h]

theorem comap_qSwitch {G : SimpleGraph W} [DecidableRel G.Adj] {Q : Matrix V V ℝ} {X : V ↪ W}
    (h : G.HasQSwitchingTuple Q X) : (G.qSwitch Q X).comap X = h.1.toGraph := by
  ext i j; rw [comap_qSwitch_adj_iff, Matrix.IsAdjMatrix.toGraph_adj h.1 i j]
  exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨fun hij ↦ by
    subst hij; exact absurd (h1.symm.trans (h.1.apply_diag i)) one_ne_zero, h1⟩⟩

omit [Fintype V] in
theorem qSwitch_adj_outside (G : SimpleGraph W) [DecidableRel G.Adj] (Q : Matrix V V ℝ)
    (X : V ↪ W) {u v : W} (hu : u ∉ Set.range X) (hv : v ∉ Set.range X) :
    (G.qSwitch Q X).Adj u v ↔ G.Adj u v := by
  have hcol : ∀ (z : W) (hz : z ∉ Set.range X) (x : W),
      switchingMatrix Q X x z = if x = z then 1 else 0 := fun z hz x ↦ by
    rw [switchingMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      splitEquiv_symm_inr X ⟨z, hz⟩]
    rcases hsx : (splitEquiv X).symm x with i | y
    · have hne : x ≠ z := fun heq ↦ by
        have := (splitEquiv X).symm_apply_eq.mp hsx
        subst heq; exact hz ⟨i, this.symm⟩
      simp [hne]
    · have hxy : x = y.val := by simpa using congrArg (splitEquiv X) hsx
      subst hxy; by_cases hyz : y.val = z <;> simp [hyz, Matrix.one_apply, Subtype.ext_iff]
  have hmul : ((switchingMatrix Q X)ᵀ * G.adjMatrix ℝ * switchingMatrix Q X) u v =
      G.adjMatrix ℝ u v := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol u hu, hcol v hv,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [qSwitch_adj_iff, hmul]
  by_cases hadj : G.Adj u v <;> [simp [hadj, G.ne_of_adj hadj]; simp [hadj]]

theorem qSwitch_adj_tuple_outside (G : SimpleGraph W) [DecidableRel G.Adj] (Q : Matrix V V ℝ)
    (X : V ↪ W) (i : V) {w : W} (hw : w ∉ Set.range X) :
    (G.qSwitch Q X).Adj (X i) w ↔
      (Qᵀ *ᵥ fun k ↦ if G.Adj (X k) w then (1 : ℝ) else 0) i = 1 := by
  have h := congrFun (congrFun (switchingMatrix_conj_adjMatrix_block G Q X)
    (.inl i)) (.inr ⟨w, hw⟩)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, splitEquiv_inl,
    splitEquiv_inr, Matrix.fromBlocks_apply₁₂] at h
  rw [qSwitch_adj_iff, and_iff_right (fun heq ↦ hw ⟨i, heq⟩), h]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem adjMatrix_qSwitch {G : SimpleGraph W} [DecidableRel G.Adj] {Q : Matrix V V ℝ}
    {X : V ↪ W} (h : G.HasQSwitchingTuple Q X) [DecidableRel (G.qSwitch Q X).Adj] :
    (G.qSwitch Q X).adjMatrix ℝ =
      (switchingMatrix Q X)ᵀ * G.adjMatrix ℝ * switchingMatrix Q X := by
  let M := (switchingMatrix Q X)ᵀ * G.adjMatrix ℝ * switchingMatrix Q X
  have hM : ∀ a b : V ⊕ {w : W // w ∉ Set.range X},
      (M (splitEquiv X a) (splitEquiv X b) = 0 ∨ M (splitEquiv X a) (splitEquiv X b) = 1) ∧
      (a = b → M (splitEquiv X a) (splitEquiv X b) = 0) := by
    intro a b
    have hb := congrFun (congrFun (switchingMatrix_conj_adjMatrix_block G Q X) a) b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm] at hb
    dsimp only [M]; rw [hb]
    rcases a with i | y <;> rcases b with j | z
    · simp only [Matrix.fromBlocks_apply₁₁]
      exact ⟨h.1.zero_or_one i j, fun heq ↦ by cases heq; exact h.1.apply_diag i⟩
    · simp only [Matrix.fromBlocks_apply₁₂]; exact ⟨(h.2 z.val z.property).2 i, fun heq ↦ by cases
        heq⟩
    · simp only [Matrix.fromBlocks_apply₂₁]
      have hsym : ((Matrix.of fun (y' : {w : W // w ∉ Set.range X}) k ↦
          if G.Adj y'.val (X k) then (1 : ℝ) else 0) * Q) y j =
          (Qᵀ *ᵥ fun k ↦ if G.Adj (X k) y.val then 1 else 0) j := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, G.adj_comm, mul_comm]
      exact ⟨hsym ▸ (h.2 y.val y.property).2 j, fun heq ↦ by cases heq⟩
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      exact ⟨by split_ifs <;> simp, fun heq ↦ by cases heq; simp⟩
  ext u v
  obtain ⟨a, rfl⟩ := (splitEquiv X).surjective u; obtain ⟨b, rfl⟩ := (splitEquiv X).surjective v
  rw [adjMatrix_apply]
  by_cases hab : a = b
  · subst hab; have h0 := (hM a a).2 rfl; dsimp only [M] at h0; rw [h0]; simp
  · have hne : splitEquiv X a ≠ splitEquiv X b := fun heq ↦ hab ((splitEquiv X).injective heq)
    by_cases hadj : (G.qSwitch Q X).Adj (splitEquiv X a) (splitEquiv X b)
    · simp [hadj, ((qSwitch_adj_iff G Q X _ _).mp hadj).2]
    · have h0 := (hM a b).1.resolve_right fun h1 ↦ hadj ((qSwitch_adj_iff G Q X _ _).mpr ⟨hne, h1⟩)
      dsimp only [M] at h0
      rw [ite_eq_right_iff.mpr fun habs ↦ False.elim (hadj habs)]
      exact h0.symm

theorem areCospectral_qSwitch [DecidableEq V] {G : SimpleGraph W} [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ) {X : V ↪ W}
    (h : G.HasQSwitchingTuple Q X) [DecidableRel (G.qSwitch Q X).Adj] :
    G.AreCospectral (G.qSwitch Q X) := by
  rw [areCospectral_def, adjMatrix_qSwitch h]
  have hUU : switchingMatrix Q X * (switchingMatrix Q X)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff W ℝ).mp (switchingMatrix_mem_orthogonalGroup hQ X)
  calc (G.adjMatrix ℝ).charpoly
      = (G.adjMatrix ℝ * (switchingMatrix Q X * (switchingMatrix Q X)ᵀ)).charpoly := by
          rw [hUU, Matrix.mul_one]
    _ = ((G.adjMatrix ℝ * switchingMatrix Q X) * (switchingMatrix Q X)ᵀ).charpoly := by
          rw [Matrix.mul_assoc]
    _ = ((switchingMatrix Q X)ᵀ * G.adjMatrix ℝ * switchingMatrix Q X).charpoly := by
          rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc]

theorem areRCospectral_qSwitch [DecidableEq V] {G : SimpleGraph W} [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal) {X : V ↪ W} (h : G.HasQSwitchingTuple Q X)
    [DecidableRel (G.qSwitch Q X).Adj] : G.AreRCospectral (G.qSwitch Q X) := by
  rcases isEmpty_or_nonempty V with hV | _
  · have hU := switchingMatrix_isRegularOrthogonal hQ (fun i ↦ IsEmpty.elim hV i) X
    exact areRCospectral_of_mul_eq_of_allOnes hU.mem_orthogonalGroup
      (adjMatrix_qSwitch h).symm hU.transpose_mul_allOnes_mul
  · have hsq : ∀ {s}, (∀ i : V, ∑ j : V, Q i j = s) → s ^ 2 = 1 := fun hs ↦ hQ.sq_eq_one hs
    obtain ⟨hO, s, hs⟩ := hQ
    rcases sq_eq_one_iff.mp (hsq hs) with rfl | rfl
    · have hU := switchingMatrix_isRegularOrthogonal ⟨hO, 1, hs⟩ hs X
      exact areRCospectral_of_mul_eq_of_allOnes hU.mem_orthogonalGroup
        (adjMatrix_qSwitch h).symm hU.transpose_mul_allOnes_mul
    · have hnegO : -Q ∈ Matrix.orthogonalGroup V ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
          neg_neg]
        exact (Matrix.mem_orthogonalGroup_iff V ℝ).mp hO
      have hnegRow : ∀ i : V, ∑ j : V, (-Q) i j = 1 := fun i ↦ by
        simp only [Matrix.neg_apply, Finset.sum_neg_distrib, hs i]; norm_num
      have hU := switchingMatrix_isRegularOrthogonal ⟨hnegO, 1, hnegRow⟩ hnegRow X
      have hzero_out : ∀ w ∉ Set.range X, ∀ i : V, ¬ G.Adj (X i) w := fun w hw ↦ by
        let v : V → ℝ := fun i ↦ if G.Adj (X i) w then 1 else 0
        have hv := h.2 w hw
        have hsum_neg : ∑ j : V, (Qᵀ *ᵥ v) j = - ∑ i : V, v i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, hs, neg_one_mul, Finset.sum_neg_distrib]
        have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ by
          by_cases hadj : G.Adj (X i) w <;> simp [v, hadj]
        have hQv_nn : 0 ≤ ∑ j : V, (Qᵀ *ᵥ v) j := Finset.sum_nonneg fun j _ ↦ by
          rcases hv.2 j with h0 | h1
          · rw [show (Qᵀ *ᵥ v) j = 0 from h0]
          · rw [show (Qᵀ *ᵥ v) j = 1 from h1]; norm_num
        have hsum0 : ∑ i : V, v i = 0 := by
          linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hv_nn i]
        intro i hadj
        have hle := Finset.single_le_sum (fun k _ ↦ hv_nn k) (Finset.mem_univ i)
        have hvi : v i = 1 := ite_eq_left_iff.mpr fun habs ↦ False.elim (habs hadj)
        linarith
      have hA_eq : (switchingMatrix (-Q) X)ᵀ * G.adjMatrix ℝ * switchingMatrix (-Q) X =
          (G.qSwitch Q X).adjMatrix ℝ := by
        rw [adjMatrix_qSwitch h]
        apply (Matrix.reindex (splitEquiv X).symm (splitEquiv X).symm).injective
        rw [switchingMatrix_conj_adjMatrix_block, switchingMatrix_conj_adjMatrix_block]
        congr 1
        · ext i j; simp [Matrix.switchedAdjMatrix_def]
        · ext i y; have h0 : ∀ x, ¬ G.Adj (X x) y.val := hzero_out y.val y.property
          simp [Matrix.mul_apply, h0]
        · ext y j; have h0 : ∀ x, ¬ G.Adj y.val (X x) :=
            fun x ha ↦ hzero_out y.val y.property x ha.symm
          simp [Matrix.mul_apply, h0]
      exact areRCospectral_of_mul_eq_of_allOnes hU.mem_orthogonalGroup hA_eq
        hU.transpose_mul_allOnes_mul

theorem areGeneralizedCospectral_qSwitch [DecidableEq V] {G : SimpleGraph W} [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal) {X : V ↪ W}
    (h : G.HasQSwitchingTuple Q X) [DecidableRel (G.qSwitch Q X).Adj] :
    G.AreGeneralizedCospectral (G.qSwitch Q X) :=
  (areRCospectral_qSwitch hQ h).areGeneralizedCospectral

theorem hasQSwitchingTuple_qSwitch_transpose [DecidableEq V] {G : SimpleGraph W}
    [DecidableRel G.Adj] {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ) {X : V ↪ W}
    (h : G.HasQSwitchingTuple Q X) [DecidableRel (G.qSwitch Q X).Adj] :
    (G.qSwitch Q X).HasQSwitchingTuple Qᵀ X := by
  have hQQ := (Matrix.mem_orthogonalGroup_iff V ℝ).mp hQ
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def, Matrix.transpose_transpose]
    have hcomap :
        ((G.qSwitch Q X).comap X).adjMatrix ℝ = Matrix.switchedAdjMatrix Q (G.comap X) := by
      ext i j; rw [adjMatrix_apply]
      by_cases hadj : ((G.qSwitch Q X).comap X).Adj i j
      · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hadj)]
        exact ((comap_qSwitch_adj_iff G Q X i j).mp hadj).2.symm
      · have hnot1 : Matrix.switchedAdjMatrix Q (G.comap X) i j ≠ 1 := fun h1 ↦ hadj
          ((comap_qSwitch_adj_iff G Q X i j).mpr ⟨fun heq ↦ by
            subst heq; exact absurd (h1.symm.trans (h.1.apply_diag i)) one_ne_zero, h1⟩)
        rw [ite_eq_right_iff.mpr fun ha ↦ False.elim (hadj ha)]
        exact ((h.1.zero_or_one i j).resolve_right hnot1).symm
    rw [hcomap, Matrix.switchedAdjMatrix_def]
    have hback : Q * (Qᵀ * (G.comap X).adjMatrix ℝ * Q) * Qᵀ = (G.comap X).adjMatrix ℝ := by
      calc Q * (Qᵀ * (G.comap X).adjMatrix ℝ * Q) * Qᵀ
          = (Q * Qᵀ) * (G.comap X).adjMatrix ℝ * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = (G.comap X).adjMatrix ℝ := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
    rw [hback]; exact isAdjMatrix_adjMatrix ℝ (G.comap X)
  · let v : V → ℝ := fun k ↦ if G.Adj (X k) w then 1 else 0
    have hv := h.2 w hw
    have hw_vec : (fun i ↦ if (G.qSwitch Q X).Adj (X i) w then (1 : ℝ) else 0) = Qᵀ *ᵥ v := by
      ext i; by_cases hadj : (G.qSwitch Q X).Adj (X i) w
      · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hadj)]
        exact ((qSwitch_adj_tuple_outside G Q X i hw).mp hadj).symm
      · rw [ite_eq_right_iff.mpr fun ha ↦ False.elim (hadj ha)]
        exact ((hv.2 i).resolve_right fun h1 ↦
          hadj ((qSwitch_adj_tuple_outside G Q X i hw).mpr h1)).symm
    rw [hw_vec, Matrix.isRespectingVec_iff, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      hQQ, Matrix.one_mulVec]
    exact ⟨hv.2, hv.1⟩

theorem qSwitch_qSwitch_transpose [DecidableEq V] {G : SimpleGraph W} [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ) {X : V ↪ W}
    (h : G.HasQSwitchingTuple Q X) [DecidableRel (G.qSwitch Q X).Adj] :
    (G.qSwitch Q X).qSwitch Qᵀ X = G := by
  have hUt : switchingMatrix Qᵀ X = (switchingMatrix Q X)ᵀ := by
    ext u v; rw [switchingMatrix_def, switchingMatrix_def, Matrix.transpose_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases (splitEquiv X).symm u with i | y <;> rcases (splitEquiv X).symm v with j | z <;>
      simp [Matrix.one_apply, eq_comm]
  have hUU := (Matrix.mem_orthogonalGroup_iff W ℝ).mp (switchingMatrix_mem_orthogonalGroup hQ X)
  ext u v; rw [qSwitch_adj_iff, adjMatrix_qSwitch h, hUt, Matrix.transpose_transpose]
  have hback : switchingMatrix Q X * ((switchingMatrix Q X)ᵀ * G.adjMatrix ℝ *
      switchingMatrix Q X) * (switchingMatrix Q X)ᵀ = G.adjMatrix ℝ := by
    simp only [Matrix.mul_assoc]; rw [hUU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [hback]; by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v <;> simp [huv, hadj, adjMatrix_apply]

omit [Fintype W] in
theorem hasQSwitchingTuple_compl [DecidableEq V] {G : SimpleGraph W} [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal) (hrow : ∀ i : V, ∑ j : V, Q i j = 1)
    {X : V ↪ W} (h : G.HasQSwitchingTuple Q X) : Gᶜ.HasQSwitchingTuple Q X := by
  classical
  refine ⟨?_, fun w hw ↦ ?_⟩
  · have hcom : Gᶜ.comap X = (G.comap X)ᶜ := by ext i j; simp [compl_adj, X.injective.ne_iff]
    have hadj : (Gᶜ.comap X).adjMatrix ℝ = ((G.comap X)ᶜ).adjMatrix ℝ := by
      ext i j; simp [adjMatrix_apply, hcom]
    simpa [Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def, hadj] using h.1.compl hQ
  · have hvec : (fun i ↦ if Gᶜ.Adj (X i) w then (1 : ℝ) else 0) =
        (1 : V → ℝ) - fun i ↦ if G.Adj (X i) w then 1 else 0 := by
      ext i; have hne : X i ≠ w := fun heq ↦ hw ⟨i, heq⟩
      by_cases hadj : G.Adj (X i) w <;> simp [compl_adj, hne, hadj]
    rw [hvec]; exact Matrix.sub_ones_mem_respectingVecs hQ hrow (h.2 w hw)

theorem qSwitch_compl [DecidableEq V] {G : SimpleGraph W} [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal) (hrow : ∀ i : V, ∑ j : V, Q i j = 1)
    {X : V ↪ W} (h : G.HasQSwitchingTuple Q X) : Gᶜ.qSwitch Q X = (G.qSwitch Q X)ᶜ := by
  classical
  have hU := switchingMatrix_isRegularOrthogonal hQ hrow X
  have hmat : (Gᶜ.qSwitch Q X).adjMatrix ℝ = ((G.qSwitch Q X)ᶜ).adjMatrix ℝ := by
    rw [adjMatrix_qSwitch (hasQSwitchingTuple_compl hQ hrow h), adjMatrix_compl_eq,
      adjMatrix_compl_eq, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff' W ℝ).mp hU.mem_orthogonalGroup,
      hU.transpose_mul_allOnes_mul, adjMatrix_qSwitch h]
  ext u v; have hij := congrFun (congrFun hmat u) v; simp only [adjMatrix_apply] at hij
  by_cases h1 : (Gᶜ.qSwitch Q X).Adj u v <;> by_cases h2 : (G.qSwitch Q X)ᶜ.Adj u v <;>
    simp [h1, h2] at hij ⊢

end QSwitchingHost

section AutQAndDistinguishing

variable {V : Type*}

/-- Left action of `Equiv.Perm V` on `V → ℝ` by `(σ • v) i = v (σ⁻¹ i)`. -/
def permVecAct (σ : Equiv.Perm V) (v : V → ℝ) : V → ℝ := fun i ↦ v (σ⁻¹ i)
lemma permVecAct_def (σ : Equiv.Perm V) (v : V → ℝ) : permVecAct σ v = fun i ↦ v (σ⁻¹ i) := rfl
@[simp, grind =] lemma permVecAct_apply (σ : Equiv.Perm V) (v : V → ℝ) (i : V) :
    permVecAct σ v i = v (σ⁻¹ i) := rfl
@[simp] lemma permVecAct_one (v : V → ℝ) : permVecAct (1 : Equiv.Perm V) v = v := rfl
lemma permVecAct_mul (σ τ : Equiv.Perm V) (v : V → ℝ) :
    permVecAct (σ * τ) v = permVecAct σ (permVecAct τ v) := rfl
@[simp] lemma permVecAct_inv_self (σ : Equiv.Perm V) (v : V → ℝ) :
    permVecAct σ⁻¹ (permVecAct σ v) = v := by ext i; simp
@[simp] lemma permVecAct_self_inv (σ : Equiv.Perm V) (v : V → ℝ) :
    permVecAct σ (permVecAct σ⁻¹ v) = v := by ext i; simp
theorem permVecAct_eq_transpose_permMatrix_mulVec [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (v : V → ℝ) : permVecAct σ v = (σ.permMatrix ℝ)ᵀ *ᵥ v := by
  ext i; rw [Matrix.transpose_permMatrix, permMatrix_mulVec_apply]; rfl

lemma respectingVecs_inv_mem [Fintype V] (Q : Matrix V V ℝ) (σ : Equiv.Perm V)
    (hσ : Set.MapsTo (permVecAct σ) Q.respectingVecs Q.respectingVecs) :
    Set.MapsTo (permVecAct σ⁻¹) Q.respectingVecs Q.respectingVecs := by
  intro v hv
  let f : Q.respectingVecs → Q.respectingVecs := fun w ↦ ⟨permVecAct σ w.val, hσ w.property⟩
  have hinj : Function.Injective f := fun w₁ w₂ h ↦ Subtype.ext <| by
    have h' := congrArg (fun x : Q.respectingVecs ↦ permVecAct σ⁻¹ x.val) h
    change permVecAct σ⁻¹ (permVecAct σ w₁.val) = permVecAct σ⁻¹ (permVecAct σ w₂.val) at h'
    rw [permVecAct_inv_self, permVecAct_inv_self] at h'
    exact h'
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective hinj ⟨v, hv⟩
  have heq : permVecAct σ w.val = v := congrArg (fun x : Q.respectingVecs ↦ x.val) hw
  rw [← heq, permVecAct_inv_self]; exact w.property

/-- Subgroup of `Equiv.Perm V` stabilizing `Q.respectingVecs` setwise. -/
def respectingVecsStab [Fintype V] (Q : Matrix V V ℝ) : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | Set.MapsTo (permVecAct σ) Q.respectingVecs Q.respectingVecs}
  one_mem' _ hv := hv
  mul_mem' hσ hτ _ hv := by rw [permVecAct_mul]; exact hσ (hτ hv)
  inv_mem' hσ := respectingVecs_inv_mem Q _ hσ
lemma respectingVecsStab_def [Fintype V] (Q : Matrix V V ℝ) :
    (respectingVecsStab Q : Set (Equiv.Perm V)) =
      {σ : Equiv.Perm V | Set.MapsTo (permVecAct σ) Q.respectingVecs Q.respectingVecs} := rfl
@[simp, grind =] lemma mem_respectingVecsStab_iff [Fintype V] (Q : Matrix V V ℝ)
    (σ : Equiv.Perm V) :
    σ ∈ respectingVecsStab Q ↔ Set.MapsTo (permVecAct σ) Q.respectingVecs Q.respectingVecs :=
  Iff.rfl

/-- Subgroup `Aut_Q(Γ)` of graph automorphisms preserving `Q.respectingVecs`. -/
def autQ [Fintype V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V) : Subgroup (Γ ≃g Γ) where
  carrier := {φ : Γ ≃g Γ | Set.MapsTo (permVecAct φ.toEquiv) Q.respectingVecs Q.respectingVecs}
  one_mem' _ hv := hv
  mul_mem' {φ ψ} hφ hψ _ hv := by
    have hmul : (φ * ψ : Γ ≃g Γ).toEquiv = (φ.toEquiv : Equiv.Perm V) * ψ.toEquiv := rfl
    change permVecAct (φ * ψ : Γ ≃g Γ).toEquiv _ ∈ _
    rw [hmul, permVecAct_mul]; exact hφ (hψ hv)
  inv_mem' {φ} hφ := respectingVecs_inv_mem Q φ.toEquiv hφ
lemma autQ_def [Fintype V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V) :
    (Γ.autQ Q : Set (Γ ≃g Γ)) =
      {φ : Γ ≃g Γ | Set.MapsTo (permVecAct φ.toEquiv) Q.respectingVecs Q.respectingVecs} := rfl
@[simp, grind =] lemma mem_autQ_iff_mapsTo [Fintype V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V)
    (φ : Γ ≃g Γ) :
    φ ∈ Γ.autQ Q ↔ Set.MapsTo (permVecAct φ.toEquiv) Q.respectingVecs Q.respectingVecs := Iff.rfl
theorem mem_autQ_of_commute [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ} {Γ : SimpleGraph V}
    {φ : Γ ≃g Γ} (hcomm : Commute Q (Equiv.Perm.permMatrix ℝ φ.toEquiv)) : φ ∈ Γ.autQ Q := by
  intro v hv; refine ⟨fun i ↦ hv.1 _, ?_⟩
  rw [permVecAct_eq_transpose_permMatrix_mulVec, Matrix.mulVec_mulVec]
  have ht : Qᵀ * (Equiv.Perm.permMatrix ℝ φ.toEquiv)ᵀ =
      (Equiv.Perm.permMatrix ℝ φ.toEquiv)ᵀ * Qᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hcomm.eq]
  rw [ht, ← Matrix.mulVec_mulVec]
  exact fun i ↦ by simpa [Matrix.transpose_permMatrix, permMatrix_mulVec_apply] using hv.2 _
theorem mem_autQ_of_permMatrix_conj [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    {Γ : SimpleGraph V} {φ : Γ ≃g Γ}
    (hconj : (Equiv.Perm.permMatrix ℝ φ.toEquiv)ᵀ * Q * Equiv.Perm.permMatrix ℝ φ.toEquiv = Q) :
    φ ∈ Γ.autQ Q := by
  refine mem_autQ_of_commute ?_; let P := Equiv.Perm.permMatrix ℝ φ.toEquiv
  calc Q * P = (P * Pᵀ) * Q * P := by rw [permMatrix_mul_transpose_permMatrix, Matrix.one_mul]
    _ = P * (Pᵀ * Q * P) := by simp only [Matrix.mul_assoc]
    _ = P * Q := by rw [hconj]
@[grind =] lemma mem_autQ_compl_iff [Fintype V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V)
    (φ : Γ ≃g Γ) : complAutMulEquiv Γ φ ∈ Γᶜ.autQ Q ↔ φ ∈ Γ.autQ Q := Iff.rfl
theorem autQ_compl [Fintype V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V) :
    Γᶜ.autQ Q = (Γ.autQ Q).map (complAutMulEquiv Γ).toMonoidHom := by
  ext ψ; simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  refine ⟨fun hψ ↦ ⟨(complAutMulEquiv Γ).symm ψ, ?_, (complAutMulEquiv Γ).apply_symm_apply ψ⟩,
    fun ⟨φ, hφ, heq⟩ ↦ heq ▸ hφ⟩
  rw [mem_autQ_iff_mapsTo] at hψ ⊢; exact hψ
/-- Group isomorphism `Γ.autQ Q ≃* Γᶜ.autQ Q`. -/
def autQComplEquiv [Fintype V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V) : Γ.autQ Q ≃* Γᶜ.autQ Q where
  toFun φ := ⟨complAutMulEquiv Γ φ.val, (mem_autQ_compl_iff Q Γ φ.val).mpr φ.property⟩
  invFun ψ := ⟨(complAutMulEquiv Γ).symm ψ.val, by rw [mem_autQ_iff_mapsTo]; exact ψ.property⟩
  left_inv φ := Subtype.ext ((complAutMulEquiv Γ).left_inv φ.val)
  right_inv ψ := Subtype.ext ((complAutMulEquiv Γ).right_inv ψ.val)
  map_mul' _ _ := Subtype.ext (map_mul (complAutMulEquiv Γ) _ _)
theorem card_autQ_compl [Fintype V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V) :
    Nat.card (Γᶜ.autQ Q) = Nat.card (Γ.autQ Q) :=
  (Nat.card_congr (autQComplEquiv Q Γ).toEquiv).symm

/-- A `(Q, Γ)`-switching method is **distinguishing** if `Γ.autQ Q` acts faithfully on
`Q.respectingVecs`. -/
def IsDistinguishing [Fintype V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V) : Prop :=
  ∀ φ ∈ Γ.autQ Q, (∀ v ∈ Q.respectingVecs, permVecAct φ.toEquiv v = v) → φ = 1
@[grind =] lemma isDistinguishing_iff [Fintype V] {Q : Matrix V V ℝ} {Γ : SimpleGraph V} :
    IsDistinguishing Q Γ ↔
      ∀ φ ∈ Γ.autQ Q, (∀ v ∈ Q.respectingVecs, permVecAct φ.toEquiv v = v) → φ = 1 := Iff.rfl
/-- Group action homomorphism `Γ.autQ Q →* Equiv.Perm Q.respectingVecs`. -/
def autQActionHom [Fintype V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V) :
    Γ.autQ Q →* Equiv.Perm Q.respectingVecs where
  toFun φ :=
    { toFun := fun v ↦ ⟨permVecAct φ.val.toEquiv v.val, φ.property v.property⟩
      invFun := fun v ↦ ⟨permVecAct φ.val.toEquiv⁻¹ v.val,
          (Subgroup.inv_mem _ φ.property) v.property⟩
      left_inv := fun v ↦ Subtype.ext (permVecAct_inv_self _ _)
      right_inv := fun v ↦ Subtype.ext (permVecAct_self_inv _ _) }
  map_one' := by ext v i; rfl
  map_mul' _ _ := by ext v i; rfl
theorem isDistinguishing_iff_injective [Fintype V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V) :
    IsDistinguishing Q Γ ↔ Function.Injective (autQActionHom Q Γ) := by
  rw [isDistinguishing_iff, injective_iff_map_eq_one]
  refine ⟨fun h ⟨φ, hφ⟩ hact ↦ Subtype.ext (h φ hφ fun v hv ↦
    congrArg (fun g : Equiv.Perm Q.respectingVecs ↦ (g ⟨v, hv⟩).val) hact), fun h φ hφ hfix ↦ ?_⟩
  exact congrArg Subtype.val (h ⟨φ, hφ⟩ (by ext ⟨v, hv⟩ i; exact congrFun (hfix v hv) i))

/-- A `(Q, Γ)`-switching method is **switching-distinguishing** if no `φ : Equiv.Perm V`
satisfies `(φ.permMatrix ℝ)ᵀ * A(Γ) * φ.permMatrix ℝ = Qᵀ * A(Γ) * Q` and
`v i = (Qᵀ *ᵥ v) (φ i)` for all `v ∈ Q.respectingVecs`. -/
def IsSwitchingDistinguishing [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] : Prop :=
  ¬ ∃ φ : Equiv.Perm V,
    (φ.permMatrix ℝ)ᵀ * Γ.adjMatrix ℝ * φ.permMatrix ℝ = Matrix.switchedAdjMatrix Q Γ ∧
      ∀ v ∈ Q.respectingVecs, ∀ i : V, v i = (Qᵀ *ᵥ v) (φ i)
@[grind =] lemma isSwitchingDistinguishing_iff [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] :
    IsSwitchingDistinguishing Q Γ ↔ ¬ ∃ φ : Equiv.Perm V,
      (φ.permMatrix ℝ)ᵀ * Γ.adjMatrix ℝ * φ.permMatrix ℝ = Matrix.switchedAdjMatrix Q Γ ∧
        ∀ v ∈ Q.respectingVecs, ∀ i : V, v i = (Qᵀ *ᵥ v) (φ i) := Iff.rfl
theorem iso_qSwitch_of_not_isSwitchingDistinguishing [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    (hnot : ¬ IsSwitchingDistinguishing Q Γ) {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {X : V ↪ W}
    (hGX : G.HasQGammaSwitchingTuple Q Γ X) : Nonempty (G ≃g G.qSwitch Q X) := by
  classical
  rw [isSwitchingDistinguishing_iff, not_not] at hnot
  obtain ⟨φ, hmat, hvec⟩ := hnot
  let ψ : Equiv.Perm W :=
    ((splitEquiv X).symm.trans (Equiv.sumCongr φ (Equiv.refl _))).trans (splitEquiv X)
  have hψ_inl : ∀ i : V, ψ (X i) = X (φ i) := fun i ↦ by simp [ψ, splitEquiv_symm_inl]
  have hψ_inr : ∀ y : {w : W // w ∉ Set.range X}, ψ y.val = y.val := fun y ↦ by
    simp [ψ, splitEquiv_symm_inr]
  have hout : ∀ (i : V) (y : {w : W // w ∉ Set.range X}),
      G.Adj (X i) y.val ↔ (G.qSwitch Q X).Adj (X (φ i)) y.val := fun i y ↦ by
    rw [qSwitch_adj_tuple_outside G Q X (φ i) y.property, ← hvec _ (hGX.2.2 y.val y.property) i]
    by_cases hadj : G.Adj (X i) y.val <;> simp [hadj]
  refine ⟨⟨ψ, fun {u v} ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := (splitEquiv X).surjective u; obtain ⟨b, rfl⟩ := (splitEquiv X).surjective v
  rcases a with i | y <;> rcases b with j | z
  · simp only [splitEquiv_inl, hψ_inl]
    have hGij : G.Adj (X i) (X j) ↔ Γ.Adj i j := by
      change (G.comap X).Adj i j ↔ Γ.Adj i j; rw [hGX.1]
    have hadj_com : (G.comap X).adjMatrix ℝ = Γ.adjMatrix ℝ := by
      ext a b; simp [adjMatrix_apply, hGX.1]
    rw [show (G.qSwitch Q X).Adj (X (φ i)) (X (φ j)) ↔ ((G.qSwitch Q X).comap X).Adj (φ i) (φ j)
      from Iff.rfl, comap_qSwitch_adj_iff, hGij, Matrix.switchedAdjMatrix_def, hadj_com]
    have hentry : Matrix.switchedAdjMatrix Q Γ (φ i) (φ j) = Γ.adjMatrix ℝ i j := by
      rw [← hmat, Matrix.transpose_permMatrix, mul_permMatrix_apply, permMatrix_mul_apply]
      simp [Equiv.symm_apply_apply]
    rw [← Matrix.switchedAdjMatrix_def, hentry, adjMatrix_apply]
    by_cases hΓ : Γ.Adj i j <;> [simp [hΓ, Γ.ne_of_adj hΓ]; simp [hΓ]]
  · simpa [splitEquiv_inl, splitEquiv_inr, hψ_inl, hψ_inr] using (hout i z).symm
  · simpa [splitEquiv_inl, splitEquiv_inr, hψ_inl, hψ_inr, adj_comm, (G.qSwitch Q X).adj_comm]
      using (hout j y).symm
  · simpa [splitEquiv_inr, hψ_inr] using qSwitch_adj_outside G Q X y.property z.property

theorem isSwitchingDistinguishing_of_exists_isEmpty_iso_qSwitch [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {W : Type*} [Fintype W]
    [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj] {X : V ↪ W}
    (hGX : G.HasQGammaSwitchingTuple Q Γ X) (hne : IsEmpty (G ≃g G.qSwitch Q X)) :
    IsSwitchingDistinguishing Q Γ :=
  by_contra fun hnot ↦ hne.elim (iso_qSwitch_of_not_isSwitchingDistinguishing hnot hGX).some

theorem isSwitchingDistinguishing_of_exists_cospectralMate_qSwitch [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {W : Type*} [Fintype W]
    [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj] {X : V ↪ W}
    (hGX : G.HasQGammaSwitchingTuple Q Γ X) [DecidableRel (G.qSwitch Q X).Adj]
    (hmate : G.IsGeneralizedCospectralMate (G.qSwitch Q X)) : IsSwitchingDistinguishing Q Γ := by
  rw [isGeneralizedCospectralMate_def] at hmate
  exact isSwitchingDistinguishing_of_exists_isEmpty_iso_qSwitch hGX hmate.2

end AutQAndDistinguishing
end SimpleGraph

/-! ### 5. GM₄ Matrix and Concrete Non-Vacuity / Sharpness Witnesses -/

namespace Matrix

private lemma not_intCast_of_mul_eq {d : ℤ} {a : ℤ} {x : ℝ} (hd : (d : ℝ) * x = a)
    (hnd : ¬ d ∣ a) : ¬ ∃ z : ℤ, x = (z : ℝ) := fun ⟨z, hz⟩ ↦
  hnd ⟨z, (Int.cast_injective (by push_cast; rw [← hz]; exact hd : ((d * z : ℤ) : ℝ) = a)).symm⟩

/-- Rational Godsil–McKay `GM₄` orthogonal matrix `½ J₄ - I₄`. -/
def qGM4Rat : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦ if i = j then (-1 / 2 : ℚ) else 1 / 2

/-- Real Godsil–McKay `GM₄` orthogonal matrix `½ J₄ - I₄`. -/
noncomputable def qGM4 : Matrix (Fin 4) (Fin 4) ℝ := qGM4Rat.map (Rat.castHom ℝ)
@[simp] theorem qGM4_apply (i j : Fin 4) : qGM4 i j = if i = j then (-1 / 2 : ℝ) else 1 / 2 := by
  by_cases hij : i = j <;> simp [qGM4, qGM4Rat, hij]
theorem qGM4_rowSum_eq_one (i : Fin 4) : ∑ j : Fin 4, qGM4 i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
theorem qGM4_isRegularOrthogonal : qGM4.IsRegularOrthogonal := by
  refine ⟨(mem_orthogonalGroup_iff (Fin 4) ℝ).mpr ?_, 1, qGM4_rowSum_eq_one⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
theorem qGM4_hasNoIntegralCols : qGM4.HasNoIntegralCols := fun j hj ↦ by
  by_cases hj0 : (0 : Fin 4) = j
  · subst hj0
    exact not_intCast_of_mul_eq (d := 2) (a := -1) (by simp; norm_num) (by decide) (hj 0)
  · exact not_intCast_of_mul_eq (d := 2) (a := 1) (by simp [hj0]) (by decide) (hj 0)

theorem card_respectingVecs_qGM4 : Nat.card qGM4.respectingVecs = 8 := by
  let mk4 : Bool × Bool × Bool × Bool → Fin 4 → Bool := fun t i ↦ match i with
    | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2
  let e4 : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
    ⟨fun b ↦ (b 0, b 1, b 2, b 3), mk4,
      fun b ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  have himg : qGM4Rat.ratRespectingBools.map e4.toEmbedding =
      Finset.univ.filter (fun t : Bool × Bool × Bool × Bool ↦
        (((if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) +
          (if t.2.2.1 then 1 else 0) + (if t.2.2.2 then 1 else 0) : ℕ) % 2) == 0) := by
    ext ⟨x0, x1, x2, x3⟩
    rw [Finset.mem_map_equiv, Finset.mem_filter, mem_ratRespectingBools,
      and_iff_right (Finset.mem_univ _)]
    dsimp [e4, mk4]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, qGM4Rat, Matrix.of_apply,
      Fin.sum_univ_four, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
    cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> simp <;> norm_num
  rw [qGM4, card_respectingVecs_map_ratCast, ← Finset.card_map e4.toEmbedding, himg]; decide

theorem isSwitchingGraph_qGM4_bot : IsSwitchingGraph qGM4 (⊥ : SimpleGraph (Fin 4)) := by
  rw [isSwitchingGraph_iff, switchedAdjMatrix_def]
  have h0 : (⊥ : SimpleGraph (Fin 4)).adjMatrix ℝ = 0 := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  rw [h0, Matrix.mul_zero, Matrix.zero_mul]; exact ⟨fun _ _ ↦ Or.inl rfl, rfl, fun _ ↦ rfl⟩
theorem isSwitchingGraph_qGM4_top : IsSwitchingGraph qGM4 (⊤ : SimpleGraph (Fin 4)) := by
  have hadj : (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ =
      ((⊥ : SimpleGraph (Fin 4))ᶜ).adjMatrix ℝ := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  simpa [isSwitchingGraph_iff, switchedAdjMatrix_def, hadj] using
    isSwitchingGraph_qGM4_bot.compl qGM4_isRegularOrthogonal

/-- Non-regular diagonal orthogonal matrix `diag(1, -1)` on `Fin 2`. -/
def nonRegularOrth : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else -1
theorem nonRegularOrth_mem_orthogonalGroup : nonRegularOrth ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [nonRegularOrth, Matrix.mul_apply, Fin.sum_univ_two]
theorem not_isRegularOrthogonal_nonRegularOrth : ¬ nonRegularOrth.IsRegularOrthogonal := by
  rintro ⟨_, s, hs⟩
  have h0 := hs 0; have h1 := hs 1; simp [nonRegularOrth, Fin.sum_univ_two] at h0 h1; linarith

/-- Rational `3 × 3` regular orthogonal matrix `⅓ (2 J₃ - 3 I₃)`. -/
def qReg3x3Rat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ if i = j then (-1 / 3 : ℚ) else 2 / 3
/-- Real `3 × 3` regular orthogonal matrix `⅓ (2 J₃ - 3 I₃)`. -/
noncomputable def qReg3x3 : Matrix (Fin 3) (Fin 3) ℝ := qReg3x3Rat.map (Rat.castHom ℝ)
@[simp] theorem qReg3x3_apply (i j : Fin 3) :
    qReg3x3 i j = if i = j then (-1 / 3 : ℝ) else 2 / 3 := by
  by_cases hij : i = j <;> simp [qReg3x3, qReg3x3Rat, hij]
theorem qReg3x3_isRegularOrthogonal : qReg3x3.IsRegularOrthogonal := by
  refine ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_, 1, fun i ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
theorem qReg3x3_hasNoIntegralCols : qReg3x3.HasNoIntegralCols := fun j hj ↦ by
  by_cases hj0 : (0 : Fin 3) = j
  · subst hj0
    exact not_intCast_of_mul_eq (d := 3) (a := -1) (by simp; norm_num) (by decide) (hj 0)
  · exact not_intCast_of_mul_eq (d := 3) (a := 2) (by simp [hj0]; norm_num) (by decide) (hj 0)
theorem isSwitchingGraph_qReg3x3_bot : IsSwitchingGraph qReg3x3 (⊥ : SimpleGraph (Fin 3)) := by
  rw [isSwitchingGraph_iff, switchedAdjMatrix_def]
  have h0 : (⊥ : SimpleGraph (Fin 3)).adjMatrix ℝ = 0 := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  rw [h0, Matrix.mul_zero, Matrix.zero_mul]; exact ⟨fun _ _ ↦ Or.inl rfl, rfl, fun _ ↦ rfl⟩
end Matrix

namespace SimpleGraph
/-- Concrete `7`-vertex graph `C₆ ⊔ K₁` (`0` isolated, `4 ~ {2,3}`, `5 ~ {1,3}`, `6 ~ {1,2}`)
switching via `qGM4` to the subdivided star `S(K₁,₃)`. -/
def gm4MateGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 4 ∧ (v = 2 ∨ v = 3)) ∨ (v = 4 ∧ (u = 2 ∨ u = 3)) ∨
    (u = 5 ∧ (v = 1 ∨ v = 3)) ∨ (v = 5 ∧ (u = 1 ∨ u = 3)) ∨
    (u = 6 ∧ (v = 1 ∨ v = 2)) ∨ (v = 6 ∧ (u = 1 ∨ u = 2))
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ |
      ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> cases h⟩
instance instDecidableRelGm4MateGraphAdj : DecidableRel gm4MateGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 4 ∧ (v = 2 ∨ v = 3)) ∨ (v = 4 ∧ (u = 2 ∨ u = 3)) ∨
     (u = 5 ∧ (v = 1 ∨ v = 3)) ∨ (v = 5 ∧ (u = 1 ∨ u = 3)) ∨
     (u = 6 ∧ (v = 1 ∨ v = 2)) ∨ (v = 6 ∧ (u = 1 ∨ u = 2))))
/-- Canonical embedding `Fin 4 ↪ Fin 7` onto `{0, 1, 2, 3}`. -/
def fin4EmbFin7 : Fin 4 ↪ Fin 7 :=
  ⟨Fin.castAdd 3, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
@[simp] lemma fin4EmbFin7_apply (i : Fin 4) : fin4EmbFin7 i = Fin.castAdd 3 i := rfl
theorem gm4MateGraph_hasQGammaSwitchingTuple :
    gm4MateGraph.HasQGammaSwitchingTuple Matrix.qGM4 (⊥ : SimpleGraph (Fin 4)) fin4EmbFin7 := by
  have hbot : gm4MateGraph.comap fin4EmbFin7 = (⊥ : SimpleGraph (Fin 4)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gm4MateGraph]
  refine ⟨hbot, ?_, fun w hw ↦ ?_⟩
  · have hadj : (gm4MateGraph.comap fin4EmbFin7).adjMatrix ℝ =
        (⊥ : SimpleGraph (Fin 4)).adjMatrix ℝ := by ext i j; simp [adjMatrix_apply, hbot]
    rw [Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def, hadj]
    exact Matrix.isSwitchingGraph_qGM4_bot
  · fin_cases w
    · exact False.elim (hw ⟨0, rfl⟩)
    · exact False.elim (hw ⟨1, rfl⟩)
    · exact False.elim (hw ⟨2, rfl⟩)
    · exact False.elim (hw ⟨3, rfl⟩)
    all_goals
      refine ⟨fun i ↦ by fin_cases i <;> simp [gm4MateGraph], fun j ↦ ?_⟩
      fin_cases j <;> simp [gm4MateGraph, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
theorem gm4MateGraph_areRCospectral_qSwitch :
    gm4MateGraph.AreRCospectral (gm4MateGraph.qSwitch Matrix.qGM4 fin4EmbFin7) :=
  areRCospectral_qSwitch Matrix.qGM4_isRegularOrthogonal gm4MateGraph_hasQGammaSwitchingTuple.2
/-- `gm4MateGraph.qSwitch qGM4 fin4EmbFin7` is a genuine generalized cospectral mate of
`gm4MateGraph` (`C₆ ⊔ K₁` has max degree `2`, whereas vertex `0` has degree `3` after switching). -/
theorem gm4MateGraph_isGeneralizedCospectralMate_qSwitch :
    gm4MateGraph.IsGeneralizedCospectralMate (gm4MateGraph.qSwitch Matrix.qGM4 fin4EmbFin7) := by
  rw [isGeneralizedCospectralMate_def]
  refine ⟨areGeneralizedCospectral_qSwitch Matrix.qGM4_isRegularOrthogonal
    gm4MateGraph_hasQGammaSwitchingTuple.2, ⟨fun e ↦ ?_⟩⟩
  have hdeg_le : ∀ v : Fin 7, gm4MateGraph.degree v ≤ 2 := by decide
  have hadj0 : ∀ w ∈ ({4, 5, 6} : Finset (Fin 7)),
      (gm4MateGraph.qSwitch Matrix.qGM4 fin4EmbFin7).Adj 0 w := by
    intro w hw
    have hw_not : w ∉ Set.range fin4EmbFin7 := by rintro ⟨i, rfl⟩; fin_cases i <;> simp at hw
    change (gm4MateGraph.qSwitch Matrix.qGM4 fin4EmbFin7).Adj (fin4EmbFin7 0) w
    rw [qSwitch_adj_tuple_outside gm4MateGraph Matrix.qGM4 fin4EmbFin7 0 hw_not]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;>
      simp [gm4MateGraph, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hsub : ({4, 5, 6} : Finset (Fin 7)) ⊆
      (gm4MateGraph.qSwitch Matrix.qGM4 fin4EmbFin7).neighborFinset 0 := fun w hw ↦
    (mem_neighborFinset ..).mpr (hadj0 w hw)
  have h3 : 3 ≤ (gm4MateGraph.qSwitch Matrix.qGM4 fin4EmbFin7).degree 0 := by
    rw [← card_neighborFinset_eq_degree]
    exact le_trans (by decide : 3 ≤ ({4, 5, 6} : Finset (Fin 7)).card) (Finset.card_le_card hsub)
  have hdeg0 := e.symm.degree_eq 0; have h2 := hdeg_le (e.symm 0); omega
theorem isSwitchingDistinguishing_qGM4_bot :
    IsSwitchingDistinguishing Matrix.qGM4 (⊥ : SimpleGraph (Fin 4)) := by
  classical
  exact isSwitchingDistinguishing_of_exists_cospectralMate_qSwitch
    gm4MateGraph_hasQGammaSwitchingTuple gm4MateGraph_isGeneralizedCospectralMate_qSwitch
private lemma qReg3x3_respectingVecs_eq {v : Fin 3 → ℝ} (hv : v ∈ Matrix.qReg3x3.respectingVecs) :
    v = 0 ∨ v = 1 := by
  by_contra hne; push Not at hne
  have hq0 := hv.2 0; have hq1 := hv.2 1; have hq2 := hv.2 2
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.qReg3x3_apply] at hq0 hq1 hq2
  rcases hv.1 0 with h0 | h0 <;> rcases hv.1 1 with h1 | h1 <;> rcases hv.1 2 with h2 | h2
  · exact hne.1 (funext fun k ↦ by fin_cases k <;> assumption)
  · simp [h0, h1, h2] at hq2; norm_num at hq2
  · simp [h0, h1, h2] at hq1; norm_num at hq1
  · simp [h0, h1, h2] at hq1; norm_num at hq1
  · simp [h0, h1, h2] at hq0; norm_num at hq0
  · simp [h0, h1, h2] at hq0; norm_num at hq0
  · simp [h0, h1, h2] at hq0; norm_num at hq0
  · exact hne.2 (funext fun k ↦ by fin_cases k <;> assumption)
/-- Sharpness witness: `(qReg3x3, ⊥)` fails `IsDistinguishing`. -/
theorem not_isDistinguishing_qReg3x3_bot :
    ¬ IsDistinguishing Matrix.qReg3x3 (⊥ : SimpleGraph (Fin 3)) := by
  intro hdist
  let φ : (⊥ : SimpleGraph (Fin 3)) ≃g (⊥ : SimpleGraph (Fin 3)) := ⟨Equiv.swap 0 1, Iff.rfl⟩
  have hφ_mem : φ ∈ (⊥ : SimpleGraph (Fin 3)).autQ Matrix.qReg3x3 := fun v hv ↦ by
    rcases qReg3x3_respectingVecs_eq hv with rfl | rfl
    · rw [show permVecAct φ.toEquiv (0 : Fin 3 → ℝ) = 0 from rfl]
      exact Matrix.zero_mem_respectingVecs _
    · rw [show permVecAct φ.toEquiv (1 : Fin 3 → ℝ) = 1 from rfl]
      exact (Matrix.ones_mem_respectingVecs_iff Matrix.qReg3x3_isRegularOrthogonal).mpr
        (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num)
  have hφ_fix : ∀ v ∈ Matrix.qReg3x3.respectingVecs, permVecAct φ.toEquiv v = v := fun v hv ↦ by
    rcases qReg3x3_respectingVecs_eq hv with rfl | rfl <;> rfl
  have h1 := congrFun (congrArg DFunLike.coe (hdist φ hφ_mem hφ_fix)) 0
  exact absurd (show (0 : Fin 3) = 1 by simpa [φ] using h1.symm) (by decide)
theorem isDistinguishing_qGM4 (Γ : SimpleGraph (Fin 4)) : IsDistinguishing Matrix.qGM4 Γ := by
  intro φ _ hfix
  have hwt2 : ∀ a b : Fin 4, a ≠ b →
      (fun i : Fin 4 ↦ if i = a ∨ i = b then (1 : ℝ) else 0) ∈ Matrix.qGM4.respectingVecs := by
    intro a b hab
    refine ⟨fun i ↦ by dsimp only; split_ifs <;> simp, fun j ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
      (fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num)
  have himp : ∀ i a b : Fin 4, a ≠ b → i = a ∨ i = b →
      φ.toEquiv⁻¹ i = a ∨ φ.toEquiv⁻¹ i = b := fun i a b hab hi ↦ by
    have h0 := congrFun (hfix _ (hwt2 a b hab)) i
    simp only [permVecAct, hi, ↓reduceIte] at h0
    refine or_iff_not_imp_left.mpr fun ha ↦ by_contra fun hb ↦ ?_
    simp only [ha, hb, or_self, ↓reduceIte] at h0; norm_num at h0
  ext i; have hinv : φ.toEquiv⁻¹ i = i := by
    fin_cases i
    · rcases himp 0 0 1 (by decide) (Or.inl rfl) with h | h <;>
        rcases himp 0 0 2 (by decide) (Or.inl rfl) with g | g <;>
        first | exact h | exact g | exact absurd (h.symm.trans g) (by decide)
    · rcases himp 1 1 0 (by decide) (Or.inl rfl) with h | h <;>
        rcases himp 1 1 2 (by decide) (Or.inl rfl) with g | g <;>
        first | exact h | exact g | exact absurd (h.symm.trans g) (by decide)
    · rcases himp 2 2 0 (by decide) (Or.inl rfl) with h | h <;>
        rcases himp 2 2 1 (by decide) (Or.inl rfl) with g | g <;>
        first | exact h | exact g | exact absurd (h.symm.trans g) (by decide)
    · rcases himp 3 3 0 (by decide) (Or.inl rfl) with h | h <;>
        rcases himp 3 3 1 (by decide) (Or.inl rfl) with g | g <;>
        first | exact h | exact g | exact absurd (h.symm.trans g) (by decide)
  exact congrArg Fin.val ((congrArg φ.toEquiv hinv).symm.trans (φ.toEquiv.apply_symm_apply i))

/-- Sharpness witness: `(qReg3x3, ⊥)` fails `IsSwitchingDistinguishing`. -/
theorem not_isSwitchingDistinguishing_qReg3x3_bot :
    ¬ IsSwitchingDistinguishing Matrix.qReg3x3 (⊥ : SimpleGraph (Fin 3)) := by
  rw [isSwitchingDistinguishing_iff, not_not]
  refine ⟨1, by simp [Matrix.switchedAdjMatrix_def], fun v hv i ↦ ?_⟩
  rcases qReg3x3_respectingVecs_eq hv with rfl | rfl
  · simp
  · simp only [Pi.one_apply, Equiv.Perm.coe_one, id_eq, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_three, mul_one, Matrix.qReg3x3_apply]
    fin_cases i <;> norm_num
end SimpleGraph
