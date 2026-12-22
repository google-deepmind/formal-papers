/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Walk Generating Matrices, Removal Cospectrality, and Matching Joins

Develops the formal power series walk generating matrix `SimpleGraph.walkGenMatrix` and
resolvent `SimpleGraph.walkResolventMatrix`, Godsil's Jacobi/Schur principal-minor identity,
removal cospectrality `SimpleGraph.AreRemovalCospectralWith` / `SimpleGraph.AreRemovalCospectral`
(Schwenk, Godsil), orthogonal intertwiner and minor-at-most-two characterizations,
closed-neighborhood extension, interior edge modification via Weinstein–Aronszajn, matching joins
`SimpleGraph.matchingJoin`, and spectral preservation of regularity and connectedness.

## Main declarations

- **Walk generating matrix & resolvent**: `SimpleGraph.walkGenMatrix`,
  `SimpleGraph.walkResolventMatrix`, `SimpleGraph.walkResolventMatrix_mul_walkGenMatrix`,
  `SimpleGraph.walkGenMatrix_mul_walkResolventMatrix`,
  `SimpleGraph.isUnit_det_walkResolventMatrix`, `SimpleGraph.det_walkResolventMatrix_eq_iff`,
  `SimpleGraph.AreCospectral.det_walkResolventMatrix_eq`.
- **Jacobi / Schur minor identity**:
  `SimpleGraph.det_walkResolventMatrix_mul_det_submatrix_walkGenMatrix`.
- **Removal cospectrality**: `SimpleGraph.AreRemovalCospectralWith`,
  `SimpleGraph.AreRemovalCospectral`,
  `SimpleGraph.areRemovalCospectralWith_iff_areCospectral_and_walkGenMatrix_eq`,
  `SimpleGraph.areRemovalCospectralWith_iff_areCospectral_and_adjMatrix_pow_eq`,
  `SimpleGraph.areRemovalCospectralWith_iff_card_le_two`,
  `SimpleGraph.areRemovalCospectralWith_of_orthogonal_intertwiner`.
- **Closed-neighborhood extension & interior modification**:
  `SimpleGraph.areRemovalCospectralWith_insert_neighborSet`,
  `SimpleGraph.areRemovalCospectralWith_of_agree_outside`,
  `SimpleGraph.areRemovalCospectralWith_deleteEdges`.
- **Matching joins**: `SimpleGraph.matchingJoin`,
  `SimpleGraph.det_walkResolventMatrix_matchingJoin`,
  `SimpleGraph.AreRemovalCospectralWith.matchingJoin_areCospectral_of_comm`,
  `SimpleGraph.AreRemovalCospectralWith.matchingJoin_areCospectral`,
  `SimpleGraph.AreRemovalCospectralWith.matchingJoin_areCospectral_left`.
- **Regularity & connectedness preservation**: `SimpleGraph.AreCospectral.adjSpectralRadius_eq`,
  `SimpleGraph.AreCospectral.isRegularOfDegree`,
  `SimpleGraph.Connected.eigenvalueMultiplicity_degree_eq_one`,
  `SimpleGraph.AreCospectral.connected`, `SimpleGraph.AreCospectral.connected_iff`, and concrete
  positive/negative witnesses.

## References

* Michael Haythorpe, Alex Newcombe, *Constructing Families of Cospectral Regular Graphs*,
  arXiv:2110.04985 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial PowerSeries

namespace SimpleGraph

/-! ### 1. Walk Generating Matrix and Resolvent -/

section WalkResolventMatrix

variable {V : Type*} [DecidableEq V]

/-- The **walk resolvent matrix** `I - X A(G) ∈ M_V(ℝ⟦X⟧)` of a simple graph `G`. -/
noncomputable def walkResolventMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ⟦X⟧ :=
  1 - (PowerSeries.X : ℝ⟦X⟧) • (G.adjMatrix ℝ).map PowerSeries.C

/-- Definitional expansion of `SimpleGraph.walkResolventMatrix`. -/
theorem walkResolventMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.walkResolventMatrix = 1 - (PowerSeries.X : ℝ⟦X⟧) • (G.adjMatrix ℝ).map PowerSeries.C :=
  rfl

/-- The walk resolvent matrix is symmetric. -/
theorem walkResolventMatrix_transpose (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.walkResolventMatrixᵀ = G.walkResolventMatrix := by
  apply Matrix.ext; intro u v
  by_cases huv : u = v
  · subst huv; simp [walkResolventMatrix_def]
  · simp [walkResolventMatrix_def, adj_comm, huv, Ne.symm huv]

end WalkResolventMatrix

section WalkGenMatrix

variable {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
  [Fintype V₂] [DecidableEq V₂]

private lemma adjMatrix_pow_transpose (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ((G.adjMatrix ℝ) ^ k)ᵀ = (G.adjMatrix ℝ) ^ k := by
  rw [Matrix.transpose_pow, G.transpose_adjMatrix]

private lemma adjMatrix_pow_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    0 ≤ ((G.adjMatrix ℝ) ^ k) u v := by
  induction k generalizing u with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_nonneg fun w _ ↦ mul_nonneg ?_ (ih w)
    simp only [adjMatrix_apply]; split_ifs <;> norm_num

/-- The **walk generating matrix** `W(G, X) = ∑_{k ≥ 0} A(G)^k X^k ∈ M_V(ℝ⟦X⟧)` of a finite
simple graph `G`. -/
noncomputable def walkGenMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ⟦X⟧ :=
  Matrix.of fun u v ↦ PowerSeries.mk fun k ↦ ((G.adjMatrix ℝ) ^ k) u v

/-- Definitional expansion of `SimpleGraph.walkGenMatrix`. -/
theorem walkGenMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.walkGenMatrix = Matrix.of fun u v ↦ PowerSeries.mk fun k ↦ ((G.adjMatrix ℝ) ^ k) u v := rfl

/-- The `k`-th coefficient of `G.walkGenMatrix u v` is `((G.adjMatrix ℝ) ^ k) u v`. -/
@[simp, grind =]
theorem coeff_walkGenMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    PowerSeries.coeff k (G.walkGenMatrix u v) = ((G.adjMatrix ℝ) ^ k) u v := by
  rw [walkGenMatrix_def, Matrix.of_apply, PowerSeries.coeff_mk]

/-- The constant term of `G.walkGenMatrix u v` is `(1 : Matrix V V ℝ) u v`. -/
@[simp]
theorem constantCoeff_walkGenMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    PowerSeries.constantCoeff (G.walkGenMatrix u v) = (1 : Matrix V V ℝ) u v := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_walkGenMatrix_apply, pow_zero]

/-- The walk generating matrix of a finite simple graph is symmetric. -/
theorem walkGenMatrix_transpose (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.walkGenMatrixᵀ = G.walkGenMatrix := by
  ext u v k
  simp [coeff_walkGenMatrix_apply, (congrFun (congrFun (adjMatrix_pow_transpose G k) v) u).symm]

/-- Left inverse identity `(I - X A(G)) W(G, X) = I` over `ℝ⟦X⟧`. -/
theorem walkResolventMatrix_mul_walkGenMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.walkResolventMatrix * G.walkGenMatrix = 1 := by
  rw [walkResolventMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext u v k
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, coeff_walkGenMatrix_apply]
  cases k with
  | zero => simp [Matrix.one_apply, PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, Matrix.mul_apply, map_sum, pow_succ', Matrix.mul_apply]
    have hsum : ∑ w : V, PowerSeries.coeff m ((G.adjMatrix ℝ).map PowerSeries.C u w *
        G.walkGenMatrix w v) = ∑ w : V, G.adjMatrix ℝ u w * ((G.adjMatrix ℝ) ^ m) w v :=
      Finset.sum_congr rfl fun w _ ↦ by
        rw [Matrix.map_apply, PowerSeries.coeff_C_mul, coeff_walkGenMatrix_apply]
    rw [hsum, sub_self]
    by_cases huv : u = v
    · subst huv; simp [PowerSeries.coeff_one]
    · simp [huv]

/-- Right inverse identity `W(G, X) (I - X A(G)) = I` over `ℝ⟦X⟧`. -/
theorem walkGenMatrix_mul_walkResolventMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.walkGenMatrix * G.walkResolventMatrix = 1 := by
  have ht := congrArg Matrix.transpose G.walkResolventMatrix_mul_walkGenMatrix
  rwa [Matrix.transpose_mul, walkGenMatrix_transpose, walkResolventMatrix_transpose,
    Matrix.transpose_one] at ht

/-- Explicit invertibility witness for `G.walkResolventMatrix` with inverse `G.walkGenMatrix`. -/
@[instance_reducible]
noncomputable def walkResolventMatrixInvertible (G : SimpleGraph V) [DecidableRel G.Adj] :
    Invertible G.walkResolventMatrix :=
  ⟨G.walkGenMatrix, G.walkGenMatrix_mul_walkResolventMatrix,
    G.walkResolventMatrix_mul_walkGenMatrix⟩

/-- The determinant of `G.walkResolventMatrix` is a unit in `ℝ⟦X⟧`. -/
theorem isUnit_det_walkResolventMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsUnit G.walkResolventMatrix.det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply]
  have h1 : G.walkResolventMatrix.map PowerSeries.constantCoeff = 1 := by
    apply Matrix.ext; intro u v
    simp only [walkResolventMatrix_def, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero,
      Matrix.one_apply]
    split_ifs <;> simp
  rw [h1, Matrix.det_one]; exact isUnit_one

private lemma eval_sub_adjMatrix_det {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ) (t : ℝ) : A.charpoly.eval t = (t • (1 : Matrix W W ℝ) - A).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1; ext i j
  by_cases hij : i = j <;> simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, hij]

private noncomputable def reciprocalCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ[X] :=
  (1 - (Polynomial.X : ℝ[X]) • (G.adjMatrix ℝ).map Polynomial.C).det

private lemma coe_reciprocalCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.reciprocalCharpoly : ℝ⟦X⟧) = G.walkResolventMatrix.det := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, reciprocalCharpoly, RingHom.map_det,
    RingHom.mapMatrix_apply, walkResolventMatrix_def]
  congr 1; apply Matrix.ext; intro u v
  by_cases huv : u = v <;> (
    simp only [Matrix.sub_apply, Matrix.one_apply, huv, ↓reduceIte, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_sub, map_one, map_zero, map_mul]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C])

private lemma eval_reciprocalCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ}
    (ht : t ≠ 0) :
    t ^ Fintype.card V * G.reciprocalCharpoly.eval t⁻¹ = (G.adjMatrix ℝ).charpoly.eval t := by
  rw [reciprocalCharpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
    ← Matrix.det_smul, eval_sub_adjMatrix_det]
  congr 1; apply Matrix.ext; intro u v
  by_cases huv : u = v
  · simp only [huv, ↓reduceIte, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  · simp only [huv, ↓reduceIte, zero_sub, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_neg,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, mul_neg, ← mul_assoc,
      mul_inv_cancel₀ ht, one_mul, mul_zero]

/-- Two finite simple graphs have equal order and equal walk-resolvent determinants if and only if
they are cospectral. -/
theorem det_walkResolventMatrix_eq_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (Fintype.card V₁ = Fintype.card V₂ ∧
        G₁.walkResolventMatrix.det = G₂.walkResolventMatrix.det) ↔
      G₁.AreCospectral G₂ := by
  constructor
  · rintro ⟨hcard, hdet⟩
    have hpoly : G₁.reciprocalCharpoly = G₂.reciprocalCharpoly := (Polynomial.coe_injective ℝ) <| by
      rw [coe_reciprocalCharpoly, coe_reciprocalCharpoly, hdet]
    rw [areCospectral_def]
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℝ)).infinite_compl.mono
      fun t ht ↦ ?_)
    have ht0 : t ≠ 0 := by simpa using ht
    change (G₁.adjMatrix ℝ).charpoly.eval t = (G₂.adjMatrix ℝ).charpoly.eval t
    rw [← eval_reciprocalCharpoly G₁ ht0, ← eval_reciprocalCharpoly G₂ ht0, hcard, hpoly]
  · intro hcos
    have hcard := hcos.card_eq; refine ⟨hcard, ?_⟩
    rw [← coe_reciprocalCharpoly, ← coe_reciprocalCharpoly]; congr 1
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℝ)).infinite_compl.mono
      fun u hu ↦ ?_)
    have hu_inv : u⁻¹ ≠ 0 := inv_ne_zero (by simpa using hu)
    have h1 := eval_reciprocalCharpoly G₁ hu_inv
    have h2 := eval_reciprocalCharpoly G₂ hu_inv
    rw [inv_inv] at h1 h2; rw [areCospectral_def] at hcos
    change G₁.reciprocalCharpoly.eval u = G₂.reciprocalCharpoly.eval u
    exact mul_left_cancel₀ (pow_ne_zero _ hu_inv) (by rw [h1, hcos, ← h2, hcard])

/-- Cospectral finite simple graphs have equal walk-resolvent determinants. -/
theorem AreCospectral.det_walkResolventMatrix_eq {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hcos : G₁.AreCospectral G₂) :
    G₁.walkResolventMatrix.det = G₂.walkResolventMatrix.det :=
  ((det_walkResolventMatrix_eq_iff G₁ G₂).mpr hcos).2

end WalkGenMatrix

/-! ### 2. Jacobi / Schur Principal-Minor Identity -/

section JacobiMinor

private lemma induce_walkResolventMatrix_eq_submatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Set V) [DecidableEq U] :
    (G.induce U).walkResolventMatrix = G.walkResolventMatrix.submatrix Subtype.val Subtype.val := by
  apply Matrix.ext; intro a b
  by_cases hab : a = b
  · subst hab; simp [walkResolventMatrix_def]
  · have hval : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
    simp [walkResolventMatrix_def, hab, hval]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Jacobi / Schur principal-minor identity** for walk generating matrices: for any subset `S`
of vertices, multiplying `G.walkResolventMatrix.det` by the principal minor of `G.walkGenMatrix`
on `S` yields `(G.induce Sᶜ).walkResolventMatrix.det`. -/
theorem det_walkResolventMatrix_mul_det_submatrix_walkGenMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype ↥S] [Fintype ↥Sᶜ] [DecidableEq ↥S]
    [DecidableEq ↥Sᶜ] :
    G.walkResolventMatrix.det *
        (G.walkGenMatrix.submatrix (Subtype.val : ↥S → V) Subtype.val).det =
      (G.induce Sᶜ).walkResolventMatrix.det := by
  classical
  let e : ↥S ⊕ ↥Sᶜ ≃ V := Equiv.Set.sumCompl S
  let ιS : ↥S → V := Subtype.val; let ιSc : ↥Sᶜ → V := Subtype.val
  let M := G.walkGenMatrix.submatrix e e; let R := G.walkResolventMatrix.submatrix e e
  let A := G.walkGenMatrix.submatrix ιS ιS; let RA := G.walkResolventMatrix.submatrix ιS ιS
  let RB := G.walkResolventMatrix.submatrix ιS ιSc; let RC := G.walkResolventMatrix.submatrix ιSc ιS
  let RD := G.walkResolventMatrix.submatrix ιSc ιSc
  have hM : M = Matrix.fromBlocks A (G.walkGenMatrix.submatrix ιS ιSc)
      (G.walkGenMatrix.submatrix ιSc ιS) (G.walkGenMatrix.submatrix ιSc ιSc) := by
    ext (i | i) (j | j) <;> rfl
  have hR : R = Matrix.fromBlocks RA RB RC RD := by ext (i | i) (j | j) <;> rfl
  have hRM : R * M = 1 := by
    rw [Matrix.submatrix_mul_equiv _ _ e e e, G.walkResolventMatrix_mul_walkGenMatrix]
    ext i j; simp [Matrix.one_apply]
  have hMR : M * R = 1 := by
    rw [Matrix.submatrix_mul_equiv _ _ e e e, G.walkGenMatrix_mul_walkResolventMatrix]
    ext i j; simp [Matrix.one_apply]
  have hRD : RD = (G.induce Sᶜ).walkResolventMatrix :=
    (induce_walkResolventMatrix_eq_submatrix G Sᶜ).symm
  let _ : Invertible RD := hRD ▸ (G.induce Sᶜ).walkResolventMatrixInvertible
  let _ : Invertible (Matrix.fromBlocks RA RB RC RD) :=
    ⟨M, by rw [← hR]; exact hMR, by rw [← hR]; exact hRM⟩
  let _ : Invertible (RA - RB * ⅟RD * RC) := Matrix.invertibleOfFromBlocks₂₂Invertible RA RB RC RD
  have hA_eq : A = ⅟(RA - RB * ⅟RD * RC) := by
    have hblk := Matrix.invOf_fromBlocks₂₂_eq RA RB RC RD
    rw [show ⅟(Matrix.fromBlocks RA RB RC RD) = M from rfl, hM] at hblk
    exact Matrix.ext fun i j ↦ by
      simpa [Matrix.toBlocks₁₁] using congrFun (congrFun (congrArg Matrix.toBlocks₁₁ hblk) i) j
  have hR_det : G.walkResolventMatrix.det = RD.det * (RA - RB * ⅟RD * RC).det := by
    rw [← Matrix.det_submatrix_equiv_self e G.walkResolventMatrix]; change R.det = _
    rw [hR, Matrix.det_fromBlocks₂₂]
  have hA_det : A.det * (RA - RB * ⅟RD * RC).det = 1 := by
    rw [hA_eq, ← Matrix.det_mul, invOf_mul_self, Matrix.det_one]
  rw [show G.walkResolventMatrix.det * A.det = RD.det * (A.det * (RA - RB * ⅟RD * RC).det) by
    rw [hR_det]; ring, hA_det, mul_one, hRD]

end JacobiMinor

/-! ### 3. Godsil Removal Cospectrality and Characterizations -/

section RemovalCospectrality

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype V₃] [DecidableEq V₃]

/-- Two vertex subsets `S ⊆ V₁` and `T ⊆ V₂` are **removal cospectral along `f : S ≃ T`** if for
every corresponding pair of finite subsets `X ⊆ S` and `Y = f(X) ⊆ T`, the deleted graphs
`G₁ \ X` and `G₂ \ Y` are cospectral. -/
def AreRemovalCospectralWith (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Set V₁) (T : Set V₂) (f : S ≃ T) : Prop :=
  ∀ (X : Finset V₁) (Y : Finset V₂),
    (X : Set V₁) ⊆ S → (Y : Set V₂) ⊆ T → (∀ a : S, a.val ∈ X ↔ (f a).val ∈ Y) →
      (G₁.induce (X : Set V₁)ᶜ).AreCospectral (G₂.induce (Y : Set V₂)ᶜ)

/-- Definitional expansion of `SimpleGraph.AreRemovalCospectralWith`. -/
theorem areRemovalCospectralWith_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Set V₁) (T : Set V₂) (f : S ≃ T) :
    G₁.AreRemovalCospectralWith G₂ S T f =
      ∀ (X : Finset V₁) (Y : Finset V₂),
        (X : Set V₁) ⊆ S → (Y : Set V₂) ⊆ T → (∀ a : S, a.val ∈ X ↔ (f a).val ∈ Y) →
          (G₁.induce (X : Set V₁)ᶜ).AreCospectral (G₂.induce (Y : Set V₂)ᶜ) := rfl

/-- Characterization of `SimpleGraph.AreRemovalCospectralWith`. -/
@[simp, grind =]
theorem areRemovalCospectralWith_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Set V₁) (T : Set V₂) (f : S ≃ T) :
    G₁.AreRemovalCospectralWith G₂ S T f ↔
      ∀ (X : Finset V₁) (Y : Finset V₂),
        (X : Set V₁) ⊆ S → (Y : Set V₂) ⊆ T → (∀ a : S, a.val ∈ X ↔ (f a).val ∈ Y) →
          (G₁.induce (X : Set V₁)ᶜ).AreCospectral (G₂.induce (Y : Set V₂)ᶜ) := Iff.rfl

/-- Two vertex subsets `S ⊆ V₁` and `T ⊆ V₂` are **removal cospectral** if there exists a bijection
`f : S ≃ T` witnessing `G₁.AreRemovalCospectralWith G₂ S T f`. -/
def AreRemovalCospectral (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Set V₁) (T : Set V₂) : Prop :=
  ∃ f : S ≃ T, G₁.AreRemovalCospectralWith G₂ S T f

/-- Definitional expansion of `SimpleGraph.AreRemovalCospectral`. -/
theorem areRemovalCospectral_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Set V₁) (T : Set V₂) :
    G₁.AreRemovalCospectral G₂ S T = ∃ f : S ≃ T, G₁.AreRemovalCospectralWith G₂ S T f := rfl

/-- Reflexivity of `SimpleGraph.AreRemovalCospectralWith` along `Equiv.refl`. -/
theorem AreRemovalCospectralWith.refl (G : SimpleGraph V₁) [DecidableRel G.Adj] (S : Set V₁) :
    G.AreRemovalCospectralWith G S S (Equiv.refl S) := fun X Y hX hY hXY ↦ by
  classical
  have heq : X = Y := Finset.ext fun v ↦
    if hv : v ∈ S then hXY ⟨v, hv⟩ else ⟨fun h ↦ absurd (hX h) hv, fun h ↦ absurd (hY h) hv⟩
  subst heq; exact AreCospectral.refl _

/-- Symmetry of `SimpleGraph.AreRemovalCospectralWith` along `f.symm`. -/
theorem AreRemovalCospectralWith.symm {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {S : Set V₁} {T : Set V₂} {f : S ≃ T}
    (h : G₁.AreRemovalCospectralWith G₂ S T f) :
    G₂.AreRemovalCospectralWith G₁ T S f.symm := fun Y X hY hX hYX ↦
  (h X Y hX hY fun a ↦ by simpa using (hYX (f a)).symm).symm

/-- Transitivity of `SimpleGraph.AreRemovalCospectralWith` along `f₁.trans f₂`. -/
theorem AreRemovalCospectralWith.trans {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    {S : Set V₁} {T : Set V₂} {U : Set V₃} {f₁ : S ≃ T} {f₂ : T ≃ U}
    (h₁₂ : G₁.AreRemovalCospectralWith G₂ S T f₁)
    (h₂₃ : G₂.AreRemovalCospectralWith G₃ T U f₂) :
    G₁.AreRemovalCospectralWith G₃ S U (f₁.trans f₂) := by
  classical
  intro X Z hX hZ hXZ
  let Y : Finset V₂ := Finset.univ.image fun a : {a : ↥S // a.val ∈ X} ↦ (f₁ a.val).val
  have hYsub : (Y : Set V₂) ⊆ T := fun y hy ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy); exact (f₁ a.val).property
  have hXY : ∀ a : S, a.val ∈ X ↔ (f₁ a).val ∈ Y := fun a ↦
    ⟨fun ha ↦ Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩, fun hy ↦ by
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
      exact (f₁.injective (Subtype.ext hb)) ▸ b.property⟩
  exact (h₁₂ X Y hX hYsub hXY).trans (h₂₃ Y Z hYsub hZ fun b ↦ by
    obtain ⟨a, rfl⟩ := f₁.surjective b; exact (hXY a).symm.trans (hXZ a))

private noncomputable def induceComplEmptyIso (G : SimpleGraph V₁) :
    G.induce ((∅ : Finset V₁) : Set V₁)ᶜ ≃g G where
  toFun a := a.val; invFun a := ⟨a, by simp⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Taking `X = ∅` and `Y = ∅` shows that removal-cospectral graphs are cospectral. -/
theorem AreRemovalCospectralWith.areCospectral {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {S : Set V₁} {T : Set V₂} {f : S ≃ T}
    (h : G₁.AreRemovalCospectralWith G₂ S T f) : G₁.AreCospectral G₂ :=
  ((induceComplEmptyIso G₁).symm.areCospectral.trans (h ∅ ∅ (by simp) (by simp) (by simp))).trans
    (induceComplEmptyIso G₂).areCospectral

private lemma eq_of_sq_eq_of_nonneg_coeff {p q : ℝ⟦X⟧} (hp : ∀ k, 0 ≤ PowerSeries.coeff k p)
    (hq : ∀ k, 0 ≤ PowerSeries.coeff k q) (hsq : p ^ 2 = q ^ 2) : p = q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
  · rfl
  · ext k; have hk := congrArg (PowerSeries.coeff k) hneg; rw [map_neg] at hk; linarith [hp k, hq k]

private def equivOfMemBij {S : Set V₁} {T : Set V₂} (f : S ≃ T) {X : Finset V₁} {Y : Finset V₂}
    (hX : (X : Set V₁) ⊆ S) (hY : (Y : Set V₂) ⊆ T) (hXY : ∀ a : S, a.val ∈ X ↔ (f a).val ∈ Y) :
    ↥(X : Set V₁) ≃ ↥(Y : Set V₂) where
  toFun x := ⟨(f ⟨x.val, hX x.property⟩).val, (hXY ⟨x.val, hX x.property⟩).mp x.property⟩
  invFun y := ⟨(f.symm ⟨y.val, hY y.property⟩).val, (hXY (f.symm ⟨y.val, hY y.property⟩)).mpr
      (by simp)⟩
  left_inv _ := Subtype.ext (by simp); right_inv _ := Subtype.ext (by simp)

private lemma card_compl_finset_eq_of_bij {S : Set V₁} {T : Set V₂} (f : S ≃ T)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (X : Finset V₁) (Y : Finset V₂)
    (hX : (X : Set V₁) ⊆ S) (hY : (Y : Set V₂) ⊆ T) (hXY : ∀ a : S, a.val ∈ X ↔ (f a).val ∈ Y) :
    Fintype.card ↥(X : Set V₁)ᶜ = Fintype.card ↥(Y : Set V₂)ᶜ := by
  have hXYcard : Fintype.card ↥(X : Set V₁) = Fintype.card ↥(Y : Set V₂) :=
    Fintype.card_congr (equivOfMemBij f hX hY hXY)
  rw [Fintype.card_compl_set, Fintype.card_compl_set]; omega

private lemma det_singleton_walkGenMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    (G.walkGenMatrix.submatrix (Subtype.val : ↥(({a} : Finset V) : Set V) → V) Subtype.val).det =
      G.walkGenMatrix a a := by
  classical
  let e : Fin 1 ≃ ↥(({a} : Finset V) : Set V) :=
    { toFun := fun _ ↦ ⟨a, by simp⟩
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (Finset.mem_singleton.mp (Finset.mem_coe.mp hz)).symm }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_one]; rfl

private lemma det_pair_walkGenMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : V} (hne : a ≠ b) :
    (G.walkGenMatrix.submatrix (Subtype.val : ↥(({a, b} : Finset V) : Set V) → V)
        Subtype.val).det =
      G.walkGenMatrix a a * G.walkGenMatrix b b - (G.walkGenMatrix a b) ^ 2 := by
  classical
  let e : Fin 2 ≃ ↥(({a, b} : Finset V) : Set V) :=
    { toFun := fun | 0 => ⟨a, by simp⟩ | 1 => ⟨b, by simp⟩
      invFun := fun ⟨z, _⟩ ↦ if z = a then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
      right_inv := fun ⟨z, hz⟩ ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        dsimp only; split_ifs with hza
        · exact Subtype.ext hza.symm
        · exact Subtype.ext (hz.resolve_left hza).symm }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  have hsymm : G.walkGenMatrix b a = G.walkGenMatrix a b :=
    congrFun (congrFun G.walkGenMatrix_transpose a) b
  simp [e, hsymm, sq]

private lemma walkGenMatrix_eq_of_card_le_two {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {S : Set V₁} {T : Set V₂} {f : S ≃ T}
    (h2 : ∀ (X : Finset V₁) (Y : Finset V₂),
      X.card ≤ 2 → (X : Set V₁) ⊆ S → (Y : Set V₂) ⊆ T →
      (∀ a : S, a.val ∈ X ↔ (f a).val ∈ Y) →
        (G₁.induce (X : Set V₁)ᶜ).AreCospectral (G₂.induce (Y : Set V₂)ᶜ)) :
    G₁.AreCospectral G₂ ∧
      ∀ a b : S, G₁.walkGenMatrix a.val b.val = G₂.walkGenMatrix (f a).val (f b).val := by
  have hcos : G₁.AreCospectral G₂ :=
    ((induceComplEmptyIso G₁).symm.areCospectral.trans
      (h2 ∅ ∅ (by simp) (by simp) (by simp) (by simp))).trans
      (induceComplEmptyIso G₂).areCospectral
  refine ⟨hcos, fun a b ↦ ?_⟩
  have hdet : G₁.walkResolventMatrix.det = G₂.walkResolventMatrix.det :=
    hcos.det_walkResolventMatrix_eq
  have hunit : G₁.walkResolventMatrix.det ≠ 0 := G₁.isUnit_det_walkResolventMatrix.ne_zero
  have hdiag : ∀ c : S, G₁.walkGenMatrix c.val c.val = G₂.walkGenMatrix (f c).val (f c).val :=
      fun c ↦ by
    have hc := h2 {c.val} {(f c).val} (by simp) (by simp [c.property])
        (by simp [(f c).property]) fun _ ↦ by
      simp [Subtype.val_inj]
    have h1 := det_walkResolventMatrix_mul_det_submatrix_walkGenMatrix G₁
      (({c.val} : Finset V₁) : Set V₁)
    have h2' := det_walkResolventMatrix_mul_det_submatrix_walkGenMatrix G₂
      (({(f c).val} : Finset V₂) : Set V₂)
    rw [det_singleton_walkGenMatrix] at h1; rw [det_singleton_walkGenMatrix] at h2'
    exact mul_left_cancel₀ hunit (by rw [h1, hc.det_walkResolventMatrix_eq, ← h2', hdet])
  by_cases hab : a = b
  · subst hab; exact hdiag a
  · have hne : a.val ≠ b.val := fun hval ↦ hab (Subtype.ext hval)
    have hfne : (f a).val ≠ (f b).val := fun hval ↦ hab (f.injective (Subtype.ext hval))
    have hpair := h2 {a.val, b.val} {(f a).val, (f b).val} Finset.card_le_two
      (by simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff]; exact ⟨a.property, b.property⟩)
      (by simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff]; exact ⟨(f a).property, (f b).property⟩)
      fun _ ↦ by simp [Subtype.val_inj, f.apply_eq_iff_eq]
    have h1 := det_walkResolventMatrix_mul_det_submatrix_walkGenMatrix G₁
      (({a.val, b.val} : Finset V₁) : Set V₁)
    have h2' := det_walkResolventMatrix_mul_det_submatrix_walkGenMatrix G₂
      (({(f a).val, (f b).val} : Finset V₂) : Set V₂)
    rw [det_pair_walkGenMatrix G₁ hne] at h1; rw [det_pair_walkGenMatrix G₂ hfne] at h2'
    have hsub : G₁.walkGenMatrix a.val a.val * G₁.walkGenMatrix b.val b.val -
        (G₁.walkGenMatrix a.val b.val) ^ 2 = G₂.walkGenMatrix (f a).val (f a).val *
        G₂.walkGenMatrix (f b).val (f b).val - (G₂.walkGenMatrix (f a).val (f b).val) ^ 2 :=
      mul_left_cancel₀ hunit (by rw [h1, hpair.det_walkResolventMatrix_eq, ← h2', hdet])
    rw [hdiag a, hdiag b] at hsub
    exact eq_of_sq_eq_of_nonneg_coeff
      (fun k ↦ coeff_walkGenMatrix_apply G₁ k a.val b.val ▸ adjMatrix_pow_nonneg G₁ k a.val b.val)
      (fun k ↦
        coeff_walkGenMatrix_apply G₂ k (f a).val (f b).val ▸ adjMatrix_pow_nonneg G₂ k (f a).val
            (f b).val)
      (by linear_combination -hsub)

/-- **Godsil's walk-matrix characterization**: `S` and `T` are removal cospectral along `f` if and
only if `G₁` and `G₂` are cospectral and the `S × S` and `T × T` principal submatrices of their walk
generating matrices coincide under `f`. -/
theorem areRemovalCospectralWith_iff_areCospectral_and_walkGenMatrix_eq (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Set V₁) (T : Set V₂)
    (f : S ≃ T) :
    G₁.AreRemovalCospectralWith G₂ S T f ↔
      G₁.AreCospectral G₂ ∧
        ∀ a b : S, G₁.walkGenMatrix a.val b.val = G₂.walkGenMatrix (f a).val (f b).val := by
  classical
  refine ⟨fun h ↦ walkGenMatrix_eq_of_card_le_two fun X Y _ hX hY hXY ↦ h X Y hX hY hXY, ?_⟩
  rintro ⟨hcos, hW⟩ X Y hX hY hXY
  rw [← det_walkResolventMatrix_eq_iff]
  refine ⟨card_compl_finset_eq_of_bij f hcos.card_eq X Y hX hY hXY, ?_⟩
  have h1 := det_walkResolventMatrix_mul_det_submatrix_walkGenMatrix G₁ (X : Set V₁)
  have h2 := det_walkResolventMatrix_mul_det_submatrix_walkGenMatrix G₂ (Y : Set V₂)
  let eXY := equivOfMemBij f hX hY hXY
  have hsub : G₁.walkGenMatrix.submatrix (Subtype.val : ↥(X : Set V₁) → V₁)
      (Subtype.val : ↥(X : Set V₁) → V₁) = (G₂.walkGenMatrix.submatrix
      (Subtype.val : ↥(Y : Set V₂) → V₂) (Subtype.val : ↥(Y : Set V₂) → V₂)).submatrix
      eXY eXY :=
    Matrix.ext fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ hW ⟨x₁, hX hx₁⟩ ⟨x₂, hX hx₂⟩
  rw [← h1, ← h2, hcos.det_walkResolventMatrix_eq, hsub, Matrix.det_submatrix_equiv_self]

/-- Walk-power matrix characterization of `SimpleGraph.AreRemovalCospectralWith`: equivalence
with cospectrality and equality of all `(k : ℕ)` matrix power entries `((A(G₁))^k)_{a, b}`. -/
theorem areRemovalCospectralWith_iff_areCospectral_and_adjMatrix_pow_eq (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Set V₁) (T : Set V₂)
    (f : S ≃ T) :
    G₁.AreRemovalCospectralWith G₂ S T f ↔
      G₁.AreCospectral G₂ ∧
        ∀ (k : ℕ) (a b : S), ((G₁.adjMatrix ℝ) ^ k) a.val b.val =
          ((G₂.adjMatrix ℝ) ^ k) (f a).val (f b).val := by
  rw [areRemovalCospectralWith_iff_areCospectral_and_walkGenMatrix_eq]
  refine and_congr Iff.rfl ⟨fun hW k a b ↦ ?_, fun hpow a b ↦ ?_⟩
  · simpa [coeff_walkGenMatrix_apply] using congrArg (PowerSeries.coeff k) (hW a b)
  · ext k; simp [coeff_walkGenMatrix_apply, hpow k a b]

/-- **Godsil's cardinality-at-most-two theorem**: `S` and `T` are removal cospectral along `f` if
and only if `G₁ \ X` and `G₂ \ f(X)` are cospectral for all subsets `X ⊆ S` with `X.card ≤ 2`. -/
theorem areRemovalCospectralWith_iff_card_le_two (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Set V₁) (T : Set V₂) (f : S ≃ T) :
    G₁.AreRemovalCospectralWith G₂ S T f ↔
      ∀ (X : Finset V₁) (Y : Finset V₂),
        X.card ≤ 2 → (X : Set V₁) ⊆ S → (Y : Set V₂) ⊆ T →
        (∀ a : S, a.val ∈ X ↔ (f a).val ∈ Y) →
          (G₁.induce (X : Set V₁)ᶜ).AreCospectral (G₂.induce (Y : Set V₂)ᶜ) :=
  ⟨fun h X Y _ hX hY hXY ↦ h X Y hX hY hXY, fun h2 ↦
    (areRemovalCospectralWith_iff_areCospectral_and_walkGenMatrix_eq G₁ G₂ S T f).mpr
      (walkGenMatrix_eq_of_card_le_two h2)⟩

/-- Removal cospectrality preserves induced adjacency on `S` and `T` via `f`. -/
theorem AreRemovalCospectralWith.adj_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {S : Set V₁} {T : Set V₂} {f : S ≃ T}
    (h : G₁.AreRemovalCospectralWith G₂ S T f) (a b : S) :
    G₁.Adj a.val b.val ↔ G₂.Adj (f a).val (f b).val := by
  have h1 := ((areRemovalCospectralWith_iff_areCospectral_and_adjMatrix_pow_eq
    G₁ G₂ S T f).mp h).2 1 a b
  simp only [pow_one, adjMatrix_apply] at h1
  split_ifs at h1 with hG₁ hG₂ hG₂ <;> simp_all

/-- Restricting a removal-cospectral correspondence to a subset `S' ⊆ S` preserves
`AreRemovalCospectralWith`. -/
theorem AreRemovalCospectralWith.subset {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {S : Set V₁} {T : Set V₂} {f : S ≃ T}
    (h : G₁.AreRemovalCospectralWith G₂ S T f) {S' : Set V₁} (hS' : S' ⊆ S) :
    G₁.AreRemovalCospectralWith G₂ S' (Subtype.val '' (f '' (Subtype.val ⁻¹' S')))
      { toFun := fun ⟨x, hx⟩ ↦ ⟨(f ⟨x, hS' hx⟩).val,
          ⟨f ⟨x, hS' hx⟩, ⟨⟨x, hS' hx⟩, hx, rfl⟩, rfl⟩⟩
        invFun := fun ⟨y, hy⟩ ↦
          ⟨(f.symm ⟨y, by rcases hy with ⟨w, _, rfl⟩; exact w.property⟩).val, by
            rcases hy with ⟨w, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) } := by
  intro X Y hX hY hXY
  refine h X Y (hX.trans hS') (fun y hy ↦ by rcases hY hy with ⟨x', _, rfl⟩; exact x'.property)
    fun a ↦ by
      by_cases ha : a.val ∈ S'
      · exact hXY ⟨a.val, ha⟩
      · refine ⟨fun hx ↦ absurd (hX hx) ha, fun hy ↦ ?_⟩
        rcases hY hy with ⟨x', ⟨x, hx, rfl⟩, hyx⟩
        have hxa : x = a := Subtype.ext (congrArg Subtype.val (f.injective (Subtype.ext hyx)))
        exact absurd (hxa ▸ hx) ha

private def induceComplUnionIso (G : SimpleGraph V₁) (X : Finset V₁)
    (X' : Finset ↥(X : Set V₁)ᶜ) :
    (G.induce (X : Set V₁)ᶜ).induce (X' : Set ↥(X : Set V₁)ᶜ)ᶜ ≃g
      G.induce ((X ∪ X'.image Subtype.val : Finset V₁) : Set V₁)ᶜ where
  toFun a := ⟨a.val.val, fun hx ↦ by
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hx
    rcases hx with hx | ⟨⟨y, hynX⟩, hy', hyx⟩
    · exact a.val.property hx
    · exact a.property ((Subtype.ext hyx : (⟨y, hynX⟩ : ↥(X : Set V₁)ᶜ) = a.val) ▸ hy')⟩
  invFun a := ⟨⟨a.val, fun hxX ↦ a.property (Finset.mem_coe.mpr (Finset.mem_union_left _ hxX))⟩,
    fun hxX' ↦ a.property (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_, hxX', rfl⟩)))⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Deleting a pair of corresponding finite subsets `X ⊆ S` and `Y = f(X) ⊆ T` leaves the remaining
portions of `S` and `T` removal cospectral in `G₁ \ X` and `G₂ \ Y`. -/
theorem AreRemovalCospectralWith.induce_compl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {S : Set V₁} {T : Set V₂} {f : S ≃ T}
    (h : G₁.AreRemovalCospectralWith G₂ S T f) (X : Finset V₁) (Y : Finset V₂)
    (hX : (X : Set V₁) ⊆ S) (hY : (Y : Set V₂) ⊆ T) (hXY : ∀ a : S, a.val ∈ X ↔ (f a).val ∈ Y) :
    (G₁.induce (X : Set V₁)ᶜ).AreRemovalCospectralWith (G₂.induce (Y : Set V₂)ᶜ)
      (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T)
      { toFun := fun ⟨⟨x, hxnX⟩, hxS⟩ ↦
          ⟨⟨(f ⟨x, hxS⟩).val, fun hmem ↦ hxnX ((hXY ⟨x, hxS⟩).mpr hmem)⟩, (f ⟨x, hxS⟩).property⟩
        invFun := fun ⟨⟨y, hynY⟩, hyT⟩ ↦
          ⟨⟨(f.symm ⟨y, hyT⟩).val, fun hmem ↦ hynY (by
            simpa using (hXY (f.symm ⟨y, hyT⟩)).mp hmem)⟩, (f.symm ⟨y, hyT⟩).property⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by simp))
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by simp)) } := by
  classical
  intro X' Y' hX' hY' hXY'
  let Xtot : Finset V₁ := X ∪ X'.image Subtype.val
  let Ytot : Finset V₂ := Y ∪ Y'.image Subtype.val
  have hXt : (Xtot : Set V₁) ⊆ S := fun v hv ↦ by
    simp only [Xtot, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hv
    rcases hv with hv | ⟨_, hx', rfl⟩ <;> [exact hX hv; exact hX' hx']
  have hYt : (Ytot : Set V₂) ⊆ T := fun w hw ↦ by
    simp only [Ytot, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hw
    rcases hw with hw | ⟨_, hy', rfl⟩ <;> [exact hY hw; exact hY' hy']
  have hXYt : ∀ a : S, a.val ∈ Xtot ↔ (f a).val ∈ Ytot := fun a ↦ by
    simp only [Xtot, Ytot, Finset.mem_union, Finset.mem_image]; constructor
    · rintro (haX | ⟨⟨x, hxnX⟩, hx', rfl⟩)
      · exact Or.inl ((hXY a).mp haX)
      · exact Or.inr ⟨⟨(f a).val, fun hmem ↦ hxnX ((hXY a).mpr hmem)⟩,
          (hXY' ⟨⟨a.val, hxnX⟩, a.property⟩).mp hx', rfl⟩
    · rintro (haY | ⟨⟨y, hynY⟩, hy', hfa⟩)
      · exact Or.inl ((hXY a).mpr haY)
      · have hfa' : y = (f a).val := hfa
        have hanX : a.val ∉ X := fun hx ↦ hynY (hfa'.symm ▸ (hXY a).mp hx)
        have hmem : (⟨(f a).val, fun hmem ↦ hanX ((hXY a).mpr hmem)⟩ : ↥(Y : Set V₂)ᶜ) ∈ Y' :=
          (Subtype.ext hfa' : (⟨y, hynY⟩ : ↥(Y : Set V₂)ᶜ) =
            ⟨(f a).val, fun hmem ↦ hanX ((hXY a).mpr hmem)⟩) ▸ hy'
        exact Or.inr ⟨⟨a.val, hanX⟩, (hXY' ⟨⟨a.val, hanX⟩, a.property⟩).mpr hmem, rfl⟩
  exact ((induceComplUnionIso G₁ X X').areCospectral.trans (h Xtot Ytot hXt hYt hXYt)).trans
    (induceComplUnionIso G₂ Y Y').symm.areCospectral

/-- **Orthogonal intertwiner criterion** for removal cospectrality: if an orthogonal matrix
`Q : Matrix V₂ V₁ ℝ` intertwines `A(G₁)` and `A(G₂)` and maps every column `e_a` (`a ∈ S`) to the
standard basis vector `e_{f a}`, then `G₁` and `G₂` are removal cospectral on `S` and `T` along
`f`. -/
theorem areRemovalCospectralWith_of_orthogonal_intertwiner {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {S : Set V₁} {T : Set V₂}
    {f : S ≃ T} (Q : Matrix V₂ V₁ ℝ) (hQTQ : Qᵀ * Q = 1) (hQQT : Q * Qᵀ = 1)
    (hinter : Q * G₁.adjMatrix ℝ = G₂.adjMatrix ℝ * Q)
    (hcol : ∀ a : S, ∀ w : V₂, Q w a.val = if w = (f a).val then 1 else 0) :
    G₁.AreRemovalCospectralWith G₂ S T f := by
  rw [areRemovalCospectralWith_iff_areCospectral_and_adjMatrix_pow_eq]
  have hcos : G₁.AreCospectral G₂ := by
    have hcard : Fintype.card V₁ = Fintype.card V₂ := by
      have h1 := congrArg Matrix.trace hQTQ; have h2 := congrArg Matrix.trace hQQT
      rw [Matrix.trace_mul_comm] at h1; simp only [Matrix.trace_one] at h1 h2
      exact Nat.cast_injective (h1.symm.trans h2)
    let e : V₁ ≃ V₂ := Fintype.equivOfCardEq hcard
    rw [areCospectral_def]
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ ↦ ?_)
    change (G₁.adjMatrix ℝ).charpoly.eval t = (G₂.adjMatrix ℝ).charpoly.eval t
    rw [eval_sub_adjMatrix_det, eval_sub_adjMatrix_det]
    have h1 : t • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ =
        Q * (t • (1 : Matrix V₁ V₁ ℝ) - G₁.adjMatrix ℝ) * Qᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hQQT, hinter, Matrix.mul_assoc, hQQT, Matrix.mul_one]
    have hd : (t • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ).det =
        (Q.reindex (Equiv.refl V₂) e * ((t • (1 : Matrix V₁ V₁ ℝ) - G₁.adjMatrix ℝ).reindex e e) *
          (Qᵀ).reindex e (Equiv.refl V₂)).det := by
      rw [h1]; congr 1; ext w₁ w₂
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl]
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Equiv.sum_comp e]; simp
    have hQdet : (Q.reindex (Equiv.refl V₂) e).det * ((Qᵀ).reindex e (Equiv.refl V₂)).det = 1 := by
      rw [← Matrix.det_mul, show Q.reindex (Equiv.refl V₂) e * (Qᵀ).reindex e (Equiv.refl V₂) =
        (1 : Matrix V₂ V₂ ℝ) from Matrix.ext fun w₁ w₂ ↦ by
          simp only [Matrix.mul_apply, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl,
            Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
          rw [Fintype.sum_equiv e.symm (fun j ↦ Q w₁ (e.symm j) * Q w₂ (e.symm j))
            (fun j ↦ Q w₁ j * Q w₂ j) (fun _ ↦ rfl)]
          simpa [Matrix.mul_apply] using congrFun (congrFun hQQT w₁) w₂, Matrix.det_one]
    rw [hd, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hQdet, one_mul, Matrix.det_reindex_self]
  refine ⟨hcos, fun k a b ↦ ?_⟩
  have hpow : ∀ n : ℕ, Q * (G₁.adjMatrix ℝ) ^ n = (G₂.adjMatrix ℝ) ^ n * Q := fun n ↦ by
    induction n with
    | zero => simp
    | succ _ ih =>
      rw [pow_succ', pow_succ', ← Matrix.mul_assoc, hinter, Matrix.mul_assoc, ih]
      rw [← Matrix.mul_assoc]
  have hrow : ∀ c : S, ∀ x : V₁, Q (f c).val x = if x = c.val then 1 else 0 := fun c x ↦ by
    by_cases hx : x = c.val
    · subst hx; simpa using hcol c (f c).val
    · have hsum : ∑ y : V₁, (Q (f c).val y) ^ 2 = 1 := by
        simpa [Matrix.mul_apply, sq] using congrFun (congrFun hQQT (f c).val) (f c).val
      have hc1 : Q (f c).val c.val = 1 := by simpa using hcol c (f c).val
      have hsub : ∑ y ∈ Finset.univ.erase c.val, (Q (f c).val y) ^ 2 = 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun y ↦ (Q (f c).val y) ^ 2)
            (Finset.mem_univ c.val),
          hc1, one_pow] at hsum; linarith
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsub x
        (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
      simp [hx, sq_eq_zero_iff.mp hzero]
  have hmat := congrFun (congrFun (hpow k) (f a).val) b.val
  rw [Matrix.mul_apply, Matrix.mul_apply] at hmat; simpa [hrow a, hcol b] using hmat

end RemovalCospectrality

/-! ### 4. Closed-Neighborhood Extension and Interior Modification -/

section Extensions

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

private lemma walkGenMatrix_apply_eq_one_add (G : SimpleGraph V₁) [DecidableRel G.Adj]
    (u y : V₁) :
    G.walkGenMatrix u y = (if u = y then 1 else 0) +
      PowerSeries.X * ∑ w ∈ G.neighborFinset u, G.walkGenMatrix w y := by
  have h := congrFun (congrFun G.walkResolventMatrix_mul_walkGenMatrix u) y
  rw [walkResolventMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sub_eq_iff_eq_add] at h
  rw [h, Matrix.one_apply]; congr 2
  have hsum : ∑ w : V₁, ((G.adjMatrix ℝ).map PowerSeries.C) u w * G.walkGenMatrix w y =
      ∑ w ∈ G.neighborFinset u, G.walkGenMatrix w y := by
    simp_rw [Matrix.map_apply, adjMatrix_apply, apply_ite PowerSeries.C, map_one, map_zero,
      ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun w ↦ by simp) fun _ _ ↦ rfl
  simpa [eq_comm, add_comm] using hsum

/-- **Closed-neighborhood extension**: if `u` and `v` have removal-cospectral neighborhoods
`G₁.neighborSet u` and `G₂.neighborSet v` along `g`, then extending `g` by `u ↦ v` gives removal
cospectrality of the closed neighborhoods `insert u (G₁.neighborSet u)` and
`insert v (G₂.neighborSet v)`. -/
theorem areRemovalCospectralWith_insert_neighborSet {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {u : V₁} {v : V₂}
    (g : G₁.neighborSet u ≃ G₂.neighborSet v)
    (h : G₁.AreRemovalCospectralWith G₂ (G₁.neighborSet u) (G₂.neighborSet v) g) :
    G₁.AreRemovalCospectralWith G₂ (insert u (G₁.neighborSet u)) (insert v (G₂.neighborSet v))
      { toFun := fun ⟨x, hx⟩ ↦
          if hxu : x = u then ⟨v, Set.mem_insert _ _⟩
          else ⟨(g ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩).val,
            Set.mem_insert_of_mem _ (g ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩).property⟩
        invFun := fun ⟨y, hy⟩ ↦
          if hyv : y = v then ⟨u, Set.mem_insert _ _⟩
          else ⟨(g.symm ⟨y, (Set.mem_insert_iff.mp hy).resolve_left hyv⟩).val,
            Set.mem_insert_of_mem _ (g.symm ⟨y,
                (Set.mem_insert_iff.mp hy).resolve_left hyv⟩).property⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          by_cases hxu : x = u
          · simp [hxu]
          · have hgv : (g ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩).val ≠ v := fun heq ↦
              (G₂.ne_of_adj ((G₂.mem_neighborSet _ _).mp
                (g ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩).property)).symm heq
            simp [hxu, hgv]
        right_inv := fun ⟨y, hy⟩ ↦ by
          by_cases hyv : y = v
          · simp [hyv]
          · have hgu : (g.symm ⟨y, (Set.mem_insert_iff.mp hy).resolve_left hyv⟩).val ≠ u :=
              fun heq ↦
              (G₁.ne_of_adj ((G₁.mem_neighborSet _ _).mp
                (g.symm ⟨y, (Set.mem_insert_iff.mp hy).resolve_left hyv⟩).property)).symm heq
            simp [hyv, hgu] } := by
  rw [areRemovalCospectralWith_iff_areCospectral_and_walkGenMatrix_eq] at h ⊢
  obtain ⟨hcos, hW⟩ := h; refine ⟨hcos, fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  let toN₁ : ∀ {w}, w ∈ G₁.neighborFinset u → G₁.neighborSet u :=
    fun hw ↦ ⟨_, (G₁.mem_neighborSet _ _).mpr ((G₁.mem_neighborFinset u _).mp hw)⟩
  let toN₂ : ∀ {w}, w ∈ G₂.neighborFinset v → G₂.neighborSet v :=
    fun hw ↦ ⟨_, (G₂.mem_neighborSet _ _).mpr ((G₂.mem_neighborFinset v _).mp hw)⟩
  have hsum_N : ∀ (f₁ : V₁ → ℝ⟦X⟧) (f₂ : V₂ → ℝ⟦X⟧),
      (∀ w : G₁.neighborSet u, f₁ w.val = f₂ (g w).val) →
      ∑ w ∈ G₁.neighborFinset u, f₁ w = ∑ w ∈ G₂.neighborFinset v, f₂ w := fun f₁ f₂ hfg ↦
    Finset.sum_bij (fun _ hw ↦ (g (toN₁ hw)).val)
      (fun _ hw ↦ (G₂.mem_neighborFinset v _).mpr ((G₂.mem_neighborSet _ _).mp (g
          (toN₁ hw)).property))
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (g.injective (Subtype.ext heq)))
      (fun _ hw ↦ ⟨(g.symm (toN₂ hw)).val,
        (G₁.mem_neighborFinset u _).mpr ((G₁.mem_neighborSet _ _).mp (g.symm (toN₂ hw)).property),
        by simp [toN₁, toN₂]⟩) (fun _ hw ↦ hfg (toN₁ hw))
  have hrow_N : ∀ b' : G₁.neighborSet u, G₁.walkGenMatrix u b'.val =
      G₂.walkGenMatrix v (g b').val :=
    fun b' ↦ by
      have hb1 : u ≠ b'.val := G₁.ne_of_adj ((G₁.mem_neighborSet _ _).mp b'.property)
      have hb2 : v ≠ (g b').val := G₂.ne_of_adj ((G₂.mem_neighborSet _ _).mp (g b').property)
      rw [walkGenMatrix_apply_eq_one_add G₁ u b'.val, walkGenMatrix_apply_eq_one_add G₂ v
          (g b').val]
      simp only [hb1, hb2, ↓reduceIte, zero_add]; congr 2
      exact hsum_N (fun w ↦ G₁.walkGenMatrix w b'.val) (fun w ↦ G₂.walkGenMatrix w (g b').val)
        (fun w ↦ hW w b')
  have hcol_N : ∀ a' : G₁.neighborSet u, G₁.walkGenMatrix a'.val u =
      G₂.walkGenMatrix (g a').val v :=
    fun a' ↦ by
      rw [← Matrix.transpose_apply (M := G₁.walkGenMatrix) u a'.val, walkGenMatrix_transpose,
        ← Matrix.transpose_apply (M := G₂.walkGenMatrix) v (g a').val, walkGenMatrix_transpose]
      exact hrow_N a'
  have huu : G₁.walkGenMatrix u u = G₂.walkGenMatrix v v := by
    rw [walkGenMatrix_apply_eq_one_add G₁ u u, walkGenMatrix_apply_eq_one_add G₂ v v]
    simp only [↓reduceIte, hsum_N (fun w ↦ G₁.walkGenMatrix w u) (fun w ↦ G₂.walkGenMatrix w v)
      hcol_N]
  by_cases hxu : x = u <;> by_cases hyv : y = u
  · simp only [Equiv.coe_fn_mk, hxu, hyv, ↓reduceDIte, huu]
  · simp only [Equiv.coe_fn_mk, hxu, hyv, ↓reduceDIte]
    exact hrow_N ⟨y, (Set.mem_insert_iff.mp hy).resolve_left hyv⟩
  · simp only [Equiv.coe_fn_mk, hxu, hyv, ↓reduceDIte]
    exact hcol_N ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩
  · simp only [Equiv.coe_fn_mk, hxu, hyv, ↓reduceDIte]
    exact hW ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩
      ⟨y, (Set.mem_insert_iff.mp hy).resolve_left hyv⟩

private noncomputable def projMat {V K : Type*} [DecidableEq V] (ι : K → V) : Matrix V K ℝ⟦X⟧ :=
  Matrix.of fun v k ↦ if v = ι k then 1 else 0

private lemma projMat_transpose_mul_projMat {V K : Type*} [Fintype V] [DecidableEq V]
    (N : Matrix V V ℝ⟦X⟧) (ι : K → V) :
    (projMat ι)ᵀ * N * projMat ι = N.submatrix ι ι := by
  apply Matrix.ext; intro a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, projMat, Matrix.of_apply,
    Matrix.submatrix_apply]
  have h1 : ∀ u : V, (∑ x : V, (if x = ι a then (1 : ℝ⟦X⟧) else 0) * N x u) = N (ι a) u :=
    fun u ↦ by
      rw [Finset.sum_eq_single (ι a) (fun x _ hx ↦ by simp [hx])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
  simp_rw [h1]
  rw [Finset.sum_eq_single (ι b) (fun x _ hx ↦ by simp [hx])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp

private lemma matrix_eq_projMat_mul_submatrix {V K : Type*} [DecidableEq V]
    [Fintype K] (M : Matrix V V ℝ⟦X⟧) (ι : K → V) (hι : Function.Injective ι)
    (hzero : ∀ u v : V, ¬ (u ∈ Set.range ι ∧ v ∈ Set.range ι) → M u v = 0) :
    M = projMat ι * M.submatrix ι ι * (projMat ι)ᵀ := by
  apply Matrix.ext; intro u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, projMat, Matrix.of_apply,
    Matrix.submatrix_apply]
  by_cases huv : u ∈ Set.range ι ∧ v ∈ Set.range ι
  · rcases huv with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩; symm
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hι.ne hb'.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [hι.ne ha'.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
  · rw [hzero u v huv]; symm
    refine Finset.sum_eq_zero fun b _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hua : u = ι a
    · have hv : v ≠ ι b := fun hvb ↦ huv ⟨⟨a, hua.symm⟩, ⟨b, hvb.symm⟩⟩; simp [hv]
    · simp [hua]

private lemma det_walkResolventMatrix_sub_delta {V : Type*} [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] (S : Set V) [Fintype ↥S]
    (hagree : ∀ u v : V, ¬ (u ∈ S ∧ v ∈ S) → (G.Adj u v ↔ G'.Adj u v)) :
    let ΔS : Matrix ↥S ↥S ℝ⟦X⟧ :=
      (((G'.adjMatrix ℝ) - (G.adjMatrix ℝ)).map PowerSeries.C).submatrix
        (Subtype.val : ↥S → V) (Subtype.val : ↥S → V)
    G'.walkResolventMatrix.det = G.walkResolventMatrix.det *
      (1 - (PowerSeries.X : ℝ⟦X⟧) •
        (G.walkGenMatrix.submatrix (Subtype.val : ↥S → V) Subtype.val * ΔS)).det := by
  classical
  intro ΔS
  let Δ : Matrix V V ℝ⟦X⟧ := ((G'.adjMatrix ℝ) - (G.adjMatrix ℝ)).map PowerSeries.C
  have hΔ0 : ∀ u v : V, ¬ (u ∈ Set.range (Subtype.val : ↥S → V) ∧
      v ∈ Set.range (Subtype.val : ↥S → V)) → Δ u v = 0 := fun u v huv ↦ by
    have hST : ¬ (u ∈ S ∧ v ∈ S) := fun ⟨hu, hv⟩ ↦ huv ⟨⟨⟨u, hu⟩, rfl⟩, ⟨⟨v, hv⟩, rfl⟩⟩
    simp [Δ, adjMatrix_apply, hagree u v hST]
  have hΔ : Δ = projMat (Subtype.val : ↥S → V) * ΔS * (projMat (Subtype.val : ↥S → V))ᵀ :=
    matrix_eq_projMat_mul_submatrix Δ Subtype.val Subtype.val_injective hΔ0
  have hres : G'.walkResolventMatrix = G.walkResolventMatrix - (PowerSeries.X : ℝ⟦X⟧) • Δ := by
    apply Matrix.ext; intro u v
    simp only [walkResolventMatrix_def, Δ, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, map_sub]; ring
  have hfac : G'.walkResolventMatrix.det * G.walkGenMatrix.det =
      (1 - (PowerSeries.X : ℝ⟦X⟧) •
        (G.walkGenMatrix.submatrix (Subtype.val : ↥S → V) Subtype.val * ΔS)).det := by
    rw [← Matrix.det_mul, hres, Matrix.sub_mul, G.walkResolventMatrix_mul_walkGenMatrix,
      Matrix.smul_mul, hΔ]
    have hcomm : (PowerSeries.X : ℝ⟦X⟧) • ((projMat (Subtype.val : ↥S → V) * ΔS *
        (projMat (Subtype.val : ↥S → V))ᵀ) * G.walkGenMatrix) =
        (projMat (Subtype.val : ↥S → V) * ΔS) *
          ((PowerSeries.X : ℝ⟦X⟧) • ((projMat (Subtype.val : ↥S → V))ᵀ * G.walkGenMatrix)) := by
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    rw [hcomm, Matrix.det_one_sub_mul_comm]
    have hsub : ((PowerSeries.X : ℝ⟦X⟧) •
        ((projMat (Subtype.val : ↥S → V))ᵀ * G.walkGenMatrix)) *
        (projMat (Subtype.val : ↥S → V) * ΔS) =
        (PowerSeries.X : ℝ⟦X⟧) •
          (G.walkGenMatrix.submatrix (Subtype.val : ↥S → V) Subtype.val * ΔS) := by
      rw [Matrix.smul_mul, ← Matrix.mul_assoc _ (projMat (Subtype.val : ↥S → V)) ΔS,
        projMat_transpose_mul_projMat]
    rw [hsub]
  have hinv : G.walkResolventMatrix.det * G.walkGenMatrix.det = 1 := by
    rw [← Matrix.det_mul, G.walkResolventMatrix_mul_walkGenMatrix, Matrix.det_one]
  calc
    G'.walkResolventMatrix.det
        = G'.walkResolventMatrix.det * (G.walkGenMatrix.det * G.walkResolventMatrix.det) := by
          rw [mul_comm G.walkGenMatrix.det, hinv, mul_one]
    _ = G.walkResolventMatrix.det * (G'.walkResolventMatrix.det * G.walkGenMatrix.det) := by ring
    _ = _ := by rw [hfac]

private lemma det_walkResolventMatrix_eq_of_agree_outside {G₁ G₁' : SimpleGraph V₁}
    {G₂ G₂' : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₁'.Adj]
    [DecidableRel G₂.Adj] [DecidableRel G₂'.Adj] {S : Set V₁} {T : Set V₂} {f : S ≃ T}
    (h : G₁.AreRemovalCospectralWith G₂ S T f)
    (hagree₁ : ∀ u v : V₁, ¬ (u ∈ S ∧ v ∈ S) → (G₁.Adj u v ↔ G₁'.Adj u v))
    (hagree₂ : ∀ u v : V₂, ¬ (u ∈ T ∧ v ∈ T) → (G₂.Adj u v ↔ G₂'.Adj u v))
    (hadj' : ∀ a b : S, G₁'.Adj a.val b.val ↔ G₂'.Adj (f a).val (f b).val) :
    G₁'.walkResolventMatrix.det = G₂'.walkResolventMatrix.det := by
  classical
  let Δ₁S := (((G₁'.adjMatrix ℝ) - (G₁.adjMatrix ℝ)).map PowerSeries.C).submatrix
    (Subtype.val : ↥S → V₁) (Subtype.val : ↥S → V₁)
  let Δ₂T := (((G₂'.adjMatrix ℝ) - (G₂.adjMatrix ℝ)).map PowerSeries.C).submatrix
    (Subtype.val : ↥T → V₂) (Subtype.val : ↥T → V₂)
  have heq₁ := det_walkResolventMatrix_sub_delta G₁ G₁' S hagree₁
  have heq₂ := det_walkResolventMatrix_sub_delta G₂ G₂' T hagree₂
  have hsubW : (G₂.walkGenMatrix.submatrix (Subtype.val : ↥T → V₂) Subtype.val).submatrix f f =
      G₁.walkGenMatrix.submatrix (Subtype.val : ↥S → V₁) Subtype.val :=
    Matrix.ext fun a b ↦ (((areRemovalCospectralWith_iff_areCospectral_and_walkGenMatrix_eq
      G₁ G₂ S T f).mp h).2 a b).symm
  have hsubΔ : Δ₂T.submatrix f f = Δ₁S :=
    Matrix.ext fun a b ↦ by simp [Δ₁S, Δ₂T, adjMatrix_apply, h.adj_iff a b, hadj' a b]
  have hmul : ((G₂.walkGenMatrix.submatrix (Subtype.val : ↥T → V₂) Subtype.val) * Δ₂T).submatrix
      f f = G₁.walkGenMatrix.submatrix (Subtype.val : ↥S → V₁) Subtype.val * Δ₁S := by
    rw [← Matrix.submatrix_mul_equiv _ _ f f f, hsubW, hsubΔ]
  have hreidx : (1 - (PowerSeries.X : ℝ⟦X⟧) •
      (G₂.walkGenMatrix.submatrix (Subtype.val : ↥T → V₂) Subtype.val * Δ₂T)).det =
      (1 - (PowerSeries.X : ℝ⟦X⟧) •
        (G₁.walkGenMatrix.submatrix (Subtype.val : ↥S → V₁) Subtype.val * Δ₁S)).det := by
    rw [← Matrix.det_submatrix_equiv_self f]
    congr 1; apply Matrix.ext; intro a b
    have hhmul := congrFun (congrFun hmul a) b
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, f.apply_eq_iff_eq,
      Matrix.smul_apply, smul_eq_mul] at hhmul ⊢
    rw [hhmul]
  rw [heq₁, heq₂, h.areCospectral.det_walkResolventMatrix_eq, hreidx]

/-- **Interior edge modification invariance**: modifying edges inside `S` on `G₁` and identically
via `f` inside `T` on `G₂` preserves `AreRemovalCospectralWith` (and hence cospectrality). -/
theorem areRemovalCospectralWith_of_agree_outside {G₁ G₁' : SimpleGraph V₁}
    {G₂ G₂' : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₁'.Adj]
    [DecidableRel G₂.Adj] [DecidableRel G₂'.Adj] {S : Set V₁} {T : Set V₂} {f : S ≃ T}
    (h : G₁.AreRemovalCospectralWith G₂ S T f)
    (hagree₁ : ∀ u v : V₁, ¬ (u ∈ S ∧ v ∈ S) → (G₁.Adj u v ↔ G₁'.Adj u v))
    (hagree₂ : ∀ u v : V₂, ¬ (u ∈ T ∧ v ∈ T) → (G₂.Adj u v ↔ G₂'.Adj u v))
    (hadj' : ∀ a b : S, G₁'.Adj a.val b.val ↔ G₂'.Adj (f a).val (f b).val) :
    G₁'.AreRemovalCospectralWith G₂' S T f := by
  intro X Y hX hY hXY
  rw [← det_walkResolventMatrix_eq_iff]
  exact ⟨card_compl_finset_eq_of_bij f h.areCospectral.card_eq X Y hX hY hXY,
    det_walkResolventMatrix_eq_of_agree_outside (h.induce_compl X Y hX hY hXY)
      (fun ⟨u, _⟩ ⟨v, _⟩ huv ↦ hagree₁ u v huv) (fun ⟨u, _⟩ ⟨v, _⟩ huv ↦ hagree₂ u v huv)
      (fun ⟨⟨a, _⟩, ha⟩ ⟨⟨b, _⟩, hb⟩ ↦ hadj' ⟨a, ha⟩ ⟨b, hb⟩)⟩

/-- **Interior edge deletion invariance**: deleting corresponding subsets of edges inside `S` and
`T` along `f` preserves `AreRemovalCospectralWith`. -/
theorem areRemovalCospectralWith_deleteEdges {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {S : Set V₁} {T : Set V₂} {f : S ≃ T}
    (h : G₁.AreRemovalCospectralWith G₂ S T f) (F₁ : Set (Sym2 V₁)) (F₂ : Set (Sym2 V₂))
    [DecidableRel (G₁.deleteEdges F₁).Adj] [DecidableRel (G₂.deleteEdges F₂).Adj]
    (hF₁ : ∀ u v : V₁, s(u, v) ∈ F₁ → u ∈ S ∧ v ∈ S)
    (hF₂ : ∀ u v : V₂, s(u, v) ∈ F₂ → u ∈ T ∧ v ∈ T)
    (hmatch : ∀ a b : S, s(a.val, b.val) ∈ F₁ ↔ s((f a).val, (f b).val) ∈ F₂) :
    (G₁.deleteEdges F₁).AreRemovalCospectralWith (G₂.deleteEdges F₂) S T f :=
  areRemovalCospectralWith_of_agree_outside h
    (fun u v huv ↦ by simp [deleteEdges_adj, mt (hF₁ u v) huv])
    (fun u v huv ↦ by simp [deleteEdges_adj, mt (hF₂ u v) huv])
    (fun a b ↦ by simp [deleteEdges_adj, h.adj_iff a b, hmatch a b])

end Extensions

/-! ### 5. Matching Joins and Cospectral Composition -/

section MatchingJoin

variable {V₁ V₂ : Type*}

/-- The **matching join** of `G : SimpleGraph V₁` and `H : SimpleGraph V₂` along a bijection
`φ : S₁ ≃ S₂` between subsets `S₁ ⊆ V₁` and `S₂ ⊆ V₂`: the disjoint union `G ⊕g H` together with
matching edges `{u, φ u}` across `S₁` and `S₂`. -/
def matchingJoin (G : SimpleGraph V₁) (H : SimpleGraph V₂) {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : S₁ ≃ S₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | .inl u₁, .inl u₂ => G.Adj u₁ u₂
    | .inr v₁, .inr v₂ => H.Adj v₁ v₂
    | .inl u, .inr v => ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v
    | .inr v, .inl u => ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v
  symm := ⟨fun a b hab ↦ by
    rcases a with u | v <;> rcases b with u' | v' <;> first | exact hab.symm | exact hab⟩
  loopless := ⟨fun a ha ↦ by rcases a with u | v <;> exact ha.ne rfl⟩

/-- Definitional expansion of `SimpleGraph.matchingJoin` adjacency. -/
theorem matchingJoin_def (G : SimpleGraph V₁) (H : SimpleGraph V₂) {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : S₁ ≃ S₂) (a b : V₁ ⊕ V₂) :
    (G.matchingJoin H φ).Adj a b =
      match a, b with
      | .inl u₁, .inl u₂ => G.Adj u₁ u₂
      | .inr v₁, .inr v₂ => H.Adj v₁ v₂
      | .inl u, .inr v => ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v
      | .inr v, .inl u => ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v := rfl

/-- Decidable adjacency instance for `SimpleGraph.matchingJoin`. -/
instance instDecidableRelMatchingJoinAdj (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : S₁ ≃ S₂) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidablePred (· ∈ S₁)] [DecidableEq V₂] :
    DecidableRel (G.matchingJoin H φ).Adj
  | .inl u₁, .inl u₂ => inferInstanceAs (Decidable (G.Adj u₁ u₂))
  | .inr v₁, .inr v₂ => inferInstanceAs (Decidable (H.Adj v₁ v₂))
  | .inl u, .inr v | .inr v, .inl u =>
      if hu : u ∈ S₁ then
        if hv : (φ ⟨u, hu⟩).val = v then isTrue ⟨hu, hv⟩ else isFalse fun ⟨_, h⟩ ↦ hv h
      else isFalse fun ⟨h, _⟩ ↦ hu h

@[simp, grind =]
theorem matchingJoin_adj_inl_inl (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : S₁ ≃ S₂) (u₁ u₂ : V₁) :
    (G.matchingJoin H φ).Adj (.inl u₁) (.inl u₂) ↔ G.Adj u₁ u₂ := Iff.rfl

@[simp, grind =]
theorem matchingJoin_adj_inr_inr (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : S₁ ≃ S₂) (v₁ v₂ : V₂) :
    (G.matchingJoin H φ).Adj (.inr v₁) (.inr v₂) ↔ H.Adj v₁ v₂ := Iff.rfl

@[simp, grind =]
theorem matchingJoin_adj_inl_inr (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : S₁ ≃ S₂) (u : V₁) (v : V₂) :
    (G.matchingJoin H φ).Adj (.inl u) (.inr v) ↔ ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v := Iff.rfl

@[simp, grind =]
theorem matchingJoin_adj_inr_inl (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : S₁ ≃ S₂) (v : V₂) (u : V₁) :
    (G.matchingJoin H φ).Adj (.inr v) (.inl u) ↔ ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v := Iff.rfl

theorem matchingJoin_adj_inl_inr_iff_symm (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : S₁ ≃ S₂) (u : V₁) (v : V₂) :
    (G.matchingJoin H φ).Adj (.inl u) (.inr v) ↔ ∃ hv : v ∈ S₂, (φ.symm ⟨v, hv⟩).val = u :=
  ⟨fun ⟨hu, h⟩ ↦ ⟨h ▸ (φ ⟨u, hu⟩).property, by subst h; simp⟩,
   fun ⟨hv, h⟩ ↦ ⟨h ▸ (φ.symm ⟨v, hv⟩).property, by subst h; simp⟩⟩

private lemma card_filter_eq_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (P : Prop) [Decidable P] (f : P → α) :
    ((Finset.univ : Finset α).filter fun a ↦ ∃ h : P, f h = a).card = if P then 1 else 0 := by
  by_cases hP : P
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hP).elim,
      show (Finset.univ.filter fun a ↦ ∃ h : P, f h = a) = {f hP} from Finset.ext fun a ↦
        ⟨fun ha ↦ by rcases (Finset.mem_filter.mp ha).2 with ⟨_, rfl⟩; simp,
         fun ha ↦ Finset.mem_filter.mpr
           ⟨Finset.mem_univ _, ⟨hP, (Finset.mem_singleton.mp ha).symm⟩⟩⟩, Finset.card_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hP h).elim,
      show (Finset.univ.filter fun a ↦ ∃ h : P, f h = a) = ∅ from Finset.ext fun a ↦ by simp [hP],
      Finset.card_empty]

private lemma card_neighborFinset_split_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (J : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel J.Adj]
    (s : Finset V₁) (f : V₁ → V₁ ⊕ V₂) (hf : Function.Injective f) (t : Finset V₂)
    (g : V₂ → V₁ ⊕ V₂) (hg : Function.Injective g) (hdisj : ∀ a b, f a ≠ g b)
    (x : V₁ ⊕ V₂) (hx : J.neighborFinset x = s.image f ∪ t.image g) :
    J.degree x = s.card + t.card := by
  rw [← J.card_neighborFinset_eq_degree, hx, Finset.card_union_of_disjoint
    (Finset.disjoint_iff_ne.mpr fun _ ha _ hb ↦ by
      simp only [Finset.mem_image] at ha hb
      rcases ha with ⟨a, _, rfl⟩; rcases hb with ⟨b, _, rfl⟩; exact hdisj a b),
    Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg]

/-- Vertex degrees on the left summand of `SimpleGraph.matchingJoin`. -/
theorem degree_matchingJoin_inl [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) {S₁ : Set V₁} {S₂ : Set V₂} (φ : S₁ ≃ S₂)
    [DecidableRel G.Adj] [DecidablePred (· ∈ S₁)]
    [DecidableRel (G.matchingJoin H φ).Adj] (u : V₁) :
    (G.matchingJoin H φ).degree (.inl u) = G.degree u + if u ∈ S₁ then 1 else 0 := by
  classical
  have hsplit := card_neighborFinset_split_sum (G.matchingJoin H φ) (G.neighborFinset u) Sum.inl
    Sum.inl_injective ((Finset.univ : Finset V₂).filter fun v ↦ ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v)
    Sum.inr Sum.inr_injective (fun _ _ ↦ by simp) (.inl u)
    (Finset.ext fun x ↦ by rcases x with u' | v <;> simp [mem_neighborFinset])
  rw [hsplit, G.card_neighborFinset_eq_degree, card_filter_eq_indicator]

/-- Vertex degrees on the right summand of `SimpleGraph.matchingJoin`. -/
theorem degree_matchingJoin_inr [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) {S₁ : Set V₁} {S₂ : Set V₂} (φ : S₁ ≃ S₂)
    [DecidableRel H.Adj] [DecidablePred (· ∈ S₂)]
    [DecidableRel (G.matchingJoin H φ).Adj] (v : V₂) :
    (G.matchingJoin H φ).degree (.inr v) = H.degree v + if v ∈ S₂ then 1 else 0 := by
  classical
  have hsplit := card_neighborFinset_split_sum (G.matchingJoin H φ)
    ((Finset.univ : Finset V₁).filter fun u ↦ ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v) Sum.inl
    Sum.inl_injective (H.neighborFinset v) Sum.inr Sum.inr_injective (fun _ _ ↦ by simp) (.inr v)
    (Finset.ext fun x ↦ by rcases x with u | v' <;> simp [mem_neighborFinset])
  have hf : ((Finset.univ : Finset V₁).filter fun u ↦ ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v) =
      (Finset.univ : Finset V₁).filter fun u ↦ ∃ hv : v ∈ S₂, (φ.symm ⟨v, hv⟩).val = u :=
    Finset.ext fun u ↦ by simpa using matchingJoin_adj_inl_inr_iff_symm G H φ u v
  rw [hsplit, hf, card_filter_eq_indicator, H.card_neighborFinset_eq_degree, add_comm]

section MatchingJoinSpectrum

variable [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

/-- **Walk-resolvent determinant formula for `SimpleGraph.matchingJoin`** via block Schur
complement and Weinstein–Aronszajn. -/
theorem det_walkResolventMatrix_matchingJoin (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : S₁ ≃ S₂) [Fintype ↥S₁] [DecidableEq ↥S₁]
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.matchingJoin H φ).Adj] :
    (G.matchingJoin H φ).walkResolventMatrix.det =
      G.walkResolventMatrix.det * H.walkResolventMatrix.det *
        ((1 : Matrix ↥S₁ ↥S₁ ℝ⟦X⟧) - (PowerSeries.X : ℝ⟦X⟧) ^ 2 •
          ((H.walkGenMatrix.submatrix (fun a : S₁ ↦ (φ a).val) (fun a : S₁ ↦ (φ a).val)) *
            (G.walkGenMatrix.submatrix (Subtype.val : ↥S₁ → V₁) Subtype.val))).det := by
  classical
  let ι₁ : ↥S₁ → V₁ := Subtype.val
  let ι₂ : ↥S₁ → V₂ := fun a ↦ (φ a).val
  let B : Matrix V₁ V₂ ℝ⟦X⟧ := projMat ι₁ * (projMat ι₂)ᵀ
  have hB : ∀ u v, B u v = if ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v then 1 else 0 := fun u v ↦ by
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, projMat, Matrix.of_apply]
    by_cases h : ∃ hu : u ∈ S₁, (φ ⟨u, hu⟩).val = v
    · obtain ⟨hu, rfl⟩ := h
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hu, rfl⟩ hc, Finset.sum_eq_single ⟨u, hu⟩
        (fun a _ ha ↦ by simp [show u ≠ ι₁ a from fun he ↦ ha (Subtype.ext he.symm)])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [ι₁, ι₂]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hua : u = a.val
      · subst hua
        simp only [ι₁, ι₂, ↓reduceIte, one_mul, ite_eq_right_iff, one_ne_zero]
        exact fun hva ↦ h ⟨a.property, hva.symm⟩
      · simp [ι₁, hua]
  have hres : (G.matchingJoin H φ).walkResolventMatrix =
      Matrix.fromBlocks G.walkResolventMatrix (-(PowerSeries.X : ℝ⟦X⟧) • B)
        (-(PowerSeries.X : ℝ⟦X⟧) • Bᵀ) H.walkResolventMatrix := by
    apply Matrix.ext; rintro (u | v) (u' | v')
    · by_cases huu' : u = u' <;> simp [walkResolventMatrix_def, huu']
    · simp only [walkResolventMatrix_def, Matrix.sub_apply, Matrix.one_apply, reduceCtorEq,
        ↓reduceIte, Matrix.smul_apply, Matrix.map_apply, adjMatrix_apply, matchingJoin_adj_inl_inr,
        smul_eq_mul, zero_sub, Matrix.fromBlocks_apply₁₂, hB]; split_ifs <;> simp
    · simp only [walkResolventMatrix_def, Matrix.sub_apply, Matrix.one_apply, reduceCtorEq,
        ↓reduceIte, Matrix.smul_apply, Matrix.map_apply, adjMatrix_apply, matchingJoin_adj_inr_inl,
        smul_eq_mul, zero_sub, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, hB]
      split_ifs <;> simp
    · by_cases hvv' : v = v' <;> simp [walkResolventMatrix_def, hvv']
  let _ : Invertible H.walkResolventMatrix := H.walkResolventMatrixInvertible
  rw [hres, Matrix.det_fromBlocks₂₂, show ⅟H.walkResolventMatrix = H.walkGenMatrix from rfl]
  have hschur : G.walkResolventMatrix -
      (-(PowerSeries.X : ℝ⟦X⟧) • B) * H.walkGenMatrix * (-(PowerSeries.X : ℝ⟦X⟧) • Bᵀ) =
      G.walkResolventMatrix * (1 - ((PowerSeries.X : ℝ⟦X⟧) ^ 2 • (G.walkGenMatrix * projMat ι₁)) *
        ((projMat ι₂)ᵀ * H.walkGenMatrix * projMat ι₂ * (projMat ι₁)ᵀ)) := by
    rw [Matrix.mul_sub, Matrix.mul_one]; congr 1
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, neg_sq,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [← Matrix.mul_assoc]; rw [G.walkResolventMatrix_mul_walkGenMatrix, Matrix.one_mul]
  rw [hschur, Matrix.det_mul, Matrix.det_one_sub_mul_comm]
  have hreorder : ((projMat ι₂)ᵀ * H.walkGenMatrix * projMat ι₂ * (projMat ι₁)ᵀ) *
        ((PowerSeries.X : ℝ⟦X⟧) ^ 2 • (G.walkGenMatrix * projMat ι₁)) =
      (PowerSeries.X : ℝ⟦X⟧) ^ 2 •
        (H.walkGenMatrix.submatrix ι₂ ι₂ * G.walkGenMatrix.submatrix ι₁ ι₁) := by
    rw [Matrix.mul_smul, ← projMat_transpose_mul_projMat H.walkGenMatrix ι₂,
      ← projMat_transpose_mul_projMat G.walkGenMatrix ι₁]; simp only [Matrix.mul_assoc]
  rw [hreorder]; ring

/-- **Matching-join cospectrality theorem**: if `(S₁, S₂)` and `(T₁, T₂)` are removal cospectral
along `g` and `h`, and the matching bijections `f₁ : S₁ ≃ T₁` and `f₂ : S₂ ≃ T₂` commute with
`g` and `h`, then `G₁.matchingJoin H₁ f₁` and `G₂.matchingJoin H₂ f₂` are cospectral. -/
theorem AreRemovalCospectralWith.matchingJoin_areCospectral_of_comm {W₁ W₂ : Type*}
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {S₁ : Set V₁} {S₂ : Set V₂} {T₁ : Set W₁} {T₂ : Set W₂} {g : S₁ ≃ S₂} {h : T₁ ≃ T₂}
    (hg : G₁.AreRemovalCospectralWith G₂ S₁ S₂ g)
    (hh : H₁.AreRemovalCospectralWith H₂ T₁ T₂ h) (f₁ : S₁ ≃ T₁) (f₂ : S₂ ≃ T₂)
    (hcomm : ∀ a : S₁, f₂ (g a) = h (f₁ a))
    [DecidableRel (G₁.matchingJoin H₁ f₁).Adj] [DecidableRel (G₂.matchingJoin H₂ f₂).Adj] :
    (G₁.matchingJoin H₁ f₁).AreCospectral (G₂.matchingJoin H₂ f₂) := by
  classical
  rw [← det_walkResolventMatrix_eq_iff]
  refine ⟨by simp [hg.areCospectral.card_eq, hh.areCospectral.card_eq], ?_⟩
  rw [det_walkResolventMatrix_matchingJoin G₁ H₁ f₁,
    det_walkResolventMatrix_matchingJoin G₂ H₂ f₂,
    hg.areCospectral.det_walkResolventMatrix_eq, hh.areCospectral.det_walkResolventMatrix_eq]
  congr 1; rw [← Matrix.det_submatrix_equiv_self g]
  have hWG := ((areRemovalCospectralWith_iff_areCospectral_and_walkGenMatrix_eq
    G₁ G₂ S₁ S₂ g).mp hg).2
  have hWH := ((areRemovalCospectralWith_iff_areCospectral_and_walkGenMatrix_eq
    H₁ H₂ T₁ T₂ h).mp hh).2
  have hsub1 : (G₂.walkGenMatrix.submatrix (Subtype.val : ↥S₂ → V₂) Subtype.val).submatrix g g =
      G₁.walkGenMatrix.submatrix (Subtype.val : ↥S₁ → V₁) Subtype.val :=
    Matrix.ext fun x y ↦ (hWG x y).symm
  have hsub2 : (H₂.walkGenMatrix.submatrix (fun c : S₂ ↦ (f₂ c).val)
      (fun c : S₂ ↦ (f₂ c).val)).submatrix g g =
      H₁.walkGenMatrix.submatrix (fun c : S₁ ↦ (f₁ c).val) (fun c : S₁ ↦ (f₁ c).val) :=
    Matrix.ext fun x y ↦ by
      simp only [Matrix.submatrix_apply, hcomm x, hcomm y]; exact (hWH (f₁ x) (f₁ y)).symm
  have hmul : ((H₂.walkGenMatrix.submatrix (fun c : S₂ ↦ (f₂ c).val) (fun c : S₂ ↦ (f₂ c).val)) *
      (G₂.walkGenMatrix.submatrix (Subtype.val : ↥S₂ → V₂) Subtype.val)).submatrix g g =
      (H₁.walkGenMatrix.submatrix (fun c : S₁ ↦ (f₁ c).val) (fun c : S₁ ↦ (f₁ c).val)) *
        (G₁.walkGenMatrix.submatrix (Subtype.val : ↥S₁ → V₁) Subtype.val) := by
    rw [← Matrix.submatrix_mul_equiv _ _ g g g, hsub2, hsub1]
  congr 1; apply Matrix.ext; intro a b
  have hhmul := congrFun (congrFun hmul a) b
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, g.apply_eq_iff_eq,
    Matrix.smul_apply, smul_eq_mul] at hhmul ⊢
  rw [hhmul]

/-- Two-sided canonical matching-join cospectrality with `f₂ = (g.symm.trans f₁).trans h`. -/
theorem AreRemovalCospectralWith.matchingJoin_areCospectral {W₁ W₂ : Type*}
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {S₁ : Set V₁} {S₂ : Set V₂} {T₁ : Set W₁} {T₂ : Set W₂} {g : S₁ ≃ S₂} {h : T₁ ≃ T₂}
    (hg : G₁.AreRemovalCospectralWith G₂ S₁ S₂ g)
    (hh : H₁.AreRemovalCospectralWith H₂ T₁ T₂ h) (f₁ : S₁ ≃ T₁)
    [DecidableRel (G₁.matchingJoin H₁ f₁).Adj]
    [DecidableRel (G₂.matchingJoin H₂ ((g.symm.trans f₁).trans h)).Adj] :
    (G₁.matchingJoin H₁ f₁).AreCospectral (G₂.matchingJoin H₂ ((g.symm.trans f₁).trans h)) :=
  hg.matchingJoin_areCospectral_of_comm hh f₁ ((g.symm.trans f₁).trans h) (fun _ ↦ by simp)

/-- One-sided matching-join cospectrality against a fixed graph `H` with `f₂ = g.symm.trans f₁`. -/
theorem AreRemovalCospectralWith.matchingJoin_areCospectral_left {W : Type*}
    [Fintype W] [DecidableEq W] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (H : SimpleGraph W)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {S₁ : Set V₁} {S₂ : Set V₂} {T : Set W}
    {g : S₁ ≃ S₂} (hg : G₁.AreRemovalCospectralWith G₂ S₁ S₂ g) (f₁ : S₁ ≃ T)
    [DecidableRel (G₁.matchingJoin H f₁).Adj]
    [DecidableRel (G₂.matchingJoin H (g.symm.trans f₁)).Adj] :
    (G₁.matchingJoin H f₁).AreCospectral (G₂.matchingJoin H (g.symm.trans f₁)) := by
  classical
  exact hg.matchingJoin_areCospectral_of_comm (AreRemovalCospectralWith.refl H T)
    f₁ (g.symm.trans f₁) fun _ ↦ by simp

end MatchingJoinSpectrum

end MatchingJoin

/-! ### 6. Regularity and Connectedness Preservation under Cospectrality -/

section RegularConnected

private lemma adjMatrix_mulVec_one_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) u = G.degree u := by
  classical
  simp_rw [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, adjMatrix_apply,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; rw [← G.card_neighborFinset_eq_degree]
  exact congrArg Finset.card (Finset.ext fun w ↦ by simp)

private lemma isRegularOfDegree_adjSpectralRadius_eq {V₁ : Type*} [Fintype V₁] [Nonempty V₁]
    {G : SimpleGraph V₁} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjSpectralRadius = k := by
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (fun i j ↦ by simp only [adjMatrix_apply]; split_ifs <;> norm_num) (fun _ ↦ zero_lt_one) ?_
  ext v; change (G.adjMatrix ℝ *ᵥ (1 : V₁ → ℝ)) v = (k : ℝ) * (1 : V₁ → ℝ) v
  rw [adjMatrix_mulVec_one_apply, hreg.degree_eq v, Pi.one_apply, mul_one]

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- Cospectral finite simple graphs have equal adjacency spectral radii. -/
theorem AreCospectral.adjSpectralRadius_eq {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hcos : G.AreCospectral H) :
    G.adjSpectralRadius = H.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · let _ : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp (hcos.card_eq ▸ Fintype.card_eq_zero)
    rw [adjSpectralRadius_isEmpty, adjSpectralRadius_isEmpty]
  · have hV₂_pos : 0 < Fintype.card V₂ := hcos.card_eq ▸ Fintype.card_pos
    let _ : Nonempty V₂ := Fintype.card_pos_iff.mp hV₂_pos
    have hchar : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
      rwa [areCospectral_def] at hcos
    have hlist : List.ofFn G.adjEigenvalues = List.ofFn H.adjEigenvalues := by
      rw [adjEigenvalues_def, adjEigenvalues_def,
        ← G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
        ← H.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀, hchar]
    have hget := congrArg (fun l : List ℝ ↦ l[0]?) hlist
    simp only [List.getElem?_ofFn, Fintype.card_pos, hV₂_pos, ↓reduceDIte,
      Option.some.injEq] at hget
    rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, H.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact hget

/-- Cospectrality preserves `k`-regularity. -/
theorem AreCospectral.isRegularOfDegree {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hcos : G.AreCospectral H) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) : H.IsRegularOfDegree k := by
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · let _ : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp (hcos.card_eq ▸ Fintype.card_eq_zero)
    exact fun w ↦ isEmptyElim w
  · let _ : Nonempty V₂ := Fintype.card_pos_iff.mp (hcos.card_eq ▸ Fintype.card_pos)
    have hmax : (H.isSymm_adjMatrix (α := ℝ)).maxEigenvalue = k := by
      rw [← H.adjSpectralRadius_eq_maxEigenvalue, ← hcos.adjSpectralRadius_eq,
        isRegularOfDegree_adjSpectralRadius_eq hreg]
    have hed : ∑ w : V₂, H.degree w = Fintype.card V₂ * k := by
      rw [H.sum_degrees_eq_twice_card_edges, ← hcos.card_edgeFinset_eq,
        ← G.sum_degrees_eq_twice_card_edges]
      simp [hreg.degree_eq, Finset.sum_const, hcos.card_eq]
    have hdot : (1 : V₂ → ℝ) ⬝ᵥ (H.adjMatrix ℝ *ᵥ (1 : V₂ → ℝ)) =
        (H.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * ((1 : V₂ → ℝ) ⬝ᵥ (1 : V₂ → ℝ)) := by
      have h1 : (1 : V₂ → ℝ) ⬝ᵥ (H.adjMatrix ℝ *ᵥ (1 : V₂ → ℝ)) = ∑ w : V₂, (H.degree w : ℝ) :=
        Finset.sum_congr rfl fun w _ ↦ by
          rw [Pi.one_apply, one_mul, adjMatrix_mulVec_one_apply]
      rw [h1, show (1 : V₂ → ℝ) ⬝ᵥ (1 : V₂ → ℝ) = Fintype.card V₂ by simp [dotProduct], hmax]
      exact_mod_cast hed.trans (mul_comm _ _)
    have hHeig := (H.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hdot
    rw [hmax] at hHeig; intro w
    exact_mod_cast (by simpa [adjMatrix_mulVec_one_apply] using congrFun hHeig w)

/-- In a connected `k`-regular finite simple graph, the adjacency eigenvalue `k` has multiplicity
`1`. -/
theorem Connected.eigenvalueMultiplicity_degree_eq_one {G : SimpleGraph V₁} [DecidableRel G.Adj]
    (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.eigenvalueMultiplicity (k : ℝ) = 1 := by
  rw [← G.finrank_eigenspace_eq_eigenvalueMultiplicity (k : ℝ)]
  have hones : (1 : V₁ → ℝ) ∈ G.eigenspace (k : ℝ) := by
    rw [mem_eigenspace_iff_sum_neighborFinset]; intro a; simp [hreg.degree_eq a]
  have hspan : G.eigenspace (k : ℝ) = Submodule.span ℝ {(1 : V₁ → ℝ)} := by
    refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hones)
    rw [mem_eigenspace_iff_sum_neighborFinset] at hx
    obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ x
      (Finset.univ_nonempty_iff.mpr hconn.nonempty)
    have hstep : ∀ a b : V₁, G.Adj a b → x a = x u → x b = x u := fun a b hab ha ↦ by
      have hsum0 : ∑ w ∈ G.neighborFinset a, (x u - x w) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
          hreg.degree_eq a, nsmul_eq_mul, hx a, ha, sub_self]
      have hwb := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        sub_nonneg.mpr (hu_max w (Finset.mem_univ w))).mp hsum0 b
        ((G.mem_neighborFinset a b).mpr hab)
      linarith [sub_eq_zero.mp hwb]
    have hconst : ∀ v : V₁, x v = x u := fun v ↦ by
      obtain ⟨p⟩ := hconn u v
      suffices ∀ {a b : V₁} (q : G.Walk a b), x a = x u → x b = x u from this p rfl
      intro a b q; induction q with
      | nil => exact id
      | cons hab _ ih => intro ha; exact ih (hstep _ _ hab ha)
    rw [show x = x u • (1 : V₁ → ℝ) by ext v; simp [hconst v]]
    exact Submodule.smul_mem _ (x u) (Submodule.subset_span (Set.mem_singleton _))
  rw [hspan, finrank_span_singleton]
  intro h0; obtain ⟨u⟩ := hconn.nonempty; simpa using congrFun h0 u

/-- Cospectrality with a connected `k`-regular graph preserves connectedness. -/
theorem AreCospectral.connected {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hcos : G.AreCospectral H)
    (hconn : G.Connected) {k : ℕ} (hreg : G.IsRegularOfDegree k) : H.Connected := by
  classical
  let _ : Nonempty V₁ := hconn.nonempty
  let _ : Nonempty V₂ := Fintype.card_pos_iff.mp (hcos.card_eq ▸ Fintype.card_pos)
  have hregH : H.IsRegularOfDegree k := hcos.isRegularOfDegree hreg
  have hfin : Module.finrank ℝ (H.eigenspace (k : ℝ)) = 1 := by
    rw [H.finrank_eigenspace_eq_eigenvalueMultiplicity, ← hcos.eigenvalueMultiplicity_eq (k : ℝ),
      hconn.eigenvalueMultiplicity_degree_eq_one hreg]
  let ind : H.ConnectedComponent → H.eigenspace (k : ℝ) := fun c ↦
    ⟨fun w ↦ if H.connectedComponentMk w = c then (1 : ℝ) else 0, by
      rw [mem_eigenspace_iff_sum_neighborFinset]; intro a
      have hsame : ∀ b ∈ H.neighborFinset a,
          H.connectedComponentMk b = H.connectedComponentMk a := fun b hb ↦
        ConnectedComponent.sound ((H.mem_neighborFinset a b).mp hb).symm.reachable
      rw [Finset.sum_congr rfl fun b hb ↦ by rw [hsame b hb], Finset.sum_const,
        H.card_neighborFinset_eq_degree, hregH.degree_eq a, nsmul_eq_mul]⟩
  have hind : LinearIndependent ℝ ind := Fintype.linearIndependent_iff.mpr fun μ hμ c ↦ by
    obtain ⟨a, ha⟩ := c.exists_rep
    have h1 : μ (H.connectedComponentMk a) = 0 := by
      simpa [ind] using congrFun (congrArg Subtype.val hμ) a
    exact (congrArg μ ha).symm.trans h1
  have hcard : Fintype.card H.ConnectedComponent ≤ 1 := by
    simpa [hfin] using hind.fintype_card_le_finrank
  let _ : Subsingleton H.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact ⟨fun u v ↦ ConnectedComponent.exact (Subsingleton.elim _ _)⟩

/-- For cospectral graphs where `G` is regular for some degree `k`, connectedness is equivalent on
`G` and `H`. -/
theorem AreCospectral.connected_iff {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hcos : G.AreCospectral H)
    (hreg : ∃ k : ℕ, G.IsRegularOfDegree k) : G.Connected ↔ H.Connected := by
  obtain ⟨k, hk⟩ := hreg
  exact ⟨fun hG ↦ hcos.connected hG hk, fun hH ↦ hcos.symm.connected hH (hcos.isRegularOfDegree hk)⟩

end RegularConnected

/-! ### 7. Positive and Negative Witnesses -/

section Witnesses

/-- Any graph isomorphism `e : G₁ ≃g G₂` witnesses removal cospectrality on any subset `S` and
its image `e '' S`. -/
theorem Iso.areRemovalCospectralWith {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (S : Set V₁) :
    G₁.AreRemovalCospectralWith G₂ S (e '' S)
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, x, hx, rfl⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by rcases hy with ⟨x, hx, rfl⟩; simpa using hx⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) } := by
  intro X Y hX hY hXY
  refine SimpleGraph.Iso.areCospectral (RelIso.mk
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, fun hy ↦ by
        obtain ⟨x', hx', hxx'⟩ := hY hy; rw [← hxx'] at hy
        exact hx (e.injective hxx' ▸ (hXY ⟨x', hx'⟩).mpr hy)⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, fun hx ↦
        hy (by simpa using (hXY ⟨e.symm y, hX hx⟩).mp hx)⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
    (fun {a b} ↦ by simp [e.map_rel_iff]))

/-- Edgeless graphs of different orders `1` and `2` are not removal cospectral even on singletons,
although their diagonal walk-generating entries `W_{0,0} = 1` coincide. -/
theorem not_areRemovalCospectral_bot_fin_one_two :
    ¬ (⊥ : SimpleGraph (Fin 1)).AreRemovalCospectral (⊥ : SimpleGraph (Fin 2))
      ({(0 : Fin 1)} : Set (Fin 1)) ({(0 : Fin 2)} : Set (Fin 2)) := by
  rintro ⟨_, hf⟩; have hcard := hf.areCospectral.card_eq; simp at hcard

/-- The cospectral non-regular pair `K_{1,4}` and `C₄ ⊕g K₁` are not removal cospectral on
`Set.univ`: regularity is essential for removal cospectrality of `Set.univ` and connectedness
preservation. -/
theorem not_areRemovalCospectral_star_c4_union_bot :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).AreRemovalCospectral
      (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) Set.univ Set.univ := by
  rintro ⟨f, hf⟩
  have h4 : (Finset.univ.filter fun b : (Set.univ : Set (Fin 1 ⊕ Fin 4)) ↦
      (completeBipartiteGraph (Fin 1) (Fin 4)).Adj (Sum.inl 0) b.val).card = 4 := by decide
  have hle2 : ∀ w : Fin 4 ⊕ Fin 1, (Finset.univ.filter fun c : (Set.univ : Set (Fin 4 ⊕ Fin 1)) ↦
      (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).Adj w c.val).card ≤ 2 := fun w ↦ by
    fin_cases w <;> decide
  have hcard_eq : (Finset.univ.filter fun b : (Set.univ : Set (Fin 1 ⊕ Fin 4)) ↦
      (completeBipartiteGraph (Fin 1) (Fin 4)).Adj (Sum.inl 0) b.val).card =
      (Finset.univ.filter fun c : (Set.univ : Set (Fin 4 ⊕ Fin 1)) ↦ (cycleGraph 4 ⊕g
        (⊥ : SimpleGraph (Fin 1))).Adj (f ⟨Sum.inl 0, trivial⟩).val c.val).card :=
    Finset.card_equiv f fun b ↦ by simpa [Finset.mem_filter] using hf.adj_iff ⟨Sum.inl 0, trivial⟩ b
  have hcontra := hle2 (f ⟨Sum.inl 0, trivial⟩).val; omega

/-- Sharpness witness for `AreCospectral.connected`: `K_{1,4}` is connected and cospectral with
`C₄ ⊕g K₁`, yet `C₄ ⊕g K₁` is disconnected. -/
theorem not_connected_of_areCospectral_star_c4_union_bot :
    (completeBipartiteGraph (Fin 1) (Fin 4)).Connected ∧
      (completeBipartiteGraph (Fin 1) (Fin 4)).AreCospectral
        (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) ∧
      ¬ (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).Connected := by
  refine ⟨⟨fun u v ↦ ?_⟩,
    areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot, fun hconn ↦ ?_⟩
  · have h0 : ∀ w : Fin 1 ⊕ Fin 4,
        (completeBipartiteGraph (Fin 1) (Fin 4)).Reachable w (.inl 0) := by
      rintro (w | w)
      · exact (Adj.reachable (v := .inr (0 : Fin 4)) (by simp)).trans (Adj.reachable (by simp))
      · exact Adj.reachable (by simp)
    exact (h0 u).trans (h0 v).symm
  · obtain ⟨p⟩ := hconn (.inl 0) (.inr 0)
    have hstay : ∀ {a b : Fin 4 ⊕ Fin 1}
        (q : (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).Walk a b),
        (∃ x, a = .inl x) → (∃ y, b = .inl y) := by
      intro a b q; induction q with
      | nil => exact id
      | @cons _ b _ hab _ ih => rintro ⟨x, rfl⟩; rcases b with y | y <;>
          first | exact ih ⟨y, rfl⟩ | exact absurd hab (not_adj_sum_inl_inr x y)
    obtain ⟨_, hy⟩ := hstay p ⟨0, rfl⟩; simp at hy

end Witnesses

end SimpleGraph
