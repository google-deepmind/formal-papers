module

public import PaperLib.Geometry.Metric.MengerEmbedding.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Quadratic Decomposition of Cayley–Menger Determinants and Half-Space Separation

This module develops the quadratic dependence of
`PaperLib.EuclideanGeometry.abstractCayleyMengerDet` on a single updated squared distance
`(r.castSucc, Fin.last (d + 1))` via `PaperLib.EuclideanGeometry.cayleyMengerUpdate`, together
with Alexandrov's half-space separation lemma relating
`PaperLib.EuclideanGeometry.cayleyMengerDerivative` at a Euclidean point configuration to the inner
product of orthogonal-projection residuals relative to the affine hyperplane spanned by the
remaining `d` facet vertices.

## Main declarations

* `PaperLib.EuclideanGeometry.cayleyMengerUpdate`,
  `PaperLib.EuclideanGeometry.cayleyMengerUpdate_def`,
  `PaperLib.EuclideanGeometry.cayleyMengerUpdate_castSucc_last`,
  `PaperLib.EuclideanGeometry.cayleyMengerUpdate_last_castSucc`,
  `PaperLib.EuclideanGeometry.cayleyMengerUpdate_castSucc_castSucc`,
  `PaperLib.EuclideanGeometry.cayleyMengerUpdate_last_last`,
  `PaperLib.EuclideanGeometry.cayleyMengerUpdate_castSucc_last_of_ne`,
  `PaperLib.EuclideanGeometry.cayleyMengerUpdate_last_castSucc_of_ne`,
  `PaperLib.EuclideanGeometry.cayleyMengerUpdate_apply_of_ne`,
  `PaperLib.EuclideanGeometry.cayleyMengerUpdate_self_of_symm`: symmetric update of a dissimilarity
  table at `(r.castSucc, Fin.last (d + 1))` and its transpose entry.
* `PaperLib.EuclideanGeometry.cayleyMengerQuadU`, `PaperLib.EuclideanGeometry.cayleyMengerQuadV`,
  `PaperLib.EuclideanGeometry.cayleyMengerQuadW`,
  `PaperLib.EuclideanGeometry.cayleyMengerDerivative` (with `_def` and update-invariance
  lemmas), `PaperLib.EuclideanGeometry.abstractCayleyMengerDet_cayleyMengerUpdate_eq`,
  `PaperLib.EuclideanGeometry.cayleyMengerQuadU_eq_neg_abstractCayleyMengerDet_equiv`,
  `PaperLib.EuclideanGeometry.cayleyMengerQuadU_comp_swap`: quadratic polynomial decomposition
  of the updated Cayley–Menger determinant and reindexing invariance of the quadratic leading
  coefficient.
* `PaperLib.EuclideanGeometry.orthProj`, `PaperLib.EuclideanGeometry.orthProj_def`,
  `PaperLib.EuclideanGeometry.orthProj_mem`,
  `PaperLib.EuclideanGeometry.vsub_orthProj_mem_direction_orthogonal`,
  `PaperLib.EuclideanGeometry.orthProj_eq_self_iff`,
  `PaperLib.EuclideanGeometry.vsub_orthProj_eq_zero_iff`,
  `PaperLib.EuclideanGeometry.orthProj_apply_mem`,
  `PaperLib.EuclideanGeometry.vsub_orthProj_eq_starProjection`,
  `PaperLib.EuclideanGeometry.coe_orthProj_eq_iff_mem`,
  `PaperLib.EuclideanGeometry.orthProj_eq_orthogonalProjectionSpan`: orthogonal projection onto a
  nonempty affine subspace via `Submodule.starProjection`.
* `PaperLib.EuclideanGeometry.facetSpan_nonempty`,
  `PaperLib.EuclideanGeometry.finrank_direction_facetSpan`,
  `PaperLib.EuclideanGeometry.finrank_orthogonal_facetSpan`,
  `PaperLib.EuclideanGeometry.exists_nonzero_orthogonal_facetSpan`: nonemptiness, dimension
  `d - 1`, codimension `1`, and nonzero normal existence for an affinely independent facet
  hyperplane.
* `PaperLib.EuclideanGeometry.sign_cayleyMengerQuadU_of_affineIndependent`,
  `PaperLib.EuclideanGeometry.cayleyMengerQuadU_neg_of_even`,
  `PaperLib.EuclideanGeometry.cayleyMengerQuadU_pos_of_odd`,
  `PaperLib.EuclideanGeometry.cayleyMengerDerivative_eq_neg_four_mul_inner`,
  `PaperLib.EuclideanGeometry.cayleyMengerDerivative_eq_neg_four_mul_inner_starProjection`,
  `PaperLib.EuclideanGeometry.neg_one_pow_mul_cayleyMengerDerivative_pos_iff`,
  `PaperLib.EuclideanGeometry.neg_one_pow_mul_cayleyMengerDerivative_neg_iff`,
  `PaperLib.EuclideanGeometry.cayleyMengerDerivative_eq_zero_iff`,
  `PaperLib.EuclideanGeometry.cayleyMengerDerivative_eq_zero_iff_of_notMem`,
  `PaperLib.EuclideanGeometry.inner_orthProj_vsub_pos_iff_same_halfSpace`,
  `PaperLib.EuclideanGeometry.inner_orthProj_vsub_neg_iff_opp_halfSpace`: Alexandrov's half-space
  sign characterization via the `2 × 2` Schur complement of the centered Gram matrix.

## References

* K. Menger, "New Foundation of Euclidean Geometry", *American Journal of Mathematics* **53**
  (1931), 721–745, doi:10.2307/2371222.
* I. J. Schoenberg, "Metric spaces and positive definite functions", *Transactions of the
  American Mathematical Society* **44** (1938), 522–536, doi:10.1090/s0002-9947-1938-1501980-0.
* M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*, Springer-Verlag, Berlin, 1997,
  doi:10.1007/978-3-642-04295-9.
* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, 2001, doi:10.1090/gsm/033.
* Victor Alexandrov, *On the existence of two affine-equivalent frameworks with prescribed edge
  lengths in Euclidean $d$-space*, arXiv:2306.13859 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

/-! ### 1. Symmetric edge-entry update and quadratic decomposition -/

section QuadraticDecomposition

/-- Symmetric update of a dissimilarity table `z : Fin (d + 2) → Fin (d + 2) → ℝ` replacing
`(r.castSucc, Fin.last (d + 1))` and `(Fin.last (d + 1), r.castSucc)` by `t`. -/
def cayleyMengerUpdate {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ) (r : Fin (d + 1))
    (t : ℝ) : Fin (d + 2) → Fin (d + 2) → ℝ :=
  fun i j ↦
    if (i = r.castSucc ∧ j = Fin.last (d + 1)) ∨ (i = Fin.last (d + 1) ∧ j = r.castSucc) then t
    else z i j

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.cayleyMengerUpdate`. -/
theorem cayleyMengerUpdate_def {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ) (r : Fin (d + 1))
    (t : ℝ) :
    cayleyMengerUpdate z r t = fun i j ↦
      if (i = r.castSucc ∧ j = Fin.last (d + 1)) ∨ (i = Fin.last (d + 1) ∧ j = r.castSucc)
      then t else z i j := by
  unfold cayleyMengerUpdate; rfl

@[simp, grind =]
theorem cayleyMengerUpdate_castSucc_last {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) : cayleyMengerUpdate z r t r.castSucc (Fin.last (d + 1)) = t := by
  simp [cayleyMengerUpdate]

@[simp, grind =]
theorem cayleyMengerUpdate_last_castSucc {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) : cayleyMengerUpdate z r t (Fin.last (d + 1)) r.castSucc = t := by
  simp [cayleyMengerUpdate]

@[simp, grind =]
theorem cayleyMengerUpdate_castSucc_castSucc {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) (i j : Fin (d + 1)) :
    cayleyMengerUpdate z r t i.castSucc j.castSucc = z i.castSucc j.castSucc := by
  simp [cayleyMengerUpdate, Fin.castSucc_ne_last]

@[simp, grind =]
theorem cayleyMengerUpdate_last_last {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) :
    cayleyMengerUpdate z r t (Fin.last (d + 1)) (Fin.last (d + 1)) =
      z (Fin.last (d + 1)) (Fin.last (d + 1)) := by
  simp [cayleyMengerUpdate, (Fin.castSucc_ne_last r).symm]

@[simp, grind =]
theorem cayleyMengerUpdate_castSucc_last_of_ne {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) {i : Fin (d + 1)} (hi : i ≠ r) :
    cayleyMengerUpdate z r t i.castSucc (Fin.last (d + 1)) = z i.castSucc (Fin.last (d + 1)) := by
  simp [cayleyMengerUpdate, Fin.castSucc_injective _ |>.ne hi, Fin.castSucc_ne_last]

@[simp, grind =]
theorem cayleyMengerUpdate_last_castSucc_of_ne {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) {j : Fin (d + 1)} (hj : j ≠ r) :
    cayleyMengerUpdate z r t (Fin.last (d + 1)) j.castSucc = z (Fin.last (d + 1)) j.castSucc := by
  simp [cayleyMengerUpdate, Fin.castSucc_injective _ |>.ne hj, Fin.castSucc_ne_last]

/-- Off the updated pair `{(r.castSucc, Fin.last (d + 1)), (Fin.last (d + 1), r.castSucc)}`,
`cayleyMengerUpdate z r t` agrees with `z`. -/
theorem cayleyMengerUpdate_apply_of_ne {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) {i j : Fin (d + 2)}
    (hij : ¬((i = r.castSucc ∧ j = Fin.last (d + 1)) ∨
      (i = Fin.last (d + 1) ∧ j = r.castSucc))) :
    cayleyMengerUpdate z r t i j = z i j := by simp [cayleyMengerUpdate, hij]

/-- Updating `z` at `(r.castSucc, Fin.last (d + 1))` with its existing symmetric value recovers
`z`. -/
theorem cayleyMengerUpdate_self_of_symm {d : ℕ} {z : Fin (d + 2) → Fin (d + 2) → ℝ}
    (hz : ∀ i j, z i j = z j i) (r : Fin (d + 1)) :
    cayleyMengerUpdate z r (z r.castSucc (Fin.last (d + 1))) = z := by
  ext i j; rw [cayleyMengerUpdate_def]; dsimp only
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hz]
  · rfl

@[simp, grind =]
theorem cayleyMengerUpdate_cayleyMengerUpdate {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (s t : ℝ) :
    cayleyMengerUpdate (cayleyMengerUpdate z r s) r t = cayleyMengerUpdate z r t := by
  ext i j; simp only [cayleyMengerUpdate_def]; split_ifs <;> rfl

/-- Symmetry is preserved by `cayleyMengerUpdate`. -/
theorem cayleyMengerUpdate_symm {d : ℕ} {z : Fin (d + 2) → Fin (d + 2) → ℝ}
    (hz : ∀ i j, z i j = z j i) (r : Fin (d + 1)) (t : ℝ) (i j : Fin (d + 2)) :
    cayleyMengerUpdate z r t i j = cayleyMengerUpdate z r t j i := by
  simp only [cayleyMengerUpdate_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (h1.symm.imp (fun ⟨hi, hj⟩ ↦ ⟨hj, hi⟩) (fun ⟨hi, hj⟩ ↦ ⟨hj, hi⟩)))
  · exact False.elim (h1 (h2.symm.imp (fun ⟨hi, hj⟩ ↦ ⟨hj, hi⟩) (fun ⟨hi, hj⟩ ↦ ⟨hj, hi⟩)))
  · exact hz i j

/-- Zero diagonal is preserved by `cayleyMengerUpdate`. -/
theorem cayleyMengerUpdate_diag_zero {d : ℕ} {z : Fin (d + 2) → Fin (d + 2) → ℝ}
    (hz : ∀ i, z i i = 0) (r : Fin (d + 1)) (t : ℝ) (i : Fin (d + 2)) :
    cayleyMengerUpdate z r t i i = 0 := by
  refine (cayleyMengerUpdate_apply_of_ne z r t ?_).trans (hz i)
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    exact Fin.castSucc_ne_last r (by first | exact h1.symm.trans h2 | exact h2.symm.trans h1)

/-- The leading quadratic coefficient `U` of
`t ↦ abstractCayleyMengerDet (cayleyMengerUpdate z r t)`, equal to minus the Cayley–Menger
determinant of the facet `{j : Fin (d + 1) // j ≠ r}`. -/
noncomputable def cayleyMengerQuadU {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) : ℝ :=
  -(abstractCayleyMengerDet (fun a b : {j : Fin (d +
      1) // j ≠ r} ↦ z a.val.castSucc b.val.castSucc))

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.cayleyMengerQuadU`. -/
theorem cayleyMengerQuadU_def {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ) (r : Fin (d + 1)) :
    cayleyMengerQuadU z r =
      -(abstractCayleyMengerDet
        (fun a b : {j : Fin (d + 1) // j ≠ r} ↦ z a.val.castSucc b.val.castSucc)) := by
  unfold cayleyMengerQuadU; rfl

/-- The constant term `W` of `t ↦ abstractCayleyMengerDet (cayleyMengerUpdate z r t)`. -/
noncomputable def cayleyMengerQuadW {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) : ℝ :=
  abstractCayleyMengerDet (cayleyMengerUpdate z r 0)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.cayleyMengerQuadW`. -/
theorem cayleyMengerQuadW_def {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ) (r : Fin (d + 1)) :
    cayleyMengerQuadW z r = abstractCayleyMengerDet (cayleyMengerUpdate z r 0) := by
  unfold cayleyMengerQuadW; rfl

/-- The linear coefficient `V` of `t ↦ abstractCayleyMengerDet (cayleyMengerUpdate z r t)`. -/
noncomputable def cayleyMengerQuadV {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) : ℝ :=
  (abstractCayleyMengerDet (cayleyMengerUpdate z r 1) -
    abstractCayleyMengerDet (cayleyMengerUpdate z r (-1))) / 2

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.cayleyMengerQuadV`. -/
theorem cayleyMengerQuadV_def {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ) (r : Fin (d + 1)) :
    cayleyMengerQuadV z r =
      (abstractCayleyMengerDet (cayleyMengerUpdate z r 1) -
        abstractCayleyMengerDet (cayleyMengerUpdate z r (-1))) / 2 := by
  unfold cayleyMengerQuadV; rfl

/-- The derivative `2 * U * z_{r, d+1} + V` of
`t ↦ abstractCayleyMengerDet (cayleyMengerUpdate z r t)` evaluated at
`t = z r.castSucc (Fin.last (d + 1))`. -/
noncomputable def cayleyMengerDerivative {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) : ℝ :=
  2 * cayleyMengerQuadU z r * z r.castSucc (Fin.last (d + 1)) + cayleyMengerQuadV z r

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.cayleyMengerDerivative`. -/
theorem cayleyMengerDerivative_def {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) :
    cayleyMengerDerivative z r =
      2 * cayleyMengerQuadU z r * z r.castSucc (Fin.last (d + 1)) + cayleyMengerQuadV z r := by
  unfold cayleyMengerDerivative; rfl

@[simp]
theorem cayleyMengerQuadU_cayleyMengerUpdate {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) :
    cayleyMengerQuadU (cayleyMengerUpdate z r t) r = cayleyMengerQuadU z r := by
  simp [cayleyMengerQuadU_def]

@[simp]
theorem cayleyMengerQuadV_cayleyMengerUpdate {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) :
    cayleyMengerQuadV (cayleyMengerUpdate z r t) r = cayleyMengerQuadV z r := by
  simp [cayleyMengerQuadV_def]

@[simp]
theorem cayleyMengerQuadW_cayleyMengerUpdate {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) :
    cayleyMengerQuadW (cayleyMengerUpdate z r t) r = cayleyMengerQuadW z r := by
  simp [cayleyMengerQuadW_def]

@[simp]
theorem cayleyMengerDerivative_cayleyMengerUpdate {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ)
    (r : Fin (d + 1)) (t : ℝ) :
    cayleyMengerDerivative (cayleyMengerUpdate z r t) r =
      2 * cayleyMengerQuadU z r * t + cayleyMengerQuadV z r := by
  simp [cayleyMengerDerivative_def]

private lemma abstractCayleyMengerMatrix_update_eq {d : ℕ}
    (z : Fin (d + 2) → Fin (d + 2) → ℝ) (r : Fin (d + 1)) (s : ℝ) :
    let M := abstractCayleyMengerMatrix (cayleyMengerUpdate z r 0)
    let r₀ : Option (Fin (d + 2)) := some r.castSucc
    let r₁ : Option (Fin (d + 2)) := some (Fin.last (d + 1))
    abstractCayleyMengerMatrix (cayleyMengerUpdate z r s) =
      (M.updateRow r₀ (M r₀ + s • Pi.single r₁ 1)).updateRow r₁
        (M r₁ + s • Pi.single r₀ 1) := by
  intro M r₀ r₁
  have hr₀₁ : r₀ ≠ r₁ := fun h ↦ Fin.castSucc_ne_last r (Option.some.inj h)
  ext a b
  rcases a with _ | i <;> rcases b with _ | j
  · simp [M, Matrix.updateRow_apply, r₀, r₁]
  · simp [M, Matrix.updateRow_apply, r₀, r₁]
  · simp [M, Matrix.updateRow_apply, r₀, r₁]
  · by_cases hi₀ : (some i : Option (Fin (d + 2))) = r₀
    · have hir : i = r.castSucc := Option.some.inj hi₀
      subst hir; rw [Matrix.updateRow_ne hr₀₁, Matrix.updateRow_self]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, M]
      by_cases hj : j = Fin.last (d + 1)
      · subst hj; simp [r₀, r₁, Fin.castSucc_ne_last]
      · rw [Pi.single_eq_of_ne (fun h ↦ hj (Option.some.inj h)), mul_zero, add_zero]
        by_cases hjr : j = r.castSucc
        · subst hjr; simp [r₀]
        · rw [abstractCayleyMengerMatrix_some_some_ne _ (Ne.symm hjr),
            abstractCayleyMengerMatrix_some_some_ne _ (Ne.symm hjr),
            cayleyMengerUpdate_apply_of_ne z r s (by simp [hj]),
            cayleyMengerUpdate_apply_of_ne z r 0 (by simp [hj])]
    · by_cases hi₁ : (some i : Option (Fin (d + 2))) = r₁
      · have hil : i = Fin.last (d + 1) := Option.some.inj hi₁
        subst hil; rw [Matrix.updateRow_self]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, M]
        by_cases hj : j = r.castSucc
        · subst hj; simp [r₀, r₁, (Fin.castSucc_ne_last r).symm]
        · rw [Pi.single_eq_of_ne (fun h ↦ hj (Option.some.inj h)), mul_zero, add_zero]
          by_cases hjl : j = Fin.last (d + 1)
          · subst hjl; simp [r₁]
          · rw [abstractCayleyMengerMatrix_some_some_ne _ (Ne.symm hjl),
              abstractCayleyMengerMatrix_some_some_ne _ (Ne.symm hjl),
              cayleyMengerUpdate_apply_of_ne z r s (by simp [hj, hjl]),
              cayleyMengerUpdate_apply_of_ne z r 0 (by simp [hj, hjl])]
      · rw [Matrix.updateRow_ne hi₁, Matrix.updateRow_ne hi₀]
        by_cases hij : i = j
        · subst hij; simp [M]
        · have hneq : ¬((i = r.castSucc ∧ j = Fin.last (d + 1)) ∨
              (i = Fin.last (d + 1) ∧ j = r.castSucc)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hi₀ (congrArg some h); exact hi₁ (congrArg some h)]
          simp [M, hij, cayleyMengerUpdate_apply_of_ne _ _ _ hneq]

private def quadSplitEquiv {d : ℕ} (r : Fin (d + 1)) :
    Fin 2 ⊕ Option {j : Fin (d + 1) // j ≠ r} ≃ Option (Fin (d + 2)) where
  toFun := Sum.elim (fun x ↦ if x = 0 then some r.castSucc else some (Fin.last (d + 1)))
    (Option.rec none (fun j ↦ some j.val.castSucc))
  invFun := fun x ↦
    if h0 : x = some r.castSucc then Sum.inl 0
    else if h1 : x = some (Fin.last (d + 1)) then Sum.inl 1
    else match x with
    | none => Sum.inr none
    | some i =>
      have hil : i ≠ Fin.last (d + 1) := fun h ↦ h1 (congrArg some h)
      Sum.inr (some ⟨i.castPred hil, fun h ↦ h0 (by rw [← Fin.castSucc_castPred i hil, h])⟩)
  left_inv := fun x ↦ by
    rcases x with c | (_ | j)
    · fin_cases c <;> simp [(Fin.castSucc_ne_last r).symm]
    · simp
    · have hj0 : (some j.val.castSucc : Option (Fin (d + 2))) ≠ some r.castSucc :=
        fun h ↦ j.property (Fin.castSucc_injective _ (Option.some.inj h))
      have hj1 : (some j.val.castSucc : Option (Fin (d + 2))) ≠ some (Fin.last (d + 1)) :=
        fun h ↦ Fin.castSucc_ne_last j.val (Option.some.inj h)
      simp [hj0, hj1, Fin.castPred_castSucc]
  right_inv := fun x ↦ by
    by_cases h0 : x = some r.castSucc
    · simp [h0]
    · by_cases h1 : x = some (Fin.last (d + 1))
      · simp [h1, (Fin.castSucc_ne_last r).symm]
      · rcases x with _ | i <;> simp [h0, h1, Fin.castSucc_castPred]

/-- **Quadratic decomposition of Cayley–Menger determinants.** Updating
`(r.castSucc, Fin.last (d + 1))` and `(Fin.last (d + 1), r.castSucc)` to `t` turns
`abstractCayleyMengerDet` into `cayleyMengerQuadU z r * t ^ 2 + cayleyMengerQuadV z r * t +
cayleyMengerQuadW z r`. -/
theorem abstractCayleyMengerDet_cayleyMengerUpdate_eq {d : ℕ}
    (z : Fin (d + 2) → Fin (d + 2) → ℝ) (r : Fin (d + 1)) (t : ℝ) :
    abstractCayleyMengerDet (cayleyMengerUpdate z r t) =
      cayleyMengerQuadU z r * t ^ 2 + cayleyMengerQuadV z r * t + cayleyMengerQuadW z r := by
  let ι := Option (Fin (d + 2))
  let κ := {j : Fin (d + 1) // j ≠ r}
  let r₀ : ι := some r.castSucc
  let r₁ : ι := some (Fin.last (d + 1))
  have hr₀₁ : r₀ ≠ r₁ := fun h ↦ Fin.castSucc_ne_last r (Option.some.inj h)
  let M : Matrix ι ι ℝ := abstractCayleyMengerMatrix (cayleyMengerUpdate z r 0)
  let e₀ : ι → ℝ := Pi.single r₁ 1
  let e₁ : ι → ℝ := Pi.single r₀ 1
  let a : ℝ := ((M.updateRow r₀ e₀).updateRow r₁ e₁).det
  let b : ℝ := (M.updateRow r₀ e₀).det + (M.updateRow r₁ e₁).det
  let c : ℝ := M.det
  have hpoly (s : ℝ) :
      abstractCayleyMengerDet (cayleyMengerUpdate z r s) = a * s ^ 2 + b * s + c := by
    rw [abstractCayleyMengerDet_def, abstractCayleyMengerMatrix_update_eq z r s]
    have hcomm (u v : ι → ℝ) :
        (M.updateRow r₀ u).updateRow r₁ v = (M.updateRow r₁ v).updateRow r₀ u := by
      ext x y
      by_cases hx₁ : x = r₁ <;> by_cases hx₀ : x = r₀ <;>
        simp [Matrix.updateRow_apply, hx₁, hx₀, hr₀₁, hr₀₁.symm]
    have h1 : (M.updateRow r₀ (M r₀ + s • e₀)).updateRow r₁ (M r₁) =
        M.updateRow r₀ (M r₀ + s • e₀) := by
      ext x y; by_cases hx₁ : x = r₁ <;> simp [Matrix.updateRow_apply, hx₁, hr₀₁.symm]
    have h2 : (M.updateRow r₁ e₁).updateRow r₀ (M r₀) = M.updateRow r₁ e₁ := by
      ext x y; by_cases hx₀ : x = r₀ <;> simp [Matrix.updateRow_apply, hx₀, hr₀₁]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, h1, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hcomm (M r₀ + s • e₀) e₁,
      Matrix.det_updateRow_add, Matrix.det_updateRow_smul, h2, ← hcomm e₀ e₁]
    dsimp [a, b, c]; ring
  have ha : a = cayleyMengerQuadU z r := by
    let σ := quadSplitEquiv r
    let N : Matrix ι ι ℝ := (M.updateRow r₀ e₀).updateRow r₁ e₁
    let A₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun x y ↦ if x = y then 0 else 1
    let A₂₁ : Matrix (Option κ) (Fin 2) ℝ := Matrix.of fun x y ↦ N (σ (Sum.inr x)) (σ (Sum.inl y))
    let A₂₂ : Matrix (Option κ) (Option κ) ℝ :=
      abstractCayleyMengerMatrix (fun a b : κ ↦ z a.val.castSucc b.val.castSucc)
    have hsub : N.submatrix σ σ = Matrix.fromBlocks A₁₁ 0 A₂₁ A₂₂ := by
      ext x y
      rcases x with i | x <;> rcases y with j | y
      · fin_cases i <;> fin_cases j <;>
          simp [N, σ, quadSplitEquiv, e₀, e₁, hr₀₁, hr₀₁.symm, A₁₁, r₀, r₁]
      · fin_cases i
        · have hy : σ (Sum.inr y) ≠ r₁ := by
            rcases y with _ | y <;> simp [σ, quadSplitEquiv, r₁, Fin.castSucc_ne_last]
          rw [Matrix.submatrix_apply]
          change N r₀ (σ (Sum.inr y)) = 0
          dsimp [N, e₀]
          rw [Matrix.updateRow_ne hr₀₁, Matrix.updateRow_self, Pi.single_eq_of_ne hy]
        · have hy : σ (Sum.inr y) ≠ r₀ := by
            rcases y with _ | y
            · simp [σ, quadSplitEquiv, r₀]
            · exact fun h ↦ y.property (Fin.castSucc_injective _ (Option.some.inj h))
          rw [Matrix.submatrix_apply]
          change N r₁ (σ (Sum.inr y)) = 0
          dsimp [N, e₁]
          rw [Matrix.updateRow_self, Pi.single_eq_of_ne hy]
      · rfl
      · rcases x with _ | x <;> rcases y with _ | y
        · simp [N, σ, quadSplitEquiv, Matrix.updateRow_ne, r₀, r₁, M, A₂₂]
        · simp [N, σ, quadSplitEquiv, Matrix.updateRow_ne, r₀, r₁, M, A₂₂]
        · have hx0 : (some x.val.castSucc : ι) ≠ r₀ :=
            fun h ↦ x.property (Fin.castSucc_injective _ (Option.some.inj h))
          have hx1 : (some x.val.castSucc : ι) ≠ r₁ :=
            fun h ↦ Fin.castSucc_ne_last x.val (Option.some.inj h)
          simp [N, σ, quadSplitEquiv, Matrix.updateRow_ne hx1, Matrix.updateRow_ne hx0, M, A₂₂]
        · have hx0 : (some x.val.castSucc : ι) ≠ r₀ :=
            fun h ↦ x.property (Fin.castSucc_injective _ (Option.some.inj h))
          have hx1 : (some x.val.castSucc : ι) ≠ r₁ :=
            fun h ↦ Fin.castSucc_ne_last x.val (Option.some.inj h)
          change N (some x.val.castSucc) (some y.val.castSucc) = A₂₂ (some x) (some y)
          dsimp [N]
          rw [Matrix.updateRow_ne hx1, Matrix.updateRow_ne hx0]
          by_cases hxy : x = y
          · subst hxy; simp [M, A₂₂]
          · have hval : x.val.castSucc ≠ y.val.castSucc :=
              Fin.castSucc_injective _ |>.ne (Subtype.coe_ne_coe.mpr hxy)
            simp [M, A₂₂, hxy, hval]
    rw [show a = (N.submatrix σ σ).det from (Matrix.det_submatrix_equiv_self σ N).symm,
      hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]
    simp only [A₁₁, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, one_mul,
      zero_sub, neg_one_mul]
    rw [cayleyMengerQuadU_def, abstractCayleyMengerDet_def]
  have hc : c = cayleyMengerQuadW z r := by rw [cayleyMengerQuadW_def, abstractCayleyMengerDet_def]
  have hb : b = cayleyMengerQuadV z r := by
    rw [cayleyMengerQuadV_def, hpoly 1, hpoly (-1)]; ring
  rw [← ha, ← hb, ← hc]; exact hpoly t

/-- Reindexing the facet `{j : Fin (d + 1) // j ≠ r}` by any equivalence preserves
`cayleyMengerQuadU`. -/
theorem cayleyMengerQuadU_eq_neg_abstractCayleyMengerDet_equiv {d : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (z : Fin (d + 2) → Fin (d + 2) → ℝ) (r : Fin (d + 1))
    (e : κ ≃ {j : Fin (d + 1) // j ≠ r}) :
    cayleyMengerQuadU z r =
      -(abstractCayleyMengerDet (fun a b : κ ↦ z (e a).val.castSucc (e b).val.castSucc)) := by
  rw [cayleyMengerQuadU_def]
  congr 1
  exact (abstractCayleyMengerDet_comp_equiv
    (fun a b : {j : Fin (d + 1) // j ≠ r} ↦ z a.val.castSucc b.val.castSucc) e).symm

/-- Swapping two facet indices `a, b : {j : Fin (d + 1) // j ≠ r}` preserves
`cayleyMengerQuadU`. -/
theorem cayleyMengerQuadU_comp_swap {d : ℕ} (z : Fin (d + 2) → Fin (d + 2) → ℝ) (r : Fin (d + 1))
    (a b : {j : Fin (d + 1) // j ≠ r}) :
    (let σ : Fin (d + 2) ≃ Fin (d + 2) := Equiv.swap a.val.castSucc b.val.castSucc
    cayleyMengerQuadU (fun i j ↦ z (σ i) (σ j)) r = cayleyMengerQuadU z r) := by
  intro σ
  let e : {j : Fin (d + 1) // j ≠ r} ≃ {j : Fin (d + 1) // j ≠ r} := Equiv.swap a b
  have hσ (x : {j : Fin (d + 1) // j ≠ r}) : σ x.val.castSucc = (e x).val.castSucc := by
    by_cases hxa : x = a
    · subst hxa; simp [σ, e]
    · by_cases hxb : x = b
      · subst hxb; simp [σ, e]
      · have hxa' : x.val.castSucc ≠ a.val.castSucc :=
          Fin.castSucc_injective _ |>.ne (Subtype.coe_ne_coe.mpr hxa)
        have hxb' : x.val.castSucc ≠ b.val.castSucc :=
          Fin.castSucc_injective _ |>.ne (Subtype.coe_ne_coe.mpr hxb)
        simp [σ, e, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa' hxb']
  have hf : (fun x y : {j : Fin (d + 1) // j ≠ r} ↦ z (σ x.val.castSucc) (σ y.val.castSucc)) =
      (fun x y : {j : Fin (d + 1) // j ≠ r} ↦ z (e x).val.castSucc (e y).val.castSucc) := by
    ext x y; simp only [hσ]
  rw [cayleyMengerQuadU_def, cayleyMengerQuadU_def, hf,
    abstractCayleyMengerDet_comp_equiv (fun x y : {j : Fin (d + 1) // j ≠ r} ↦
      z x.val.castSucc y.val.castSucc) e]

end QuadraticDecomposition

/-! ### 2. Affine orthogonal projection and facet hyperplane dimension -/

section AffineOrthProj

section General

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Orthogonal projection of a point `q : P` onto a nonempty affine subspace `s` whose direction
admits an orthogonal projection, taking an explicit nonemptiness proof `hs` in place of a
`[Nonempty s]` instance (cf. `EuclideanGeometry.orthogonalProjection`). -/
noncomputable def orthProj (s : AffineSubspace ℝ P) (hs : (s : Set P).Nonempty)
    [s.direction.HasOrthogonalProjection] (q : P) : s :=
  ⟨s.direction.starProjection (q -ᵥ hs.some) +ᵥ hs.some,
    AffineSubspace.vadd_mem_of_mem_direction (Submodule.starProjection_apply_mem _ _) hs.some_mem⟩

/-- Definitional unfolding of the ambient point of `PaperLib.EuclideanGeometry.orthProj`. -/
theorem orthProj_def (s : AffineSubspace ℝ P) (hs : (s : Set P).Nonempty)
    [s.direction.HasOrthogonalProjection] (q : P) :
    (orthProj s hs q : P) = s.direction.starProjection (q -ᵥ hs.some) +ᵥ hs.some := by
  unfold orthProj; rfl

/-- The orthogonal projection `orthProj s hs q` lies in `s`. -/
theorem orthProj_mem (s : AffineSubspace ℝ P) (hs : (s : Set P).Nonempty)
    [s.direction.HasOrthogonalProjection] (q : P) : (orthProj s hs q : P) ∈ s :=
        (orthProj s hs q).property

/-- Evaluating `orthProj s hs q` using any basepoint `x₀ ∈ s`. -/
theorem orthProj_apply_mem (s : AffineSubspace ℝ P) (hs : (s : Set P).Nonempty)
    [s.direction.HasOrthogonalProjection] {x₀ : P} (hx₀ : x₀ ∈ s) (q : P) :
    (orthProj s hs q : P) = s.direction.starProjection (q -ᵥ x₀) +ᵥ x₀ := by
  rw [orthProj_def, vadd_eq_vadd_iff_sub_eq_vsub, ← map_sub, vsub_sub_vsub_cancel_left]
  exact Submodule.starProjection_eq_self_iff.mpr (s.vsub_mem_direction hs.some_mem hx₀)

/-- The residual `q -ᵥ orthProj s hs q` belongs to `s.directionᗮ`. -/
theorem vsub_orthProj_mem_direction_orthogonal (s : AffineSubspace ℝ P) (hs : (s : Set P).Nonempty)
    [s.direction.HasOrthogonalProjection] (q : P) :
    q -ᵥ (orthProj s hs q : P) ∈ s.directionᗮ := by
  rw [orthProj_def, vsub_vadd_eq_vsub_sub]; exact Submodule.sub_starProjection_mem_orthogonal _

/-- For any basepoint `x₀ ∈ s`, the residual `q -ᵥ orthProj s hs q` equals
`s.directionᗮ.starProjection (q -ᵥ x₀)`. -/
theorem vsub_orthProj_eq_starProjection (s : AffineSubspace ℝ P) (hs : (s : Set P).Nonempty)
    [s.direction.HasOrthogonalProjection] {x₀ : P} (hx₀ : x₀ ∈ s) (q : P) :
    q -ᵥ (orthProj s hs q : P) = s.directionᗮ.starProjection (q -ᵥ x₀) := by
  rw [orthProj_apply_mem s hs hx₀, vsub_vadd_eq_vsub_sub, Submodule.starProjection_orthogonal_val]

/-- Characteristic property of `orthProj s hs q`. -/
theorem coe_orthProj_eq_iff_mem (s : AffineSubspace ℝ P) (hs : (s : Set P).Nonempty)
    [s.direction.HasOrthogonalProjection] {q y : P} :
    (orthProj s hs q : P) = y ↔ y ∈ s ∧ q -ᵥ y ∈ s.directionᗮ := by
  constructor
  · rintro rfl; exact ⟨orthProj_mem s hs q, vsub_orthProj_mem_direction_orthogonal s hs q⟩
  · rintro ⟨hys, hqy⟩
    rw [orthProj_apply_mem s hs hys,
      (Submodule.starProjection_apply_eq_zero_iff s.direction).mpr hqy, zero_vadd]

/-- A point equals its orthogonal projection onto `s` if and only if it belongs to `s`. -/
@[simp]
theorem orthProj_eq_self_iff (s : AffineSubspace ℝ P) (hs : (s : Set P).Nonempty)
    [s.direction.HasOrthogonalProjection] {q : P} : (orthProj s hs q : P) = q ↔ q ∈ s := by
  rw [coe_orthProj_eq_iff_mem, vsub_self, and_iff_left (Submodule.zero_mem _)]

/-- The orthogonal residual `q -ᵥ orthProj s hs q` vanishes if and only if `q ∈ s`. -/
theorem vsub_orthProj_eq_zero_iff (s : AffineSubspace ℝ P) (hs : (s : Set P).Nonempty)
    [s.direction.HasOrthogonalProjection] {q : P} : q -ᵥ (orthProj s hs q : P) = 0 ↔ q ∈ s := by
  rw [vsub_eq_zero_iff_eq, eq_comm, orthProj_eq_self_iff]

/-- Compatibility with Mathlib's `Affine.Simplex.orthogonalProjectionSpan`. -/
theorem orthProj_eq_orthogonalProjectionSpan {n : ℕ} (t : Affine.Simplex ℝ P n) (q : P) :
    (orthProj (affineSpan ℝ (Set.range t.points))
      ⟨t.points 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ q : P) =
      (t.orthogonalProjectionSpan q : P) := by
  symm
  exact _root_.EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem.mpr
    ⟨orthProj_mem _ _ q, vsub_orthProj_mem_direction_orthogonal _ _ q⟩

end General

section FacetHyperplane

private lemma card_facetIdx {d : ℕ} (r : Fin (d + 1)) :
    Fintype.card {j : Fin (d + 1) // j ≠ r} = d := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have h1 : Fintype.card {j : Fin (d + 1) // j = r} = 1 := Fintype.card_unique
  omega

/-- When `1 ≤ d`, the affine span of the facet `{j : Fin (d + 1) // j ≠ r}` is nonempty. -/
theorem facetSpan_nonempty {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1)) :
    (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc) :
      Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (by rw [card_facetIdx]; omega :
    0 < Fintype.card {j : Fin (d + 1) // j ≠ r})
  exact ⟨p j₀.val.castSucc, subset_affineSpan ℝ _ ⟨j₀, rfl⟩⟩

/-- An affinely independent facet `fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.1.castSucc` in
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) spans an affine subspace of dimension `d - 1`. -/
theorem finrank_direction_facetSpan {d : ℕ} (hd : 1 ≤ d)
    {p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {r : Fin (d + 1)}
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    Module.finrank ℝ
        (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)).direction =
      d - 1 := by
  rw [direction_affineSpan]; exact hind.finrank_vectorSpan (by rw [card_facetIdx]; omega)

/-- The orthogonal complement of the affine hull of `d` affinely independent points in
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) is `1`-dimensional. -/
theorem finrank_orthogonal_facetSpan {d : ℕ} (hd : 1 ≤ d)
    {p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {r : Fin (d + 1)}
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    Module.finrank ℝ
        (affineSpan ℝ (Set.range fun j : {j : Fin (d +
            1) // j ≠ r} ↦ p j.val.castSucc)).directionᗮ =
      1 := by
  have hadd :=
    (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦
      p j.val.castSucc)).direction.finrank_add_finrank_orthogonal
  rw [finrank_direction_facetSpan hd hind, finrank_euclideanSpace_fin] at hadd; omega

/-- There exists a nonzero normal vector in the orthogonal complement of an affinely independent
facet hyperplane in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`). -/
theorem exists_nonzero_orthogonal_facetSpan {d : ℕ} (hd : 1 ≤ d)
    {p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} {r : Fin (d + 1)}
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    ∃ ν : EuclideanSpace ℝ (Fin d),
      ν ∈ (affineSpan ℝ
        (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)).directionᗮ ∧
      ν ≠ 0 := by
  obtain ⟨v, hv_ne, _⟩ := finrank_eq_one_iff'.mp (finrank_orthogonal_facetSpan hd hind)
  exact ⟨v.val, v.property, fun h ↦ hv_ne (Subtype.ext h)⟩

end FacetHyperplane

end AffineOrthProj

/-! ### 3. Half-space sign characterization (Alexandrov's half-space lemma) -/

section HalfSpaceSeparation

/-- Sign of `cayleyMengerQuadU` for an affinely independent facet of `d` points in
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`): `0 < (-1 : ℝ) ^ (d + 1) * cayleyMengerQuadU z r`. -/
theorem sign_cayleyMengerQuadU_of_affineIndependent {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    0 < (-1 : ℝ) ^ (d + 1) * cayleyMengerQuadU (fun i j ↦ dist (p i) (p j) ^ 2) r := by
  let ι := {j : Fin (d + 1) // j ≠ r}
  have hcard : Fintype.card ι = (d - 1) + 1 := by rw [card_facetIdx]; omega
  obtain ⟨j₁⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let z_ι : ι → ι → ℝ := fun a b ↦ dist (p a.val.castSucc) (p b.val.castSucc) ^ 2
  have hz_diag : ∀ a : ι, z_ι a a = 0 := fun a ↦ by simp [z_ι]
  have hz_symm : ∀ a b : ι, z_ι a b = z_ι b a := fun a b ↦ by simp [z_ι, dist_comm]
  have hcm := abstractCayleyMengerDet_eq_centeredGramMatrix_det hz_diag hz_symm j₁ hcard
  rw [show (d - 1) + 1 = d by omega] at hcm
  have hgram : centeredGramMatrix z_ι j₁ =
      Matrix.gram ℝ (fun a : {a : ι // a ≠ j₁} ↦ p a.val.val.castSucc -ᵥ p j₁.val.castSucc) :=
    centeredGramMatrix_dist_sq_eq_gram (fun a : ι ↦ p a.val.castSucc) j₁
  have hli : LinearIndependent ℝ
      (fun a : {a : ι // a ≠ j₁} ↦ p a.val.val.castSucc -ᵥ p j₁.val.castSucc) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ (fun a : ι ↦ p a.val.castSucc) j₁).mp hind
  have hdet_pos : 0 < (centeredGramMatrix z_ι j₁).det := by
    rw [hgram]; exact (Matrix.posDef_gram_of_linearIndependent hli).det_pos
  have hu : cayleyMengerQuadU (fun i j ↦ dist (p i) (p j) ^ 2) r =
      (-1 : ℝ) ^ (d + 1) * 2 ^ (d - 1) * (centeredGramMatrix z_ι j₁).det := by
    rw [cayleyMengerQuadU_def]; change -abstractCayleyMengerDet z_ι = _; rw [hcm, pow_succ']; ring
  rw [hu, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num; positivity

/-- When `d` is even (`1 ≤ d`) and the facet is affinely independent, `cayleyMengerQuadU < 0`. -/
theorem cayleyMengerQuadU_neg_of_even {d : ℕ} (hd : 1 ≤ d) (heven : Even d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    cayleyMengerQuadU (fun i j ↦ dist (p i) (p j) ^ 2) r < 0 := by
  have hpos := sign_cayleyMengerQuadU_of_affineIndependent hd p r hind
  rw [pow_succ', heven.neg_one_pow, mul_one] at hpos; linarith

/-- When `d` is odd (`1 ≤ d`) and the facet is affinely independent, `0 < cayleyMengerQuadU`. -/
theorem cayleyMengerQuadU_pos_of_odd {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    0 < cayleyMengerQuadU (fun i j ↦ dist (p i) (p j) ^ 2) r := by
  have hpos := sign_cayleyMengerQuadU_of_affineIndependent hd p r hind
  rw [pow_succ', hodd.neg_one_pow, mul_neg_one, neg_neg, one_mul] at hpos; exact hpos

private def facetSplitEquiv {d : ℕ} (r : Fin (d + 1))
    (j₁ : {j : Fin (d + 1) // j ≠ r}) :
    {a : {j : Fin (d + 1) // j ≠ r} // a ≠ j₁} ⊕ Fin 2 ≃
      {i : Fin (d + 2) // i ≠ j₁.val.castSucc} where
  toFun := Sum.elim
    (fun a ↦ ⟨a.val.val.castSucc, fun h ↦ a.property (Subtype.ext (Fin.castSucc_injective _ h))⟩)
    (fun c ↦ if c = 0 then
        ⟨r.castSucc, fun h ↦ j₁.property (Fin.castSucc_injective _ h).symm⟩
      else
        ⟨Fin.last (d + 1), fun h ↦ (Fin.castSucc_ne_last j₁.val).symm h⟩)
  invFun := fun x ↦
    if hlast : x.val = Fin.last (d + 1) then Sum.inr 1
    else
      let j : Fin (d + 1) := x.val.castPred hlast
      if hjr : j = r then Sum.inr 0
      else Sum.inl ⟨⟨j, hjr⟩, fun h ↦ x.property (by
        rw [← Fin.castSucc_castPred x.val hlast]
        exact congrArg (Fin.castSucc ∘ Subtype.val) h)⟩
  left_inv := fun x ↦ by
    rcases x with a | c
    · have ha_last : a.val.val.castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
      simp only [Sum.elim_inl, ha_last, ↓reduceDIte, Fin.castPred_castSucc, a.val.property,
          Subtype.coe_eta]
    · fin_cases c <;> simp [Fin.castSucc_ne_last]
  right_inv := fun x ↦ by
    by_cases hlast : x.val = Fin.last (d + 1)
    · simp only [hlast, ↓reduceDIte, Sum.elim_inr, one_ne_zero, ↓reduceIte]
      exact Subtype.ext hlast.symm
    · simp only [hlast, ↓reduceDIte]
      split_ifs with hjr <;> [exact Subtype.ext (by simp [← hjr, Fin.castSucc_castPred]);
        exact Subtype.ext (by simp [Fin.castSucc_castPred])]

private lemma facetSplitEquiv_inl {d : ℕ} (r : Fin (d + 1)) (j₁ : {j : Fin (d + 1) // j ≠ r})
    (a : {a : {j : Fin (d + 1) // j ≠ r} // a ≠ j₁}) :
    (facetSplitEquiv r j₁ (Sum.inl a)).val = a.val.val.castSucc := rfl

private lemma facetSplitEquiv_inr_val {d : ℕ} (r : Fin (d + 1)) (j₁ : {j : Fin (d + 1) // j ≠ r})
    (c : Fin 2) :
    (facetSplitEquiv r j₁ (Sum.inr c)).val = if c = 0 then r.castSucc else Fin.last (d + 1) := by
  fin_cases c <;> rfl

private lemma centered_dist_sq_eq_inner {d : ℕ}
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (i₀ a b : Fin (d + 2)) :
    (dist (p i₀) (p a) ^ 2 + dist (p i₀) (p b) ^ 2 - dist (p a) (p b) ^ 2) / 2 =
      ⟪p a -ᵥ p i₀, p b -ᵥ p i₀⟫ := by
  rw [dist_comm (p i₀) (p a), dist_comm (p i₀) (p b),
    dist_eq_norm_vsub (EuclideanSpace ℝ (Fin d)), dist_eq_norm_vsub (EuclideanSpace ℝ (Fin d)),
    dist_eq_norm_vsub (EuclideanSpace ℝ (Fin d)),
    show p a -ᵥ p b = (p a -ᵥ p i₀) - (p b -ᵥ p i₀) by simp, norm_sub_sq_real]
  ring

private lemma fin_two_cases (c : Fin 2) : c = 0 ∨ c = 1 := by fin_cases c <;> simp

private lemma submatrix_centeredGramMatrix_update_eq {d : ℕ}
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (j₁ : {j : Fin (d + 1) // j ≠ r}) (t : ℝ) :
    let i₀ := j₁.val.castSucc
    let z := fun i j ↦ dist (p i) (p j) ^ 2
    let v : {a : {j : Fin (d + 1) // j ≠ r} // a ≠ j₁} → EuclideanSpace ℝ (Fin d) :=
      fun a ↦ p a.val.val.castSucc -ᵥ p i₀
    let w : Fin 2 → EuclideanSpace ℝ (Fin d) :=
      ![p r.castSucc -ᵥ p i₀, p (Fin.last (d + 1)) -ᵥ p i₀]
    let B := Matrix.gram ℝ v
    let C : Matrix {a : {j : Fin (d + 1) // j ≠ r} // a ≠ j₁} (Fin 2) ℝ :=
      Matrix.of fun a c ↦ ⟪v a, w c⟫
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun c₁ c₂ ↦
        ⟪w c₁, w c₂⟫ + if c₁ = c₂ then 0 else (z r.castSucc (Fin.last (d + 1)) - t) / 2
    (centeredGramMatrix (cayleyMengerUpdate z r t) i₀).submatrix
        (facetSplitEquiv r j₁) (facetSplitEquiv r j₁) =
      Matrix.fromBlocks B C Cᵀ D := by
  intro i₀ z v w B C D
  have hi₀_r : i₀ ≠ r.castSucc := Fin.castSucc_injective _ |>.ne j₁.property
  have hi₀_l : i₀ ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
  have hrl : Fin.last (d + 1) ≠ r.castSucc := (Fin.castSucc_ne_last r).symm
  have ht₀ : z r.castSucc (Fin.last (d + 1)) = ‖w 0 - w 1‖ ^ 2 := by
    simp [z, w, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin d))]
  have h01 : ⟪w 0, w 1⟫ = (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 - z r.castSucc (Fin.last (d + 1))) / 2 := by
    rw [ht₀, norm_sub_sq_real]; ring
  have hn0 : z i₀ r.castSucc = ‖w 0‖ ^ 2 := by
    rw [show z i₀ r.castSucc = dist (p i₀) (p r.castSucc) ^ 2 from rfl,
      dist_comm, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin d))]; rfl
  have hn1 : z i₀ (Fin.last (d + 1)) = ‖w 1‖ ^ 2 := by
    rw [show z i₀ (Fin.last (d + 1)) = dist (p i₀) (p (Fin.last (d + 1))) ^ 2 from rfl,
      dist_comm, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin d))]; rfl
  have hw0 : w 0 = p r.castSucc -ᵥ p i₀ := rfl
  have hw1 : w 1 = p (Fin.last (d + 1)) -ᵥ p i₀ := rfl
  ext x y
  rcases x with a | c₁ <;> rcases y with b | c₂
  · have ha_l : a.val.val.castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
    have hb_l : b.val.val.castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
    rw [Matrix.submatrix_apply, centeredGramMatrix_apply, Matrix.fromBlocks_apply₁₁,
      facetSplitEquiv_inl, facetSplitEquiv_inl,
      cayleyMengerUpdate_apply_of_ne z r t (by simp [ha_l, hi₀_l]),
      cayleyMengerUpdate_apply_of_ne z r t (by simp [hb_l, hi₀_l]),
      cayleyMengerUpdate_apply_of_ne z r t (by simp [ha_l, hb_l])]
    exact centered_dist_sq_eq_inner p i₀ a.val.val.castSucc b.val.val.castSucc
  · have ha_r : a.val.val.castSucc ≠ r.castSucc := Fin.castSucc_injective _ |>.ne a.val.property
    have ha_l : a.val.val.castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
    rw [Matrix.submatrix_apply, centeredGramMatrix_apply, Matrix.fromBlocks_apply₁₂,
      facetSplitEquiv_inl, facetSplitEquiv_inr_val]
    rcases fin_two_cases c₂ with rfl | rfl
    · change (cayleyMengerUpdate z r t i₀ a.val.val.castSucc +
        cayleyMengerUpdate z r t i₀ r.castSucc -
          cayleyMengerUpdate z r t a.val.val.castSucc r.castSucc) / 2 = ⟪v a, w 0⟫
      rw [cayleyMengerUpdate_apply_of_ne z r t (by simp [ha_l, hi₀_l]),
        cayleyMengerUpdate_apply_of_ne z r t (by simp [hi₀_l]),
        cayleyMengerUpdate_apply_of_ne z r t (by simp [ha_l]), hw0]
      exact centered_dist_sq_eq_inner p i₀ a.val.val.castSucc r.castSucc
    · change (cayleyMengerUpdate z r t i₀ a.val.val.castSucc +
          cayleyMengerUpdate z r t i₀ (Fin.last (d + 1)) -
          cayleyMengerUpdate z r t a.val.val.castSucc (Fin.last (d + 1))) / 2 = ⟪v a, w 1⟫
      rw [cayleyMengerUpdate_apply_of_ne z r t (by simp [ha_l, hi₀_l]),
        cayleyMengerUpdate_apply_of_ne z r t (by simp [hi₀_r, hrl]),
        cayleyMengerUpdate_apply_of_ne z r t (by simp [ha_r]), hw1]
      exact centered_dist_sq_eq_inner p i₀ a.val.val.castSucc (Fin.last (d + 1))
  · have hb_r : b.val.val.castSucc ≠ r.castSucc := Fin.castSucc_injective _ |>.ne b.val.property
    have hb_l : b.val.val.castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last _
    rw [Matrix.submatrix_apply, centeredGramMatrix_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.transpose_apply, facetSplitEquiv_inl, facetSplitEquiv_inr_val]
    rcases fin_two_cases c₁ with rfl | rfl
    · change (cayleyMengerUpdate z r t i₀ r.castSucc +
        cayleyMengerUpdate z r t i₀ b.val.val.castSucc -
          cayleyMengerUpdate z r t r.castSucc b.val.val.castSucc) / 2 = ⟪v b, w 0⟫
      rw [cayleyMengerUpdate_apply_of_ne z r t (by simp [hi₀_l]),
        cayleyMengerUpdate_apply_of_ne z r t (by simp [hb_l, hi₀_l]),
        cayleyMengerUpdate_apply_of_ne z r t (by simp [hb_l]), hw0,
        centered_dist_sq_eq_inner p i₀ r.castSucc b.val.val.castSucc, real_inner_comm]
    · change (cayleyMengerUpdate z r t i₀ (Fin.last (d + 1)) +
          cayleyMengerUpdate z r t i₀ b.val.val.castSucc -
          cayleyMengerUpdate z r t (Fin.last (d + 1)) b.val.val.castSucc) / 2 = ⟪v b, w 1⟫
      rw [cayleyMengerUpdate_apply_of_ne z r t (by simp [hi₀_r, hrl]),
        cayleyMengerUpdate_apply_of_ne z r t (by simp [hb_l, hi₀_l]),
        cayleyMengerUpdate_apply_of_ne z r t (by simp [hb_r]), hw1,
        centered_dist_sq_eq_inner p i₀ (Fin.last (d + 1)) b.val.val.castSucc, real_inner_comm]
  · rw [Matrix.submatrix_apply, centeredGramMatrix_apply, Matrix.fromBlocks_apply₂₂,
      facetSplitEquiv_inr_val, facetSplitEquiv_inr_val]
    rcases fin_two_cases c₁ with rfl | rfl <;> rcases fin_two_cases c₂ with rfl | rfl
    · change (cayleyMengerUpdate z r t i₀ r.castSucc + cayleyMengerUpdate z r t i₀ r.castSucc -
          cayleyMengerUpdate z r t r.castSucc r.castSucc) / 2 = ⟪w 0, w 0⟫ + 0
      rw [cayleyMengerUpdate_apply_of_ne z r t (by simp [hi₀_l]),
        cayleyMengerUpdate_diag_zero (fun i ↦ by simp [z]) r t r.castSucc, hn0,
        real_inner_self_eq_norm_sq]
      ring
    · change (cayleyMengerUpdate z r t i₀ r.castSucc +
          cayleyMengerUpdate z r t i₀ (Fin.last (d + 1)) -
          cayleyMengerUpdate z r t r.castSucc (Fin.last (d + 1))) / 2 =
        ⟪w 0, w 1⟫ + (z r.castSucc (Fin.last (d + 1)) - t) / 2
      rw [cayleyMengerUpdate_apply_of_ne z r t (by simp [hi₀_l]),
        cayleyMengerUpdate_apply_of_ne z r t (by simp [hi₀_r, hrl]),
        cayleyMengerUpdate_castSucc_last, hn0, hn1, h01]
      ring
    · change (cayleyMengerUpdate z r t i₀ (Fin.last (d + 1)) +
          cayleyMengerUpdate z r t i₀ r.castSucc -
          cayleyMengerUpdate z r t (Fin.last (d + 1)) r.castSucc) / 2 =
        ⟪w 1, w 0⟫ + (z r.castSucc (Fin.last (d + 1)) - t) / 2
      rw [cayleyMengerUpdate_apply_of_ne z r t (by simp [hi₀_r, hrl]),
        cayleyMengerUpdate_apply_of_ne z r t (by simp [hi₀_l]),
        cayleyMengerUpdate_last_castSucc, hn0, hn1, real_inner_comm, h01]
      ring
    · change (cayleyMengerUpdate z r t i₀ (Fin.last (d + 1)) +
          cayleyMengerUpdate z r t i₀ (Fin.last (d + 1)) -
          cayleyMengerUpdate z r t (Fin.last (d + 1)) (Fin.last (d + 1))) / 2 = ⟪w 1, w 1⟫ + 0
      rw [cayleyMengerUpdate_apply_of_ne z r t (by simp [hi₀_r, hrl]),
        cayleyMengerUpdate_diag_zero (fun i ↦ by simp [z]) r t (Fin.last (d + 1)), hn1,
        real_inner_self_eq_norm_sq]
      ring

private lemma schur_complement_gram_facet {d : ℕ}
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (j₁ : {j : Fin (d + 1) // j ≠ r})
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    let H := affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)
    let i₀ := j₁.val.castSucc
    let v : {a : {j : Fin (d + 1) // j ≠ r} // a ≠ j₁} → EuclideanSpace ℝ (Fin d) :=
      fun a ↦ p a.val.val.castSucc -ᵥ p i₀
    let w : Fin 2 → EuclideanSpace ℝ (Fin d) :=
      ![p r.castSucc -ᵥ p i₀, p (Fin.last (d + 1)) -ᵥ p i₀]
    let B := Matrix.gram ℝ v
    let C : Matrix {a : {j : Fin (d + 1) // j ≠ r} // a ≠ j₁} (Fin 2) ℝ :=
      Matrix.of fun a c ↦ ⟪v a, w c⟫
    ∀ c₁ c₂ : Fin 2,
      ⟪w c₁, w c₂⟫ - (Cᵀ * B⁻¹ * C) c₁ c₂ =
        ⟪H.directionᗮ.starProjection (w c₁), H.directionᗮ.starProjection (w c₂)⟫ := by
  intro H i₀ v w B C c₁ c₂
  have hli : LinearIndependent ℝ v :=
    (affineIndependent_iff_linearIndependent_vsub ℝ
      (fun a : {j : Fin (d + 1) // j ≠ r} ↦ p a.val.castSucc) j₁).mp hind
  have hB_pd : B.PosDef := Matrix.posDef_gram_of_linearIndependent hli
  have hspan_v : H.direction = Submodule.span ℝ (Set.range v) := by
    rw [show H = affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)
        from rfl,
      direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ _ j₁]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩; by_cases hj : j = j₁ <;>
        [exact (hj ▸ by simp); exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩]
    · rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨a.val, rfl⟩
  let π : Fin 2 → EuclideanSpace ℝ (Fin d) := fun c ↦ H.direction.starProjection (w c)
  have hα_exists : ∀ c : Fin 2,
      ∃ α : {a : {j : Fin (d + 1) // j ≠ r} // a ≠ j₁} → ℝ, π c = ∑ a, α a • v a := by
    intro c
    have hm : π c ∈ Submodule.span ℝ (Set.range v) := by
      rw [← hspan_v]; exact Submodule.starProjection_apply_mem H.direction (w c)
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm; exact ⟨c', hc'.symm⟩
  choose α hα using hα_exists
  have hinner_proj (c : Fin 2) (a : {a : {j : Fin (d + 1) // j ≠ r} // a ≠ j₁}) :
      ⟪v a, w c⟫ = ⟪v a, π c⟫ := by
    have horth := Submodule.starProjection_inner_eq_zero (K := H.direction) (w c) (v a)
      (by rw [hspan_v]; exact Submodule.subset_span ⟨a, rfl⟩)
    have horth' : ⟪v a, w c - H.direction.starProjection (w c)⟫ = 0 := by
      rw [real_inner_comm]; exact horth
    rw [inner_sub_right] at horth'
    change ⟪v a, w c⟫ - ⟪v a, π c⟫ = 0 at horth'
    linarith
  have hB_mul_α (c : Fin 2) (b : {a : {j : Fin (d + 1) // j ≠ r} // a ≠ j₁}) :
      (B *ᵥ α c) b = C b c := by
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ a, B b a * α c a = ⟪v b, ∑ a, α c a • v a⟫ := by
      simp only [B, Matrix.gram_apply, inner_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum, ← hα c]; exact (hinner_proj c b).symm
  have hinv_C (a : {a : {j : Fin (d + 1) // j ≠ r} // a ≠ j₁}) (c : Fin 2) :
      (B⁻¹ * C) a c = α c a := by
    have hcol : (fun b ↦ C b c) = B *ᵥ α c := funext fun b ↦ (hB_mul_α c b).symm
    have hmul : (B⁻¹ * C) a c = (B⁻¹ *ᵥ (fun b ↦ C b c)) a := by
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
    rw [hmul, hcol, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB_pd.det_pos.ne'), Matrix.one_mulVec]
  have hCtBC : (Cᵀ * B⁻¹ * C) c₁ c₂ = ⟪π c₁, π c₂⟫ := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hstep : ∑ a, Cᵀ c₁ a * (B⁻¹ * C) a c₂ = ∑ a, ⟪v a, π c₁⟫ * α c₂ a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.transpose_apply, hinv_C]; dsimp [C]; rw [hinner_proj c₁ a]
    rw [hstep, show ∑ a, ⟪v a, π c₁⟫ * α c₂ a = ⟪∑ a, α c₂ a • v a, π c₁⟫ by
      rw [sum_inner]; exact Finset.sum_congr rfl fun a _ ↦ by rw [real_inner_smul_left]; ring,
      ← hα c₂, real_inner_comm]
  rw [hCtBC]
  let u₁ := H.directionᗮ.starProjection (w c₁)
  let u₂ := H.directionᗮ.starProjection (w c₂)
  have h1 : w c₁ = π c₁ + u₁ := by
    rw [show u₁ = w c₁ - π c₁ from Submodule.starProjection_orthogonal_val (K := H.direction) _]
    abel
  have h2 : w c₂ = π c₂ + u₂ := by
    rw [show u₂ = w c₂ - π c₂ from Submodule.starProjection_orthogonal_val (K := H.direction) _]
    abel
  have ho₁ : ⟪π c₁, u₂⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
    (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)
  have ho₂ : ⟪u₁, π c₂⟫ = 0 := Submodule.inner_left_of_mem_orthogonal
    (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)
  conv_lhs => rw [h1, h2]
  simp only [inner_add_left, inner_add_right, ho₁, ho₂]; ring

/-- **Alexandrov derivative–inner-product identity (star-projection form).**
For any affinely independent facet of `d` points in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) and any
basepoint `x₀ ∈ H`, `cayleyMengerDerivative z r = -4 * cayleyMengerQuadU z r * ⟪u₀, u₁⟫` where
`u₀, u₁` are the orthogonal-complement projections of `p r.castSucc -ᵥ x₀` and
`p (Fin.last (d + 1)) -ᵥ x₀`. -/
theorem cayleyMengerDerivative_eq_neg_four_mul_inner_starProjection {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    cayleyMengerDerivative (fun i j ↦ dist (p i) (p j) ^ 2) r =
      -4 * cayleyMengerQuadU (fun i j ↦ dist (p i) (p j) ^ 2) r *
        ⟪(affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦
            p j.val.castSucc)).directionᗮ.starProjection (p r.castSucc -ᵥ x₀),
          (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦
            p j.val.castSucc)).directionᗮ.starProjection (p (Fin.last (d + 1)) -ᵥ x₀)⟫ := by
  let H := affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)
  let ι := {j : Fin (d + 1) // j ≠ r}
  have hcard_ι : Fintype.card ι = d := card_facetIdx r
  obtain ⟨j₁⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let i₀ : Fin (d + 2) := j₁.val.castSucc
  have hi₀_mem : p i₀ ∈ H := subset_affineSpan ℝ _ ⟨j₁, rfl⟩
  let z : Fin (d + 2) → Fin (d + 2) → ℝ := fun i j ↦ dist (p i) (p j) ^ 2
  have hz_diag : ∀ i, z i i = 0 := fun i ↦ by simp [z]
  have hz_symm : ∀ i j, z i j = z j i := fun i j ↦ by simp [z, dist_comm]
  let v : {a : ι // a ≠ j₁} → EuclideanSpace ℝ (Fin d) := fun a ↦ p a.val.val.castSucc -ᵥ p i₀
  let w : Fin 2 → EuclideanSpace ℝ (Fin d) :=
    ![p r.castSucc -ᵥ p i₀, p (Fin.last (d + 1)) -ᵥ p i₀]
  let B := Matrix.gram ℝ v
  let C : Matrix {a : ι // a ≠ j₁} (Fin 2) ℝ := Matrix.of fun a c ↦ ⟪v a, w c⟫
  let t₀ : ℝ := z r.castSucc (Fin.last (d + 1))
  let D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun c₁ c₂ ↦ ⟪w c₁, w c₂⟫ + if c₁ = c₂ then 0 else (t₀ - t) / 2
  have hB_pd : B.PosDef := Matrix.posDef_gram_of_linearIndependent
    ((affineIndependent_iff_linearIndependent_vsub ℝ (fun a : ι ↦ p a.val.castSucc) j₁).mp hind)
  let invB : Invertible B := hB_pd.isUnit.invertible
  let u : Fin 2 → EuclideanSpace ℝ (Fin d) := fun c ↦ H.directionᗮ.starProjection (w c)
  have hschur := schur_complement_gram_facet p r j₁ hind
  have hu_base (q : EuclideanSpace ℝ (Fin d)) :
      H.directionᗮ.starProjection (q -ᵥ p i₀) = H.directionᗮ.starProjection (q -ᵥ x₀) := by
    have hzero : H.directionᗮ.starProjection (x₀ -ᵥ p i₀) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff H.directionᗮ).mpr
        (by rw [Submodule.orthogonal_orthogonal]; exact H.vsub_mem_direction hx₀ hi₀_mem)
    rw [show q -ᵥ p i₀ = (q -ᵥ x₀) + (x₀ -ᵥ p i₀) by simp, map_add, hzero, add_zero]
  have hu₀_eq : u 0 = H.directionᗮ.starProjection (p r.castSucc -ᵥ x₀) := hu_base (p r.castSucc)
  have hu₁_eq : u 1 = H.directionᗮ.starProjection (p (Fin.last (d + 1)) -ᵥ x₀) :=
    hu_base (p (Fin.last (d + 1)))
  have hdet_t (t : ℝ) :
      abstractCayleyMengerDet (cayleyMengerUpdate z r t) =
        (-1 : ℝ) ^ (d + 2) * 2 ^ (d + 1) * B.det *
          (‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 - (⟪u 0, u 1⟫ + (t₀ - t) / 2) ^ 2) := by
    rw [abstractCayleyMengerDet_eq_centeredGramMatrix_det
        (cayleyMengerUpdate_diag_zero hz_diag r t) (cayleyMengerUpdate_symm hz_symm r t) i₀
        (Fintype.card_fin (d + 2)),
      ← Matrix.det_submatrix_equiv_self (facetSplitEquiv r j₁),
      submatrix_centeredGramMatrix_update_eq p r j₁ t, Matrix.det_fromBlocks₁₁,
      Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_two]
    have hs00 : (D t - Cᵀ * B⁻¹ * C) 0 0 = ‖u 0‖ ^ 2 := by
      simp only [Matrix.sub_apply, D, Matrix.of_apply, ↓reduceIte, add_zero]
      rw [hschur 0 0, real_inner_self_eq_norm_sq]
    have hs11 : (D t - Cᵀ * B⁻¹ * C) 1 1 = ‖u 1‖ ^ 2 := by
      simp only [Matrix.sub_apply, D, Matrix.of_apply, ↓reduceIte, add_zero]
      rw [hschur 1 1, real_inner_self_eq_norm_sq]
    have hs01 : (D t - Cᵀ * B⁻¹ * C) 0 1 = ⟪u 0, u 1⟫ + (t₀ - t) / 2 := by
      simp only [Matrix.sub_apply, D, Matrix.of_apply, zero_ne_one, ↓reduceIte]
      have h := hschur 0 1; dsimp [u, B, C, w, v, i₀] at h ⊢; linarith
    have hs10 : (D t - Cᵀ * B⁻¹ * C) 1 0 = ⟪u 0, u 1⟫ + (t₀ - t) / 2 := by
      simp only [Matrix.sub_apply, D, Matrix.of_apply, one_ne_zero, ↓reduceIte]
      have h := hschur 1 0; dsimp [u, B, C, w, v, i₀] at h ⊢
      rw [real_inner_comm (H.directionᗮ.starProjection _) (H.directionᗮ.starProjection _)] at h
      linarith
    rw [hs00, hs11, hs01, hs10]; ring
  have hB_eq_facet : B = centeredGramMatrix (fun a b : ι ↦ z a.val.castSucc b.val.castSucc) j₁ :=
    (centeredGramMatrix_dist_sq_eq_gram (fun a : ι ↦ p a.val.castSucc) j₁).symm
  have hU_eq : cayleyMengerQuadU z r = (-1 : ℝ) ^ (d + 1) * 2 ^ (d - 1) * B.det := by
    rw [cayleyMengerQuadU_def, hB_eq_facet, abstractCayleyMengerDet_eq_centeredGramMatrix_det
      (fun a : ι ↦ hz_diag a.val.castSucc) (fun a b : ι ↦ hz_symm a.val.castSucc b.val.castSucc) j₁
      (by omega : Fintype.card ι = (d - 1) + 1), show (d - 1) + 1 = d by omega, pow_succ']
    ring
  have hK_eq : (-1 : ℝ) ^ (d + 2) * 2 ^ (d + 1) * B.det = -4 * cayleyMengerQuadU z r := by
    rw [hU_eq, show d + 2 = (d + 1) + 1 from rfl, pow_succ',
      show (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ ((d - 1) + 2) by congr 1; omega, pow_add]
    norm_num; ring
  have hV_eq : cayleyMengerQuadV z r = -4 * cayleyMengerQuadU z r * (⟪u 0, u 1⟫ + t₀ / 2) := by
    rw [cayleyMengerQuadV_def, hdet_t 1, hdet_t (-1), hK_eq]; ring
  rw [cayleyMengerDerivative_def, hV_eq]
  change 2 * cayleyMengerQuadU z r * t₀ +
    -4 * cayleyMengerQuadU z r * (⟪u 0, u 1⟫ + t₀ / 2) =
    -4 * cayleyMengerQuadU z r *
      ⟪H.directionᗮ.starProjection (p r.castSucc -ᵥ x₀),
        H.directionᗮ.starProjection (p (Fin.last (d + 1)) -ᵥ x₀)⟫
  rw [← hu₀_eq, ← hu₁_eq]; ring

/-- **Alexandrov derivative–inner-product identity.**
For any affinely independent facet `fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.1.castSucc` in
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), with facet hyperplane `H`,
`cayleyMengerDerivative z r = -4 * cayleyMengerQuadU z r * ⟪u₀, u₁⟫` where
`u₀ = p r.castSucc -ᵥ orthProj H _ (p r.castSucc)` and
`u₁ = p (Fin.last (d + 1)) -ᵥ orthProj H _ (p (Fin.last (d + 1)))`. -/
theorem cayleyMengerDerivative_eq_neg_four_mul_inner {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    cayleyMengerDerivative (fun i j ↦ dist (p i) (p j) ^ 2) r =
      -4 * cayleyMengerQuadU (fun i j ↦ dist (p i) (p j) ^ 2) r *
        ⟪p r.castSucc -ᵥ (orthProj
            (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
            (facetSpan_nonempty hd p r) (p r.castSucc) : EuclideanSpace ℝ (Fin d)),
          p (Fin.last (d + 1)) -ᵥ (orthProj
            (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
            (facetSpan_nonempty hd p r) (p (Fin.last (d + 1))) : EuclideanSpace ℝ (Fin d))⟫ := by
  let H := affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)
  let hH := facetSpan_nonempty hd p r
  rw [vsub_orthProj_eq_starProjection H hH hH.some_mem (p r.castSucc),
    vsub_orthProj_eq_starProjection H hH hH.some_mem (p (Fin.last (d + 1)))]
  exact cayleyMengerDerivative_eq_neg_four_mul_inner_starProjection hd p r hind hH.some_mem

private lemma neg_one_pow_mul_cayleyMengerDerivative_eq {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    let H := affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)
    let hH := facetSpan_nonempty hd p r
    let c := 4 * ((-1 : ℝ) ^ (d + 1) * cayleyMengerQuadU (fun i j ↦ dist (p i) (p j) ^ 2) r)
    0 < c ∧
      (-1 : ℝ) ^ d * cayleyMengerDerivative (fun i j ↦ dist (p i) (p j) ^ 2) r =
        c * ⟪p r.castSucc -ᵥ (orthProj H hH (p r.castSucc) : EuclideanSpace ℝ (Fin d)),
          p (Fin.last (d + 1)) -ᵥ
            (orthProj H hH (p (Fin.last (d + 1))) : EuclideanSpace ℝ (Fin d))⟫ := by
  have hsign := sign_cayleyMengerQuadU_of_affineIndependent hd p r hind
  refine ⟨by positivity, ?_⟩
  rw [cayleyMengerDerivative_eq_neg_four_mul_inner hd p r hind, pow_succ']; ring

/-- **Alexandrov half-space separation (same open half-space).**
`0 < (-1 : ℝ) ^ d * cayleyMengerDerivative z r ↔ 0 < ⟪u₀, u₁⟫`. -/
theorem neg_one_pow_mul_cayleyMengerDerivative_pos_iff {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    0 < (-1 : ℝ) ^ d * cayleyMengerDerivative (fun i j ↦ dist (p i) (p j) ^ 2) r ↔
      0 < ⟪p r.castSucc -ᵥ (orthProj
          (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
          (facetSpan_nonempty hd p r) (p r.castSucc) : EuclideanSpace ℝ (Fin d)),
        p (Fin.last (d + 1)) -ᵥ (orthProj
          (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
          (facetSpan_nonempty hd p r) (p (Fin.last (d + 1))) : EuclideanSpace ℝ (Fin d))⟫ := by
  obtain ⟨hc, hfac⟩ := neg_one_pow_mul_cayleyMengerDerivative_eq hd p r hind
  rw [hfac, mul_pos_iff_of_pos_left hc]

/-- **Alexandrov half-space separation (opposite open half-spaces).**
`(-1 : ℝ) ^ d * cayleyMengerDerivative z r < 0 ↔ ⟪u₀, u₁⟫ < 0`. -/
theorem neg_one_pow_mul_cayleyMengerDerivative_neg_iff {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    (-1 : ℝ) ^ d * cayleyMengerDerivative (fun i j ↦ dist (p i) (p j) ^ 2) r < 0 ↔
      ⟪p r.castSucc -ᵥ (orthProj
          (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
          (facetSpan_nonempty hd p r) (p r.castSucc) : EuclideanSpace ℝ (Fin d)),
        p (Fin.last (d + 1)) -ᵥ (orthProj
          (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
          (facetSpan_nonempty hd p r) (p (Fin.last (d + 1))) : EuclideanSpace ℝ (Fin d))⟫ < 0 := by
  obtain ⟨hc, hfac⟩ := neg_one_pow_mul_cayleyMengerDerivative_eq hd p r hind
  rw [hfac, mul_neg_iff]
  exact ⟨fun h ↦ h.elim And.right (fun ⟨_hc', _⟩ ↦ False.elim (by linarith)),
    fun h ↦ Or.inl ⟨hc, h⟩⟩

/-- **Alexandrov half-space separation (hyperplane incidence).**
For an affinely independent facet `H`, `cayleyMengerDerivative z r = 0` if and only if at least
one of `p r.castSucc` or `p (Fin.last (d + 1))` lies on `H`. -/
theorem cayleyMengerDerivative_eq_zero_iff {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    cayleyMengerDerivative (fun i j ↦ dist (p i) (p j) ^ 2) r = 0 ↔
      p r.castSucc ∈
          affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc) ∨
        p (Fin.last (d + 1)) ∈
          affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc) := by
  let H := affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)
  let hH := facetSpan_nonempty hd p r
  let u₀ := p r.castSucc -ᵥ (orthProj H hH (p r.castSucc) : EuclideanSpace ℝ (Fin d))
  let u₁ := p (Fin.last (d + 1)) -ᵥ
    (orthProj H hH (p (Fin.last (d + 1))) : EuclideanSpace ℝ (Fin d))
  have hsign := sign_cayleyMengerQuadU_of_affineIndependent hd p r hind
  have h4u_ne : (-4 : ℝ) * cayleyMengerQuadU (fun i j ↦ dist (p i) (p j) ^ 2) r ≠ 0 :=
    mul_ne_zero (by norm_num) (fun h ↦ by rw [h, mul_zero] at hsign; exact lt_irrefl 0 hsign)
  rw [cayleyMengerDerivative_eq_neg_four_mul_inner hd p r hind, mul_eq_zero, or_iff_right h4u_ne]
  obtain ⟨ν, hν_mem, hν_ne⟩ := exists_nonzero_orthogonal_facetSpan hd hind
  have hspan : H.directionᗮ = ℝ ∙ ν :=
    eq_span_singleton_of_mem_of_finrank_eq_one (finrank_orthogonal_facetSpan hd hind) hν_mem hν_ne
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ vsub_orthProj_mem_direction_orthogonal H hH (p r.castSucc))
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ vsub_orthProj_mem_direction_orthogonal H hH (p (Fin.last (d + 1))))
  have hinner : ⟪u₀, u₁⟫ = (c₀ * c₁) * ‖ν‖ ^ 2 := by
    rw [show u₀ = c₀ • ν from hc₀.symm, show u₁ = c₁ • ν from hc₁.symm,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  change ⟪u₀, u₁⟫ = 0 ↔ p r.castSucc ∈ H ∨ p (Fin.last (d + 1)) ∈ H
  rw [hinner, mul_eq_zero, or_iff_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν_ne)), mul_eq_zero]
  have hc₀_iff : c₀ = 0 ↔ p r.castSucc ∈ H := by
    rw [← vsub_orthProj_eq_zero_iff H hH]
    change c₀ = 0 ↔ p r.castSucc -ᵥ (orthProj H hH (p r.castSucc) : _) = 0
    rw [← hc₀, smul_eq_zero, or_iff_left hν_ne]
  have hc₁_iff : c₁ = 0 ↔ p (Fin.last (d + 1)) ∈ H := by
    rw [← vsub_orthProj_eq_zero_iff H hH]
    change c₁ = 0 ↔ p (Fin.last (d + 1)) -ᵥ (orthProj H hH (p (Fin.last (d + 1))) : _) = 0
    rw [← hc₁, smul_eq_zero, or_iff_left hν_ne]
  rw [hc₀_iff, hc₁_iff]

/-- When `p r.castSucc ∉ H`, `cayleyMengerDerivative z r = 0` holds if and only if
`p (Fin.last (d + 1)) ∈ H`. -/
theorem cayleyMengerDerivative_eq_zero_iff_of_notMem {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
    (hnot : p r.castSucc ∉
      affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    cayleyMengerDerivative (fun i j ↦ dist (p i) (p j) ^ 2) r = 0 ↔
      p (Fin.last (d + 1)) ∈
        affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc) := by
  rw [cayleyMengerDerivative_eq_zero_iff hd p r hind, or_iff_right hnot]

private lemma orthProj_normal_coordinates {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
    {ν x₀ : EuclideanSpace ℝ (Fin d)}
    (hν_mem : ν ∈
      (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)).directionᗮ)
    (hν_ne : ν ≠ 0)
    (hx₀ : x₀ ∈ affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    let H := affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)
    let hH := facetSpan_nonempty hd p r
    let u₀ := p r.castSucc -ᵥ (orthProj H hH (p r.castSucc) : EuclideanSpace ℝ (Fin d))
    let u₁ := p (Fin.last (d + 1)) -ᵥ
      (orthProj H hH (p (Fin.last (d + 1))) : EuclideanSpace ℝ (Fin d))
    ∃ c₀ c₁ : ℝ,
      ⟪u₀, u₁⟫ = (c₀ * c₁) * ‖ν‖ ^ 2 ∧
      ⟪p r.castSucc -ᵥ x₀, ν⟫ = c₀ * ‖ν‖ ^ 2 ∧
      ⟪p (Fin.last (d + 1)) -ᵥ x₀, ν⟫ = c₁ * ‖ν‖ ^ 2 := by
  intro H hH u₀ u₁
  have hspan : H.directionᗮ = ℝ ∙ ν :=
    eq_span_singleton_of_mem_of_finrank_eq_one (finrank_orthogonal_facetSpan hd hind) hν_mem hν_ne
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ vsub_orthProj_mem_direction_orthogonal H hH (p r.castSucc))
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ vsub_orthProj_mem_direction_orthogonal H hH (p (Fin.last (d + 1))))
  have hq (q : EuclideanSpace ℝ (Fin d)) (c : ℝ)
      (hc : c • ν = q -ᵥ (orthProj H hH q : EuclideanSpace ℝ (Fin d))) :
      ⟪q -ᵥ x₀, ν⟫ = c * ‖ν‖ ^ 2 := by
    have hsplit : q -ᵥ x₀ =
        (q -ᵥ (orthProj H hH q : EuclideanSpace ℝ (Fin d))) +
          ((orthProj H hH q : EuclideanSpace ℝ (Fin d)) -ᵥ x₀) := by simp
    have horth : ⟪(orthProj H hH q : EuclideanSpace ℝ (Fin d)) -ᵥ x₀, ν⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (H.vsub_mem_direction (orthProj_mem H hH _) hx₀) hν_mem
    rw [hsplit, inner_add_left, horth, add_zero, ← hc, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  refine ⟨c₀, c₁, ?_, hq (p r.castSucc) c₀ hc₀, hq (p (Fin.last (d + 1))) c₁ hc₁⟩
  rw [show u₀ = c₀ • ν from hc₀.symm, show u₁ = c₁ • ν from hc₁.symm,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- **Hyperplane-functional equivalence (same open half-space).**
For any nonzero normal `ν ∈ H.directionᗮ` and basepoint `x₀ ∈ H`, `0 < ⟪u₀, u₁⟫` holds if and only
if `p r.castSucc` and `p (Fin.last (d + 1))` evaluate with the same nonzero sign against `ν`. -/
theorem inner_orthProj_vsub_pos_iff_same_halfSpace {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
    {ν x₀ : EuclideanSpace ℝ (Fin d)}
    (hν_mem : ν ∈
      (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)).directionᗮ)
    (hν_ne : ν ≠ 0)
    (hx₀ : x₀ ∈ affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    0 < ⟪p r.castSucc -ᵥ (orthProj
          (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
          (facetSpan_nonempty hd p r) (p r.castSucc) : EuclideanSpace ℝ (Fin d)),
        p (Fin.last (d + 1)) -ᵥ (orthProj
          (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
          (facetSpan_nonempty hd p r) (p (Fin.last (d + 1))) : EuclideanSpace ℝ (Fin d))⟫ ↔
      (0 < ⟪p r.castSucc -ᵥ x₀, ν⟫ ∧ 0 < ⟪p (Fin.last (d + 1)) -ᵥ x₀, ν⟫) ∨
        (⟪p r.castSucc -ᵥ x₀, ν⟫ < 0 ∧ ⟪p (Fin.last (d + 1)) -ᵥ x₀, ν⟫ < 0) := by
  obtain ⟨c₀, c₁, hu, hq₀, hq₁⟩ := orthProj_normal_coordinates hd p r hind hν_mem hν_ne hx₀
  have hν_pos : 0 < ‖ν‖ ^ 2 := pow_pos (norm_pos_iff.mpr hν_ne) 2
  have hpos (x : ℝ) : 0 < x * ‖ν‖ ^ 2 ↔ 0 < x := mul_pos_iff_of_pos_right hν_pos
  have hneg (x : ℝ) : x * ‖ν‖ ^ 2 < 0 ↔ x < 0 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hu, hq₀, hq₁, hpos, hpos, hpos, hneg, hneg]
  exact mul_pos_iff

/-- **Hyperplane-functional equivalence (opposite open half-spaces).**
For any nonzero normal `ν ∈ H.directionᗮ` and basepoint `x₀ ∈ H`, `⟪u₀, u₁⟫ < 0` holds if and only
if `p r.castSucc` and `p (Fin.last (d + 1))` evaluate with opposite strict signs against `ν`. -/
theorem inner_orthProj_vsub_neg_iff_opp_halfSpace {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (r : Fin (d + 1))
    (hind : AffineIndependent ℝ (fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
    {ν x₀ : EuclideanSpace ℝ (Fin d)}
    (hν_mem : ν ∈
      (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)).directionᗮ)
    (hν_ne : ν ≠ 0)
    (hx₀ : x₀ ∈ affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc)) :
    ⟪p r.castSucc -ᵥ (orthProj
          (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
          (facetSpan_nonempty hd p r) (p r.castSucc) : EuclideanSpace ℝ (Fin d)),
        p (Fin.last (d + 1)) -ᵥ (orthProj
          (affineSpan ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ r} ↦ p j.val.castSucc))
          (facetSpan_nonempty hd p r) (p (Fin.last (d + 1))) : EuclideanSpace ℝ (Fin d))⟫ < 0 ↔
      (0 < ⟪p r.castSucc -ᵥ x₀, ν⟫ ∧ ⟪p (Fin.last (d + 1)) -ᵥ x₀, ν⟫ < 0) ∨
        (⟪p r.castSucc -ᵥ x₀, ν⟫ < 0 ∧ 0 < ⟪p (Fin.last (d + 1)) -ᵥ x₀, ν⟫) := by
  obtain ⟨c₀, c₁, hu, hq₀, hq₁⟩ := orthProj_normal_coordinates hd p r hind hν_mem hν_ne hx₀
  have hν_pos : 0 < ‖ν‖ ^ 2 := pow_pos (norm_pos_iff.mpr hν_ne) 2
  have hpos (x : ℝ) : 0 < x * ‖ν‖ ^ 2 ↔ 0 < x := mul_pos_iff_of_pos_right hν_pos
  have hneg (x : ℝ) : x * ‖ν‖ ^ 2 < 0 ↔ x < 0 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hu, hq₀, hq₁, hneg, hpos, hneg, hneg, hpos]
  exact mul_neg_iff

end HalfSpaceSeparation

/-! ### 4. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma affineIndependent_fin_two_facet_base (p : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hp1 : p 1 = WithLp.toLp 2 ![0, 0]) (hp2 : p 2 = WithLp.toLp 2 ![1, 0]) :
    AffineIndependent ℝ (fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc) := by
  let q : {j : Fin 3 // j ≠ 0} → EuclideanSpace ℝ (Fin 2) := fun j ↦ p j.val.castSucc
  let j₁ : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
  let j₂ : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ q j₁, Fintype.linearIndependent_iff]
  intro g hg a
  have ha : a = ⟨j₂, by decide⟩ := by
    rcases a with ⟨⟨i, hi⟩, hi1⟩
    fin_cases i <;> [exact absurd rfl hi; exact absurd (Subtype.ext rfl) hi1; rfl]
  subst ha
  have hsum : ∑ i : {a : {j : Fin 3 // j ≠ 0} // a ≠ j₁}, g i • (q i.val -ᵥ q j₁) =
      g ⟨j₂, by decide⟩ • (q j₂ -ᵥ q j₁) := by
    refine Finset.sum_eq_single (⟨j₂, by decide⟩ : {a : {j : Fin 3 // j ≠ 0} // a ≠ j₁})
      ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro b _ hb
    exact absurd (by
      rcases b with ⟨⟨i, hi⟩, hi1⟩
      fin_cases i <;> [exact absurd rfl hi; exact absurd (Subtype.ext rfl) hi1; rfl]) hb
  rw [hsum] at hg
  have h0 : g ⟨j₂, by decide⟩ * (q j₂ -ᵥ q j₁) 0 = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hg
  have hq0 : (q j₂ -ᵥ q j₁) 0 = 1 := by change (p 2 - p 1) 0 = 1; rw [hp2, hp1]; simp
  rwa [hq0, mul_one] at h0

private lemma unit_y_mem_orthogonal_xAxis (p : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hp1 : p 1 = WithLp.toLp 2 ![0, 0]) (hp2 : p 2 = WithLp.toLp 2 ![1, 0]) :
    WithLp.toLp 2 ![0, 1] ∈
      (affineSpan ℝ (Set.range fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc)).directionᗮ := by
  let ν : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ _ ⟨1, by decide⟩,
    Submodule.mem_orthogonal]
  intro w hw; rw [Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨c, rfl⟩ := hw
  rw [sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [real_inner_smul_left]
  rcases j with ⟨j, hj⟩
  fin_cases j
  · exact absurd rfl hj
  · simp
  · have hinner : ⟪p 2 -ᵥ p 1, ν⟫ = 0 := by
      change ⟪p 2 - p 1, ν⟫ = 0; rw [hp2, hp1]; simp [ν, PiLp.inner_apply, Fin.sum_univ_two]
    change c ⟨2, hj⟩ * ⟪p 2 -ᵥ p 1, ν⟫ = 0; rw [hinner, mul_zero]

private lemma unit_y_ne_zero : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h; have h1 : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp
  rw [h] at h1; simp at h1

private lemma notMem_facet_of_inner_ne_zero {d : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} {x₀ ν q : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ H) (hν : ν ∈ H.directionᗮ) (hq : ⟪q -ᵥ x₀, ν⟫ ≠ 0) : q ∉ H := fun hmem ↦
  hq (Submodule.inner_right_of_mem_orthogonal (H.vsub_mem_direction hmem hx₀) hν)

/-- **Non-vacuity witness (same open half-space) in `ℝ²`**: for
`p₀ = (0, 1)`, `p₁ = (0, 0)`, `p₂ = (1, 0)`, `p₃ = (0, 2)`, the facet `{p₁, p₂}` is affinely
independent, `p₀` and `p₃` lie in the same open half-space `y > 0`, and
`0 < (-1 : ℝ) ^ 2 * cayleyMengerDerivative z 0`. -/
private theorem exists_fin_two_same_halfSpace_witness :
    ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (let H := affineSpan ℝ (Set.range fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc)
      let z := fun i j ↦ dist (p i) (p j) ^ 2
      AffineIndependent ℝ (fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc) ∧
        p 0 ∉ H ∧ p 3 ∉ H ∧ 0 < (-1 : ℝ) ^ 2 * cayleyMengerDerivative z 0) := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]]
  have hp0 : p 0 = WithLp.toLp 2 ![0, 1] := rfl
  have hp1 : p 1 = WithLp.toLp 2 ![0, 0] := rfl
  have hp2 : p 2 = WithLp.toLp 2 ![1, 0] := rfl
  have hp3 : p 3 = WithLp.toLp 2 ![0, 2] := rfl
  have hind := affineIndependent_fin_two_facet_base p hp1 hp2
  let ν : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hν_mem := unit_y_mem_orthogonal_xAxis p hp1 hp2
  have hx₀ : p 1 ∈ affineSpan ℝ (Set.range fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc) :=
    subset_affineSpan ℝ _ ⟨⟨1, by decide⟩, rfl⟩
  have h0_pos : 0 < ⟪p 0 -ᵥ p 1, ν⟫ := by
    change 0 < ⟪p 0 - p 1, ν⟫; rw [hp0, hp1]; simp [ν, PiLp.inner_apply, Fin.sum_univ_two]
  have h3_pos : 0 < ⟪p 3 -ᵥ p 1, ν⟫ := by
    change 0 < ⟪p 3 - p 1, ν⟫; rw [hp3, hp1]; simp [ν, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨p, hind, notMem_facet_of_inner_ne_zero hx₀ hν_mem h0_pos.ne',
    notMem_facet_of_inner_ne_zero hx₀ hν_mem h3_pos.ne', ?_⟩
  rw [neg_one_pow_mul_cayleyMengerDerivative_pos_iff (by decide : 1 ≤ 2) p 0 hind,
    inner_orthProj_vsub_pos_iff_same_halfSpace (by decide : 1 ≤ 2) p 0 hind hν_mem
      unit_y_ne_zero hx₀]
  exact Or.inl ⟨h0_pos, h3_pos⟩

/-- **Non-vacuity witness (opposite open half-spaces) in `ℝ²`**: for
`p₀ = (0, 1)`, `p₁ = (0, 0)`, `p₂ = (1, 0)`, `p₃ = (0, -2)`, the facet `{p₁, p₂}` is affinely
independent, `p₀` and `p₃` lie in opposite open half-spaces relative to `y = 0`, and
`(-1 : ℝ) ^ 2 * cayleyMengerDerivative z 0 < 0`. -/
private theorem exists_fin_two_opp_halfSpace_witness :
    ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (let H := affineSpan ℝ (Set.range fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc)
      let z := fun i j ↦ dist (p i) (p j) ^ 2
      AffineIndependent ℝ (fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc) ∧
        p 0 ∉ H ∧ p 3 ∉ H ∧ (-1 : ℝ) ^ 2 * cayleyMengerDerivative z 0 < 0) := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, -2]]
  have hp0 : p 0 = WithLp.toLp 2 ![0, 1] := rfl
  have hp1 : p 1 = WithLp.toLp 2 ![0, 0] := rfl
  have hp2 : p 2 = WithLp.toLp 2 ![1, 0] := rfl
  have hp3 : p 3 = WithLp.toLp 2 ![0, -2] := rfl
  have hind := affineIndependent_fin_two_facet_base p hp1 hp2
  let ν : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hν_mem := unit_y_mem_orthogonal_xAxis p hp1 hp2
  have hx₀ : p 1 ∈ affineSpan ℝ (Set.range fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc) :=
    subset_affineSpan ℝ _ ⟨⟨1, by decide⟩, rfl⟩
  have h0_pos : 0 < ⟪p 0 -ᵥ p 1, ν⟫ := by
    change 0 < ⟪p 0 - p 1, ν⟫; rw [hp0, hp1]; simp [ν, PiLp.inner_apply, Fin.sum_univ_two]
  have h3_neg : ⟪p 3 -ᵥ p 1, ν⟫ < 0 := by
    change ⟪p 3 - p 1, ν⟫ < 0; rw [hp3, hp1]; simp [ν, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨p, hind, notMem_facet_of_inner_ne_zero hx₀ hν_mem h0_pos.ne',
    notMem_facet_of_inner_ne_zero hx₀ hν_mem h3_neg.ne, ?_⟩
  rw [neg_one_pow_mul_cayleyMengerDerivative_neg_iff (by decide : 1 ≤ 2) p 0 hind,
    inner_orthProj_vsub_neg_iff_opp_halfSpace (by decide : 1 ≤ 2) p 0 hind hν_mem
      unit_y_ne_zero hx₀]
  exact Or.inl ⟨h0_pos, h3_neg⟩

/-- **Boundary sharpness witness on `K₄` in `ℝ²`**: for
`p₁ = (0, 0)`, `p₂ = (1, 0)`, `p₀ = (2, 0) ∈ H`, and `p₃ = (0, 1) ∉ H`, the derivative
`cayleyMengerDerivative z 0` vanishes even though `p₃ ∉ H`, showing that the non-incidence
hypothesis `p r.castSucc ∉ H` in `cayleyMengerDerivative_eq_zero_iff_of_notMem` cannot be
dropped. -/
private theorem exists_fin_two_boundary_sharpness_witness :
    ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (let H := affineSpan ℝ (Set.range fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc)
      let z := fun i j ↦ dist (p i) (p j) ^ 2
      AffineIndependent ℝ (fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc) ∧
        p 0 ∈ H ∧ p 3 ∉ H ∧ cayleyMengerDerivative z 0 = 0) := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have hp0 : p 0 = WithLp.toLp 2 ![2, 0] := rfl
  have hp1 : p 1 = WithLp.toLp 2 ![0, 0] := rfl
  have hp2 : p 2 = WithLp.toLp 2 ![1, 0] := rfl
  have hp3 : p 3 = WithLp.toLp 2 ![0, 1] := rfl
  have hind := affineIndependent_fin_two_facet_base p hp1 hp2
  let H := affineSpan ℝ (Set.range fun j : {j : Fin 3 // j ≠ 0} ↦ p j.val.castSucc)
  have hp1_mem : p 1 ∈ H := subset_affineSpan ℝ _ ⟨⟨1, by decide⟩, rfl⟩
  have hp2_mem : p 2 ∈ H := subset_affineSpan ℝ _ ⟨⟨2, by decide⟩, rfl⟩
  have hp0_mem : p 0 ∈ H := by
    rw [← AffineSubspace.vsub_left_mem_direction_iff_mem hp1_mem]
    have hdir : p 2 -ᵥ p 1 ∈ H.direction := H.vsub_mem_direction hp2_mem hp1_mem
    have hscaled : p 1 -ᵥ p 0 = (-2 : ℝ) • (p 2 -ᵥ p 1) := by
      ext i; fin_cases i <;> simp [hp0, hp1, hp2]
    rw [hscaled]; exact H.direction.smul_mem (-2) hdir
  have hν_mem := unit_y_mem_orthogonal_xAxis p hp1 hp2
  have h3_one : ⟪p 3 -ᵥ p 1, WithLp.toLp 2 ![0, 1]⟫ = 1 := by
    change ⟪p 3 - p 1, WithLp.toLp 2 ![0, 1]⟫ = 1
    rw [hp3, hp1]; simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hderiv0 : cayleyMengerDerivative (fun i j ↦ dist (p i) (p j) ^ 2) 0 = 0 :=
    (cayleyMengerDerivative_eq_zero_iff (by decide : 1 ≤ 2) p 0 hind).mpr (Or.inl hp0_mem)
  exact ⟨p, hind, hp0_mem, notMem_facet_of_inner_ne_zero hp1_mem hν_mem (by linarith), hderiv0⟩

end Witnesses

end PaperLib.EuclideanGeometry
