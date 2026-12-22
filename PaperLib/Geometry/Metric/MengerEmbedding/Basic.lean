module

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
public import TauCeti.LinearAlgebra.Matrix.Minor

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Abstract Cayley–Menger Determinants and Sylvester Principal-Minor Criteria

This module develops the coordinate-free abstract Cayley–Menger determinant for arbitrary finite
dissimilarities `z : ι → ι → ℝ`, finite-subset Cayley–Menger determinants `cayleyMengerDetFinset`,
centered Gram matrices, the abstract Cayley–Menger–Gram determinant identity, and a positive
determinant corollary of Sylvester's principal-minor criterion for real symmetric matrices.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.EuclideanGeometry.abstractCayleyMengerMatrix`: abstract bordered Cayley–Menger matrix
  on `Option ι` with zero diagonal on `some`.
* `PaperLib.EuclideanGeometry.abstractCayleyMengerDet`: abstract Cayley–Menger determinant on a
  finite index type `ι`.
* `PaperLib.EuclideanGeometry.cayleyMengerDetFinset`: finite-subset Cayley–Menger determinant for
  a dissimilarity `ρ : α → α → ℝ`.
* `PaperLib.EuclideanGeometry.centeredGramMatrix`: centered Gram matrix anchored at a basepoint
  `i₀ : ι`.

## Main results

* `PaperLib.EuclideanGeometry.isSymm_abstractCayleyMengerMatrix`,
  `PaperLib.EuclideanGeometry.abstractCayleyMengerMatrix_submatrix_equiv`,
  `PaperLib.EuclideanGeometry.abstractCayleyMengerDet_def`,
  `PaperLib.EuclideanGeometry.abstractCayleyMengerDet_comp_equiv`,
  `PaperLib.EuclideanGeometry.abstractCayleyMengerDet_empty`,
  `PaperLib.EuclideanGeometry.abstractCayleyMengerDet_fin_one`,
  `PaperLib.EuclideanGeometry.abstractCayleyMengerDet_fin_two`,
  `PaperLib.EuclideanGeometry.abstractCayleyMengerDet_dist_sq_eq_cayleyMengerDet`:
  symmetry, invariance under index equivalences, low-dimensional evaluations, and bridge to
  `Affine.Simplex.cayleyMengerDet`.
* `PaperLib.EuclideanGeometry.cayleyMengerDetFinset_def`,
  `PaperLib.EuclideanGeometry.cayleyMengerDetFinset_empty`,
  `PaperLib.EuclideanGeometry.cayleyMengerDetFinset_singleton`,
  `PaperLib.EuclideanGeometry.cayleyMengerDetFinset_pair`,
  `PaperLib.EuclideanGeometry.cayleyMengerDetFinset_map`,
  `PaperLib.EuclideanGeometry.cayleyMengerDetFinset_eq_cayleyMengerDet`,
  `PaperLib.EuclideanGeometry.cayleyMengerDetFinset_image_eq_cayleyMengerDet`:
  finite-set Cayley–Menger determinant identities for `ρ : α → α → ℝ`.
* `PaperLib.EuclideanGeometry.centeredGramMatrix_apply`,
  `PaperLib.EuclideanGeometry.isSymm_centeredGramMatrix`,
  `PaperLib.EuclideanGeometry.principalMinor_centeredGramMatrix_eq`,
  `PaperLib.EuclideanGeometry.centeredGramMatrix_dist_sq_eq_gram`,
  `PaperLib.EuclideanGeometry.abstractCayleyMengerDet_eq_centeredGramMatrix_det`,
  `PaperLib.EuclideanGeometry.neg_one_pow_mul_abstractCayleyMengerDet_eq`,
  `PaperLib.EuclideanGeometry.two_pow_mul_principalMinor_centeredGramMatrix_eq`:
  symmetry, principal-minor restriction, Euclidean `Matrix.gram` identification, and exact
  determinant identity with `abstractCayleyMengerDet`.
* `PaperLib.Matrix.IsSymm.posDef_of_forall_principalMinor_nonneg_of_det_pos`:
  positive-definiteness corollary of Sylvester's principal-minor criterion for real symmetric
  matrices with positive determinant.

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

/-! ### 1. Abstract Cayley–Menger matrices and determinants -/

namespace PaperLib.EuclideanGeometry

section AbstractCayleyMenger

variable {ι κ : Type*}

/-- The abstract bordered Cayley–Menger matrix on `Option ι` associated with a real
dissimilarity function `z : ι → ι → ℝ`, with `0` at `(none, none)`, `1` on the border
`none × some _` and `some _ × none`, `0` on the diagonal `(some i, some i)`, and `z i j` at
`(some i, some j)` for `i ≠ j`. -/
def abstractCayleyMengerMatrix [DecidableEq ι] (z : ι → ι → ℝ) :
    Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some i, some j => if i = j then 0 else z i j

@[simp, grind =]
theorem abstractCayleyMengerMatrix_none_none [DecidableEq ι] (z : ι → ι → ℝ) :
    abstractCayleyMengerMatrix z none none = 0 := by
  simp [abstractCayleyMengerMatrix]

@[simp, grind =]
theorem abstractCayleyMengerMatrix_none_some [DecidableEq ι] (z : ι → ι → ℝ) (j : ι) :
    abstractCayleyMengerMatrix z none (some j) = 1 := by
  simp [abstractCayleyMengerMatrix]

@[simp, grind =]
theorem abstractCayleyMengerMatrix_some_none [DecidableEq ι] (z : ι → ι → ℝ) (i : ι) :
    abstractCayleyMengerMatrix z (some i) none = 1 := by
  simp [abstractCayleyMengerMatrix]

@[simp, grind =]
theorem abstractCayleyMengerMatrix_some_some_self [DecidableEq ι] (z : ι → ι → ℝ) (i : ι) :
    abstractCayleyMengerMatrix z (some i) (some i) = 0 := by
  simp [abstractCayleyMengerMatrix]

@[simp, grind =]
theorem abstractCayleyMengerMatrix_some_some_ne [DecidableEq ι] (z : ι → ι → ℝ) {i j : ι}
    (hij : i ≠ j) : abstractCayleyMengerMatrix z (some i) (some j) = z i j := by
  simp [abstractCayleyMengerMatrix, hij]

@[simp, grind =]
theorem abstractCayleyMengerMatrix_some_some_of_diag_zero [DecidableEq ι] (z : ι → ι → ℝ)
    (i j : ι) (hz : z i i = 0) :
    abstractCayleyMengerMatrix z (some i) (some j) = z i j := by
  by_cases hij : i = j
  · subst hij; simp [hz]
  · simp [hij]

/-- The abstract Cayley–Menger matrix of a symmetric dissimilarity `z` is symmetric. -/
theorem isSymm_abstractCayleyMengerMatrix [DecidableEq ι] {z : ι → ι → ℝ}
    (hz : ∀ i j, z i j = z j i) : (abstractCayleyMengerMatrix z).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply]
  rcases a with _ | i <;> rcases b with _ | j
  · simp
  · simp
  · simp
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, hz i j]

/-- Reindexing `Option κ ≃ Option ι` via `Equiv.optionCongr e` pulls back
`abstractCayleyMengerMatrix z` to the abstract Cayley–Menger matrix of the pulled-back
dissimilarity. -/
theorem abstractCayleyMengerMatrix_submatrix_equiv [DecidableEq ι] [DecidableEq κ]
    (z : ι → ι → ℝ) (e : κ ≃ ι) :
    (abstractCayleyMengerMatrix z).submatrix (Equiv.optionCongr e) (Equiv.optionCongr e) =
      abstractCayleyMengerMatrix (fun i j ↦ z (e i) (e j)) := by
  ext a b
  rcases a with _ | i <;> rcases b with _ | j
  · simp
  · simp
  · simp
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, e.injective.ne hij]

/-- The abstract Cayley–Menger determinant of a dissimilarity `z : ι → ι → ℝ` on a finite
index type `ι`. -/
noncomputable def abstractCayleyMengerDet [Fintype ι] [DecidableEq ι] (z : ι → ι → ℝ) : ℝ :=
  (abstractCayleyMengerMatrix z).det

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.abstractCayleyMengerDet`. -/
theorem abstractCayleyMengerDet_def [Fintype ι] [DecidableEq ι] (z : ι → ι → ℝ) :
    abstractCayleyMengerDet z = (abstractCayleyMengerMatrix z).det := by
  unfold abstractCayleyMengerDet; rfl

/-- Pullback along an equivalence of index types preserves `abstractCayleyMengerDet`. -/
theorem abstractCayleyMengerDet_comp_equiv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (z : ι → ι → ℝ) (e : κ ≃ ι) :
    abstractCayleyMengerDet (fun i j ↦ z (e i) (e j)) = abstractCayleyMengerDet z := by
  rw [abstractCayleyMengerDet_def, ← abstractCayleyMengerMatrix_submatrix_equiv,
    Matrix.det_submatrix_equiv_self (Equiv.optionCongr e), ← abstractCayleyMengerDet_def]

/-- On an empty index type, `abstractCayleyMengerDet z` vanishes. -/
@[simp, grind =]
theorem abstractCayleyMengerDet_empty [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (z : ι → ι → ℝ) : abstractCayleyMengerDet z = 0 := by
  rw [abstractCayleyMengerDet_def, Matrix.det_eq_elem_of_subsingleton _ none]
  simp

/-- On `Fin 1`, `abstractCayleyMengerDet z = -1`. -/
@[simp, grind =]
theorem abstractCayleyMengerDet_fin_one (z : Fin 1 → Fin 1 → ℝ) :
    abstractCayleyMengerDet z = -1 := by
  let e : Fin 2 ≃ Option (Fin 1) :=
    { toFun := fun a ↦ if a = 0 then none else some 0
      invFun := Option.rec 0 (fun _ ↦ 1)
      left_inv := fun a ↦ by fin_cases a <;> rfl
      right_inv := fun a ↦ by
        rcases a with _ | i
        · rfl
        · fin_cases i; rfl }
  rw [abstractCayleyMengerDet_def, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp [e]

/-- On `Fin 2`, `abstractCayleyMengerDet z = z 0 1 + z 1 0`. -/
@[simp, grind =]
theorem abstractCayleyMengerDet_fin_two (z : Fin 2 → Fin 2 → ℝ) :
    abstractCayleyMengerDet z = z 0 1 + z 1 0 := by
  let e : Fin 3 ≃ Option (Fin 2) :=
    { toFun := ![none, some 0, some 1]
      invFun := Option.rec 0 (Fin.cases 1 (fun _ ↦ 2))
      left_inv := fun a ↦ by fin_cases a <;> rfl
      right_inv := fun a ↦ by
        rcases a with _ | i
        · rfl
        · fin_cases i <;> rfl }
  rw [abstractCayleyMengerDet_def, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  simp [e]

/-- The abstract Cayley–Menger determinant of the squared vertex distances of an `n`-simplex
`s` coincides with `s.cayleyMengerDet`. -/
theorem abstractCayleyMengerDet_dist_sq_eq_cayleyMengerDet {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {n : ℕ} (s : Affine.Simplex ℝ P n) :
    abstractCayleyMengerDet (fun i j : Fin (n + 1) ↦ dist (s.points i) (s.points j) ^ 2) =
      s.cayleyMengerDet := by
  let e : Option (Fin (n + 1)) ≃ Fin (n + 2) :=
    { toFun := Option.rec (Fin.last (n + 1)) Fin.castSucc
      invFun := Fin.lastCases none some
      left_inv := fun a ↦ by rcases a with _ | i <;> simp
      right_inv := fun b ↦ Fin.lastCases (by simp) (fun i ↦ by simp) b }
  have hsub : s.cayleyMengerMatrix.submatrix e e =
      abstractCayleyMengerMatrix
        (fun i j : Fin (n + 1) ↦ dist (s.points i) (s.points j) ^ 2) := by
    ext a b
    rcases a with _ | i <;> rcases b with _ | j
    · simp [e]
    · simp [e]
    · simp [e]
    · simp [e, abstractCayleyMengerMatrix_some_some_of_diag_zero]
  rw [abstractCayleyMengerDet_def, ← hsub, Matrix.det_submatrix_equiv_self,
    Affine.Simplex.cayleyMengerDet_def]

end AbstractCayleyMenger

/-! ### 2. Finite-subset Cayley–Menger determinants -/

section CayleyMengerFinset

/-- The Cayley–Menger determinant of a real dissimilarity/distance function `ρ : α → α → ℝ`
restricted to a finite subset `s : Finset α`, computed from the squared values `ρ x y ^ 2`. -/
noncomputable def cayleyMengerDetFinset {α : Type*} (ρ : α → α → ℝ) (s : Finset α) : ℝ := by
  classical
  exact abstractCayleyMengerDet (fun x y : ↥s ↦ ρ x.val y.val ^ 2)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.cayleyMengerDetFinset`. -/
theorem cayleyMengerDetFinset_def {α : Type*} [DecidableEq α] (ρ : α → α → ℝ) (s : Finset α) :
    cayleyMengerDetFinset ρ s =
      abstractCayleyMengerDet (fun x y : ↥s ↦ ρ x.val y.val ^ 2) := by
  dsimp only [cayleyMengerDetFinset]
  congr!

/-- The Cayley–Menger determinant of the empty finset is `0`. -/
@[simp, grind =]
theorem cayleyMengerDetFinset_empty {α : Type*} (ρ : α → α → ℝ) :
    cayleyMengerDetFinset ρ (∅ : Finset α) = 0 := by
  classical
  rw [cayleyMengerDetFinset_def, abstractCayleyMengerDet_empty]

/-- The Cayley–Menger determinant of any singleton finset `{x}` is `-1`. -/
@[simp, grind =]
theorem cayleyMengerDetFinset_singleton {α : Type*} (ρ : α → α → ℝ) (x : α) :
    cayleyMengerDetFinset ρ {x} = -1 := by
  classical
  let e : Fin 1 ≃ ↥({x} : Finset α) :=
    { toFun := fun _ ↦ ⟨x, Finset.mem_singleton_self x⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ Subsingleton.elim _ _
      right_inv := fun a ↦ Subtype.ext (Finset.mem_singleton.mp a.property).symm }
  rw [cayleyMengerDetFinset_def, ← abstractCayleyMengerDet_comp_equiv _ e,
    abstractCayleyMengerDet_fin_one]

/-- On a two-element finset `{x, y}` with `x ≠ y`,
`cayleyMengerDetFinset ρ {x, y} = ρ x y ^ 2 + ρ y x ^ 2`. -/
@[simp, grind =]
theorem cayleyMengerDetFinset_pair {α : Type*} [DecidableEq α] (ρ : α → α → ℝ)
    {x y : α} (hxy : x ≠ y) :
    cayleyMengerDetFinset ρ {x, y} = ρ x y ^ 2 + ρ y x ^ 2 := by
  let e : Fin 2 ≃ ↥({x, y} : Finset α) :=
    { toFun := fun a ↦ if a = 0 then ⟨x, by simp⟩ else ⟨y, by simp⟩
      invFun := fun a ↦ if a.val = x then 0 else 1
      left_inv := fun a ↦ by fin_cases a <;> simp [hxy.symm]
      right_inv := fun a ↦ by
        by_cases ha : a.val = x
        · exact Subtype.ext (by simp [ha])
        · have hay : a.val = y := by
            rcases Finset.mem_insert.mp a.property with h | h
            · exact absurd h ha
            · exact Finset.mem_singleton.mp h
          dsimp only
          simp only [ha, ↓reduceIte, one_ne_zero]
          exact Subtype.ext hay.symm }
  rw [cayleyMengerDetFinset_def, ← abstractCayleyMengerDet_comp_equiv _ e,
    abstractCayleyMengerDet_fin_two]
  simp [e]

/-- Pushing a finite subset forward along an embedding pulls back `cayleyMengerDetFinset`. -/
theorem cayleyMengerDetFinset_map {α β : Type*} (ρ : α → α → ℝ) (e : β ↪ α)
    (s : Finset β) :
    cayleyMengerDetFinset ρ (s.map e) =
      cayleyMengerDetFinset (fun x y ↦ ρ (e x) (e y)) s := by
  classical
  rw [cayleyMengerDetFinset_def, cayleyMengerDetFinset_def]
  exact (abstractCayleyMengerDet_comp_equiv (fun x y : ↥(s.map e) ↦ ρ x.val y.val ^ 2)
    (s.equivMap e)).symm

/-- The finite-set Cayley–Menger determinant of the vertex finset of an `n`-simplex `s`
(via `Finset.univ.map`) equals `s.cayleyMengerDet`. -/
theorem cayleyMengerDetFinset_eq_cayleyMengerDet {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {n : ℕ} (s : Affine.Simplex ℝ P n) :
    cayleyMengerDetFinset dist (Finset.univ.map ⟨s.points, s.independent.injective⟩) =
      s.cayleyMengerDet := by
  classical
  let e : Fin (n + 1) ≃ ↥(Finset.univ : Finset (Fin (n + 1))) :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [cayleyMengerDetFinset_map, cayleyMengerDetFinset_def,
    ← abstractCayleyMengerDet_comp_equiv _ e]
  exact abstractCayleyMengerDet_dist_sq_eq_cayleyMengerDet s

/-- The finite-set Cayley–Menger determinant of `Finset.univ.image s.points` equals
`s.cayleyMengerDet`. -/
theorem cayleyMengerDetFinset_image_eq_cayleyMengerDet {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [DecidableEq P] {n : ℕ} (s : Affine.Simplex ℝ P n) :
    cayleyMengerDetFinset dist (Finset.univ.image s.points) = s.cayleyMengerDet := by
  have himg : Finset.univ.image s.points =
      Finset.univ.map ⟨s.points, s.independent.injective⟩ := by
    ext p; simp
  rw [himg]
  exact cayleyMengerDetFinset_eq_cayleyMengerDet s

end CayleyMengerFinset

/-! ### 3. Centered Gram matrices and abstract Cayley–Menger–Gram identity -/

section CenteredGram

/-- The centered Gram matrix of a dissimilarity `z : ι → ι → ℝ` anchored at `i₀ : ι`, indexed
by `{i : ι // i ≠ i₀}`, with `(i, j)`-entry `(z i₀ i + z i₀ j - z i j) / 2`. -/
noncomputable def centeredGramMatrix {ι : Type*} (z : ι → ι → ℝ) (i₀ : ι) :
    Matrix {i : ι // i ≠ i₀} {i : ι // i ≠ i₀} ℝ :=
  Matrix.of fun i j ↦ (z i₀ i.val + z i₀ j.val - z i.val j.val) / 2

@[grind =]
theorem centeredGramMatrix_apply {ι : Type*} (z : ι → ι → ℝ) (i₀ : ι)
    (i j : {i : ι // i ≠ i₀}) :
    centeredGramMatrix z i₀ i j = (z i₀ i.val + z i₀ j.val - z i.val j.val) / 2 := by
  unfold centeredGramMatrix; rfl

/-- The centered Gram matrix of a symmetric dissimilarity `z` is symmetric. -/
theorem isSymm_centeredGramMatrix {ι : Type*} {z : ι → ι → ℝ} (hz : ∀ i j, z i j = z j i)
    (i₀ : ι) : (centeredGramMatrix z i₀).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, centeredGramMatrix_apply, hz i.val j.val]
  ring

/-- Any principal minor of `centeredGramMatrix z i₀` on `s : Finset {i : ι // i ≠ i₀}` equals
the determinant of the centered Gram matrix of `z` restricted to `insert i₀ (s.image Subtype.val)`
and anchored at `i₀`. -/
theorem principalMinor_centeredGramMatrix_eq {ι : Type*} [DecidableEq ι] (z : ι → ι → ℝ)
    (i₀ : ι) (s : Finset {i : ι // i ≠ i₀}) :
    (centeredGramMatrix z i₀).principalMinor s =
      (centeredGramMatrix (fun x y : ↥(insert i₀ (s.image Subtype.val)) ↦ z x.val y.val)
        ⟨i₀, Finset.mem_insert_self i₀ _⟩).det := by
  let t : Finset ι := insert i₀ (s.image Subtype.val)
  let b₀ : ↥t := ⟨i₀, Finset.mem_insert_self i₀ _⟩
  let e : ↥s ≃ {y : ↥t // y ≠ b₀} :=
    { toFun := fun x ↦ ⟨⟨x.val.val, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ x.property)⟩,
        fun h ↦ x.val.property (congrArg Subtype.val h)⟩
      invFun := fun y ↦
        have hy_ne : y.val.val ≠ i₀ := fun h ↦ y.property (Subtype.ext h)
        ⟨⟨y.val.val, hy_ne⟩, by
          have hm : y.val.val ∈ s.image Subtype.val :=
            Finset.mem_of_mem_insert_of_ne y.val.property hy_ne
          obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp hm
          have ha_eq : (⟨y.val.val, hy_ne⟩ : {i : ι // i ≠ i₀}) = a := Subtype.ext hay.symm
          rwa [ha_eq]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (centeredGramMatrix z i₀).submatrix (Subtype.val : ↥s → {i : ι // i ≠ i₀})
      Subtype.val =
      (centeredGramMatrix (fun x y : ↥t ↦ z x.val y.val) b₀).submatrix e e := by
    ext i j
    rfl
  rw [Matrix.principalMinor_def, hsub, Matrix.det_submatrix_equiv_self]

/-- For any family of points `p : ι → P` in a Euclidean affine space, the centered Gram matrix
of the squared pairwise distances `dist (p i) (p j) ^ 2` at `i₀` equals the Euclidean Gram
matrix `Matrix.gram ℝ` of the anchored vectors `p i -ᵥ p i₀` (`i ≠ i₀`). -/
theorem centeredGramMatrix_dist_sq_eq_gram {ι V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (p : ι → P) (i₀ : ι) :
    centeredGramMatrix (fun i j ↦ dist (p i) (p j) ^ 2) i₀ =
      Matrix.gram ℝ (fun i : {i : ι // i ≠ i₀} ↦ p i.val -ᵥ p i₀) := by
  ext i j
  rw [centeredGramMatrix_apply, Matrix.gram_apply, dist_comm (p i₀) (p i.val),
    dist_comm (p i₀) (p j.val), dist_eq_norm_vsub V, dist_eq_norm_vsub V, dist_eq_norm_vsub V,
    show p i.val -ᵥ p j.val = (p i.val -ᵥ p i₀) - (p j.val -ᵥ p i₀) by simp, norm_sub_sq_real]
  ring

/-- **Abstract Cayley–Menger–Gram identity.** For any symmetric zero-diagonal dissimilarity
`z : ι → ι → ℝ` on a finite type `ι` of cardinality `k + 1` and any basepoint `i₀ : ι`,
`abstractCayleyMengerDet z = (-1) ^ (k + 1) * 2 ^ k * (centeredGramMatrix z i₀).det`. -/
theorem abstractCayleyMengerDet_eq_centeredGramMatrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ι → ℝ} (hz_diag : ∀ i, z i i = 0) (hz_symm : ∀ i j, z i j = z j i)
    (i₀ : ι) {k : ℕ} (hcard : Fintype.card ι = k + 1) :
    abstractCayleyMengerDet z =
      (-1 : ℝ) ^ (k + 1) * 2 ^ k * (centeredGramMatrix z i₀).det := by
  let κ := {i : ι // i ≠ i₀}
  have hk_card : Fintype.card κ = k := by
    change Fintype.card {i : ι // i ≠ i₀} = k
    rw [Fintype.card_subtype_compl]
    have h1 : Fintype.card {i : ι // i = i₀} = 1 := Fintype.card_unique
    omega
  let e : Fin 2 ⊕ κ ≃ Option ι :=
    { toFun := Sum.elim (fun a ↦ if a = 0 then some i₀ else none) (fun i ↦ some i.val)
      invFun := Option.rec (Sum.inl 1) (fun i ↦ if h : i = i₀ then Sum.inl 0 else Sum.inr ⟨i, h⟩)
      left_inv := fun x ↦ by
        rcases x with a | i
        · fin_cases a <;> simp
        · simp [i.property]
      right_inv := fun x ↦ by
        rcases x with _ | i
        · simp
        · by_cases h : i = i₀ <;> simp [h] }
  let C : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ := (abstractCayleyMengerMatrix z).submatrix e e
  let C₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then (0 : ℝ) else 1
  let B : Matrix κ (Fin 2) ℝ := Matrix.of fun i a ↦ if a = 0 then 1 else z i₀ i.val
  let L : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ := Matrix.fromBlocks 1 0 (-B) 1
  have hL_det : L.det = 1 := by
    simp [L]
  have hC₁₁ : C.toBlocks₁₁ = C₁₁ := by
    ext a b
    dsimp [C, Matrix.toBlocks₁₁, C₁₁, e]
    fin_cases a <;> fin_cases b <;> simp
  have hC₁₂ (a : Fin 2) (j : κ) :
      C.toBlocks₁₂ a j = if a = 0 then z i₀ j.val else 1 := by
    dsimp [C, Matrix.toBlocks₁₂, e]
    fin_cases a <;> simp [j.property.symm]
  have hC₂₁ (i : κ) (b : Fin 2) :
      C.toBlocks₂₁ i b = if b = 0 then z i₀ i.val else 1 := by
    dsimp [C, Matrix.toBlocks₂₁, e]
    fin_cases b
    · simp [i.property, hz_symm i.val i₀]
    · simp
  have hC₂₂ (i j : κ) : C.toBlocks₂₂ i j = z i.val j.val := by
    dsimp [C, Matrix.toBlocks₂₂, e]
    simp [abstractCayleyMengerMatrix_some_some_of_diag_zero z i.val j.val (hz_diag i.val)]
  have hbot_left : -B * C.toBlocks₁₁ + C.toBlocks₂₁ = 0 := by
    ext i b
    simp only [Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_two, hC₁₁, C₁₁, B, Matrix.of_apply, hC₂₁, Matrix.zero_apply]
    fin_cases b <;> norm_num
  have htop_right : C.toBlocks₁₁ * (-Bᵀ) + C.toBlocks₁₂ = 0 := by
    ext a j
    simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_two, hC₁₁, C₁₁, B, Matrix.transpose_apply, Matrix.of_apply, hC₁₂,
      Matrix.zero_apply]
    fin_cases a <;> norm_num
  have hbot_right : -B * C.toBlocks₁₂ + C.toBlocks₂₂ = (-2 : ℝ) • centeredGramMatrix z i₀ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_two, B, Matrix.of_apply, hC₁₂, hC₂₂, Matrix.smul_apply, smul_eq_mul,
      centeredGramMatrix_apply]
    norm_num
    ring
  have hcong : L * C * Lᵀ =
      Matrix.fromBlocks C.toBlocks₁₁ 0 0 ((-2 : ℝ) • centeredGramMatrix z i₀) := by
    have hLT : Lᵀ = Matrix.fromBlocks 1 (-Bᵀ) 0 1 := by
      simp [L, Matrix.fromBlocks_transpose]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks C]
    rw [hLT]
    simp only [L, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [hbot_left]
    simp only [Matrix.zero_mul, zero_add, htop_right, hbot_right]
  have hdet : abstractCayleyMengerDet z = (L * C * Lᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one,
      abstractCayleyMengerDet_def, ← Matrix.det_submatrix_equiv_self e]
  rw [hdet, hcong, Matrix.det_fromBlocks_zero₁₂, hC₁₁, Matrix.det_fin_two, Matrix.det_smul,
    hk_card]
  simp only [C₁₁, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, one_mul,
    zero_sub]
  have hpow : (-1 : ℝ) * (-2 : ℝ) ^ k = (-1 : ℝ) ^ (k + 1) * 2 ^ k := by
    rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow, pow_succ']
    ring
  rw [← mul_assoc, hpow]

/-- Equivalent sign-cleared form of `abstractCayleyMengerDet_eq_centeredGramMatrix_det`:
`(-1) ^ (k + 1) * abstractCayleyMengerDet z = 2 ^ k * (centeredGramMatrix z i₀).det`. -/
theorem neg_one_pow_mul_abstractCayleyMengerDet_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ι → ℝ} (hz_diag : ∀ i, z i i = 0) (hz_symm : ∀ i j, z i j = z j i)
    (i₀ : ι) {k : ℕ} (hcard : Fintype.card ι = k + 1) :
    (-1 : ℝ) ^ (k + 1) * abstractCayleyMengerDet z = 2 ^ k * (centeredGramMatrix z i₀).det := by
  rw [abstractCayleyMengerDet_eq_centeredGramMatrix_det hz_diag hz_symm i₀ hcard,
    ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Principal-minor form of `neg_one_pow_mul_abstractCayleyMengerDet_eq`: for any finite subset
`s` of `{i : ι // i ≠ i₀}`, `2 ^ s.card * (centeredGramMatrix z i₀).principalMinor s` equals
`(-1) ^ (s.card + 1)` times the abstract Cayley–Menger determinant of `z` restricted to
`insert i₀ (s.image Subtype.val)`. -/
theorem two_pow_mul_principalMinor_centeredGramMatrix_eq {ι : Type*} [DecidableEq ι]
    {z : ι → ι → ℝ} (hz_diag : ∀ i, z i i = 0) (hz_symm : ∀ i j, z i j = z j i)
    (i₀ : ι) (s : Finset {i : ι // i ≠ i₀}) :
    2 ^ s.card * (centeredGramMatrix z i₀).principalMinor s =
      (-1 : ℝ) ^ (s.card + 1) *
        abstractCayleyMengerDet (fun x y : ↥(insert i₀ (s.image Subtype.val)) ↦ z x.val y.val) := by
  have hi₀ : i₀ ∉ s.image Subtype.val := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro a _ ha
    exact a.property ha
  have hcard : Fintype.card ↥(insert i₀ (s.image Subtype.val)) = s.card + 1 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem hi₀,
      Finset.card_image_of_injective _ Subtype.val_injective]
  rw [principalMinor_centeredGramMatrix_eq, ← neg_one_pow_mul_abstractCayleyMengerDet_eq
    (fun x ↦ hz_diag x.val) (fun x y ↦ hz_symm x.val y.val) ⟨i₀, Finset.mem_insert_self i₀ _⟩ hcard]

end CenteredGram

end PaperLib.EuclideanGeometry

/-! ### 4. Sylvester principal-minor corollary for real symmetric matrices -/

namespace PaperLib.Matrix

open _root_.Matrix

section SylvesterCriteria

/-- A `Unit × Unit` real matrix with strictly positive `((), ())` entry is positive
semidefinite. -/
private lemma posSemidef_unit_of_pos {S : Matrix Unit Unit ℝ} (hS : 0 < S () ()) :
    S.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; simp [Subsingleton.elim i j]
  · simp only [dotProduct, mulVec, Fintype.sum_unique, star_trivial]
    calc
      0 ≤ (x PUnit.unit * x PUnit.unit) * S PUnit.unit PUnit.unit :=
        mul_nonneg (mul_self_nonneg _) hS.le
      _ = x PUnit.unit * (S PUnit.unit PUnit.unit * x PUnit.unit) := by ring

/-- **Sylvester's criterion (positive definite case, finite index type).** -/
private lemma posDef_of_forall_principalMinor_pos_finite {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hpm : ∀ s : Finset ι, s.Nonempty → 0 < A.principalMinor s) : A.PosDef := by
  let _inst : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ (n : ℕ) {κ : Type _} [Fintype κ] [DecidableEq κ], Fintype.card κ = n →
      ∀ {B : Matrix κ κ ℝ}, B.IsSymm →
        (∀ s : Finset κ, s.Nonempty → 0 < B.principalMinor s) → B.PosDef from
    h (Fintype.card ι) rfl hA hpm
  intro n
  induction n with
  | zero =>
    intro κ _ _ hcard B _ _
    have h_empty : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    exact PosDef.of_isEmpty B
  | succ k ih =>
    intro κ _ _ hcard B hB hBpm
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hne
    let κ' := {x : κ // x ≠ i₀}
    have hk_card : Fintype.card κ' = k := by
      change Fintype.card {x : κ // x ≠ i₀} = k
      rw [Fintype.card_subtype_compl]
      have h1 : Fintype.card {x : κ // x = i₀} = 1 := Fintype.card_unique
      omega
    let e : κ' ⊕ Unit ≃ κ :=
      { toFun := Sum.elim Subtype.val (fun _ ↦ i₀)
        invFun := fun x ↦ if h : x = i₀ then Sum.inr () else Sum.inl ⟨x, h⟩
        left_inv := fun x ↦ by
          rcases x with x | ⟨⟩
          · simp [x.property]
          · simp
        right_inv := fun x ↦ by
          by_cases hx : x = i₀ <;> simp [hx] }
    let B₁₁ : Matrix κ' κ' ℝ := B.submatrix Subtype.val Subtype.val
    let B₁₂ : Matrix κ' Unit ℝ := of fun x _ ↦ B x.val i₀
    let B₂₂ : Matrix Unit Unit ℝ := of fun _ _ ↦ B i₀ i₀
    have hB₁₁_symm : B₁₁.IsSymm := hB.submatrix Subtype.val
    have hB₁₁_pm : ∀ s : Finset κ', s.Nonempty → 0 < B₁₁.principalMinor s := by
      intro s hs
      have hsub_pm :
          B₁₁.principalMinor s = B.principalMinor (s.map (Function.Embedding.subtype _)) := by
        simpa [B₁₁] using principalMinor_submatrix B (Function.Embedding.subtype _) s
      rw [hsub_pm]
      exact hBpm _ hs.map
    have hB₁₁_pd : B₁₁.PosDef := ih hk_card hB₁₁_symm hB₁₁_pm
    let _inv : Invertible B₁₁ := hB₁₁_pd.isUnit.invertible
    have hsub : B.submatrix e e = fromBlocks B₁₁ B₁₂ B₁₂ᴴ B₂₂ := by
      ext (x | ⟨⟩) (y | ⟨⟩)
      · rfl
      · rfl
      · simp only [submatrix_apply, conjTranspose_eq_transpose_of_trivial, fromBlocks_apply₂₁,
          transpose_apply]
        exact (hB.apply i₀ y.val).symm
      · rfl
    let S : Matrix Unit Unit ℝ := B₂₂ - B₁₂ᴴ * B₁₁⁻¹ * B₁₂
    have hdet_B' : (B.submatrix e e).det = B₁₁.det * S.det := by
      rw [hsub, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    have hB_det_pos : 0 < (B.submatrix e e).det := by
      rw [det_submatrix_equiv_self e B, ← principalMinor_univ]
      exact hBpm Finset.univ (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
    have hS_det_pos : 0 < S.det := by
      rw [hdet_B'] at hB_det_pos
      exact (mul_pos_iff_of_pos_left hB₁₁_pd.det_pos).mp hB_det_pos
    have hS_pos : 0 < S () () := by
      simpa [det_unique] using hS_det_pos
    have hB'_psd : (B.submatrix e e).PosSemidef := by
      rw [hsub]
      exact (PosDef.fromBlocks₁₁ B₁₂ B₂₂ hB₁₁_pd).mpr (posSemidef_unit_of_pos hS_pos)
    have hB'_pd : (B.submatrix e e).PosDef :=
      hB'_psd.posDef_iff_det_ne_zero.mpr hB_det_pos.ne'
    have hBe : B = (B.submatrix e e).submatrix e.symm e.symm := by
      ext i j; simp
    rw [hBe]
    exact hB'_pd.submatrix e.symm.injective

/-- Perturbing a real symmetric matrix with nonnegative principal minors by `ε • 1` (`ε > 0`)
produces a symmetric matrix whose principal minors are all strictly positive. -/
private lemma principalMinor_add_smul_one_pos {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hpm : ∀ s : Finset ι, 0 ≤ A.principalMinor s)
    {ε : ℝ} (hε : 0 < ε) (s : Finset ι) :
    0 < (A + ε • 1).principalMinor s := by
  let B : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  let N : ℕ := Fintype.card s
  have hchar : (A + ε • 1).principalMinor s = (-B).charpoly.eval ε := by
    rw [principalMinor_def, eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [B, add_comm]
    · simp [B, hij]
  have heval : (-B).charpoly.eval ε =
      ∑ k ∈ Finset.range (N + 1), B.principalMinorSum k * ε ^ (N - k) := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt (charpoly_natDegree_eq_dim (-B))
      (Nat.lt_succ_self N)), ← Finset.sum_range_reflect]
    simp only [Nat.succ_sub_one]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (-B) hk_le]
    have hsum_neg : (-B).principalMinorSum k = (-1 : ℝ) ^ k * B.principalMinorSum k := by
      rw [principalMinorSum_def, principalMinorSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_card : t.card = k := (Finset.mem_powersetCard.mp ht).2
      rw [show (-B : Matrix s s ℝ) = (-1 : ℝ) • B by simp, principalMinor_smul, ht_card]
    rw [hsum_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hchar, heval]
  have hterm_nonneg : ∀ k ∈ Finset.range (N + 1), 0 ≤ B.principalMinorSum k * ε ^ (N - k) := by
    intro k _
    refine mul_nonneg ?_ (pow_nonneg hε.le _)
    rw [principalMinorSum_def]
    refine Finset.sum_nonneg fun t _ ↦ ?_
    have hsub_pm :
        B.principalMinor t = A.principalMinor (t.map (Function.Embedding.subtype _)) := by
      simpa [B] using principalMinor_submatrix A (Function.Embedding.subtype _) t
    rw [hsub_pm]
    exact hpm _
  have h0_pos : 0 < B.principalMinorSum 0 * ε ^ (N - 0) := by
    rw [principalMinorSum_zero, one_mul]
    exact pow_pos hε _
  exact lt_of_lt_of_le h0_pos
    (Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr (Nat.succ_pos N)))

/-- **Sylvester's criterion (positive semidefinite case, finite index type).** -/
private lemma posSemidef_of_forall_principalMinor_nonneg_finite {ι : Type*} [Finite ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hpm : ∀ s : Finset ι, 0 ≤ A.principalMinor s) : A.PosSemidef := by
  let _inst : Fintype ι := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hA) fun x ↦ ?_
  by_contra! hx
  let a : ℝ := star x ⬝ᵥ (A *ᵥ x)
  let b : ℝ := x ⬝ᵥ x
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  let ε : ℝ := (-a) / (2 * (b + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hx) (by positivity)
  have hsymm_ε : (A + ε • 1).IsSymm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, hA.apply i j]
  have hpd_ε : (A + ε • 1).PosDef :=
    posDef_of_forall_principalMinor_pos_finite hsymm_ε
      (fun s _ ↦ principalMinor_add_smul_one_pos hpm hε s)
  have hnonneg_ε : 0 ≤ star x ⬝ᵥ ((A + ε • 1) *ᵥ x) := hpd_ε.posSemidef.dotProduct_mulVec_nonneg x
  have hexpand : star x ⬝ᵥ ((A + ε • 1) *ᵥ x) = a + ε * b := by
    simp [a, b, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have hεb : ε * b ≤ (-a) / 2 := by
    calc
      ε * b = (-a) * b / (2 * (b + 1)) := by dsimp [ε]; ring
      _ ≤ (-a) * (b + 1) / (2 * (b + 1)) := by
        gcongr
        · linarith
        · linarith
      _ = (-a) / 2 := by
        have hb1 : b + 1 ≠ 0 := by linarith
        field_simp
  linarith

/-- A real symmetric matrix whose principal minors are all nonnegative and whose determinant is
strictly positive is positive definite. -/
theorem IsSymm.posDef_of_forall_principalMinor_nonneg_of_det_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hpm : ∀ s : Finset ι, 0 ≤ A.principalMinor s) (hdet : 0 < A.det) : A.PosDef :=
  (posSemidef_of_forall_principalMinor_nonneg_finite hA hpm).posDef_iff_det_ne_zero.mpr hdet.ne'

end SylvesterCriteria

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness on `Fin 2`**: the Gram matrix of the linearly independent Euclidean
vectors `(1, 0)` and `(1, 1)` is symmetric, has strictly positive principal minors `1`, `2`, `1`,
and is positive definite. -/
private theorem exists_fin_two_gram_posDef_witness :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let G := gram ℝ v
      G.IsSymm ∧ (∀ s : Finset (Fin 2), s.Nonempty → 0 < G.principalMinor s) ∧ G.PosDef := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
  have hsymm : (gram ℝ v).IsSymm := (isHermitian_gram ℝ v).isSymm
  have hpm : ∀ s : Finset (Fin 2), s.Nonempty → 0 < (gram ℝ v).principalMinor s := by
    intro s hs
    have hG00 : gram ℝ v 0 0 = 1 := by
      simp only [gram_apply, v, cons_val_zero, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two]
      norm_num
    have hG01 : gram ℝ v 0 1 = 1 := by
      simp only [gram_apply, v, cons_val_zero, cons_val_one, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
      norm_num
    have hG10 : gram ℝ v 1 0 = 1 := by
      simp only [gram_apply, v, cons_val_zero, cons_val_one, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
      norm_num
    have hG11 : gram ℝ v 1 1 = 2 := by
      simp only [gram_apply, v, cons_val_one, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two]
      norm_num
    have hcases : s = {0} ∨ s = {1} ∨ s = Finset.univ := by
      rcases hs with ⟨i, hi⟩
      fin_cases i
      · dsimp at hi
        by_cases h1 : (1 : Fin 2) ∈ s
        · right; right; ext j; fin_cases j <;> simp [hi, h1]
        · left; ext j; fin_cases j <;> simp [hi, h1]
      · dsimp at hi
        by_cases h0 : (0 : Fin 2) ∈ s
        · right; right; ext j; fin_cases j <;> simp [hi, h0]
        · right; left; ext j; fin_cases j <;> simp [hi, h0]
    rcases hcases with rfl | rfl | rfl
    · rw [principalMinor_def, det_eq_elem_of_subsingleton _ ⟨0, by simp⟩, submatrix_apply, hG00]
      norm_num
    · rw [principalMinor_def, det_eq_elem_of_subsingleton _ ⟨1, by simp⟩, submatrix_apply, hG11]
      norm_num
    · rw [principalMinor_univ, det_fin_two, hG00, hG11, hG01, hG10]
      norm_num
  have hpm_nonneg : ∀ s : Finset (Fin 2), 0 ≤ (gram ℝ v).principalMinor s := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [principalMinor_empty]; norm_num
    · exact (hpm s hs).le
  have hdet : 0 < (gram ℝ v).det := by
    rw [← principalMinor_univ]
    exact hpm Finset.univ Finset.univ_nonempty
  exact ⟨v, hsymm, hpm,
    IsSymm.posDef_of_forall_principalMinor_nonneg_of_det_pos hsymm hpm_nonneg hdet⟩

/-- **Sharpness witness on `Fin 2`**: the symmetric matrix `[[1, 2], [2, 1]]` has strictly
positive `1 × 1` principal minors (`1 > 0`), yet has negative determinant `-3` and is not
positive semidefinite (witnessed by `x = (1, -1)` giving `xᵀ A x = -2 < 0`). -/
private theorem exists_fin_two_symm_diag_one_offDiag_two_not_posSemidef :
    let A : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i = j then 1 else 2
    A.IsSymm ∧ (∀ i : Fin 2, 0 < A.principalMinor {i}) ∧ A.det < 0 ∧ ¬ A.PosSemidef := by
  intro A
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · intro i
    rw [principalMinor_def, det_eq_elem_of_subsingleton _ ⟨i, by simp⟩, submatrix_apply]
    simp [A]
  · rw [det_fin_two]; simp [A]; norm_num
  · intro hpsd
    have h := hpsd.dotProduct_mulVec_nonneg ![1, -1]
    simp [A, dotProduct, mulVec, Fin.sum_univ_two] at h

end Witnesses

end PaperLib.Matrix
