module

public import PaperLib.Geometry.Metric.MengerEmbedding.Quadratic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Simplex Volume for Arbitrary Point Configurations, Cayley–Menger Formulas, and Gradients

This module extends Euclidean simplex volume `Affine.Simplex.volume` from affinely independent
simplices to arbitrary `(n + 1)`-point tuples `p : Fin (n + 1) → P` via `Affine.simplexVol`,
setting the volume to `0` on affinely dependent tuples. It establishes full invariance under
reindexing, affine isometries, and translations; proves the unconditional Gram-determinant and
Cayley–Menger determinant identities for `simplexVol p ^ 2` (including Heron's formula for `n = 2`
and the tetrahedral formula for `n = 3`); proves the inductive base-and-height formula for
`simplexVol (Fin.snoc p x) ^ 2` via `PaperLib.EuclideanGeometry.orthProj` and computes its exact
Fréchet gradient with respect to the appended vertex `x`; proves `C^m` smoothness (`m : WithTop ℕ∞`,
including `ω`) in arbitrary real inner product spaces and constructs the multivariate coordinate
polynomial `Affine.cayleyMengerVolumeSqPoly` in `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Affine.simplexVol`, `Affine.simplexVol_def`, `Affine.simplexVol_of_affineIndependent`,
  `Affine.simplexVol_of_not_affineIndependent`, `Affine.simplexVol_nonneg`,
  `Affine.simplexVol_eq_zero_iff`, `Affine.simplexVol_pos_iff`, `Affine.simplexVol_zero`,
  `Affine.simplexVol_one`, `Affine.simplexVol_comp_equiv`, `Affine.simplexVol_reindex`,
  `Affine.simplexVol_map`, `Affine.simplexVol_vadd_const`: arbitrary-tuple `n`-simplex volume
  and basic invariance API.
* `Affine.simplexVol_sq_eq_gram_det`, `Affine.simplexVol_sq_eq_cayleyMengerDet`,
  `Affine.simplexVol_two_sq_heron`, `Affine.simplexVol_two_sq_heron_factored`,
  `Affine.simplexVol_two_sq_semiperimeter`, `Affine.simplexVol_three_sq_cayleyMenger`:
  unconditional Gram-determinant and Cayley–Menger formulas for squared simplex volume and their
  low-dimensional evaluations.
* `Affine.simplexVol_snoc_sq_eq_base_mul_dist_sq`,
  `Affine.simplexVol_snoc_sq_eq_base_mul_norm_starProjection_sq`,
  `Affine.hasGradientAt_simplexVol_snoc_sq`, `Affine.contDiff_simplexVol_sq`,
  `Affine.cayleyMengerMatrixPoly`, `Affine.cayleyMengerVolumeSqPoly`,
  `Affine.simplexVol_sq_eq_eval_cayleyMengerVolumeSqPoly`: inductive base-and-height formula,
  vertex gradient, `C^m` smoothness, and multivariate coordinate polynomial identity.
* `Affine.simplexVol_stdBasis_eq`, `Affine.simplexVol_collinear_eq_zero`: standard-basis
  non-degenerate witness and collinear degenerate witness.

## References

* Dohyun Kim, Hansol Park, Woojoo Shim, *Higher-order interaction model from geometric
  measurements*, arXiv:2211.13001 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Affine

/-! ### 1. Arbitrary-tuple simplex volume and basic invariances -/

section BasicVol

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*}
variable [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

/-- Euclidean `n`-simplex volume of an arbitrary vertex tuple `p : Fin (n + 1) → P`, equal to
`(Affine.Simplex.mk p h).volume` when `p` is affinely independent and `0` otherwise. -/
noncomputable def simplexVol {n : ℕ} (p : Fin (n + 1) → P) : ℝ :=
  @dite _ (AffineIndependent ℝ p) (Classical.propDecidable _)
    (fun h ↦ (Affine.Simplex.mk p h).volume) (fun _ ↦ 0)

/-- Definitional unfolding of `Affine.simplexVol`. -/
theorem simplexVol_def {n : ℕ} (p : Fin (n + 1) → P) :
    simplexVol p =
      @dite _ (AffineIndependent ℝ p) (Classical.propDecidable _)
        (fun h ↦ (Affine.Simplex.mk p h).volume) (fun _ ↦ 0) :=
  rfl

/-- On an affinely independent tuple `p`, `simplexVol p` equals `(Affine.Simplex.mk p h).volume`. -/
theorem simplexVol_of_affineIndependent {n : ℕ} {p : Fin (n + 1) → P}
    (h : AffineIndependent ℝ p) :
    simplexVol p = (Affine.Simplex.mk p h).volume := by
  rw [simplexVol_def, dite_eq_left h]

/-- On an affinely dependent tuple `p`, `simplexVol p` vanishes. -/
theorem simplexVol_of_not_affineIndependent {n : ℕ} {p : Fin (n + 1) → P}
    (h : ¬ AffineIndependent ℝ p) :
    simplexVol p = 0 := by
  rw [simplexVol_def, dite_eq_right h]

/-- `Affine.simplexVol` is always nonnegative. -/
theorem simplexVol_nonneg {n : ℕ} (p : Fin (n + 1) → P) : 0 ≤ simplexVol p := by
  by_cases h : AffineIndependent ℝ p
  · rw [simplexVol_of_affineIndependent h]
    exact (Affine.Simplex.mk p h).volume_pos.le
  · rw [simplexVol_of_not_affineIndependent h]

/-- `simplexVol p` is strictly positive if and only if `p` is affinely independent. -/
theorem simplexVol_pos_iff {n : ℕ} (p : Fin (n + 1) → P) :
    0 < simplexVol p ↔ AffineIndependent ℝ p := by
  by_cases h : AffineIndependent ℝ p
  · simp [simplexVol_of_affineIndependent h, h]
  · simp [simplexVol_of_not_affineIndependent h, h]

/-- `simplexVol p` vanishes if and only if `p` is affinely dependent. -/
theorem simplexVol_eq_zero_iff {n : ℕ} (p : Fin (n + 1) → P) :
    simplexVol p = 0 ↔ ¬ AffineIndependent ℝ p := by
  by_cases h : AffineIndependent ℝ p
  · simp [simplexVol_of_affineIndependent h, h,
      (Affine.Simplex.mk p h).volume_pos.ne']
  · simp [simplexVol_of_not_affineIndependent h, h]

/-- The `0`-simplex volume of any single-point tuple is `1`. -/
@[simp, grind =]
theorem simplexVol_zero (p : Fin 1 → P) : simplexVol p = 1 := by
  have h : AffineIndependent ℝ p := affineIndependent_of_subsingleton ℝ p
  rw [simplexVol_of_affineIndependent h, Affine.Simplex.volume_eq_one]

/-- The `1`-simplex volume of any pair tuple `p : Fin 2 → P` equals `dist (p 0) (p 1)`. -/
@[simp, grind =]
theorem simplexVol_one (p : Fin 2 → P) : simplexVol p = dist (p 0) (p 1) := by
  by_cases h01 : p 0 = p 1
  · have hdep : ¬ AffineIndependent ℝ p := fun h ↦ by
      have hinj := h.injective (show p 0 = p 1 from h01)
      exact Fin.zero_ne_one hinj
    rw [simplexVol_of_not_affineIndependent hdep, h01, dist_self]
  · have hp : p = ![p 0, p 1] := by
      ext i
      fin_cases i <;> rfl
    have hind : AffineIndependent ℝ p := by
      rw [hp]
      exact affineIndependent_of_ne ℝ h01
    rw [simplexVol_of_affineIndependent hind, Affine.Simplex.volume_eq_dist]

/-- Precomposing a vertex tuple by an index equivalence preserves `simplexVol`. -/
@[simp, grind =]
theorem simplexVol_comp_equiv {m n : ℕ} (p : Fin (n + 1) → P) (e : Fin (m + 1) ≃ Fin (n + 1)) :
    simplexVol (p ∘ e) = simplexVol p := by
  by_cases h : AffineIndependent ℝ p
  · have he : AffineIndependent ℝ (p ∘ e) := (affineIndependent_equiv e).2 h
    rw [simplexVol_of_affineIndependent he, simplexVol_of_affineIndependent h]
    have hre : Affine.Simplex.mk (p ∘ e) he = (Affine.Simplex.mk p h).reindex e.symm := by
      ext i
      rfl
    rw [hre, Affine.Simplex.volume_reindex]
  · have he : ¬ AffineIndependent ℝ (p ∘ e) := fun hpe ↦
      h ((affineIndependent_equiv e).1 hpe)
    rw [simplexVol_of_not_affineIndependent he, simplexVol_of_not_affineIndependent h]

/-- Reindexing a vertex tuple by `e : Fin (n + 1) ≃ Fin (m + 1)` preserves `simplexVol`. -/
theorem simplexVol_reindex {m n : ℕ} (p : Fin (n + 1) → P) (e : Fin (n + 1) ≃ Fin (m + 1)) :
    simplexVol (p ∘ e.symm) = simplexVol p :=
  simplexVol_comp_equiv p e.symm

/-- Affine isometries preserve `simplexVol`. -/
@[simp]
theorem simplexVol_map {n : ℕ} (p : Fin (n + 1) → P) (f : P →ᵃⁱ[ℝ] P₂) :
    simplexVol (f ∘ p) = simplexVol p := by
  by_cases h : AffineIndependent ℝ p
  · have hf : AffineIndependent ℝ (f ∘ p) := h.map' f.toAffineMap f.injective
    rw [simplexVol_of_affineIndependent hf, simplexVol_of_affineIndependent h]
    have hmap :
        Affine.Simplex.mk (f ∘ p) hf = (Affine.Simplex.mk p h).map f.toAffineMap f.injective := by
      ext i
      rfl
    rw [hmap, Affine.Simplex.volume_map]
  · have hf : ¬ AffineIndependent ℝ (f ∘ p) := fun hfp ↦
      h (AffineIndependent.of_comp f.toAffineMap hfp)
    rw [simplexVol_of_not_affineIndependent hf, simplexVol_of_not_affineIndependent h]

/-- Translating all vertices by a constant vector `v : V` preserves `simplexVol`. -/
@[simp]
theorem simplexVol_vadd_const {n : ℕ} (p : Fin (n + 1) → P) (v : V) :
    simplexVol (fun i ↦ v +ᵥ p i) = simplexVol p := by
  let f : P →ᵃⁱ[ℝ] P := (AffineIsometryEquiv.constVAdd ℝ P v).toAffineIsometry
  change simplexVol (f ∘ p) = simplexVol p
  exact simplexVol_map p f

end BasicVol

/-! ### 2. Gram-determinant and Cayley–Menger formulas -/

section CayleyMengerFormula

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Equivalence between `Fin n` and `{i : Fin (n + 1) // i ≠ 0}`. -/
private def finEquivNeZero (n : ℕ) : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun j := j.val.pred j.property
  left_inv i := Fin.pred_succ i
  right_inv j := Subtype.ext (Fin.succ_pred j.val j.property)

/-- **Unconditional Gram-determinant volume identity.** For every `p : Fin (n + 1) → P`,
`((n!) * simplexVol p) ^ 2` equals the Gram determinant of the anchored edge vectors
`p i.succ -ᵥ p 0`. -/
theorem simplexVol_sq_eq_gram_det {n : ℕ} (p : Fin (n + 1) → P) :
    ((n.factorial : ℝ) * simplexVol p) ^ 2 =
      (Matrix.gram ℝ (fun i : Fin n ↦ p i.succ -ᵥ p 0)).det := by
  by_cases h : AffineIndependent ℝ p
  · rw [simplexVol_of_affineIndependent h]
    exact (Affine.Simplex.det_gram_eq_factorial_mul_volume_sq (Affine.Simplex.mk p h)).symm
  · rw [simplexVol_of_not_affineIndependent h, mul_zero, sq, zero_mul]
    have hli : ¬ LinearIndependent ℝ (fun j : {i : Fin (n + 1) // i ≠ 0} ↦ p j.val -ᵥ p 0) :=
      mt (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mpr h
    have hli_fin : ¬ LinearIndependent ℝ (fun i : Fin n ↦ p i.succ -ᵥ p 0) := by
      intro hl
      exact hli (by
        have hcomp :
            (fun j : {i : Fin (n + 1) // i ≠ 0} ↦ p j.val -ᵥ p 0) =
              (fun i : Fin n ↦ p i.succ -ᵥ p 0) ∘ (finEquivNeZero n).symm := by
          ext j
          simp [finEquivNeZero]
        rw [hcomp]
        exact hl.comp _ (finEquivNeZero n).symm.injective)
    exact (not_not.mp (Matrix.det_gram_ne_zero_iff_linearIndependent.not.mpr hli_fin)).symm

/-- **Unconditional Cayley–Menger volume identity.** For every `p : Fin (n + 1) → P`,
`simplexVol p ^ 2` equals `((-1)^(n + 1) / (2^n * (n!)^2)) * abstractCayleyMengerDet ...`. -/
theorem simplexVol_sq_eq_cayleyMengerDet {n : ℕ} (p : Fin (n + 1) → P) :
    simplexVol p ^ 2 =
      ((-1 : ℝ) ^ (n + 1) / (2 ^ n * (n.factorial : ℝ) ^ 2)) *
        PaperLib.EuclideanGeometry.abstractCayleyMengerDet
          (fun i j : Fin (n + 1) ↦ dist (p i) (p j) ^ 2) := by
  let z : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j ↦ dist (p i) (p j) ^ 2
  have hz_diag : ∀ i, z i i = 0 := fun i ↦ by simp [z]
  have hz_symm : ∀ i j, z i j = z j i := fun i j ↦ by simp [z, dist_comm]
  have hcm := PaperLib.EuclideanGeometry.neg_one_pow_mul_abstractCayleyMengerDet_eq
    hz_diag hz_symm (0 : Fin (n + 1)) (Fintype.card_fin (n + 1))
  have hgram :
      PaperLib.EuclideanGeometry.centeredGramMatrix z 0 =
        Matrix.gram ℝ (fun j : {i : Fin (n + 1) // i ≠ 0} ↦ p j.val -ᵥ p 0) :=
    PaperLib.EuclideanGeometry.centeredGramMatrix_dist_sq_eq_gram p 0
  have hsub :
      (Matrix.gram ℝ (fun j : {i : Fin (n + 1) // i ≠ 0} ↦ p j.val -ᵥ p 0)).submatrix
          (finEquivNeZero n) (finEquivNeZero n) =
        Matrix.gram ℝ (fun i : Fin n ↦ p i.succ -ᵥ p 0) := by
    ext i j
    rfl
  have hdet :
      (PaperLib.EuclideanGeometry.centeredGramMatrix z 0).det =
        (Matrix.gram ℝ (fun i : Fin n ↦ p i.succ -ᵥ p 0)).det := by
    rw [hgram, ← hsub, Matrix.det_submatrix_equiv_self]
  rw [hdet, ← simplexVol_sq_eq_gram_det p] at hcm
  have _hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    simplexVol p ^ 2
        = ((2 ^ n * (n.factorial : ℝ) ^ 2)⁻¹) *
            (2 ^ n * ((n.factorial : ℝ) * simplexVol p) ^ 2) := by
          field_simp
    _ = ((2 ^ n * (n.factorial : ℝ) ^ 2)⁻¹) *
          ((-1 : ℝ) ^ (n + 1) * PaperLib.EuclideanGeometry.abstractCayleyMengerDet z) := by
        rw [← hcm]
    _ = ((-1 : ℝ) ^ (n + 1) / (2 ^ n * (n.factorial : ℝ) ^ 2)) *
          PaperLib.EuclideanGeometry.abstractCayleyMengerDet z := by
        ring

/-- **Heron's formula (expanded polynomial form)** for an arbitrary triple `p : Fin 3 → P`. -/
theorem simplexVol_two_sq_heron (p : Fin 3 → P) :
    simplexVol p ^ 2 =
      (2 * (dist (p 0) (p 1) ^ 2 * dist (p 1) (p 2) ^ 2 +
            dist (p 1) (p 2) ^ 2 * dist (p 0) (p 2) ^ 2 +
            dist (p 0) (p 2) ^ 2 * dist (p 0) (p 1) ^ 2) -
          (dist (p 0) (p 1) ^ 4 + dist (p 1) (p 2) ^ 4 + dist (p 0) (p 2) ^ 4)) / 16 := by
  have hgram := simplexVol_sq_eq_gram_det p
  rw [Matrix.det_fin_two, Matrix.gram_apply, Matrix.gram_apply, Matrix.gram_apply,
    Matrix.gram_apply] at hgram
  let u : V := p 1 -ᵥ p 0
  let v : V := p 2 -ᵥ p 0
  have hu : ⟪u, u⟫ = dist (p 0) (p 1) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, dist_comm, dist_eq_norm_vsub V]
  have hv : ⟪v, v⟫ = dist (p 0) (p 2) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, dist_comm, dist_eq_norm_vsub V]
  have huv : 2 * ⟪u, v⟫ = dist (p 0) (p 1) ^ 2 + dist (p 0) (p 2) ^ 2 - dist (p 1) (p 2) ^ 2 := by
    have hsub : p 1 -ᵥ p 2 = u - v := by simp [u, v]
    rw [dist_eq_norm_vsub V (p 1) (p 2), hsub, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v, hu, hv]
    ring
  have h4 : 16 * simplexVol p ^ 2 = 4 * ⟪u, u⟫ * ⟪v, v⟫ - (2 * ⟪u, v⟫) ^ 2 := by
    have hgram' : (2 * simplexVol p) ^ 2 = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫ := by
      change (2 * simplexVol p) ^ 2 = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪v, u⟫ at hgram
      rw [show ⟪v, u⟫ = ⟪u, v⟫ from real_inner_comm _ _] at hgram
      exact hgram
    linarith
  rw [hu, hv, huv] at h4
  linarith

/-- **Heron's formula (factored edge-length form)** for an arbitrary triple `p : Fin 3 → P`. -/
theorem simplexVol_two_sq_heron_factored (p : Fin 3 → P) :
    let a := dist (p 1) (p 2)
    let b := dist (p 0) (p 2)
    let c := dist (p 0) (p 1)
    simplexVol p ^ 2 = ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) / 16 := by
  dsimp only
  rw [simplexVol_two_sq_heron]
  ring

/-- **Heron's formula (semiperimeter form)** for an arbitrary triple `p : Fin 3 → P`. -/
theorem simplexVol_two_sq_semiperimeter (p : Fin 3 → P) :
    let a := dist (p 1) (p 2)
    let b := dist (p 0) (p 2)
    let c := dist (p 0) (p 1)
    let s := (a + b + c) / 2
    simplexVol p ^ 2 = s * (s - a) * (s - b) * (s - c) := by
  dsimp only
  rw [simplexVol_two_sq_heron_factored]
  ring

/-- **Three-dimensional Cayley–Menger volume formula** for an arbitrary quadruple
`p : Fin 4 → P`. -/
theorem simplexVol_three_sq_cayleyMenger (p : Fin 4 → P) :
    simplexVol p ^ 2 =
      (1 / 288 : ℝ) *
        PaperLib.EuclideanGeometry.abstractCayleyMengerDet
          (fun i j : Fin 4 ↦ dist (p i) (p j) ^ 2) := by
  rw [simplexVol_sq_eq_cayleyMengerDet]
  norm_num [Nat.factorial]

end CayleyMengerFormula

/-! ### 3. Inductive base-and-height formula, gradient, smoothness, and polynomiality -/

section VertexGradient

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

omit [MetricSpace P] in
private lemma snoc_of_ne_last {n : ℕ} (p : Fin (n + 1) → P) (x : P)
    {j : Fin (n + 2)} (hj : j ≠ Fin.last (n + 1)) :
    (Fin.snoc p x : Fin (n + 2) → P) j = p (j.castPred hj) := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin (n + 1), k.castSucc = j :=
    ⟨j.castPred hj, Fin.castSucc_castPred j hj⟩
  rw [Fin.snoc_castSucc, Fin.castPred_castSucc]

private lemma affineIndependent_snoc_iff {n : ℕ} (p : Fin (n + 1) → P) (x : P) :
    AffineIndependent ℝ (Fin.snoc p x : Fin (n + 2) → P) ↔
      AffineIndependent ℝ p ∧ x ∉ affineSpan ℝ (Set.range p) := by
  have hcast : p = (Fin.snoc p x : Fin (n + 2) → P) ∘ Fin.castSucc := by
    ext i
    simp
  have himg : (Fin.snoc p x : Fin (n + 2) → P) '' {Fin.last (n + 1)}ᶜ = Set.range p := by
    ext y
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.castPred hj, (snoc_of_ne_last p x hj).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k.castSucc, Fin.castSucc_ne_last k, by simp⟩
  have hx' : (Fin.snoc p x : Fin (n + 2) → P) (Fin.last (n + 1)) = x := by simp
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [hcast]
      exact h.comp_embedding Fin.castSuccEmb
    · have hnot := h.notMem_affineSpan_sdiff (Fin.last (n + 1)) Set.univ
      have hsdiff : Set.univ \ {Fin.last (n + 1)} = ({Fin.last (n + 1)}ᶜ : Set (Fin (n + 2))) :=
        by ext; simp
      rw [hx', hsdiff, himg] at hnot
      exact hnot
  · rintro ⟨hp, hx⟩
    let e : Fin (n + 1) ≃ {j : Fin (n + 2) // j ≠ Fin.last (n + 1)} :=
      { toFun := fun k ↦ ⟨k.castSucc, Fin.castSucc_ne_last k⟩
        invFun := fun j ↦ j.val.castPred j.property
        left_inv := fun _ ↦ Fin.castPred_castSucc
        right_inv := fun j ↦ Subtype.ext (Fin.castSucc_castPred j.val j.property) }
    have hsub : AffineIndependent ℝ (fun j : {j : Fin (n + 2) // j ≠ Fin.last (n + 1)} ↦
        (Fin.snoc p x : Fin (n + 2) → P) j.val) := by
      have hcomp :
          (fun j : {j : Fin (n + 2) // j ≠ Fin.last (n + 1)} ↦
              (Fin.snoc p x : Fin (n + 2) → P) j.val) =
            p ∘ e.symm := by
        ext j
        exact snoc_of_ne_last p x j.property
      rw [hcomp]
      exact (affineIndependent_equiv e.symm).2 hp
    refine AffineIndependent.affineIndependent_of_notMem_span hsub ?_
    have himg' : (Fin.snoc p x : Fin (n + 2) → P) '' {j : Fin (n + 2) | j ≠ Fin.last (n + 1)} =
        Set.range p :=
      himg
    rwa [himg', hx']

/-- **Unconditional base-and-height formula.** For any `p : Fin (n + 1) → P` and `x : P`,
`simplexVol (Fin.snoc p x) ^ 2` equals `((n + 1)^2)⁻¹ * simplexVol p ^ 2 * d(x, proj(x))^2`,
where `proj` is `PaperLib.EuclideanGeometry.orthProj` onto `affineSpan ℝ (Set.range p)`. -/
theorem simplexVol_snoc_sq_eq_base_mul_dist_sq {n : ℕ} (p : Fin (n + 1) → P) (x : P) :
    simplexVol (Fin.snoc p x) ^ 2 =
      ((n + 1 : ℝ) ^ 2)⁻¹ * simplexVol p ^ 2 *
        dist x (PaperLib.EuclideanGeometry.orthProj (affineSpan ℝ (Set.range p))
          ⟨p 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ x) ^ 2 := by
  let S := affineSpan ℝ (Set.range p)
  have hS : (S : Set P).Nonempty := ⟨p 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩
  by_cases hp : AffineIndependent ℝ p
  · by_cases hx : x ∈ S
    · have hnot : ¬ AffineIndependent ℝ (Fin.snoc p x) :=
        fun h ↦ ((affineIndependent_snoc_iff p x).1 h).2 hx
      rw [simplexVol_of_not_affineIndependent hnot,
        (PaperLib.EuclideanGeometry.orthProj_eq_self_iff S hS).2 hx, dist_self]
      ring
    · have hsnoc : AffineIndependent ℝ (Fin.snoc p x) :=
        (affineIndependent_snoc_iff p x).2 ⟨hp, hx⟩
      let s : Affine.Simplex ℝ P (n + 1) := ⟨Fin.snoc p x, hsnoc⟩
      have hs_last : s.points (Fin.last (n + 1)) = x := by simp [s]
      have hface : s.faceOpposite (Fin.last (n + 1)) = Affine.Simplex.mk p hp := by
        ext i
        simp [s, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove_last]
      have hfoot : (s.altitudeFoot (Fin.last (n + 1)) : P) =
          (PaperLib.EuclideanGeometry.orthProj S hS x : P) := by
        have hfoot_def : (s.altitudeFoot (Fin.last (n + 1)) : P) =
            ((s.faceOpposite (Fin.last (n + 1))).orthogonalProjectionSpan x : P) := by
          rw [Affine.Simplex.altitudeFoot, hs_last]
        rw [hfoot_def, hface]
        exact (PaperLib.EuclideanGeometry.orthProj_eq_orthogonalProjectionSpan
          (Affine.Simplex.mk p hp) x).symm
      have hvol := s.volume_eq (Fin.last (n + 1))
      have hheight :
          s.height (Fin.last (n + 1)) = dist x (PaperLib.EuclideanGeometry.orthProj S hS x) := by
        rw [Affine.Simplex.height, hs_last, hfoot]
      rw [simplexVol_of_affineIndependent hsnoc, simplexVol_of_affineIndependent hp, hvol,
        hheight, hface]
      dsimp only [S]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp
      push_cast
      ring
  · have hnot : ¬ AffineIndependent ℝ (Fin.snoc p x) :=
      fun h ↦ hp ((affineIndependent_snoc_iff p x).1 h).1
    rw [simplexVol_of_not_affineIndependent hnot, simplexVol_of_not_affineIndependent hp]
    ring

/-- Orthogonal-projection residual form of `Affine.simplexVol_snoc_sq_eq_base_mul_dist_sq` in
terms of `Submodule.starProjection` onto `(affineSpan ℝ (Set.range p)).directionᗮ`. -/
theorem simplexVol_snoc_sq_eq_base_mul_norm_starProjection_sq {n : ℕ} (p : Fin (n + 1) → P)
    (x : P) :
    simplexVol (Fin.snoc p x) ^ 2 =
      ((n + 1 : ℝ) ^ 2)⁻¹ * simplexVol p ^ 2 *
        ‖(affineSpan ℝ (Set.range p)).directionᗮ.starProjection (x -ᵥ p 0)‖ ^ 2 := by
  let S := affineSpan ℝ (Set.range p)
  have hS : (S : Set P).Nonempty := ⟨p 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩
  have hres :
      x -ᵥ (PaperLib.EuclideanGeometry.orthProj S hS x : P) =
        S.directionᗮ.starProjection (x -ᵥ p 0) :=
    PaperLib.EuclideanGeometry.vsub_orthProj_eq_starProjection S hS
      (subset_affineSpan ℝ _ ⟨0, rfl⟩) x
  rw [simplexVol_snoc_sq_eq_base_mul_dist_sq, dist_eq_norm_vsub V, hres]

/-- **Exact vertex gradient of squared simplex volume.** In any complete real inner product space
`V`, for fixed `p : Fin (n + 1) → V` and `x : V`, the map `y ↦ simplexVol (Fin.snoc p y) ^ 2`
has gradient `(2 / ((n + 1 : ℝ) ^ 2) * simplexVol p ^ 2) • (x - orthProj ... x)` at `x`. -/
theorem hasGradientAt_simplexVol_snoc_sq [CompleteSpace V] {n : ℕ} (p : Fin (n + 1) → V)
    (x : V) :
    HasGradientAt (fun y ↦ simplexVol (Fin.snoc p y) ^ 2)
      ((2 / ((n + 1 : ℝ) ^ 2) * simplexVol p ^ 2) •
        (x - (PaperLib.EuclideanGeometry.orthProj (affineSpan ℝ (Set.range p))
          ⟨p 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ x : V)))
      x := by
  let S := affineSpan ℝ (Set.range p)
  have hS : (S : Set V).Nonempty := ⟨p 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩
  let L : V →L[ℝ] V := S.directionᗮ.starProjection
  let g : V → V := fun y ↦ L (y - p 0)
  have hg_fderiv : HasFDerivAt g L x := by
    have hsub : HasFDerivAt (fun y : V ↦ y - p 0) (ContinuousLinearMap.id ℝ V) x :=
      (hasFDerivAt_id x).sub_const (p 0)
    exact L.hasFDerivAt.comp x hsub
  have hnorm_sq : HasFDerivAt (fun y ↦ ‖g y‖ ^ 2) (2 • (innerSL ℝ (g x)).comp L) x :=
    hg_fderiv.norm_sq
  have hdual : (2 • (innerSL ℝ (g x)).comp L) = InnerProductSpace.toDual ℝ V ((2 : ℝ) • g x) := by
    ext v
    rw [two_smul, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, two_smul, inner_add_left]
    have horth : ⟪g x, v - L v⟫ = 0 := by
      have h1 : g x ∈ S.directionᗮ := Submodule.starProjection_apply_mem S.directionᗮ (x - p 0)
      have h2 : v - L v ∈ S.directionᗮᗮ := Submodule.sub_starProjection_mem_orthogonal v
      exact Submodule.inner_right_of_mem_orthogonal h1 h2
    rw [inner_sub_right] at horth
    linarith
  rw [hdual] at hnorm_sq
  have hgrad_norm : HasGradientAt (fun y ↦ ‖g y‖ ^ 2) ((2 : ℝ) • g x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr hnorm_sq
  let c : ℝ := ((n + 1 : ℝ) ^ 2)⁻¹ * simplexVol p ^ 2
  have hfun : (fun y ↦ simplexVol (Fin.snoc p y) ^ 2) = fun y ↦ c * ‖g y‖ ^ 2 := by
    ext y
    exact simplexVol_snoc_sq_eq_base_mul_norm_starProjection_sq p y
  have hscaled : HasFDerivAt (fun y ↦ c * ‖g y‖ ^ 2)
      (c • InnerProductSpace.toDual ℝ V ((2 : ℝ) • g x)) x :=
    hgrad_norm.hasFDerivAt.const_mul c
  have hscaled_dual :
      c • InnerProductSpace.toDual ℝ V ((2 : ℝ) • g x) =
        InnerProductSpace.toDual ℝ V
          ((2 / ((n + 1 : ℝ) ^ 2) * simplexVol p ^ 2) •
            (x - (PaperLib.EuclideanGeometry.orthProj S hS x : V))) := by
    have hgx : g x = x - (PaperLib.EuclideanGeometry.orthProj S hS x : V) :=
      (PaperLib.EuclideanGeometry.vsub_orthProj_eq_starProjection S hS
        (subset_affineSpan ℝ _ ⟨0, rfl⟩) x).symm
    rw [← map_smul, smul_smul, hgx]
    congr 2
    simp only [c]
    ring
  rw [hfun]
  exact hasGradientAt_iff_hasFDerivAt.mpr (hscaled_dual ▸ hscaled)

/-- **Smoothness of squared simplex volume.** In any real inner product space `V`, the function
`p ↦ simplexVol p ^ 2` on `Fin (n + 1) → V` is `C^m` for every `m : WithTop ℕ∞` (including `∞` and
`ω`). -/
theorem contDiff_simplexVol_sq {n : ℕ} (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun p : Fin (n + 1) → V ↦ simplexVol p ^ 2) := by
  have hfun :
      (fun p : Fin (n + 1) → V ↦ simplexVol p ^ 2) =
        fun p ↦ ((n.factorial : ℝ) ^ 2)⁻¹ *
          (Matrix.gram ℝ (fun i : Fin n ↦ p i.succ - p 0)).det := by
    ext p
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hgram := simplexVol_sq_eq_gram_det p
    calc
      simplexVol p ^ 2 = ((n.factorial : ℝ) ^ 2)⁻¹ * ((n.factorial : ℝ) * simplexVol p) ^ 2 := by
        field_simp
      _ = ((n.factorial : ℝ) ^ 2)⁻¹ * (Matrix.gram ℝ (fun i : Fin n ↦ p i.succ - p 0)).det := by
        rw [hgram]; rfl
  rw [hfun]
  refine ContDiff.const_smul (((n.factorial : ℝ) ^ 2)⁻¹) ?_
  have hdet :
      (fun p : Fin (n + 1) → V ↦ (Matrix.gram ℝ (fun i : Fin n ↦ p i.succ - p 0)).det) =
        fun p ↦ ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) •
            ∏ i : Fin n, ⟪p (σ i).succ - p 0, p i.succ - p 0⟫ := by
    ext p
    rw [Matrix.det_apply']
    rfl
  rw [hdet]
  refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ (contDiff_prod fun i _ ↦ ?_)
  exact ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ V) (σ i).succ).sub
    (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ V) 0)).inner ℝ
    ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ V) i.succ).sub
      (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ V) 0))

/-- Bordered `(n + 2) × (n + 2)` Cayley–Menger matrix with polynomial squared-distance entries
`∑ k : Fin d, (X (i, k) - X (j, k)) ^ 2` in `MvPolynomial (Fin (n + 1) × Fin d) ℝ`. -/
noncomputable def cayleyMengerMatrixPoly (n d : ℕ) :
    Matrix (Option (Fin (n + 1))) (Option (Fin (n + 1)))
      (MvPolynomial (Fin (n + 1) × Fin d) ℝ) :=
  Matrix.of fun a b ↦
    match a, b with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some i, some j =>
      if i = j then 0 else ∑ k : Fin d, (MvPolynomial.X (i, k) - MvPolynomial.X (j, k)) ^ 2

/-- Definitional unfolding of `Affine.cayleyMengerMatrixPoly`. -/
theorem cayleyMengerMatrixPoly_def (n d : ℕ) :
    cayleyMengerMatrixPoly n d =
      Matrix.of fun a b ↦
        match a, b with
        | none, none => 0
        | none, some _ => 1
        | some _, none => 1
        | some i, some j =>
          if i = j then 0
          else ∑ k : Fin d, (MvPolynomial.X (i, k) - MvPolynomial.X (j, k)) ^ 2 :=
  rfl

@[simp, grind =]
theorem cayleyMengerMatrixPoly_none_none (n d : ℕ) :
    cayleyMengerMatrixPoly n d none none = 0 := rfl

@[simp, grind =]
theorem cayleyMengerMatrixPoly_none_some (n d : ℕ) (j : Fin (n + 1)) :
    cayleyMengerMatrixPoly n d none (some j) = 1 := rfl

@[simp, grind =]
theorem cayleyMengerMatrixPoly_some_none (n d : ℕ) (i : Fin (n + 1)) :
    cayleyMengerMatrixPoly n d (some i) none = 1 := rfl

@[simp, grind =]
theorem cayleyMengerMatrixPoly_some_some_self (n d : ℕ) (i : Fin (n + 1)) :
    cayleyMengerMatrixPoly n d (some i) (some i) = 0 := by
  simp [cayleyMengerMatrixPoly]

/-- Multivariate polynomial expressing squared `n`-simplex volume on `(EuclideanSpace ℝ (Fin d))`
via the Cayley–Menger determinant formula. -/
noncomputable def cayleyMengerVolumeSqPoly (n d : ℕ) :
    MvPolynomial (Fin (n + 1) × Fin d) ℝ :=
  MvPolynomial.C ((-1 : ℝ) ^ (n + 1) / (2 ^ n * (n.factorial : ℝ) ^ 2)) *
    (cayleyMengerMatrixPoly n d).det

/-- Definitional unfolding of `Affine.cayleyMengerVolumeSqPoly`. -/
theorem cayleyMengerVolumeSqPoly_def (n d : ℕ) :
    cayleyMengerVolumeSqPoly n d =
      MvPolynomial.C ((-1 : ℝ) ^ (n + 1) / (2 ^ n * (n.factorial : ℝ) ^ 2)) *
        (cayleyMengerMatrixPoly n d).det :=
  rfl

/-- Evaluating `Affine.cayleyMengerVolumeSqPoly n d` at the vertex coordinates of any tuple
`p : Fin (n + 1) → EuclideanSpace ℝ (Fin d)` recovers `simplexVol p ^ 2`. -/
theorem simplexVol_sq_eq_eval_cayleyMengerVolumeSqPoly {n d : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    simplexVol p ^ 2 =
      MvPolynomial.eval (fun ik : Fin (n + 1) × Fin d ↦ p ik.1 ik.2)
        (cayleyMengerVolumeSqPoly n d) := by
  let ev : MvPolynomial (Fin (n + 1) × Fin d) ℝ →+* ℝ :=
    MvPolynomial.eval (fun ik : Fin (n + 1) × Fin d ↦ p ik.1 ik.2)
  have hmap :
      (cayleyMengerMatrixPoly n d).map ev =
        PaperLib.EuclideanGeometry.abstractCayleyMengerMatrix
          (fun i j : Fin (n + 1) ↦ dist (p i) (p j) ^ 2) := by
    ext a b
    rcases a with _ | i <;> rcases b with _ | j
    · simp [cayleyMengerMatrixPoly_def]
    · simp [cayleyMengerMatrixPoly_def]
    · simp [cayleyMengerMatrixPoly_def]
    · by_cases hij : i = j
      · subst hij
        simp [cayleyMengerMatrixPoly_def]
      · simp only [Matrix.map_apply, cayleyMengerMatrixPoly_def, Matrix.of_apply, hij,
          ↓reduceIte, map_sum, map_pow, map_sub, ev, MvPolynomial.eval_X,
          PaperLib.EuclideanGeometry.abstractCayleyMengerMatrix_some_some_ne _ hij,
          EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]
  rw [simplexVol_sq_eq_cayleyMengerDet p, cayleyMengerVolumeSqPoly_def,
    PaperLib.EuclideanGeometry.abstractCayleyMengerDet_def]
  change _ = ev (MvPolynomial.C ((-1 : ℝ) ^ (n + 1) / (2 ^ n * (n.factorial : ℝ) ^ 2)) *
    (cayleyMengerMatrixPoly n d).det)
  rw [map_mul, show ev (MvPolynomial.C _) = _ from MvPolynomial.eval_C _, RingHom.map_det]
  rw [show ev.mapMatrix (cayleyMengerMatrixPoly n d) = (cayleyMengerMatrixPoly n d).map ev from rfl,
    hmap]

end VertexGradient

/-! ### 4. Non-degenerate and degenerate witnesses -/

section Witnesses

/-- **Non-degenerate witness.** The standard basis `n`-simplex in `EuclideanSpace ℝ (Fin n)` with
vertices `0, e_0, ..., e_{n - 1}` has volume `(n!)⁻¹`. -/
theorem simplexVol_stdBasis_eq (n : ℕ) :
    simplexVol (Fin.cases (0 : EuclideanSpace ℝ (Fin n))
      (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))) = (n.factorial : ℝ)⁻¹ := by
  let p : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.cases 0 (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))
  have hgram :
      Matrix.gram ℝ (fun i : Fin n ↦ p i.succ -ᵥ p 0) = 1 := by
    ext i j
    simp only [Matrix.gram_apply, p, Fin.cases_succ, Fin.cases_zero, vsub_eq_sub, sub_zero,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [EuclideanSpace.inner_single_left, hij]
  have hsq : ((n.factorial : ℝ) * simplexVol p) ^ 2 = 1 := by
    rw [simplexVol_sq_eq_gram_det p, hgram, Matrix.det_one]
  have hnonneg : 0 ≤ (n.factorial : ℝ) * simplexVol p :=
    mul_nonneg (Nat.cast_nonneg _) (simplexVol_nonneg p)
  have hprod : (n.factorial : ℝ) * simplexVol p = 1 := by
    nlinarith [sq_nonneg ((n.factorial : ℝ) * simplexVol p - 1)]
  exact eq_inv_of_mul_eq_one_right hprod

/-- **Degenerate witness.** The collinear triple `(0, 0), (1, 0), (2, 0)` in
`EuclideanSpace ℝ (Fin 2)` has zero `2`-simplex volume. -/
theorem simplexVol_collinear_eq_zero :
    simplexVol (![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[2, 0]] :
      Fin 3 → EuclideanSpace ℝ (Fin 2)) = 0 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[2, 0]]
  have h01 : dist (p 0) (p 1) = 1 := by
    rw [dist_eq_norm]
    have hnorm : ‖p 0 - p 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [p]
    have hn : 0 ≤ ‖p 0 - p 1‖ := norm_nonneg _
    nlinarith
  have h12 : dist (p 1) (p 2) = 1 := by
    rw [dist_eq_norm]
    have hnorm : ‖p 1 - p 2‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [p]
    have hn : 0 ≤ ‖p 1 - p 2‖ := norm_nonneg _
    nlinarith
  have h02 : dist (p 0) (p 2) = 2 := by
    rw [dist_eq_norm]
    have hnorm : ‖p 0 - p 2‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [p]
    have hn : 0 ≤ ‖p 0 - p 2‖ := norm_nonneg _
    nlinarith
  have hsq : simplexVol p ^ 2 = 0 := by
    rw [simplexVol_two_sq_heron, h01, h12, h02]
    norm_num
  exact sq_eq_zero_iff.mp hsq

end Witnesses

end Affine
