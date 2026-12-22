module

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.LinearAlgebra.Projectivization.Frame

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Collinearity, Projective Collineations, and Desargues' Theorem

This module develops collinearity, triangles, and triangle perspectivity for abstract point-line
configurations `(P, L)` with `[Membership P L]`, and establishes matrix collineations, finite
order and point/line counts, the determinant criterion for collinearity, equivalence with
`Projectivization.IsCollinear`, and Desargues' theorem in the coordinate projective plane
`PG₂(K) = (ℙ K (Fin 3 → K), ℙ K (Fin 3 → K))` over any field `K`.

## Main declarations

- `Configuration.CollinearTriple`, `Configuration.IsTriangle`,
  `Configuration.InPerspectiveFromPoint`, `Configuration.InPerspective`: abstract collinearity,
  triangles, and perspectivity from a point, with `_def`/`_iff` APIs, symmetry lemmas, and
  `Configuration.Iso` transfer.
- `Configuration.ofField.collineationOfMatrix`: projective collineation induced by `GL (Fin 3) K`
  acting contragrediently on lines via `(A⁻¹)ᵀ`.
- `Configuration.ofField.order_eq_card`, `Configuration.ofField.card_points_eq`,
  `Configuration.ofField.lineCount_eq`, `Configuration.ofField.pointCount_eq`: finite projective
  order `|K|`, point count `|K|² + |K| + 1`, and point/line degrees `|K| + 1` on `PG₂(K)`.
- `Configuration.ofField.collinearTriple_mk_iff_det_eq_zero`,
  `Configuration.ofField.collinearTriple_iff_det_rep_eq_zero`,
  `Configuration.ofField.isTriangle_mk_iff_det_ne_zero`,
  `Configuration.ofField.collinearTriple_iff_projectivization_isCollinear`: determinant and
  projective subspace characterizations of collinearity and triangles in `PG₂(K)`.
- `Configuration.ofField.desargues`, `Configuration.ofField.desargues_exists`,
  `Configuration.ofField.desargues_mkPoint`: Desargues' theorem in `PG₂(K)` over an arbitrary
  field `K`, together with `Configuration.ofField.desargues_witness_of_two_ne_zero`,
  `Configuration.ofField.desargues_witness_rat`, and `Configuration.ofField.isTriangle_stdBasis`.

## References

* Patrick J. Browne, Steven T. Dougherty, Padraig Ó Catháin, *Segre's theorem on ovals in
  Desarguesian projective planes*, arXiv:2301.05171 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Configuration

open scoped LinearAlgebra.Projectivization Matrix

section AbstractCollinearity

variable (L : Type*) {P : Type*} [Membership P L]

/-- Three points `p₁, p₂, p₃` in a configuration `(P, L)` are *collinear* if they lie on a common
line `l : L`. -/
def CollinearTriple (p₁ p₂ p₃ : P) : Prop := ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l

/-- Definitional unfolding of `Configuration.CollinearTriple`. -/
lemma collinearTriple_def (p₁ p₂ p₃ : P) :
    CollinearTriple L p₁ p₂ p₃ = ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l := rfl

/-- Explicit characterization of `Configuration.CollinearTriple`. -/
@[simp, grind =] lemma collinearTriple_iff {p₁ p₂ p₃ : P} :
    CollinearTriple L p₁ p₂ p₃ ↔ ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l := Iff.rfl

/-- Three points in a configuration `(P, L)` form a *triangle* if they are not collinear. -/
def IsTriangle (p₁ p₂ p₃ : P) : Prop := ¬ CollinearTriple L p₁ p₂ p₃

/-- Definitional unfolding of `Configuration.IsTriangle`. -/
lemma isTriangle_def (p₁ p₂ p₃ : P) :
    IsTriangle L p₁ p₂ p₃ = ¬ CollinearTriple L p₁ p₂ p₃ := rfl

/-- Explicit characterization of `Configuration.IsTriangle`. -/
@[simp, grind =] lemma isTriangle_iff {p₁ p₂ p₃ : P} :
    IsTriangle L p₁ p₂ p₃ ↔ ¬ CollinearTriple L p₁ p₂ p₃ := Iff.rfl

/-- Two ordered triples of points `(p₁, p₂, p₃)` and `(s₁, s₂, s₃)` are *in perspective from a
point* `c` if each corresponding pair `(pᵢ, sᵢ)` is collinear with `c`. -/
def InPerspectiveFromPoint (p₁ p₂ p₃ s₁ s₂ s₃ c : P) : Prop :=
  CollinearTriple L p₁ s₁ c ∧ CollinearTriple L p₂ s₂ c ∧ CollinearTriple L p₃ s₃ c

/-- Definitional unfolding of `Configuration.InPerspectiveFromPoint`. -/
lemma inPerspectiveFromPoint_def (p₁ p₂ p₃ s₁ s₂ s₃ c : P) :
    InPerspectiveFromPoint L p₁ p₂ p₃ s₁ s₂ s₃ c =
      (CollinearTriple L p₁ s₁ c ∧ CollinearTriple L p₂ s₂ c ∧ CollinearTriple L p₃ s₃ c) := rfl

/-- Explicit characterization of `Configuration.InPerspectiveFromPoint`. -/
@[simp, grind =] lemma inPerspectiveFromPoint_iff {p₁ p₂ p₃ s₁ s₂ s₃ c : P} :
    InPerspectiveFromPoint L p₁ p₂ p₃ s₁ s₂ s₃ c ↔
      CollinearTriple L p₁ s₁ c ∧ CollinearTriple L p₂ s₂ c ∧ CollinearTriple L p₃ s₃ c := Iff.rfl

/-- Two ordered triples `(p₁, p₂, p₃)` and `(s₁, s₂, s₃)` are *in perspective* (from a point) if
there exists a center of perspectivity `c : P`. -/
def InPerspective (p₁ p₂ p₃ s₁ s₂ s₃ : P) : Prop :=
  ∃ c : P, InPerspectiveFromPoint L p₁ p₂ p₃ s₁ s₂ s₃ c

/-- Definitional unfolding of `Configuration.InPerspective`. -/
lemma inPerspective_def (p₁ p₂ p₃ s₁ s₂ s₃ : P) :
    InPerspective L p₁ p₂ p₃ s₁ s₂ s₃ =
      ∃ c : P, InPerspectiveFromPoint L p₁ p₂ p₃ s₁ s₂ s₃ c := rfl

/-- Explicit characterization of `Configuration.InPerspective`. -/
@[simp, grind =] lemma inPerspective_iff {p₁ p₂ p₃ s₁ s₂ s₃ : P} :
    InPerspective L p₁ p₂ p₃ s₁ s₂ s₃ ↔
      ∃ c : P, InPerspectiveFromPoint L p₁ p₂ p₃ s₁ s₂ s₃ c := Iff.rfl

variable {L}

lemma CollinearTriple.swap₁₂ {p₁ p₂ p₃ : P} (h : CollinearTriple L p₁ p₂ p₃) :
    CollinearTriple L p₂ p₁ p₃ :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₂, h₁, h₃⟩

lemma CollinearTriple.swap₂₃ {p₁ p₂ p₃ : P} (h : CollinearTriple L p₁ p₂ p₃) :
    CollinearTriple L p₁ p₃ p₂ :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₁, h₃, h₂⟩

lemma CollinearTriple.swap₁₃ {p₁ p₂ p₃ : P} (h : CollinearTriple L p₁ p₂ p₃) :
    CollinearTriple L p₃ p₂ p₁ :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₃, h₂, h₁⟩

lemma CollinearTriple.rotateLeft {p₁ p₂ p₃ : P} (h : CollinearTriple L p₁ p₂ p₃) :
    CollinearTriple L p₂ p₃ p₁ :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₂, h₃, h₁⟩

lemma CollinearTriple.rotateRight {p₁ p₂ p₃ : P} (h : CollinearTriple L p₁ p₂ p₃) :
    CollinearTriple L p₃ p₁ p₂ :=
  let ⟨l, h₁, h₂, h₃⟩ := h; ⟨l, h₃, h₁, h₂⟩

lemma collinearTriple_comm₁₂ {p₁ p₂ p₃ : P} :
    CollinearTriple L p₁ p₂ p₃ ↔ CollinearTriple L p₂ p₁ p₃ :=
  ⟨CollinearTriple.swap₁₂, CollinearTriple.swap₁₂⟩

lemma collinearTriple_comm₂₃ {p₁ p₂ p₃ : P} :
    CollinearTriple L p₁ p₂ p₃ ↔ CollinearTriple L p₁ p₃ p₂ :=
  ⟨CollinearTriple.swap₂₃, CollinearTriple.swap₂₃⟩

lemma collinearTriple_comm₁₃ {p₁ p₂ p₃ : P} :
    CollinearTriple L p₁ p₂ p₃ ↔ CollinearTriple L p₃ p₂ p₁ :=
  ⟨CollinearTriple.swap₁₃, CollinearTriple.swap₁₃⟩

lemma IsTriangle.swap₁₂ {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) : IsTriangle L p₂ p₁ p₃ :=
  mt CollinearTriple.swap₁₂ h

lemma IsTriangle.swap₂₃ {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) : IsTriangle L p₁ p₃ p₂ :=
  mt CollinearTriple.swap₂₃ h

lemma IsTriangle.swap₁₃ {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) : IsTriangle L p₃ p₂ p₁ :=
  mt CollinearTriple.swap₁₃ h

lemma IsTriangle.rotateLeft {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) : IsTriangle L p₂ p₃ p₁ :=
  mt CollinearTriple.rotateRight h

lemma IsTriangle.rotateRight {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) : IsTriangle L p₃ p₁ p₂ :=
  mt CollinearTriple.rotateLeft h

lemma InPerspectiveFromPoint.symm {p₁ p₂ p₃ s₁ s₂ s₃ c : P}
    (h : InPerspectiveFromPoint L p₁ p₂ p₃ s₁ s₂ s₃ c) :
    InPerspectiveFromPoint L s₁ s₂ s₃ p₁ p₂ p₃ c :=
  ⟨h.1.swap₁₂, h.2.1.swap₁₂, h.2.2.swap₁₂⟩

lemma InPerspective.symm {p₁ p₂ p₃ s₁ s₂ s₃ : P} (h : InPerspective L p₁ p₂ p₃ s₁ s₂ s₃) :
    InPerspective L s₁ s₂ s₃ p₁ p₂ p₃ :=
  let ⟨c, hc⟩ := h; ⟨c, hc.symm⟩

/-- Every projective plane has at least two distinct points. -/
lemma ProjectivePlane.nontrivial_points [ProjectivePlane P L] : Nontrivial P := by
  obtain ⟨_, p₂, p₃, _, _, l₃, _, _, _, _, h₂₃, _, _, h₃₃⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  exact ⟨⟨p₂, p₃, fun h ↦ h₃₃ (h ▸ h₂₃)⟩⟩

/-- In a `HasLines` configuration with `[Nontrivial P]`, any two points lie on a common line. -/
lemma exists_line_mem_pair [HasLines P L] [Nontrivial P] (p q : P) : ∃ l : L, p ∈ l ∧ q ∈ l := by
  rcases eq_or_ne p q with rfl | hne
  · obtain ⟨r, hr⟩ := exists_ne p
    exact ⟨HasLines.mkLine hr.symm, (HasLines.mkLine_ax hr.symm).1, (HasLines.mkLine_ax hr.symm).1⟩
  · exact ⟨HasLines.mkLine hne, HasLines.mkLine_ax hne⟩

/-- In a `HasLines` configuration with `[Nontrivial P]`, a triple with `p₁ = p₂` is collinear. -/
lemma collinearTriple_of_eq_left [HasLines P L] [Nontrivial P] {p₁ p₂ p₃ : P} (h : p₁ = p₂) :
    CollinearTriple L p₁ p₂ p₃ := by
  subst h; obtain ⟨l, h₁, h₃⟩ := exists_line_mem_pair (L := L) p₁ p₃; exact ⟨l, h₁, h₁, h₃⟩

/-- In a `HasLines` configuration with `[Nontrivial P]`, a triple with `p₂ = p₃` is collinear. -/
lemma collinearTriple_of_eq_right [HasLines P L] [Nontrivial P] {p₁ p₂ p₃ : P} (h : p₂ = p₃) :
    CollinearTriple L p₁ p₂ p₃ := (collinearTriple_of_eq_left h).rotateRight

/-- In a `HasLines` configuration with `[Nontrivial P]`, a triple with `p₁ = p₃` is collinear. -/
lemma collinearTriple_of_eq_mid [HasLines P L] [Nontrivial P] {p₁ p₂ p₃ : P} (h : p₁ = p₃) :
    CollinearTriple L p₁ p₂ p₃ := (collinearTriple_of_eq_left h).swap₂₃

/-- The first two vertices of a triangle in a nontrivial `HasLines` configuration are distinct. -/
lemma IsTriangle.ne₁₂ [HasLines P L] [Nontrivial P] {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) :
    p₁ ≠ p₂ := fun heq ↦ h (collinearTriple_of_eq_left heq)

/-- The first and third vertices of a triangle in a nontrivial `HasLines` configuration are
distinct. -/
lemma IsTriangle.ne₁₃ [HasLines P L] [Nontrivial P] {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) :
    p₁ ≠ p₃ := fun heq ↦ h (collinearTriple_of_eq_mid heq)

/-- The second and third vertices of a triangle in a nontrivial `HasLines` configuration are
distinct. -/
lemma IsTriangle.ne₂₃ [HasLines P L] [Nontrivial P] {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) :
    p₂ ≠ p₃ := fun heq ↦ h (collinearTriple_of_eq_right heq)

/-- If `p₁, p₂, p₃` form a triangle and `l` passes through `p₁` and `p₂`, then `p₃ ∉ l`. -/
lemma IsTriangle.not_mem_side₁₂ {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) {l : L}
    (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) : p₃ ∉ l := fun h₃ ↦ h ⟨l, h₁, h₂, h₃⟩

/-- If `p₁, p₂, p₃` form a triangle and `l` passes through `p₁` and `p₃`, then `p₂ ∉ l`. -/
lemma IsTriangle.not_mem_side₁₃ {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) {l : L}
    (h₁ : p₁ ∈ l) (h₃ : p₃ ∈ l) : p₂ ∉ l := fun h₂ ↦ h ⟨l, h₁, h₂, h₃⟩

/-- If `p₁, p₂, p₃` form a triangle and `l` passes through `p₂` and `p₃`, then `p₁ ∉ l`. -/
lemma IsTriangle.not_mem_side₂₃ {p₁ p₂ p₃ : P} (h : IsTriangle L p₁ p₂ p₃) {l : L}
    (h₂ : p₂ ∈ l) (h₃ : p₃ ∈ l) : p₁ ∉ l := fun h₁ ↦ h ⟨l, h₁, h₂, h₃⟩

end AbstractCollinearity

namespace Iso

variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]

/-- Incidence isomorphisms preserve and reflect collinearity of three points. -/
@[grind =] lemma collinearTriple_iff (e : Iso P₁ L₁ P₂ L₂) {p₁ p₂ p₃ : P₁} :
    CollinearTriple L₂ (e.pointEquiv p₁) (e.pointEquiv p₂) (e.pointEquiv p₃) ↔
      CollinearTriple L₁ p₁ p₂ p₃ := by
  refine ⟨fun ⟨l, h₁, h₂, h₃⟩ ↦ ⟨e.lineEquiv.symm l, e.pointEquiv_mem_iff.mp h₁,
    e.pointEquiv_mem_iff.mp h₂, e.pointEquiv_mem_iff.mp h₃⟩,
    fun ⟨l, h₁, h₂, h₃⟩ ↦ ⟨e.lineEquiv l, e.mem_iff.mpr h₁, e.mem_iff.mpr h₂, e.mem_iff.mpr h₃⟩⟩

/-- Incidence isomorphisms preserve and reflect triangles. -/
@[grind =] lemma isTriangle_iff (e : Iso P₁ L₁ P₂ L₂) {p₁ p₂ p₃ : P₁} :
    IsTriangle L₂ (e.pointEquiv p₁) (e.pointEquiv p₂) (e.pointEquiv p₃) ↔
      IsTriangle L₁ p₁ p₂ p₃ := by
  simp only [Configuration.isTriangle_iff, e.collinearTriple_iff]

/-- Incidence isomorphisms preserve and reflect perspectivity from a given point. -/
@[grind =] lemma inPerspectiveFromPoint_iff (e : Iso P₁ L₁ P₂ L₂)
    {p₁ p₂ p₃ s₁ s₂ s₃ c : P₁} :
    InPerspectiveFromPoint L₂ (e.pointEquiv p₁) (e.pointEquiv p₂) (e.pointEquiv p₃)
      (e.pointEquiv s₁) (e.pointEquiv s₂) (e.pointEquiv s₃) (e.pointEquiv c) ↔
      InPerspectiveFromPoint L₁ p₁ p₂ p₃ s₁ s₂ s₃ c := by
  simp only [Configuration.inPerspectiveFromPoint_iff, e.collinearTriple_iff]

/-- Incidence isomorphisms preserve and reflect perspectivity of two triangles. -/
@[grind =] lemma inPerspective_iff (e : Iso P₁ L₁ P₂ L₂) {p₁ p₂ p₃ s₁ s₂ s₃ : P₁} :
    InPerspective L₂ (e.pointEquiv p₁) (e.pointEquiv p₂) (e.pointEquiv p₃)
      (e.pointEquiv s₁) (e.pointEquiv s₂) (e.pointEquiv s₃) ↔
      InPerspective L₁ p₁ p₂ p₃ s₁ s₂ s₃ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨e.pointEquiv.symm c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨e.pointEquiv c, ?_⟩⟩
  · simpa only [Equiv.apply_symm_apply] using e.inPerspectiveFromPoint_iff.mp
      (by simpa only [Equiv.apply_symm_apply] using hc)
  · exact e.inPerspectiveFromPoint_iff.mpr hc

end Iso

namespace ofField

section MatrixCollineation

variable {K : Type*} [Field K]

/-- Linear equivalence on `Fin 3 → K` given by left multiplication by `A : GL (Fin 3) K`. -/
def mulVecLinearEquiv (A : Matrix.GeneralLinearGroup (Fin 3) K) :
    (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
  (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv

/-- Contragredient matrix `(A⁻¹)ᵀ` in `GL (Fin 3) K`. -/
def contragredient (A : Matrix.GeneralLinearGroup (Fin 3) K) :
    Matrix.GeneralLinearGroup (Fin 3) K where
  val := (A⁻¹).valᵀ
  inv := A.valᵀ
  val_inv := by rw [← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, A.inv_mul, Matrix.transpose_one]

/-- Evaluating `mulVecLinearEquiv A` multiplies on the left by `A`. -/
@[simp, grind =] lemma mulVecLinearEquiv_apply (A : Matrix.GeneralLinearGroup (Fin 3) K)
    (v : Fin 3 → K) : mulVecLinearEquiv A v = A.val.mulVec v := rfl

/-- Evaluating `(mulVecLinearEquiv A).symm` multiplies on the left by `A⁻¹`. -/
@[simp, grind =] lemma mulVecLinearEquiv_symm_apply (A : Matrix.GeneralLinearGroup (Fin 3) K)
    (v : Fin 3 → K) : (mulVecLinearEquiv A).symm v = (A⁻¹).val.mulVec v := rfl

/-- Underlying matrix of `contragredient A` is `(A⁻¹)ᵀ`. -/
@[simp, grind =] lemma contragredient_val (A : Matrix.GeneralLinearGroup (Fin 3) K) :
    (contragredient A).val = (A⁻¹).valᵀ := rfl

/-- Underlying matrix of `(contragredient A)⁻¹` is `Aᵀ`. -/
@[simp, grind =] lemma contragredient_inv_val (A : Matrix.GeneralLinearGroup (Fin 3) K) :
    ((contragredient A)⁻¹).val = A.valᵀ := rfl

/-- Projective collineation of `PG₂(K) = (ℙ K (Fin 3 → K), ℙ K (Fin 3 → K))` induced by an
invertible `3 × 3` matrix `A : GL (Fin 3) K`, acting on points by `v ↦ A *ᵥ v` and contragrediently
on lines by `l ↦ (A⁻¹)ᵀ *ᵥ l`. -/
def collineationOfMatrix (A : Matrix.GeneralLinearGroup (Fin 3) K) :
    Collineation (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) where
  pointEquiv := Projectivization.mapEquiv (mulVecLinearEquiv A)
  lineEquiv := Projectivization.mapEquiv (mulVecLinearEquiv (contragredient A))
  mem_iff' {p l} := by
    induction p using Projectivization.ind with | h v hv =>
    induction l using Projectivization.ind with | h w hw =>
    rw [Projectivization.mapEquiv_mk, Projectivization.mapEquiv_mk, ofField.mem_iff,
      ofField.mem_iff, Projectivization.orthogonal_mk, Projectivization.orthogonal_mk]
    simp only [mulVecLinearEquiv_apply, contragredient_val]
    rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, A.inv_mul,
      Matrix.one_mulVec, dotProduct_comm]

/-- Evaluating the point bijection of `collineationOfMatrix A` on a point `mk K v hv`. -/
@[simp, grind =] lemma collineationOfMatrix_pointEquiv_mk
    (A : Matrix.GeneralLinearGroup (Fin 3) K) {v : Fin 3 → K} (hv : v ≠ 0) :
    (collineationOfMatrix A).pointEquiv (Projectivization.mk K v hv) =
      Projectivization.mk K (A.val.mulVec v)
        (map_zero (mulVecLinearEquiv A) ▸ (mulVecLinearEquiv A).injective.ne hv) := rfl

/-- Evaluating the inverse point bijection of `collineationOfMatrix A` on `mk K v hv`. -/
@[simp, grind =] lemma collineationOfMatrix_pointEquiv_symm_mk
    (A : Matrix.GeneralLinearGroup (Fin 3) K) {v : Fin 3 → K} (hv : v ≠ 0) :
    (collineationOfMatrix A).pointEquiv.symm (Projectivization.mk K v hv) =
      Projectivization.mk K ((A⁻¹).val.mulVec v)
        (map_zero (mulVecLinearEquiv A).symm ▸ (mulVecLinearEquiv A).symm.injective.ne hv) := rfl

/-- Evaluating the line bijection of `collineationOfMatrix A` on a line `mk K w hw`. -/
@[simp, grind =] lemma collineationOfMatrix_lineEquiv_mk
    (A : Matrix.GeneralLinearGroup (Fin 3) K) {w : Fin 3 → K} (hw : w ≠ 0) :
    (collineationOfMatrix A).lineEquiv (Projectivization.mk K w hw) =
      Projectivization.mk K ((A⁻¹).valᵀ.mulVec w)
        (map_zero (mulVecLinearEquiv (contragredient A)) ▸
          (mulVecLinearEquiv (contragredient A)).injective.ne hw) := rfl

/-- Evaluating the inverse line bijection of `collineationOfMatrix A` on `mk K w hw`. -/
@[simp, grind =] lemma collineationOfMatrix_lineEquiv_symm_mk
    (A : Matrix.GeneralLinearGroup (Fin 3) K) {w : Fin 3 → K} (hw : w ≠ 0) :
    (collineationOfMatrix A).lineEquiv.symm (Projectivization.mk K w hw) =
      Projectivization.mk K (A.valᵀ.mulVec w)
        (map_zero (mulVecLinearEquiv (contragredient A)).symm ▸
          (mulVecLinearEquiv (contragredient A)).symm.injective.ne hw) := rfl

/-- Incidence preservation for `Configuration.ofField.collineationOfMatrix`. -/
@[grind =] lemma collineationOfMatrix_mem_iff
    (A : Matrix.GeneralLinearGroup (Fin 3) K) {p l : ℙ K (Fin 3 → K)} :
    (collineationOfMatrix A).pointEquiv p ∈ (collineationOfMatrix A).lineEquiv l ↔ p ∈ l :=
  (collineationOfMatrix A).mem_iff

end MatrixCollineation

section FiniteCounts

variable (K : Type*) [Field K] [Finite K]

/-- Over a finite field `K`, the projective plane `PG₂(K)` has `|K|² + |K| + 1` points. -/
theorem card_points_eq :
    Nat.card (ℙ K (Fin 3 → K)) = Nat.card K ^ 2 + Nat.card K + 1 := by
  rw [Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)]
  simp [Finset.sum_range_succ]; ring

/-- Over a finite field `K`, the projective plane `PG₂(K)` has order `Nat.card K`. -/
theorem order_eq_card :
    let _ := ofField.projectivePlane K
    ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) = Nat.card K := by
  let _ := ofField.projectivePlane K
  cases nonempty_fintype (ℙ K (Fin 3 → K))
  have hpp := ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
  rw [← Nat.card_eq_fintype_card, card_points_eq K] at hpp
  nlinarith [ProjectivePlane.one_lt_order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))]

/-- Over a finite field `K`, every point of `PG₂(K)` lies on `Nat.card K + 1` lines. -/
theorem lineCount_eq (p : ℙ K (Fin 3 → K)) :
    lineCount (ℙ K (Fin 3 → K)) p = Nat.card K + 1 := by
  let _ := ofField.projectivePlane K
  rw [ProjectivePlane.lineCount_eq (ℙ K (Fin 3 → K)) p, order_eq_card K]

/-- Over a finite field `K`, every line of `PG₂(K)` contains `Nat.card K + 1` points. -/
theorem pointCount_eq (l : ℙ K (Fin 3 → K)) :
    pointCount (ℙ K (Fin 3 → K)) l = Nat.card K + 1 := by
  let _ := ofField.projectivePlane K
  rw [ProjectivePlane.pointCount_eq (ℙ K (Fin 3 → K)) l, order_eq_card K]

end FiniteCounts

section DeterminantCriterion

variable {K : Type*} [Field K]

private lemma det_of_rows_fin3 (u v w : Fin 3 → K) :
    Matrix.det (Matrix.of ![u, v, w]) =
      u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0
        + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]

/-- Three points `[u], [v], [w]` in `PG₂(K)` are collinear if and only if the `3 × 3` matrix with
rows `u, v, w` has determinant zero. -/
theorem collinearTriple_mk_iff_det_eq_zero {u v w : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    CollinearTriple (ℙ K (Fin 3 → K)) (Projectivization.mk K u hu) (Projectivization.mk K v hv)
      (Projectivization.mk K w hw) ↔ Matrix.det (Matrix.of ![u, v, w]) = 0 := by
  rw [collinearTriple_iff, ← Matrix.exists_mulVec_eq_zero_iff (M := Matrix.of ![u, v, w])]
  constructor
  · rintro ⟨l, h₁, h₂, h₃⟩
    induction l using Projectivization.ind with | h n hn =>
    refine ⟨n, hn, ?_⟩
    ext i
    fin_cases i
    · exact (Projectivization.orthogonal_mk hu hn).mp h₁
    · exact (Projectivization.orthogonal_mk hv hn).mp h₂
    · exact (Projectivization.orthogonal_mk hw hn).mp h₃
  · rintro ⟨n, hn, hmul⟩
    refine ⟨Projectivization.mk K n hn, ?_, ?_, ?_⟩
    · exact (Projectivization.orthogonal_mk hu hn).mpr
        (by simpa [Matrix.mulVec] using congr_fun hmul 0)
    · exact (Projectivization.orthogonal_mk hv hn).mpr
        (by simpa [Matrix.mulVec] using congr_fun hmul 1)
    · exact (Projectivization.orthogonal_mk hw hn).mpr
        (by simpa [Matrix.mulVec] using congr_fun hmul 2)

/-- Three points `p₁, p₂, p₃` in `PG₂(K)` are collinear if and only if the `3 × 3` matrix formed
by their representatives has determinant zero. -/
theorem collinearTriple_iff_det_rep_eq_zero (p₁ p₂ p₃ : ℙ K (Fin 3 → K)) :
    CollinearTriple (ℙ K (Fin 3 → K)) p₁ p₂ p₃ ↔
      Matrix.det (Matrix.of ![p₁.rep, p₂.rep, p₃.rep]) = 0 := by
  have h := collinearTriple_mk_iff_det_eq_zero p₁.rep_ne_zero p₂.rep_ne_zero p₃.rep_ne_zero
  simpa only [Projectivization.mk_rep] using h

/-- Three points `[u], [v], [w]` in `PG₂(K)` form a triangle if and only if the `3 × 3` matrix with
rows `u, v, w` has nonzero determinant. -/
theorem isTriangle_mk_iff_det_ne_zero {u v w : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    IsTriangle (ℙ K (Fin 3 → K)) (Projectivization.mk K u hu) (Projectivization.mk K v hv)
      (Projectivization.mk K w hw) ↔ Matrix.det (Matrix.of ![u, v, w]) ≠ 0 := by
  rw [isTriangle_iff, collinearTriple_mk_iff_det_eq_zero hu hv hw]

/-- Three points `p₁, p₂, p₃` in `PG₂(K)` form a triangle if and only if the `3 × 3` matrix formed
by their representatives has nonzero determinant. -/
theorem isTriangle_iff_det_rep_ne_zero (p₁ p₂ p₃ : ℙ K (Fin 3 → K)) :
    IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃ ↔
      Matrix.det (Matrix.of ![p₁.rep, p₂.rep, p₃.rep]) ≠ 0 := by
  rw [isTriangle_iff, collinearTriple_iff_det_rep_eq_zero]

/-- In `PG₂(K)`, combinatorial collinearity of three points coincides with
`Projectivization.IsCollinear {p₁, p₂, p₃}`. -/
theorem collinearTriple_iff_projectivization_isCollinear (p₁ p₂ p₃ : ℙ K (Fin 3 → K)) :
    CollinearTriple (ℙ K (Fin 3 → K)) p₁ p₂ p₃ ↔
      Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ K (Fin 3 → K))) := by
  induction p₁ using Projectivization.ind with | h u hu =>
  induction p₂ using Projectivization.ind with | h v hv =>
  induction p₃ using Projectivization.ind with | h w hw =>
  constructor
  · rintro ⟨l, h₁, h₂, h₃⟩
    induction l using Projectivization.ind with | h n hn =>
    let f : (Fin 3 → K) →ₗ[K] K :=
      { toFun := fun x ↦ x ⬝ᵥ n
        map_add' := fun x y ↦ add_dotProduct x y n
        map_smul' := fun c x ↦ by simp [smul_dotProduct] }
    have hsurj : Function.Surjective f := by
      have hne : ∃ x : Fin 3 → K, f x ≠ 0 := by
        obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := Function.ne_iff.mp hn
        refine ⟨Pi.single i 1, ?_⟩
        simpa [f] using hi
      obtain ⟨x, hx⟩ := hne
      intro y
      refine ⟨(y / f x) • x, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
    have hfin : Module.finrank K (LinearMap.ker f) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_fin_fun] at hrn
      omega
    refine ⟨(LinearMap.ker f).projectivization, inferInstance, ?_, ?_⟩
    · rw [Projectivization.Subspace.submodule.apply_symm_apply, hfin]
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact (Projectivization.orthogonal_mk hu hn).mp h₁
      · exact (Projectivization.orthogonal_mk hv hn).mp h₂
      · exact (Projectivization.orthogonal_mk hw hn).mp h₃
  · rintro ⟨M, _, hdim, hsub⟩
    have hlt : Module.finrank K M.submodule < Module.finrank K (Fin 3 → K) := by
      rw [Module.finrank_fin_fun]; omega
    have hnot : ¬ LinearIndependent K (Matrix.of ![u, v, w]) := by
      intro hli
      have hle : Submodule.span K (Set.range (Matrix.of ![u, v, w])) ≤ M.submodule := by
        rw [Submodule.span_le]
        rintro x ⟨i, rfl⟩
        fin_cases i
        · exact (Projectivization.Subspace.mem_submodule_iff M hu).mpr (hsub (by simp))
        · exact (Projectivization.Subspace.mem_submodule_iff M hv).mpr (hsub (by simp))
        · exact (Projectivization.Subspace.mem_submodule_iff M hw).mpr (hsub (by simp))
      have h3 : Module.finrank K (Submodule.span K (Set.range (Matrix.of ![u, v, w]))) = 3 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have := Submodule.finrank_mono hle
      omega
    rw [collinearTriple_mk_iff_det_eq_zero hu hv hw]
    exact Matrix.det_eq_zero_of_not_linearIndependent_rows (A := Matrix.of ![u, v, w]) hnot

end DeterminantCriterion

section Desargues

variable {K : Type*} [Field K]

private def e₀Vec : Fin 3 → K := ![1, 0, 0]

private def e₁Vec : Fin 3 → K := ![0, 1, 0]

private def e₂Vec : Fin 3 → K := ![0, 0, 1]

private def onesVec : Fin 3 → K := ![1, 1, 1]

private lemma e₀Vec_ne : (e₀Vec (K := K)) ≠ 0 := by intro h; simpa [e₀Vec] using congr_fun h 0

private lemma e₁Vec_ne : (e₁Vec (K := K)) ≠ 0 := by intro h; simpa [e₁Vec] using congr_fun h 1

private lemma e₂Vec_ne : (e₂Vec (K := K)) ≠ 0 := by intro h; simpa [e₂Vec] using congr_fun h 2

private lemma onesVec_ne : (onesVec (K := K)) ≠ 0 := by intro h; simpa [onesVec] using congr_fun h 0

private def e₀Pt : ℙ K (Fin 3 → K) := Projectivization.mk K e₀Vec e₀Vec_ne

private def e₁Pt : ℙ K (Fin 3 → K) := Projectivization.mk K e₁Vec e₁Vec_ne

private def e₂Pt : ℙ K (Fin 3 → K) := Projectivization.mk K e₂Vec e₂Vec_ne

private def onesPt : ℙ K (Fin 3 → K) := Projectivization.mk K onesVec onesVec_ne

private lemma dotProduct_fin3 (v w : Fin 3 → K) :
    v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma det_rows_eq_zero_of_sum_zero (u v w : Fin 3 → K) (h : u + v + w = 0) :
    Matrix.det (Matrix.of ![u, v, w]) = 0 := by
  have h1 : w = -(u + v) := eq_neg_of_add_eq_zero_right h
  have h0 : w 0 = -(u 0 + v 0) := congr_fun h1 0
  have h1' : w 1 = -(u 1 + v 1) := congr_fun h1 1
  have h2 : w 2 = -(u 2 + v 2) := congr_fun h1 2
  rw [det_of_rows_fin3, h0, h1', h2]
  ring

private lemma det_rows_eq_zero_of_lin_comb (u v w : Fin 3 → K) {c₁ c₂ : K}
    (h : w = c₁ • u + c₂ • v) : Matrix.det (Matrix.of ![u, v, w]) = 0 := by
  have h0 : w 0 = c₁ * u 0 + c₂ * v 0 := congr_fun h 0
  have h1 : w 1 = c₁ * u 1 + c₂ * v 1 := congr_fun h 1
  have h2 : w 2 = c₁ * u 2 + c₂ * v 2 := congr_fun h 2
  rw [det_of_rows_fin3, h0, h1, h2]; ring

private lemma exists_collineation_to_std_frame {p₁ p₂ p₃ c : ℙ K (Fin 3 → K)}
    (ht : IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃)
    (hc₁₂ : ¬ CollinearTriple (ℙ K (Fin 3 → K)) p₁ p₂ c)
    (hc₁₃ : ¬ CollinearTriple (ℙ K (Fin 3 → K)) p₁ p₃ c)
    (hc₂₃ : ¬ CollinearTriple (ℙ K (Fin 3 → K)) p₂ p₃ c) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) K,
      (collineationOfMatrix A).pointEquiv e₀Pt = p₁ ∧
      (collineationOfMatrix A).pointEquiv e₁Pt = p₂ ∧
      (collineationOfMatrix A).pointEquiv e₂Pt = p₃ ∧
      (collineationOfMatrix A).pointEquiv onesPt = c := by
  induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
  induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
  induction p₃ using Projectivization.ind with | h v₃ hv₃ =>
  induction c using Projectivization.ind with | h vc hvc =>
  have hdetT : Matrix.det (Matrix.of ![v₁, v₂, v₃])ᵀ ≠ 0 := by
    rw [Matrix.det_transpose]; exact (isTriangle_mk_iff_det_ne_zero hv₁ hv₂ hv₃).mp ht
  let M : Matrix.GeneralLinearGroup (Fin 3) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![v₁, v₂, v₃])ᵀ hdetT
  let a : Fin 3 → K := (M⁻¹).val.mulVec vc
  have hMa : M.val.mulVec a = vc := by simp [a, Matrix.mulVec_mulVec]
  have hvc_eq : vc = a 0 • v₁ + a 1 • v₂ + a 2 • v₃ := by
    ext i; have hi := congr_fun hMa i; rw [Matrix.mulVec, dotProduct_fin3] at hi
    change _ = a 0 * v₁ i + a 1 * v₂ i + a 2 * v₃ i
    have hM : M.val i 0 = v₁ i ∧ M.val i 1 = v₂ i ∧ M.val i 2 = v₃ i := ⟨rfl, rfl, rfl⟩
    rw [hM.1, hM.2.1, hM.2.2] at hi; linear_combination -hi
  have ha0 : a 0 ≠ 0 := fun h0 ↦ hc₂₃ <| (collinearTriple_mk_iff_det_eq_zero hv₂ hv₃ hvc).mpr <|
    det_rows_eq_zero_of_lin_comb v₂ v₃ vc (c₁ := a 1) (c₂ := a 2) (by simpa [h0] using hvc_eq)
  have ha1 : a 1 ≠ 0 := fun h1 ↦ hc₁₃ <| (collinearTriple_mk_iff_det_eq_zero hv₁ hv₃ hvc).mpr <|
    det_rows_eq_zero_of_lin_comb v₁ v₃ vc (c₁ := a 0) (c₂ := a 2) (by simpa [h1] using hvc_eq)
  have ha2 : a 2 ≠ 0 := fun h2 ↦ hc₁₂ <| (collinearTriple_mk_iff_det_eq_zero hv₁ hv₂ hvc).mpr <|
    det_rows_eq_zero_of_lin_comb v₁ v₂ vc (c₁ := a 0) (c₂ := a 1) (by simpa [h2] using hvc_eq)
  have hDdet : (Matrix.diagonal a).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact mul_ne_zero (mul_ne_zero ha0 ha1) ha2
  let D : Matrix.GeneralLinearGroup (Fin 3) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal a) hDdet
  let A : Matrix.GeneralLinearGroup (Fin 3) K := M * D
  have hcol : ∀ (j : Fin 3) (ej : Fin 3 → K), ej = Pi.single j 1 →
      A.val.mulVec ej = a j • (Matrix.of ![v₁, v₂, v₃] j) := fun j ej hej ↦ by
    ext i; change (M.val * D.val).mulVec ej i = a j * Matrix.of ![v₁, v₂, v₃] j i
    rw [← Matrix.mulVec_mulVec, hej]
    have hD : D.val.mulVec (Pi.single j 1) = Pi.single j (a j) := by
      ext k; by_cases hkj : k = j <;> simp [D, Matrix.mulVec_diagonal, hkj]
    rw [hD, Matrix.mulVec, dotProduct_single, mul_comm]; rfl
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · rw [e₀Pt, collineationOfMatrix_pointEquiv_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨a 0, (hcol 0 e₀Vec (by ext k; fin_cases k <;> simp [e₀Vec])).symm⟩
  · rw [e₁Pt, collineationOfMatrix_pointEquiv_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨a 1, (hcol 1 e₁Vec (by ext k; fin_cases k <;> simp [e₁Vec])).symm⟩
  · rw [e₂Pt, collineationOfMatrix_pointEquiv_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨a 2, (hcol 2 e₂Vec (by ext k; fin_cases k <;> simp [e₂Vec])).symm⟩
  · rw [onesPt, collineationOfMatrix_pointEquiv_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    rw [one_smul]; symm; change (M.val * D.val).mulVec onesVec = vc; rw [← Matrix.mulVec_mulVec]
    have hDones : D.val.mulVec onesVec = a := by
      ext j; fin_cases j <;> simp [D, onesVec, Matrix.mulVec_diagonal]
    rw [hDones, hMa]

private lemma mem_mk_of_dot3 {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0) :
    Projectivization.mk K u hu ∈ Projectivization.mk K v hv := by
  rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_fin3]; exact h

private lemma mem_line_of_sub {u v w : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    {l : ℙ K (Fin 3 → K)} (h1 : Projectivization.mk K u hu ∈ l)
    (h2 : Projectivization.mk K v hv ∈ l) (hsub : w = u - v) :
    Projectivization.mk K w hw ∈ l := by
  induction l using Projectivization.ind with | h n hn =>
  rw [ofField.mem_iff, Projectivization.orthogonal_mk] at h1 h2 ⊢
  rw [hsub, sub_dotProduct, h1, h2, sub_self]

private lemma std_collinear_s₁ {s : ℙ K (Fin 3 → K)}
    (hs : CollinearTriple (ℙ K (Fin 3 → K)) e₀Pt s onesPt) (hne : s ≠ e₀Pt) :
    ∃ t : K, s = Projectivization.mk K ![1 + t, 1, 1] (by intro h; simpa using congr_fun h 1) := by
  induction s using Projectivization.ind with | h v hv =>
  have hdet := (collinearTriple_mk_iff_det_eq_zero e₀Vec_ne hv onesVec_ne).mp hs
  rw [det_of_rows_fin3] at hdet
  have hv12 : v 1 = v 2 := by
    simp only [e₀Vec, onesVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hdet
    linear_combination hdet
  have hv1 : v 1 ≠ 0 := fun h1 ↦ hne <| (Projectivization.mk_eq_mk_iff' ..).mpr
    ⟨v 0, by ext i; fin_cases i <;> simp [e₀Vec, h1, ← hv12]⟩
  refine ⟨v 0 / v 1 - 1, (Projectivization.mk_eq_mk_iff' ..).mpr ⟨v 1, ?_⟩⟩
  ext i; fin_cases i
  · change v 1 * (1 + (v 0 / v 1 - 1)) = v 0; field_simp [hv1]; ring
  · simp [hv12]
  · simp [hv12]

private lemma std_collinear_s₂ {s : ℙ K (Fin 3 → K)}
    (hs : CollinearTriple (ℙ K (Fin 3 → K)) e₁Pt s onesPt) (hne : s ≠ e₁Pt) :
    ∃ t : K, s = Projectivization.mk K ![1, 1 + t, 1] (by intro h; simpa using congr_fun h 0) := by
  induction s using Projectivization.ind with | h v hv =>
  have hdet := (collinearTriple_mk_iff_det_eq_zero e₁Vec_ne hv onesVec_ne).mp hs
  rw [det_of_rows_fin3] at hdet
  have hv02 : v 0 = v 2 := by
    simp only [e₁Vec, onesVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hdet
    linear_combination -hdet
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hne <| (Projectivization.mk_eq_mk_iff' ..).mpr
    ⟨v 1, by ext i; fin_cases i <;> simp [e₁Vec, h0, ← hv02]⟩
  refine ⟨v 1 / v 0 - 1, (Projectivization.mk_eq_mk_iff' ..).mpr ⟨v 0, ?_⟩⟩
  ext i; fin_cases i
  · simp [hv02]
  · change v 0 * (1 + (v 1 / v 0 - 1)) = v 1; field_simp [hv0]; ring
  · simp [hv02]

private lemma std_collinear_s₃ {s : ℙ K (Fin 3 → K)}
    (hs : CollinearTriple (ℙ K (Fin 3 → K)) e₂Pt s onesPt) (hne : s ≠ e₂Pt) :
    ∃ t : K, s = Projectivization.mk K ![1, 1, 1 + t] (by intro h; simpa using congr_fun h 0) := by
  induction s using Projectivization.ind with | h v hv =>
  have hdet := (collinearTriple_mk_iff_det_eq_zero e₂Vec_ne hv onesVec_ne).mp hs
  rw [det_of_rows_fin3] at hdet
  have hv01 : v 0 = v 1 := by
    simp only [e₂Vec, onesVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hdet
    linear_combination hdet
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hne <| (Projectivization.mk_eq_mk_iff' ..).mpr
    ⟨v 2, by ext i; fin_cases i <;> simp [e₂Vec, h0, ← hv01]⟩
  refine ⟨v 2 / v 0 - 1, (Projectivization.mk_eq_mk_iff' ..).mpr ⟨v 0, ?_⟩⟩
  ext i; fin_cases i
  · simp [hv01]
  · simp [hv01]
  · change v 0 * (1 + (v 2 / v 0 - 1)) = v 2; field_simp [hv0]; ring

private lemma desargues_std_frame
    {s₁ s₂ s₃ lp₁₂ lp₁₃ lp₂₃ ls₁₂ ls₁₃ ls₂₃ x₁₂ x₁₃ x₂₃ : ℙ K (Fin 3 → K)}
    (hs : IsTriangle (ℙ K (Fin 3 → K)) s₁ s₂ s₃)
    (hpersp : InPerspectiveFromPoint (ℙ K (Fin 3 → K)) e₀Pt e₁Pt e₂Pt s₁ s₂ s₃ onesPt)
    (hne₁ : s₁ ≠ e₀Pt) (hne₂ : s₂ ≠ e₁Pt) (hne₃ : s₃ ≠ e₂Pt)
    (hp₁₂₁ : e₀Pt ∈ lp₁₂) (hp₁₂₂ : e₁Pt ∈ lp₁₂)
    (hp₁₃₁ : e₀Pt ∈ lp₁₃) (hp₁₃₃ : e₂Pt ∈ lp₁₃)
    (hp₂₃₂ : e₁Pt ∈ lp₂₃) (hp₂₃₃ : e₂Pt ∈ lp₂₃)
    (hs₁₂₁ : s₁ ∈ ls₁₂) (hs₁₂₂ : s₂ ∈ ls₁₂)
    (hs₁₃₁ : s₁ ∈ ls₁₃) (hs₁₃₃ : s₃ ∈ ls₁₃)
    (hs₂₃₂ : s₂ ∈ ls₂₃) (hs₂₃₃ : s₃ ∈ ls₂₃)
    (hd₁₂ : lp₁₂ ≠ ls₁₂) (hd₁₃ : lp₁₃ ≠ ls₁₃) (hd₂₃ : lp₂₃ ≠ ls₂₃)
    (hx₁₂ : x₁₂ ∈ lp₁₂ ∧ x₁₂ ∈ ls₁₂) (hx₁₃ : x₁₃ ∈ lp₁₃ ∧ x₁₃ ∈ ls₁₃)
    (hx₂₃ : x₂₃ ∈ lp₂₃ ∧ x₂₃ ∈ ls₂₃) :
    CollinearTriple (ℙ K (Fin 3 → K)) x₁₂ x₁₃ x₂₃ := by
  let _ := ofField.projectivePlane K
  have _ : Nontrivial (ℙ K (Fin 3 → K)) :=
    ProjectivePlane.nontrivial_points (L := ℙ K (Fin 3 → K))
  obtain ⟨t₁, rfl⟩ := std_collinear_s₁ hpersp.1 hne₁
  obtain ⟨t₂, rfl⟩ := std_collinear_s₂ hpersp.2.1 hne₂
  obtain ⟨t₃, rfl⟩ := std_collinear_s₃ hpersp.2.2 hne₃
  have h12_ne : t₁ ≠ 0 ∨ t₂ ≠ 0 := by
    by_contra h0; push Not at h0; apply hs.ne₁₂; simp only [h0.1, h0.2, add_zero]
  have h13_ne : t₁ ≠ 0 ∨ t₃ ≠ 0 := by
    by_contra h0; push Not at h0; apply hs.ne₁₃; simp only [h0.1, h0.2, add_zero]
  have h23_ne : t₂ ≠ 0 ∨ t₃ ≠ 0 := by
    by_contra h0; push Not at h0; apply hs.ne₂₃; simp only [h0.1, h0.2, add_zero]
  let u₁₂ : Fin 3 → K := ![t₁, -t₂, 0]
  let u₁₃ : Fin 3 → K := ![-t₁, 0, t₃]
  let u₂₃ : Fin 3 → K := ![0, t₂, -t₃]
  have hu₁₂ : u₁₂ ≠ 0 := fun h0 ↦ h12_ne.elim
    (fun h ↦ h (by simpa [u₁₂] using congr_fun h0 0))
    (fun h ↦ h (neg_eq_zero.mp (by simpa [u₁₂] using congr_fun h0 1)))
  have hu₁₃ : u₁₃ ≠ 0 := fun h0 ↦ h13_ne.elim
    (fun h ↦ h (neg_eq_zero.mp (by simpa [u₁₃] using congr_fun h0 0)))
    (fun h ↦ h (by simpa [u₁₃] using congr_fun h0 2))
  have hu₂₃ : u₂₃ ≠ 0 := fun h0 ↦ h23_ne.elim
    (fun h ↦ h (by simpa [u₂₃] using congr_fun h0 1))
    (fun h ↦ h (neg_eq_zero.mp (by simpa [u₂₃] using congr_fun h0 2)))
  have hlp₁₂_eq : lp₁₂ = e₂Pt := PartialLinear.eq_of_ne_point
    (fun h ↦ by obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ..).mp h
                simpa [e₀Vec, e₁Vec] using congr_fun hc 0)
    hp₁₂₁ hp₁₂₂ (mem_mk_of_dot3 _ _ (by simp [e₀Vec, e₂Vec]))
    (mem_mk_of_dot3 _ _ (by simp [e₁Vec, e₂Vec]))
  have hlp₁₃_eq : lp₁₃ = e₁Pt := PartialLinear.eq_of_ne_point
    (fun h ↦ by obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ..).mp h
                simpa [e₀Vec, e₂Vec] using congr_fun hc 0)
    hp₁₃₁ hp₁₃₃ (mem_mk_of_dot3 _ _ (by simp [e₀Vec, e₁Vec]))
    (mem_mk_of_dot3 _ _ (by simp [e₂Vec, e₁Vec]))
  have hlp₂₃_eq : lp₂₃ = e₀Pt := PartialLinear.eq_of_ne_point
    (fun h ↦ by obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ..).mp h
                simpa [e₁Vec, e₂Vec] using congr_fun hc 1)
    hp₂₃₂ hp₂₃₃ (mem_mk_of_dot3 _ _ (by simp [e₁Vec, e₀Vec]))
    (mem_mk_of_dot3 _ _ (by simp [e₂Vec, e₀Vec]))
  have hx₁₂_eq : x₁₂ = Projectivization.mk K u₁₂ hu₁₂ := PartialLinear.eq_of_ne_line hd₁₂
    hx₁₂.1 (hlp₁₂_eq ▸ mem_mk_of_dot3 _ _ (by simp [u₁₂, e₂Vec]))
    hx₁₂.2 (mem_line_of_sub _ _ hu₁₂ hs₁₂₁ hs₁₂₂ (by ext i; fin_cases i <;> simp [u₁₂]))
  have hx₁₃_eq : x₁₃ = Projectivization.mk K u₁₃ hu₁₃ := PartialLinear.eq_of_ne_line hd₁₃
    hx₁₃.1 (hlp₁₃_eq ▸ mem_mk_of_dot3 _ _ (by simp [u₁₃, e₁Vec]))
    hx₁₃.2 (mem_line_of_sub _ _ hu₁₃ hs₁₃₃ hs₁₃₁ (by ext i; fin_cases i <;> simp [u₁₃]))
  have hx₂₃_eq : x₂₃ = Projectivization.mk K u₂₃ hu₂₃ := PartialLinear.eq_of_ne_line hd₂₃
    hx₂₃.1 (hlp₂₃_eq ▸ mem_mk_of_dot3 _ _ (by simp [u₂₃, e₀Vec]))
    hx₂₃.2 (mem_line_of_sub _ _ hu₂₃ hs₂₃₂ hs₂₃₃ (by ext i; fin_cases i <;> simp [u₂₃]))
  rw [hx₁₂_eq, hx₁₃_eq, hx₂₃_eq, collinearTriple_mk_iff_det_eq_zero hu₁₂ hu₁₃ hu₂₃]
  exact det_rows_eq_zero_of_sum_zero u₁₂ u₁₃ u₂₃ (by ext i; fin_cases i <;> simp [u₁₂, u₁₃, u₂₃])

private lemma collinear_of_center_eq_vertex₁
    {p₁ p₂ p₃ s₁ s₂ s₃ lp₁₂ lp₁₃ lp₂₃ ls₁₂ ls₁₃ ls₂₃ x₁₂ x₁₃ x₂₃ : ℙ K (Fin 3 → K)}
    (hp : IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃)
    (hpersp : InPerspectiveFromPoint (ℙ K (Fin 3 → K)) p₁ p₂ p₃ s₁ s₂ s₃ p₁)
    (hp₁₂₁ : p₁ ∈ lp₁₂) (hp₁₂₂ : p₂ ∈ lp₁₂)
    (hp₁₃₁ : p₁ ∈ lp₁₃) (hp₁₃₃ : p₃ ∈ lp₁₃)
    (hs₁₂₂ : s₂ ∈ ls₁₂) (hs₁₃₃ : s₃ ∈ ls₁₃) (hs₂₃₂ : s₂ ∈ ls₂₃) (hs₂₃₃ : s₃ ∈ ls₂₃)
    (hd₁₂ : lp₁₂ ≠ ls₁₂) (hd₁₃ : lp₁₃ ≠ ls₁₃)
    (hx₁₂ : x₁₂ ∈ lp₁₂ ∧ x₁₂ ∈ ls₁₂) (hx₁₃ : x₁₃ ∈ lp₁₃ ∧ x₁₃ ∈ ls₁₃)
    (hx₂₃ : x₂₃ ∈ lp₂₃ ∧ x₂₃ ∈ ls₂₃) :
    CollinearTriple (ℙ K (Fin 3 → K)) x₁₂ x₁₃ x₂₃ := by
  let _ := ofField.projectivePlane K
  have _ : Nontrivial (ℙ K (Fin 3 → K)) :=
    ProjectivePlane.nontrivial_points (L := ℙ K (Fin 3 → K))
  obtain ⟨m₂, hm₂_p₂, hm₂_s₂, hm₂_p₁⟩ := hpersp.2.1
  have hm₂_eq : m₂ = lp₁₂ := PartialLinear.eq_of_ne_point hp.ne₁₂ hm₂_p₁ hm₂_p₂ hp₁₂₁ hp₁₂₂
  have hs₂_lp₁₂ : s₂ ∈ lp₁₂ := hm₂_eq ▸ hm₂_s₂
  have hx₁₂_eq : x₁₂ = s₂ := PartialLinear.eq_of_ne_line hd₁₂ hx₁₂.1 hs₂_lp₁₂ hx₁₂.2 hs₁₂₂
  obtain ⟨m₃, hm₃_p₃, hm₃_s₃, hm₃_p₁⟩ := hpersp.2.2
  have hm₃_eq : m₃ = lp₁₃ := PartialLinear.eq_of_ne_point hp.ne₁₃ hm₃_p₁ hm₃_p₃ hp₁₃₁ hp₁₃₃
  have hs₃_lp₁₃ : s₃ ∈ lp₁₃ := hm₃_eq ▸ hm₃_s₃
  have hx₁₃_eq : x₁₃ = s₃ := PartialLinear.eq_of_ne_line hd₁₃ hx₁₃.1 hs₃_lp₁₃ hx₁₃.2 hs₁₃₃
  exact ⟨ls₂₃, hx₁₂_eq ▸ hs₂₃₂, hx₁₃_eq ▸ hs₂₃₃, hx₂₃.2⟩

private lemma not_collinear_center_side
    {p₁ p₂ s₁ s₂ c lp₁₂ ls₁₂ : ℙ K (Fin 3 → K)}
    (hp₁₂_ne : p₁ ≠ p₂) (hs₁₂_ne : s₁ ≠ s₂)
    (hc₁ : c ≠ p₁) (hc₂ : c ≠ p₂)
    (h1 : CollinearTriple (ℙ K (Fin 3 → K)) p₁ s₁ c)
    (h2 : CollinearTriple (ℙ K (Fin 3 → K)) p₂ s₂ c)
    (hp₁₂₁ : p₁ ∈ lp₁₂) (hp₁₂₂ : p₂ ∈ lp₁₂)
    (hs₁₂₁ : s₁ ∈ ls₁₂) (hs₁₂₂ : s₂ ∈ ls₁₂)
    (hd₁₂ : lp₁₂ ≠ ls₁₂) :
    ¬ CollinearTriple (ℙ K (Fin 3 → K)) p₁ p₂ c := by
  let _ := ofField.projectivePlane K
  rintro ⟨m, hm₁, hm₂, hmc⟩
  have hm_eq : m = lp₁₂ := PartialLinear.eq_of_ne_point hp₁₂_ne hm₁ hm₂ hp₁₂₁ hp₁₂₂
  have hc_lp : c ∈ lp₁₂ := hm_eq ▸ hmc
  obtain ⟨m₁, hm₁_p₁, hm₁_s₁, hm₁_c⟩ := h1
  have hm₁_eq : m₁ = lp₁₂ := PartialLinear.eq_of_ne_point hc₁.symm hm₁_p₁ hm₁_c hp₁₂₁ hc_lp
  obtain ⟨m₂, hm₂_p₂, hm₂_s₂, hm₂_c⟩ := h2
  have hm₂_eq : m₂ = lp₁₂ := PartialLinear.eq_of_ne_point hc₂.symm hm₂_p₂ hm₂_c hp₁₂₂ hc_lp
  exact hd₁₂ (PartialLinear.eq_of_ne_point hs₁₂_ne (hm₁_eq ▸ hm₁_s₁) (hm₂_eq ▸ hm₂_s₂) hs₁₂₁ hs₁₂₂)

/-- **Desargues' theorem** in `PG₂(K)` over any field `K`: if two triangles `(p₁, p₂, p₃)` and
`(s₁, s₂, s₃)` are in perspective from a point and their corresponding side lines are distinct,
then the three intersection points `x₁₂ = p₁p₂ ∩ s₁s₂`, `x₁₃ = p₁p₃ ∩ s₁s₃`, and
`x₂₃ = p₂p₃ ∩ s₂s₃` are collinear. -/
theorem desargues
    {p₁ p₂ p₃ s₁ s₂ s₃ lp₁₂ lp₁₃ lp₂₃ ls₁₂ ls₁₃ ls₂₃ x₁₂ x₁₃ x₂₃ : ℙ K (Fin 3 → K)}
    (hp : IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃)
    (hs : IsTriangle (ℙ K (Fin 3 → K)) s₁ s₂ s₃)
    (hpersp : InPerspective (ℙ K (Fin 3 → K)) p₁ p₂ p₃ s₁ s₂ s₃)
    (hp₁₂₁ : p₁ ∈ lp₁₂) (hp₁₂₂ : p₂ ∈ lp₁₂)
    (hp₁₃₁ : p₁ ∈ lp₁₃) (hp₁₃₃ : p₃ ∈ lp₁₃)
    (hp₂₃₂ : p₂ ∈ lp₂₃) (hp₂₃₃ : p₃ ∈ lp₂₃)
    (hs₁₂₁ : s₁ ∈ ls₁₂) (hs₁₂₂ : s₂ ∈ ls₁₂)
    (hs₁₃₁ : s₁ ∈ ls₁₃) (hs₁₃₃ : s₃ ∈ ls₁₃)
    (hs₂₃₂ : s₂ ∈ ls₂₃) (hs₂₃₃ : s₃ ∈ ls₂₃)
    (hd₁₂ : lp₁₂ ≠ ls₁₂) (hd₁₃ : lp₁₃ ≠ ls₁₃) (hd₂₃ : lp₂₃ ≠ ls₂₃)
    (hx₁₂ : x₁₂ ∈ lp₁₂ ∧ x₁₂ ∈ ls₁₂) (hx₁₃ : x₁₃ ∈ lp₁₃ ∧ x₁₃ ∈ ls₁₃)
    (hx₂₃ : x₂₃ ∈ lp₂₃ ∧ x₂₃ ∈ ls₂₃) :
    CollinearTriple (ℙ K (Fin 3 → K)) x₁₂ x₁₃ x₂₃ := by
  let _ := ofField.projectivePlane K
  have _ : Nontrivial (ℙ K (Fin 3 → K)) :=
    ProjectivePlane.nontrivial_points (L := ℙ K (Fin 3 → K))
  obtain ⟨c, hc⟩ := hpersp
  by_cases heq₁ : p₁ = s₁
  · have h₁₂ : x₁₂ = p₁ := PartialLinear.eq_of_ne_line hd₁₂ hx₁₂.1 hp₁₂₁ hx₁₂.2 (heq₁ ▸ hs₁₂₁)
    have h₁₃ : x₁₃ = p₁ := PartialLinear.eq_of_ne_line hd₁₃ hx₁₃.1 hp₁₃₁ hx₁₃.2 (heq₁ ▸ hs₁₃₁)
    exact collinearTriple_of_eq_left (h₁₂.trans h₁₃.symm)
  by_cases heq₂ : p₂ = s₂
  · have h₁₂ : x₁₂ = p₂ := PartialLinear.eq_of_ne_line hd₁₂ hx₁₂.1 hp₁₂₂ hx₁₂.2 (heq₂ ▸ hs₁₂₂)
    have h₂₃ : x₂₃ = p₂ := PartialLinear.eq_of_ne_line hd₂₃ hx₂₃.1 hp₂₃₂ hx₂₃.2 (heq₂ ▸ hs₂₃₂)
    exact collinearTriple_of_eq_mid (h₁₂.trans h₂₃.symm)
  by_cases heq₃ : p₃ = s₃
  · have h₁₃ : x₁₃ = p₃ := PartialLinear.eq_of_ne_line hd₁₃ hx₁₃.1 hp₁₃₃ hx₁₃.2 (heq₃ ▸ hs₁₃₃)
    have h₂₃ : x₂₃ = p₃ := PartialLinear.eq_of_ne_line hd₂₃ hx₂₃.1 hp₂₃₃ hx₂₃.2 (heq₃ ▸ hs₂₃₃)
    exact collinearTriple_of_eq_right (h₁₃.trans h₂₃.symm)
  by_cases hc₁ : c = p₁
  · subst hc₁
    exact collinear_of_center_eq_vertex₁ hp hc hp₁₂₁ hp₁₂₂ hp₁₃₁ hp₁₃₃
      hs₁₂₂ hs₁₃₃ hs₂₃₂ hs₂₃₃ hd₁₂ hd₁₃ hx₁₂ hx₁₃ hx₂₃
  by_cases hc₂ : c = p₂
  · subst hc₂
    have h := collinear_of_center_eq_vertex₁ hp.swap₁₂ ⟨hc.2.1, hc.1, hc.2.2⟩
      hp₁₂₂ hp₁₂₁ hp₂₃₂ hp₂₃₃ hs₁₂₁ hs₂₃₃ hs₁₃₁ hs₁₃₃ hd₁₂ hd₂₃ hx₁₂ hx₂₃ hx₁₃
    exact h.swap₂₃
  by_cases hc₃ : c = p₃
  · subst hc₃
    have h := collinear_of_center_eq_vertex₁ hp.swap₁₃ ⟨hc.2.2, hc.2.1, hc.1⟩
      hp₂₃₃ hp₂₃₂ hp₁₃₃ hp₁₃₁ hs₂₃₂ hs₁₃₁ hs₁₂₂ hs₁₂₁ hd₂₃ hd₁₃ hx₂₃ hx₁₃ hx₁₂
    exact h.swap₁₃
  have hnc₁₂ : ¬ CollinearTriple (ℙ K (Fin 3 → K)) p₁ p₂ c :=
    not_collinear_center_side hp.ne₁₂ hs.ne₁₂ hc₁ hc₂ hc.1 hc.2.1 hp₁₂₁ hp₁₂₂ hs₁₂₁ hs₁₂₂ hd₁₂
  have hnc₁₃ : ¬ CollinearTriple (ℙ K (Fin 3 → K)) p₁ p₃ c :=
    not_collinear_center_side hp.ne₁₃ hs.ne₁₃ hc₁ hc₃ hc.1 hc.2.2 hp₁₃₁ hp₁₃₃ hs₁₃₁ hs₁₃₃ hd₁₃
  have hnc₂₃ : ¬ CollinearTriple (ℙ K (Fin 3 → K)) p₂ p₃ c :=
    not_collinear_center_side hp.ne₂₃ hs.ne₂₃ hc₂ hc₃ hc.2.1 hc.2.2 hp₂₃₂ hp₂₃₃ hs₂₃₂ hs₂₃₃ hd₂₃
  obtain ⟨A, hA₁, hA₂, hA₃, hAc⟩ := exists_collineation_to_std_frame hp hnc₁₂ hnc₁₃ hnc₂₃
  let e : Iso (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) :=
    (collineationOfMatrix A).toIso.symm
  have he₁ : e.pointEquiv p₁ = e₀Pt := by rw [← hA₁]; exact e.pointEquiv.apply_symm_apply _
  have he₂ : e.pointEquiv p₂ = e₁Pt := by rw [← hA₂]; exact e.pointEquiv.apply_symm_apply _
  have he₃ : e.pointEquiv p₃ = e₂Pt := by rw [← hA₃]; exact e.pointEquiv.apply_symm_apply _
  have hec : e.pointEquiv c = onesPt := by rw [← hAc]; exact e.pointEquiv.apply_symm_apply _
  have hstd :
      CollinearTriple (ℙ K (Fin 3 → K)) (e.pointEquiv x₁₂) (e.pointEquiv x₁₃) (e.pointEquiv x₂₃) :=
    desargues_std_frame
      (e.isTriangle_iff.mpr hs)
      (by simpa only [he₁, he₂, he₃, hec] using e.inPerspectiveFromPoint_iff.mpr hc)
      (by rw [← he₁]; exact e.pointEquiv.injective.ne (Ne.symm heq₁))
      (by rw [← he₂]; exact e.pointEquiv.injective.ne (Ne.symm heq₂))
      (by rw [← he₃]; exact e.pointEquiv.injective.ne (Ne.symm heq₃))
      (he₁ ▸ e.mem_iff.mpr hp₁₂₁) (he₂ ▸ e.mem_iff.mpr hp₁₂₂)
      (he₁ ▸ e.mem_iff.mpr hp₁₃₁) (he₃ ▸ e.mem_iff.mpr hp₁₃₃)
      (he₂ ▸ e.mem_iff.mpr hp₂₃₂) (he₃ ▸ e.mem_iff.mpr hp₂₃₃)
      (e.mem_iff.mpr hs₁₂₁) (e.mem_iff.mpr hs₁₂₂)
      (e.mem_iff.mpr hs₁₃₁) (e.mem_iff.mpr hs₁₃₃)
      (e.mem_iff.mpr hs₂₃₂) (e.mem_iff.mpr hs₂₃₃)
      (e.lineEquiv.injective.ne hd₁₂) (e.lineEquiv.injective.ne hd₁₃)
      (e.lineEquiv.injective.ne hd₂₃)
      ⟨e.mem_iff.mpr hx₁₂.1, e.mem_iff.mpr hx₁₂.2⟩
      ⟨e.mem_iff.mpr hx₁₃.1, e.mem_iff.mpr hx₁₃.2⟩
      ⟨e.mem_iff.mpr hx₂₃.1, e.mem_iff.mpr hx₂₃.2⟩
  exact e.collinearTriple_iff.mp hstd

private lemma exists_common_point_ofField (l₁ l₂ : ℙ K (Fin 3 → K)) :
    ∃ x : ℙ K (Fin 3 → K), x ∈ l₁ ∧ x ∈ l₂ := by
  let _ := ofField.projectivePlane K
  rcases eq_or_ne l₁ l₂ with rfl | hne
  · obtain ⟨p, _, _, _, _, _, hp, -⟩ :=
      ProjectivePlane.exists_three_points_mem (P := ℙ K (Fin 3 → K)) l₁
    exact ⟨p, hp, hp⟩
  · exact ⟨HasPoints.mkPoint hne, HasPoints.mkPoint_ax hne⟩

/-- **Existential form of Desargues' theorem** in `PG₂(K)` over any field `K` (without assuming
corresponding sides are distinct): if two triangles `(p₁, p₂, p₃)` and `(s₁, s₂, s₃)` are in
perspective from a point, then there exist intersection points `x₁₂ ∈ lp₁₂ ∩ ls₁₂`,
`x₁₃ ∈ lp₁₃ ∩ ls₁₃`, and `x₂₃ ∈ lp₂₃ ∩ ls₂₃` that are collinear. -/
theorem desargues_exists
    {p₁ p₂ p₃ s₁ s₂ s₃ lp₁₂ lp₁₃ lp₂₃ ls₁₂ ls₁₃ ls₂₃ : ℙ K (Fin 3 → K)}
    (hp : IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃)
    (hs : IsTriangle (ℙ K (Fin 3 → K)) s₁ s₂ s₃)
    (hpersp : InPerspective (ℙ K (Fin 3 → K)) p₁ p₂ p₃ s₁ s₂ s₃)
    (hp₁₂₁ : p₁ ∈ lp₁₂) (hp₁₂₂ : p₂ ∈ lp₁₂)
    (hp₁₃₁ : p₁ ∈ lp₁₃) (hp₁₃₃ : p₃ ∈ lp₁₃)
    (hp₂₃₂ : p₂ ∈ lp₂₃) (hp₂₃₃ : p₃ ∈ lp₂₃)
    (hs₁₂₁ : s₁ ∈ ls₁₂) (hs₁₂₂ : s₂ ∈ ls₁₂)
    (hs₁₃₁ : s₁ ∈ ls₁₃) (hs₁₃₃ : s₃ ∈ ls₁₃)
    (hs₂₃₂ : s₂ ∈ ls₂₃) (hs₂₃₃ : s₃ ∈ ls₂₃) :
    ∃ x₁₂ x₁₃ x₂₃ : ℙ K (Fin 3 → K),
      (x₁₂ ∈ lp₁₂ ∧ x₁₂ ∈ ls₁₂) ∧ (x₁₃ ∈ lp₁₃ ∧ x₁₃ ∈ ls₁₃) ∧ (x₂₃ ∈ lp₂₃ ∧ x₂₃ ∈ ls₂₃) ∧
      CollinearTriple (ℙ K (Fin 3 → K)) x₁₂ x₁₃ x₂₃ := by
  let _ := ofField.projectivePlane K
  have _ : Nontrivial (ℙ K (Fin 3 → K)) :=
    ProjectivePlane.nontrivial_points (L := ℙ K (Fin 3 → K))
  by_cases hd₁₂ : lp₁₂ = ls₁₂
  · subst hd₁₂
    obtain ⟨x₁₃, hx₁₃⟩ := exists_common_point_ofField lp₁₃ ls₁₃
    obtain ⟨x₂₃, hx₂₃⟩ := exists_common_point_ofField lp₂₃ ls₂₃
    obtain ⟨l, hl₁₃, hl₂₃⟩ := exists_line_mem_pair (L := ℙ K (Fin 3 → K)) x₁₃ x₂₃
    obtain ⟨x₁₂, hx₁₂_l, hx₁₂_lp⟩ := exists_common_point_ofField l lp₁₂
    exact ⟨x₁₂, x₁₃, x₂₃, ⟨hx₁₂_lp, hx₁₂_lp⟩, hx₁₃, hx₂₃, ⟨l, hx₁₂_l, hl₁₃, hl₂₃⟩⟩
  by_cases hd₁₃ : lp₁₃ = ls₁₃
  · subst hd₁₃
    obtain ⟨x₁₂, hx₁₂⟩ := exists_common_point_ofField lp₁₂ ls₁₂
    obtain ⟨x₂₃, hx₂₃⟩ := exists_common_point_ofField lp₂₃ ls₂₃
    obtain ⟨l, hl₁₂, hl₂₃⟩ := exists_line_mem_pair (L := ℙ K (Fin 3 → K)) x₁₂ x₂₃
    obtain ⟨x₁₃, hx₁₃_l, hx₁₃_lp⟩ := exists_common_point_ofField l lp₁₃
    exact ⟨x₁₂, x₁₃, x₂₃, hx₁₂, ⟨hx₁₃_lp, hx₁₃_lp⟩, hx₂₃, ⟨l, hl₁₂, hx₁₃_l, hl₂₃⟩⟩
  by_cases hd₂₃ : lp₂₃ = ls₂₃
  · subst hd₂₃
    obtain ⟨x₁₂, hx₁₂⟩ := exists_common_point_ofField lp₁₂ ls₁₂
    obtain ⟨x₁₃, hx₁₃⟩ := exists_common_point_ofField lp₁₃ ls₁₃
    obtain ⟨l, hl₁₂, hl₁₃⟩ := exists_line_mem_pair (L := ℙ K (Fin 3 → K)) x₁₂ x₁₃
    obtain ⟨x₂₃, hx₂₃_l, hx₂₃_lp⟩ := exists_common_point_ofField l lp₂₃
    exact ⟨x₁₂, x₁₃, x₂₃, hx₁₂, hx₁₃, ⟨hx₂₃_lp, hx₂₃_lp⟩, ⟨l, hl₁₂, hl₁₃, hx₂₃_l⟩⟩
  obtain ⟨x₁₂, hx₁₂⟩ := exists_common_point_ofField lp₁₂ ls₁₂
  obtain ⟨x₁₃, hx₁₃⟩ := exists_common_point_ofField lp₁₃ ls₁₃
  obtain ⟨x₂₃, hx₂₃⟩ := exists_common_point_ofField lp₂₃ ls₂₃
  exact ⟨x₁₂, x₁₃, x₂₃, hx₁₂, hx₁₃, hx₂₃,
    desargues hp hs hpersp hp₁₂₁ hp₁₂₂ hp₁₃₁ hp₁₃₃ hp₂₃₂ hp₂₃₃
      hs₁₂₁ hs₁₂₂ hs₁₃₁ hs₁₃₃ hs₂₃₂ hs₂₃₃ hd₁₂ hd₁₃ hd₂₃ hx₁₂ hx₁₃ hx₂₃⟩

/-- The projective plane `PG₂(K)` over any field `K` is nontrivial (local to this section). -/
local instance instNontrivialProjPlane : Nontrivial (ℙ K (Fin 3 → K)) := by
  let _ := ofField.projectivePlane K
  exact ProjectivePlane.nontrivial_points (L := ℙ K (Fin 3 → K))

/-- **Desargues' theorem via `HasPoints.mkPoint` and `HasLines.mkLine`** in `PG₂(K)` over any
field `K` with `[DecidableEq K]` (using the canonical `ProjectivePlane` instance). -/
theorem desargues_mkPoint [DecidableEq K]
    {p₁ p₂ p₃ s₁ s₂ s₃ : ℙ K (Fin 3 → K)}
    (hp : IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃)
    (hs : IsTriangle (ℙ K (Fin 3 → K)) s₁ s₂ s₃)
    (hpersp : InPerspective (ℙ K (Fin 3 → K)) p₁ p₂ p₃ s₁ s₂ s₃)
    (hd₁₂ : HasLines.mkLine (L := ℙ K (Fin 3 → K)) hp.ne₁₂ ≠ HasLines.mkLine hs.ne₁₂)
    (hd₁₃ : HasLines.mkLine (L := ℙ K (Fin 3 → K)) hp.ne₁₃ ≠ HasLines.mkLine hs.ne₁₃)
    (hd₂₃ : HasLines.mkLine (L := ℙ K (Fin 3 → K)) hp.ne₂₃ ≠ HasLines.mkLine hs.ne₂₃) :
    CollinearTriple (ℙ K (Fin 3 → K))
      (HasPoints.mkPoint (P := ℙ K (Fin 3 → K)) hd₁₂)
      (HasPoints.mkPoint (P := ℙ K (Fin 3 → K)) hd₁₃)
      (HasPoints.mkPoint (P := ℙ K (Fin 3 → K)) hd₂₃) :=
  desargues hp hs hpersp
    (HasLines.mkLine_ax hp.ne₁₂).1 (HasLines.mkLine_ax hp.ne₁₂).2
    (HasLines.mkLine_ax hp.ne₁₃).1 (HasLines.mkLine_ax hp.ne₁₃).2
    (HasLines.mkLine_ax hp.ne₂₃).1 (HasLines.mkLine_ax hp.ne₂₃).2
    (HasLines.mkLine_ax hs.ne₁₂).1 (HasLines.mkLine_ax hs.ne₁₂).2
    (HasLines.mkLine_ax hs.ne₁₃).1 (HasLines.mkLine_ax hs.ne₁₃).2
    (HasLines.mkLine_ax hs.ne₂₃).1 (HasLines.mkLine_ax hs.ne₂₃).2
    hd₁₂ hd₁₃ hd₂₃
    (HasPoints.mkPoint_ax hd₁₂) (HasPoints.mkPoint_ax hd₁₃) (HasPoints.mkPoint_ax hd₂₃)

end Desargues

section Witnesses

/-- Negative witness over any field `K`: the coordinate vertices `[1:0:0]`, `[0:1:0]`, `[0:0:1]`
form a triangle (are not collinear) in `PG₂(K)`. -/
theorem isTriangle_stdBasis (K : Type*) [Field K] :
    IsTriangle (ℙ K (Fin 3 → K))
      (Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by intro h; simpa using congr_fun h 0))
      (Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by intro h; simpa using congr_fun h 1))
      (Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by intro h; simpa using congr_fun h 2)) := by
  rw [isTriangle_mk_iff_det_ne_zero, det_of_rows_fin3]; simp

/-- Concrete non-vacuity witness for Desargues' theorem over any field `K` with `(2 : K) ≠ 0`:
the coordinate triangle `([1:0:0], [0:1:0], [0:0:1])` and `([-1:1:1], [1:-1:1], [1:1:-1])` are
triangles in perspective from `[1:1:1]`, with distinct corresponding side lines meeting at
`[1:-1:0]`, `[-1:0:1]`, `[0:1:-1]`, all lying on the axis `[1:1:1]`. -/
theorem desargues_witness_of_two_ne_zero (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    let mkPt (v : Fin 3 → K) (hv : v ≠ 0) : ℙ K (Fin 3 → K) := Projectivization.mk K v hv
    let p₁ := mkPt ![1, 0, 0] (by intro h; simpa using congr_fun h 0)
    let p₂ := mkPt ![0, 1, 0] (by intro h; simpa using congr_fun h 1)
    let p₃ := mkPt ![0, 0, 1] (by intro h; simpa using congr_fun h 2)
    let s₁ := mkPt ![-1, 1, 1] (by intro h; simpa using congr_fun h 1)
    let s₂ := mkPt ![1, -1, 1] (by intro h; simpa using congr_fun h 0)
    let s₃ := mkPt ![1, 1, -1] (by intro h; simpa using congr_fun h 0)
    let c := mkPt ![1, 1, 1] (by intro h; simpa using congr_fun h 0)
    let ls₁₂ := mkPt ![1, 1, 0] (by intro h; simpa using congr_fun h 0)
    let ls₁₃ := mkPt ![1, 0, 1] (by intro h; simpa using congr_fun h 0)
    let ls₂₃ := mkPt ![0, 1, 1] (by intro h; simpa using congr_fun h 1)
    let x₁₂ := mkPt ![1, -1, 0] (by intro h; simpa using congr_fun h 0)
    let x₁₃ := mkPt ![-1, 0, 1] (by intro h; simpa using congr_fun h 2)
    let x₂₃ := mkPt ![0, 1, -1] (by intro h; simpa using congr_fun h 1)
    IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃ ∧ IsTriangle (ℙ K (Fin 3 → K)) s₁ s₂ s₃ ∧
      InPerspectiveFromPoint (ℙ K (Fin 3 → K)) p₁ p₂ p₃ s₁ s₂ s₃ c ∧
      (p₁ ∈ p₃ ∧ p₂ ∈ p₃) ∧ (p₁ ∈ p₂ ∧ p₃ ∈ p₂) ∧ (p₂ ∈ p₁ ∧ p₃ ∈ p₁) ∧
      (s₁ ∈ ls₁₂ ∧ s₂ ∈ ls₁₂) ∧ (s₁ ∈ ls₁₃ ∧ s₃ ∈ ls₁₃) ∧ (s₂ ∈ ls₂₃ ∧ s₃ ∈ ls₂₃) ∧
      p₃ ≠ ls₁₂ ∧ p₂ ≠ ls₁₃ ∧ p₁ ≠ ls₂₃ ∧
      (x₁₂ ∈ p₃ ∧ x₁₂ ∈ ls₁₂) ∧ (x₁₃ ∈ p₂ ∧ x₁₃ ∈ ls₁₃) ∧ (x₂₃ ∈ p₁ ∧ x₂₃ ∈ ls₂₃) ∧
      x₁₂ ∈ c ∧ x₁₃ ∈ c ∧ x₂₃ ∈ c ∧ CollinearTriple (ℙ K (Fin 3 → K)) x₁₂ x₁₃ x₂₃ := by
  intro mkPt p₁ p₂ p₃ s₁ s₂ s₃ c ls₁₂ ls₁₃ ls₂₃ x₁₂ x₁₃ x₂₃
  have hts : IsTriangle (ℙ K (Fin 3 → K)) s₁ s₂ s₃ := by
    rw [isTriangle_mk_iff_det_ne_zero, det_of_rows_fin3]
    have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
    convert h4 using 1; simp; ring
  have hpersp : InPerspectiveFromPoint (ℙ K (Fin 3 → K)) p₁ p₂ p₃ s₁ s₂ s₃ c := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [collinearTriple_mk_iff_det_eq_zero, det_of_rows_fin3] <;> simp
  have hx₁₂c : x₁₂ ∈ c := mem_mk_of_dot3 _ _ (by simp)
  have hx₁₃c : x₁₃ ∈ c := mem_mk_of_dot3 _ _ (by simp)
  have hx₂₃c : x₂₃ ∈ c := mem_mk_of_dot3 _ _ (by simp)
  exact ⟨isTriangle_stdBasis K, hts, hpersp,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ..).mp h
               simpa using congr_fun ht 2,
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ..).mp h
               simpa using congr_fun ht 1,
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ..).mp h
               simpa using congr_fun ht 0,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    hx₁₂c, hx₁₃c, hx₂₃c, ⟨c, hx₁₂c, hx₁₃c, hx₂₃c⟩⟩

/-- Concrete Desargues configuration over `ℚ`, specializing `desargues_witness_of_two_ne_zero`. -/
theorem desargues_witness_rat :
    ∃ (p₁ p₂ p₃ s₁ s₂ s₃ c lp₁₂ lp₁₃ lp₂₃ ls₁₂ ls₁₃ ls₂₃ x₁₂ x₁₃ x₂₃ : ℙ ℚ (Fin 3 → ℚ)),
      IsTriangle (ℙ ℚ (Fin 3 → ℚ)) p₁ p₂ p₃ ∧ IsTriangle (ℙ ℚ (Fin 3 → ℚ)) s₁ s₂ s₃ ∧
      InPerspectiveFromPoint (ℙ ℚ (Fin 3 → ℚ)) p₁ p₂ p₃ s₁ s₂ s₃ c ∧
      (p₁ ∈ lp₁₂ ∧ p₂ ∈ lp₁₂) ∧ (p₁ ∈ lp₁₃ ∧ p₃ ∈ lp₁₃) ∧ (p₂ ∈ lp₂₃ ∧ p₃ ∈ lp₂₃) ∧
      (s₁ ∈ ls₁₂ ∧ s₂ ∈ ls₁₂) ∧ (s₁ ∈ ls₁₃ ∧ s₃ ∈ ls₁₃) ∧ (s₂ ∈ ls₂₃ ∧ s₃ ∈ ls₂₃) ∧
      lp₁₂ ≠ ls₁₂ ∧ lp₁₃ ≠ ls₁₃ ∧ lp₂₃ ≠ ls₂₃ ∧
      (x₁₂ ∈ lp₁₂ ∧ x₁₂ ∈ ls₁₂) ∧ (x₁₃ ∈ lp₁₃ ∧ x₁₃ ∈ ls₁₃) ∧ (x₂₃ ∈ lp₂₃ ∧ x₂₃ ∈ ls₂₃) ∧
      x₁₂ ∈ c ∧ x₁₃ ∈ c ∧ x₂₃ ∈ c ∧ CollinearTriple (ℙ ℚ (Fin 3 → ℚ)) x₁₂ x₁₃ x₂₃ :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, desargues_witness_of_two_ne_zero ℚ (by norm_num)⟩

end Witnesses

end ofField

end Configuration

end
