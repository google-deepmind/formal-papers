module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Incidence
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Combinatorics.Configuration
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Orthogonal Line Arrangements, the Fano Plane, and Separation Witnesses

This module connects projective orthogonal lines `Projectivization.orthogonalLine` in
`ℙ K (Fin 3 → K)` over an arbitrary field `K` to the abstract incidence combinatorics of
`LineArrangement`, constructs the seven-line Fano plane arrangement over `ZMod 2` attaining
equality `7 = 7` in the dual De Bruijn–Erdős inequality with zero ordinary vertices (`t_2 = 0`,
`t_3 = 7`), and provides separation witnesses in `ℙ ℝ (Fin 3 → ℝ)` distinguishing concurrent
pencils, simple non-pencil arrangements, near-pencils, and non-arrangements.

## Main declarations

- `LineArrangement.isLineArrangement_image_orthogonalLine`,
  `LineArrangement.ncard_image_orthogonalLine`,
  `LineArrangement.multiplicity_image_orthogonalLine`: general `[Field K]` bridge lemmas for
  families `Projectivization.orthogonalLine '' S` in `ℙ K (Fin 3 → K)`.
- `LineArrangement.fanoArrangement`, `LineArrangement.finite_fanoArrangement`,
  `LineArrangement.isLineArrangement_fanoArrangement`, `LineArrangement.ncard_fanoArrangement`,
  `LineArrangement.not_isPencil_fanoArrangement`, `LineArrangement.ncard_vertices_fanoArrangement`,
  `LineArrangement.pointCountOfMultiplicity_fanoArrangement_three`,
  `LineArrangement.pointCountOfMultiplicity_fanoArrangement_two`,
  `LineArrangement.ordinaryVertices_fanoArrangement`,
  `LineArrangement.not_isSimple_fanoArrangement`: the seven-line Fano plane arrangement over
  `ZMod 2` and its multiplicity spectrum.
- `LineArrangement.exists_real_isPencil`, `LineArrangement.exists_real_isSimple_not_isPencil`,
  `LineArrangement.exists_real_nearPencil`, `LineArrangement.exists_real_not_isLineArrangement`:
  separation witnesses in `ℙ ℝ (Fin 3 → ℝ)` constructed via `Projectivization.orthogonalLine`.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace LineArrangement

section OrthogonalLineBridge

variable {K : Type*} [Field K]

/-- Over any field `K`, the family `Projectivization.orthogonalLine '' S` of orthogonal projective
lines determined by `S : Set (ℙ K (Fin 3 → K))` is an incidence line arrangement. -/
theorem isLineArrangement_image_orthogonalLine (S : Set (ℙ K (Fin 3 → K))) :
    IsLineArrangement (Projectivization.orthogonalLine '' S) := by
  rw [isLineArrangement_iff]
  rintro _ ⟨v, -, rfl⟩ _ ⟨w, -, rfl⟩ hne
  exact Projectivization.existsUnique_mem_orthogonalLine_inter
    (fun hvw ↦ hne (congrArg Projectivization.orthogonalLine hvw))

/-- Over any field `K`, `Projectivization.orthogonalLine` preserves `Set.ncard` on subsets of
`ℙ K (Fin 3 → K)`. -/
@[simp]
theorem ncard_image_orthogonalLine (S : Set (ℙ K (Fin 3 → K))) :
    (Projectivization.orthogonalLine '' S).ncard = S.ncard :=
  Set.ncard_image_of_injective S Projectivization.orthogonalLine_injective

/-- Over any field `K`, the multiplicity of `p : ℙ K (Fin 3 → K)` in
`Projectivization.orthogonalLine '' S` equals
`{v ∈ S | p ∈ Projectivization.orthogonalLine v}.ncard`. -/
theorem multiplicity_image_orthogonalLine (S : Set (ℙ K (Fin 3 → K))) (p : ℙ K (Fin 3 → K)) :
    multiplicity (Projectivization.orthogonalLine '' S) p =
      {v ∈ S | p ∈ Projectivization.orthogonalLine v}.ncard := by
  rw [multiplicity_def]
  have heq : {L ∈ Projectivization.orthogonalLine '' S | p ∈ L} =
      Projectivization.orthogonalLine '' {v ∈ S | p ∈ Projectivization.orthogonalLine v} := by
    ext L
    simp only [Set.mem_sep_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨v, hvS, rfl⟩, hpv⟩; exact ⟨v, ⟨hvS, hpv⟩, rfl⟩
    · rintro ⟨v, ⟨hvS, hpv⟩, rfl⟩; exact ⟨⟨v, hvS, rfl⟩, hpv⟩
  rw [heq, ncard_image_orthogonalLine]

end OrthogonalLineBridge

section FanoArrangement

/-- The Fano plane line arrangement over `ZMod 2`, consisting of all `7` orthogonal projective
lines `Projectivization.orthogonalLine v` in `ℙ (ZMod 2) (Fin 3 → ZMod 2)`. -/
def fanoArrangement : Set (Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) :=
  Projectivization.orthogonalLine '' Set.univ

/-- Definitional equality for `LineArrangement.fanoArrangement`. -/
lemma fanoArrangement_def :
    fanoArrangement =
      Projectivization.orthogonalLine '' (Set.univ : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) := by rfl

/-- Membership characterization for `LineArrangement.fanoArrangement`. -/
@[grind =]
lemma mem_fanoArrangement_iff {L : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))} :
    L ∈ fanoArrangement ↔
      ∃ v : ℙ (ZMod 2) (Fin 3 → ZMod 2), Projectivization.orthogonalLine v = L := by
  simp [fanoArrangement_def]

/-- The Fano plane arrangement `LineArrangement.fanoArrangement` is finite. -/
theorem finite_fanoArrangement : fanoArrangement.Finite := by
  rw [fanoArrangement_def]; exact Set.finite_univ.image _

/-- The Fano plane arrangement `LineArrangement.fanoArrangement` is an incidence line
arrangement. -/
theorem isLineArrangement_fanoArrangement : IsLineArrangement fanoArrangement := by
  rw [fanoArrangement_def]; exact isLineArrangement_image_orthogonalLine Set.univ

private lemma card_fanoPlane : Nat.card (ℙ (ZMod 2) (Fin 3 → ZMod 2)) = 7 := by
  have hfr : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp
  rw [Projectivization.card_of_finrank (ZMod 2) (Fin 3 → ZMod 2) hfr]
  have hc : Nat.card (ZMod 2) = 2 := by simp
  rw [hc]; decide

private lemma multiplicity_fanoArrangement (p : ℙ (ZMod 2) (Fin 3 → ZMod 2)) :
    multiplicity fanoArrangement p = 3 := by
  classical
  let P := ℙ (ZMod 2) (Fin 3 → ZMod 2)
  have _ : Fintype P := Fintype.ofFinite P
  have hord : Configuration.ProjectivePlane.order P P = 2 := by
    have hc : Fintype.card P = 7 := by rw [Fintype.card_eq_nat_card, card_fanoPlane]
    have hpts := Configuration.ProjectivePlane.card_points P P
    rw [hc] at hpts; nlinarith
  have hlc : Configuration.lineCount P p = 3 := by
    rw [Configuration.ProjectivePlane.lineCount_eq P p, hord]
  rw [fanoArrangement_def, multiplicity_image_orthogonalLine]
  have heq : {v ∈ (Set.univ : Set P) | p ∈ Projectivization.orthogonalLine v} =
      {v : P | p ∈ v} := by
    ext v
    simp only [Set.mem_univ, true_and, Projectivization.mem_orthogonalLine_iff, Set.mem_ofPred_eq]
    rfl
  rw [heq, ← Nat.card_coe_set_eq]
  exact hlc

/-- The Fano plane arrangement consists of `7` projective lines. -/
@[simp]
theorem ncard_fanoArrangement : fanoArrangement.ncard = 7 := by
  rw [fanoArrangement_def, ncard_image_orthogonalLine, Set.ncard_univ, card_fanoPlane]

/-- The Fano plane arrangement is not a pencil. -/
theorem not_isPencil_fanoArrangement : ¬ IsPencil fanoArrangement := by
  rw [isPencil_iff]
  rintro ⟨p, hp⟩
  have hsub : fanoArrangement ⊆ {L ∈ fanoArrangement | p ∈ L} := fun L hL ↦ ⟨hL, hp L hL⟩
  have hle : fanoArrangement.ncard ≤ multiplicity fanoArrangement p := by
    rw [multiplicity_def]
    exact Set.ncard_le_ncard hsub (finite_fanoArrangement.subset (Set.sep_subset _ _))
  rw [ncard_fanoArrangement, multiplicity_fanoArrangement] at hle
  lia

private lemma vertices_fanoArrangement_eq_univ : vertices fanoArrangement = Set.univ := by
  ext p
  simp only [Set.mem_univ, iff_true]
  exact (mem_vertices_iff_two_le_multiplicity finite_fanoArrangement).mpr
    (by rw [multiplicity_fanoArrangement]; decide)

/-- The Fano plane arrangement has `7` intersection vertices, attaining equality in the dual
De Bruijn–Erdős inequality. -/
@[simp]
theorem ncard_vertices_fanoArrangement : (vertices fanoArrangement).ncard = 7 := by
  rw [vertices_fanoArrangement_eq_univ, Set.ncard_univ, card_fanoPlane]

/-- Every vertex of the Fano plane arrangement has multiplicity `3`, giving `t_3 = 7`. -/
@[simp]
theorem pointCountOfMultiplicity_fanoArrangement_three :
    pointCountOfMultiplicity fanoArrangement 3 = 7 := by
  have heq : verticesOfMultiplicity fanoArrangement 3 = Set.univ := by
    ext p; simp [vertices_fanoArrangement_eq_univ, multiplicity_fanoArrangement]
  rw [pointCountOfMultiplicity_def, heq, Set.ncard_univ, card_fanoPlane]

/-- The Fano plane arrangement has zero ordinary (double) vertices: `t_2 = 0`. -/
@[simp]
theorem pointCountOfMultiplicity_fanoArrangement_two :
    pointCountOfMultiplicity fanoArrangement 2 = 0 := by
  have heq : verticesOfMultiplicity fanoArrangement 2 = ∅ := by
    ext p; simp [multiplicity_fanoArrangement]
  rw [pointCountOfMultiplicity_def, heq, Set.ncard_empty]

/-- The ordinary vertex set of the Fano plane arrangement is empty. -/
theorem ordinaryVertices_fanoArrangement : ordinaryVertices fanoArrangement = ∅ := by
  rw [ordinaryVertices_def]; ext p; simp [multiplicity_fanoArrangement]

/-- The Fano plane arrangement is not simple. -/
theorem not_isSimple_fanoArrangement : ¬ IsSimple fanoArrangement := by
  rw [isSimple_iff_ncard_vertices_eq_choose_two finite_fanoArrangement
    isLineArrangement_fanoArrangement, ncard_vertices_fanoArrangement, ncard_fanoArrangement]
  decide

end FanoArrangement

section RealProjectiveWitnesses

private noncomputable def pt100 : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp)

private noncomputable def pt010 : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp)

private noncomputable def pt001 : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp)

private noncomputable def pt110 : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (![1, 1, 0] : Fin 3 → ℝ) (by simp)

private noncomputable def pt1m10 : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (![1, -1, 0] : Fin 3 → ℝ) (by simp)

private lemma mk_ne_of_det2 {u v : Fin 3 → ℝ} {hu : u ≠ 0} {hv : v ≠ 0} (i j : Fin 3)
    (hd : u i * v j ≠ u j * v i) :
    Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv := by
  rw [Ne, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, rfl⟩
  exact hd (by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma orthogonal_mk3 {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    {h₁ : (![a₁, b₁, c₁] : Fin 3 → ℝ) ≠ 0} {h₂ : (![a₂, b₂, c₂] : Fin 3 → ℝ) ≠ 0} :
    (Projectivization.mk ℝ ![a₁, b₁, c₁] h₁).orthogonal (Projectivization.mk ℝ ![a₂, b₂, c₂] h₂) ↔
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ = 0 := by
  rw [Projectivization.orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

private lemma pt100_ne_pt010 : pt100 ≠ pt010 := mk_ne_of_det2 0 1 (by norm_num)

private lemma pt100_ne_pt001 : pt100 ≠ pt001 := mk_ne_of_det2 0 2 (by norm_num)

private lemma pt100_ne_pt110 : pt100 ≠ pt110 := mk_ne_of_det2 0 1 (by norm_num)

private lemma pt100_ne_pt1m10 : pt100 ≠ pt1m10 := mk_ne_of_det2 0 1 (by norm_num)

private lemma pt010_ne_pt001 : pt010 ≠ pt001 := mk_ne_of_det2 1 2 (by norm_num)

private lemma pt010_ne_pt110 : pt010 ≠ pt110 := mk_ne_of_det2 0 1 (by norm_num)

private lemma pt010_ne_pt1m10 : pt010 ≠ pt1m10 := mk_ne_of_det2 0 1 (by norm_num)

private lemma pt001_ne_pt110 : pt001 ≠ pt110 := mk_ne_of_det2 0 2 (by norm_num)

/-- In the real projective plane `ℙ ℝ (Fin 3 → ℝ)`, there exists a `3`-line concurrent pencil
(`IsPencil 𝒜 ∧ ¬ IsSimple 𝒜`) with `𝒜.ncard = 3` and `(vertices 𝒜).ncard = 1`. -/
theorem exists_real_isPencil :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      𝒜.Finite ∧ IsLineArrangement 𝒜 ∧ IsPencil 𝒜 ∧ ¬ IsSimple 𝒜 ∧
        𝒜.ncard = 3 ∧ (vertices 𝒜).ncard = 1 := by
  let S : Set (ℙ ℝ (Fin 3 → ℝ)) := {pt100, pt010, pt110}
  have hSfin : S.Finite := ((Set.finite_singleton pt110).insert pt010).insert pt100
  have hScard : S.ncard = 3 := Set.ncard_eq_three.mpr
    ⟨pt100, pt010, pt110, pt100_ne_pt010, pt100_ne_pt110, pt010_ne_pt110, rfl⟩
  let 𝒜 := Projectivization.orthogonalLine '' S
  have hfin : 𝒜.Finite := hSfin.image _
  have harr : IsLineArrangement 𝒜 := isLineArrangement_image_orthogonalLine S
  have hcard : 𝒜.ncard = 3 := (ncard_image_orthogonalLine S).trans hScard
  have hpencil : IsPencil 𝒜 := by
    rw [isPencil_iff]
    refine ⟨pt001, ?_⟩
    rintro _ ⟨v, rfl | rfl | rfl, rfl⟩ <;>
      norm_num [pt001, pt100, pt010, pt110, orthogonal_mk3]
  have hvcard : (vertices 𝒜).ncard = 1 :=
    (isPencil_iff_ncard_vertices_eq_one hfin harr (by lia)).mp hpencil
  have hnsimple : ¬ IsSimple 𝒜 := by
    rw [isSimple_iff_ncard_vertices_eq_choose_two hfin harr, hvcard, hcard]; decide
  exact ⟨𝒜, hfin, harr, hpencil, hnsimple, hcard, hvcard⟩

/-- In the real projective plane `ℙ ℝ (Fin 3 → ℝ)`, the three coordinate lines form a finite
simple non-pencil arrangement (`IsSimple 𝒜 ∧ ¬ IsPencil 𝒜`) with `𝒜.ncard = 3`,
`(vertices 𝒜).ncard = 3`, and `pointCountOfMultiplicity 𝒜 2 = 3`. -/
theorem exists_real_isSimple_not_isPencil :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      𝒜.Finite ∧ IsLineArrangement 𝒜 ∧ IsSimple 𝒜 ∧ ¬ IsPencil 𝒜 ∧
        𝒜.ncard = 3 ∧ (vertices 𝒜).ncard = 3 ∧ pointCountOfMultiplicity 𝒜 2 = 3 := by
  let S : Set (ℙ ℝ (Fin 3 → ℝ)) := {pt100, pt010, pt001}
  have hSfin : S.Finite := ((Set.finite_singleton pt001).insert pt010).insert pt100
  have hScard : S.ncard = 3 := Set.ncard_eq_three.mpr
    ⟨pt100, pt010, pt001, pt100_ne_pt010, pt100_ne_pt001, pt010_ne_pt001, rfl⟩
  let 𝒜 := Projectivization.orthogonalLine '' S
  have hfin : 𝒜.Finite := hSfin.image _
  have harr : IsLineArrangement 𝒜 := isLineArrangement_image_orthogonalLine S
  have hcard : 𝒜.ncard = 3 := (ncard_image_orthogonalLine S).trans hScard
  have hVsub : S ⊆ vertices 𝒜 := by
    rintro p (rfl | rfl | rfl) <;> rw [mem_vertices_iff]
    · exact ⟨_, ⟨pt010, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩,
        _, ⟨pt001, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl), rfl⟩,
        Projectivization.orthogonalLine_injective.ne pt010_ne_pt001,
        by norm_num [pt100, pt010, orthogonal_mk3], by norm_num [pt100, pt001, orthogonal_mk3]⟩
    · exact ⟨_, ⟨pt100, Set.mem_insert _ _, rfl⟩,
        _, ⟨pt001, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl), rfl⟩,
        Projectivization.orthogonalLine_injective.ne pt100_ne_pt001,
        by norm_num [pt010, pt100, orthogonal_mk3], by norm_num [pt010, pt001, orthogonal_mk3]⟩
    · exact ⟨_, ⟨pt100, Set.mem_insert _ _, rfl⟩,
        _, ⟨pt010, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩,
        Projectivization.orthogonalLine_injective.ne pt100_ne_pt010,
        by norm_num [pt001, pt100, orthogonal_mk3], by norm_num [pt001, pt010, orthogonal_mk3]⟩
  have h3le : 3 ≤ (vertices 𝒜).ncard :=
    hScard.symm.trans_le (Set.ncard_le_ncard hVsub (finite_vertices hfin harr))
  have hvcard : (vertices 𝒜).ncard = 3 :=
    le_antisymm (by simpa [hcard] using ncard_vertices_le_choose_two hfin harr) h3le
  have hsimple : IsSimple 𝒜 :=
    (isSimple_iff_ncard_vertices_eq_choose_two hfin harr).mpr (by rw [hvcard, hcard]; rfl)
  have hnp : ¬ IsPencil 𝒜 := by
    rw [isPencil_iff_ncard_vertices_eq_one hfin harr (by lia), hvcard]; decide
  have ht2 : pointCountOfMultiplicity 𝒜 2 = 3 := by
    have heq : verticesOfMultiplicity 𝒜 2 = vertices 𝒜 := by
      ext p; simp only [mem_verticesOfMultiplicity_iff, and_iff_left_iff_imp]
      exact hsimple.multiplicity_eq_two
    rw [pointCountOfMultiplicity_def, heq, hvcard]
  exact ⟨𝒜, hfin, harr, hsimple, hnp, hcard, hvcard, ht2⟩

private lemma filter_four_eq (a b c d : ℙ ℝ (Fin 3 → ℝ)) (P : ℙ ℝ (Fin 3 → ℝ) → Prop)
    (ha : P a) (hb : P b) (hc : ¬ P c) (hd : P d) :
    {x : ℙ ℝ (Fin 3 → ℝ) | x ∈ ({a, b, c, d} : Set (ℙ ℝ (Fin 3 → ℝ))) ∧ P x} = {a, b, d} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind

private lemma filter_four_two_eq (a b c d : ℙ ℝ (Fin 3 → ℝ)) (P : ℙ ℝ (Fin 3 → ℝ) → Prop)
    (ha : ¬ P a) (hb : P b) (hc : P c) (hd : ¬ P d) :
    {x : ℙ ℝ (Fin 3 → ℝ) | x ∈ ({a, b, c, d} : Set (ℙ ℝ (Fin 3 → ℝ))) ∧ P x} = {b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind

/-- In the real projective plane `ℙ ℝ (Fin 3 → ℝ)`, there exists a `4`-line near-pencil
(`¬ IsSimple 𝒜 ∧ ¬ IsPencil 𝒜`) attaining De Bruijn–Erdős equality `𝒜.ncard = 4` and
`(vertices 𝒜).ncard = 4`, with `pointCountOfMultiplicity 𝒜 2 = 3` and
`pointCountOfMultiplicity 𝒜 3 = 1`. -/
theorem exists_real_nearPencil :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      𝒜.Finite ∧ IsLineArrangement 𝒜 ∧ ¬ IsSimple 𝒜 ∧ ¬ IsPencil 𝒜 ∧
        𝒜.ncard = 4 ∧ (vertices 𝒜).ncard = 4 ∧
          pointCountOfMultiplicity 𝒜 2 = 3 ∧ pointCountOfMultiplicity 𝒜 3 = 1 := by
  let S : Set (ℙ ℝ (Fin 3 → ℝ)) := {pt100, pt010, pt001, pt110}
  have hSfin : S.Finite :=
    (((Set.finite_singleton pt110).insert pt001).insert pt010).insert pt100
  have hScard : S.ncard = 4 := Set.ncard_eq_four.mpr
    ⟨pt100, pt010, pt001, pt110, pt100_ne_pt010, pt100_ne_pt001, pt100_ne_pt110,
      pt010_ne_pt001, pt010_ne_pt110, pt001_ne_pt110, rfl⟩
  let 𝒜 := Projectivization.orthogonalLine '' S
  have hfin : 𝒜.Finite := hSfin.image _
  have harr : IsLineArrangement 𝒜 := isLineArrangement_image_orthogonalLine S
  have hcard : 𝒜.ncard = 4 := (ncard_image_orthogonalLine S).trans hScard
  have hm001 : multiplicity 𝒜 pt001 = 3 := by
    rw [multiplicity_image_orthogonalLine, filter_four_eq pt100 pt010 pt001 pt110 _
      (by norm_num [pt001, pt100, orthogonal_mk3]) (by norm_num [pt001, pt010, orthogonal_mk3])
      (by norm_num [pt001, orthogonal_mk3]) (by norm_num [pt001, pt110, orthogonal_mk3])]
    exact Set.ncard_eq_three.mpr
      ⟨pt100, pt010, pt110, pt100_ne_pt010, pt100_ne_pt110, pt010_ne_pt110, rfl⟩
  have hm100 : multiplicity 𝒜 pt100 = 2 := by
    rw [multiplicity_image_orthogonalLine, filter_four_two_eq pt100 pt010 pt001 pt110 _
      (by norm_num [pt100, orthogonal_mk3]) (by norm_num [pt100, pt010, orthogonal_mk3])
      (by norm_num [pt100, pt001, orthogonal_mk3]) (by norm_num [pt100, pt110, orthogonal_mk3])]
    exact Set.ncard_pair pt010_ne_pt001
  have hm010 : multiplicity 𝒜 pt010 = 2 := by
    have hperm : S = {pt010, pt100, pt001, pt110} := by ext x; simp [S, or_left_comm]
    rw [multiplicity_image_orthogonalLine, hperm, filter_four_two_eq pt010 pt100 pt001 pt110 _
      (by norm_num [pt010, orthogonal_mk3]) (by norm_num [pt010, pt100, orthogonal_mk3])
      (by norm_num [pt010, pt001, orthogonal_mk3]) (by norm_num [pt010, pt110, orthogonal_mk3])]
    exact Set.ncard_pair pt100_ne_pt001
  have hm1m10 : multiplicity 𝒜 pt1m10 = 2 := by
    have hperm : S = {pt100, pt001, pt110, pt010} := by ext x; simp [S, or_comm, or_left_comm]
    rw [multiplicity_image_orthogonalLine, hperm, filter_four_two_eq pt100 pt001 pt110 pt010 _
      (by norm_num [pt1m10, pt100, orthogonal_mk3]) (by norm_num [pt1m10, pt001, orthogonal_mk3])
      (by norm_num [pt1m10, pt110, orthogonal_mk3]) (by norm_num [pt1m10, pt010, orthogonal_mk3])]
    exact Set.ncard_pair pt001_ne_pt110
  have hV {p : ℙ ℝ (Fin 3 → ℝ)} (hm : 2 ≤ multiplicity 𝒜 p) : p ∈ vertices 𝒜 :=
    (mem_vertices_iff_two_le_multiplicity hfin).mpr hm
  have h3_le_t2 : 3 ≤ pointCountOfMultiplicity 𝒜 2 := by
    have hV2 : (verticesOfMultiplicity 𝒜 2).Finite :=
      (finite_vertices hfin harr).subset (verticesOfMultiplicity_subset_vertices 𝒜 2)
    have hsub : ({pt100, pt010, pt1m10} : Set (ℙ ℝ (Fin 3 → ℝ))) ⊆ verticesOfMultiplicity 𝒜 2 := by
      rintro p (rfl | rfl | rfl) <;> rw [mem_verticesOfMultiplicity_iff]
      · exact ⟨hV (by lia), hm100⟩
      · exact ⟨hV (by lia), hm010⟩
      · exact ⟨hV (by lia), hm1m10⟩
    have hc3 : ({pt100, pt010, pt1m10} : Set (ℙ ℝ (Fin 3 → ℝ))).ncard = 3 :=
      Set.ncard_eq_three.mpr
        ⟨pt100, pt010, pt1m10, pt100_ne_pt010, pt100_ne_pt1m10, pt010_ne_pt1m10, rfl⟩
    rw [pointCountOfMultiplicity_def]
    exact hc3.symm.trans_le (Set.ncard_le_ncard hsub hV2)
  have h1_le_t3 : 1 ≤ pointCountOfMultiplicity 𝒜 3 := by
    have hV3 : (verticesOfMultiplicity 𝒜 3).Finite :=
      (finite_vertices hfin harr).subset (verticesOfMultiplicity_subset_vertices 𝒜 3)
    rw [pointCountOfMultiplicity_def]
    exact Nat.one_le_iff_ne_zero.mpr
      (Set.ncard_ne_zero_of_mem (mem_verticesOfMultiplicity_iff.mpr ⟨hV (by lia), hm001⟩) hV3)
  have sum_Icc_2_4 (g : ℕ → ℕ) : ∑ k ∈ Finset.Icc 2 4, g k = g 2 + g 3 + g 4 := by
    have hIcc : Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) := by decide
    have h2 : (2 : ℕ) ∉ ({3, 4} : Finset ℕ) := by decide
    have h3 : (3 : ℕ) ∉ ({4} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton, add_assoc]
  have hquad := choose_two_ncard_eq_sum_choose_two_mul_pointCount hfin harr
  rw [hcard, sum_Icc_2_4] at hquad
  have hc22 : (2 : ℕ).choose 2 = 1 := by decide
  have hc32 : (3 : ℕ).choose 2 = 3 := by decide
  have hc42 : (4 : ℕ).choose 2 = 6 := by decide
  rw [hc42, hc22, hc32] at hquad
  have ht2 : pointCountOfMultiplicity 𝒜 2 = 3 := by lia
  have ht3 : pointCountOfMultiplicity 𝒜 3 = 1 := by lia
  have ht4 : pointCountOfMultiplicity 𝒜 4 = 0 := by lia
  have hvcard : (vertices 𝒜).ncard = 4 := by
    rw [ncard_vertices_eq_sum_pointCountOfMultiplicity hfin harr, hcard, sum_Icc_2_4,
      ht2, ht3, ht4]
  have hnsimple : ¬ IsSimple 𝒜 := by
    rw [isSimple_iff_ncard_vertices_eq_choose_two hfin harr, hvcard, hcard]; decide
  have hnp : ¬ IsPencil 𝒜 := by
    rw [isPencil_iff_ncard_vertices_eq_one hfin harr (by lia), hvcard]; decide
  exact ⟨𝒜, hfin, harr, hnsimple, hnp, hcard, hvcard, ht2, ht3⟩

/-- In the real projective plane `ℙ ℝ (Fin 3 → ℝ)`, there exists a finite `2`-element subset
family that is not an incidence line arrangement (`¬ IsLineArrangement 𝒜`). -/
theorem exists_real_not_isLineArrangement :
    ∃ 𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ))),
      𝒜.Finite ∧ 𝒜.ncard = 2 ∧ ¬ IsLineArrangement 𝒜 := by
  let L := Projectivization.orthogonalLine pt100
  have hne : (∅ : Set (ℙ ℝ (Fin 3 → ℝ))) ≠ L :=
    (Set.Nonempty.ne_empty ⟨pt001, by norm_num [L, pt001, pt100, orthogonal_mk3]⟩).symm
  refine ⟨{∅, L}, (Set.finite_singleton L).insert ∅, Set.ncard_pair hne, ?_⟩
  rw [isLineArrangement_iff]
  intro harr
  obtain ⟨_, hp, -⟩ := harr ∅ (Set.mem_insert _ _) L (Set.mem_insert_of_mem _ rfl) hne
  exact hp.1

end RealProjectiveWitnesses

end LineArrangement

end
