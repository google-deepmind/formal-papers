/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Topology.MetricSpace.Similarity

/-!
# Euclidean Triangle Similarity and Thales's Intercept Theorem

Characterizations of triangle similarity (side-length proportionality, congruence as unit-ratio
similarity, angle-angle-angle equality, and side-angle-side proportionality) together with
Thales's intercept theorem in real Euclidean affine spaces and its specialization to triangle
transversals, proved under standard Lean axioms.

## Main results

* `EuclideanGeometry.similar_triangle_iff_exists_ratio`,
  `EuclideanGeometry.congruent_triangle_iff_similar_one`: side-ratio characterization of metric
  similarity on triangles and congruence as unit-scale similarity.
* `EuclideanGeometry.angle_eq_of_similar_triangle`,
  `EuclideanGeometry.similar_triangle_of_angle_eq`,
  `EuclideanGeometry.similar_triangle_iff_angle_eq`,
  `EuclideanGeometry.similar_triangle_of_eq_angle_of_dist_ratio`: angle preservation and AAA / SAS
  criteria for triangle similarity.
* `EuclideanGeometry.intercept_theorem_scale`,
  `EuclideanGeometry.intercept_theorem`,
  `EuclideanGeometry.similar_triangle_of_intercept`,
  `EuclideanGeometry.triangle_transversal_similar`: Thales's intercept theorem in both intercept
  configurations, parallelism converse, and triangle transversal proportionality.

## References

* Euclid, *Elements*, Book VI, Propositions 2, 4, 5, and 6.
* H. S. M. Coxeter and S. L. Greitzer, *Geometry Revisited*, New Mathematical Library, vol. 19,
  Mathematical Association of America, 1967, Chapter 1.
* Nasser Heydari, Kazuo Muroi, *Similarity of Triangles and Intercept Theorem in Elamite
  Mathematics*, arXiv:2310.06997 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine EuclideanGeometry

namespace EuclideanGeometry

section Similarity
variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private lemma dist_fin3_iff {A B C A' B' C' : P} {k : ℝ} :
    (∀ i₁ i₂ : Fin 3,
      dist (![A, B, C] i₁) (![A, B, C] i₂) = k * dist (![A', B', C'] i₁) (![A', B', C'] i₂)) ↔
      (dist A B = k * dist A' B' ∧ dist A C = k * dist A' C' ∧ dist B C = k * dist B' C') := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h 0 1
    · simpa using h 0 2
    · simpa using h 1 2
  · rintro ⟨hab, hac, hbc⟩ i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [dist_self, dist_comm, hab, hac, hbc]

/-- Two triangles `![A, B, C]` and `![A', B', C']` in a Euclidean affine space are similar if and
only if there exists a positive ratio `k > 0` scaling all three corresponding side lengths. -/
theorem similar_triangle_iff_exists_ratio (A B C A' B' C' : P) :
    Similar ![A, B, C] ![A', B', C'] ↔
      ∃ k : ℝ, 0 < k ∧
        dist A B = k * dist A' B' ∧ dist A C = k * dist A' C' ∧ dist B C = k * dist B' C' := by
  rw [similar_iff_exists_pos_dist_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (dist_fin3_iff.mp h)⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, dist_fin3_iff.mpr h⟩

/-- Two triangles with `A' ≠ B'` are congruent if and only if they are similar and satisfy
`dist A B = dist A' B'` (similarity with scale factor `1`). -/
theorem congruent_triangle_iff_similar_one {A B C A' B' C' : P} (hAB' : A' ≠ B') :
    Congruent ![A, B, C] ![A', B', C'] ↔
      (Similar ![A, B, C] ![A', B', C'] ∧ dist A B = dist A' B') := by
  constructor
  · intro h
    refine ⟨h.similar, ?_⟩
    have h01 := congruent_iff_dist_eq.mp h 0 1
    simpa using h01
  · rintro ⟨hsim, hab⟩
    obtain ⟨k, hk, h1, h2, h3⟩ := (similar_triangle_iff_exists_ratio A B C A' B' C').mp hsim
    have hd : dist A' B' ≠ 0 := dist_ne_zero.mpr hAB'
    have hk1 : k = 1 := by
      have : k * dist A' B' = 1 * dist A' B' := by linarith
      exact mul_right_cancel₀ hd this
    subst hk1
    rw [congruent_iff_dist_eq]
    have h' :=
      (dist_fin3_iff (k := 1)).mpr ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    simpa using h'

private lemma angle_eq_of_dist_scale {X Y Z X' Y' Z' : P} {k : ℝ} (hk : 0 < k)
    (hXY : dist X Y = k * dist X' Y') (hXZ : dist X Z = k * dist X' Z')
    (hYZ : dist Y Z = k * dist Y' Z') :
    ∠ Y X Z = ∠ Y' X' Z' := by
  by_cases h1 : dist X' Y' = 0
  · have hXY0 : dist X Y = 0 := by simp [hXY, h1]
    have hX'Y' : X' = Y' := dist_eq_zero.mp h1
    have hXY_eq : X = Y := dist_eq_zero.mp hXY0
    subst hX'Y' hXY_eq
    simp [angle_self_left]
  · by_cases h2 : dist X' Z' = 0
    · have hXZ0 : dist X Z = 0 := by simp [hXZ, h2]
      have hX'Z' : X' = Z' := dist_eq_zero.mp h2
      have hXZ_eq : X = Z := dist_eq_zero.mp hXZ0
      subst hX'Z' hXZ_eq
      simp [angle_self_right]
    · have hcos1 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle Y X Z
      have hcos2 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle Y' X' Z'
      have hY'X' : dist Y' X' ≠ 0 := by rwa [dist_comm]
      have hZ'X' : dist Z' X' ≠ 0 := by rwa [dist_comm]
      have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk.ne'
      have hcos_eq : Real.cos (∠ Y X Z) = Real.cos (∠ Y' X' Z') := by
        have hYX : dist Y X = k * dist Y' X' := by simpa [dist_comm] using hXY
        have hZX : dist Z X = k * dist Z' X' := by simpa [dist_comm] using hXZ
        have hYZ' : dist Y Z = k * dist Y' Z' := hYZ
        have hpoly :
            2 * k ^ 2 * dist Y' X' * dist Z' X' *
              (Real.cos (∠ Y X Z) - Real.cos (∠ Y' X' Z')) = 0 := by
          calc
            2 * k ^ 2 * dist Y' X' * dist Z' X' *
                (Real.cos (∠ Y X Z) - Real.cos (∠ Y' X' Z'))
              = k ^ 2 * (dist Y' X' * dist Y' X' + dist Z' X' * dist Z' X' -
                  2 * dist Y' X' * dist Z' X' * Real.cos (∠ Y' X' Z') - dist Y' Z' * dist Y' Z') -
                (dist Y X * dist Y X + dist Z X * dist Z X -
                  2 * dist Y X * dist Z X * Real.cos (∠ Y X Z) - dist Y Z * dist Y Z) := by
              rw [hYX, hZX, hYZ']
              ring
            _ = 0 := by
              rw [hcos1, hcos2]
              ring
        have hfac : 2 * k ^ 2 * dist Y' X' * dist Z' X' ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hk2) hY'X') hZ'X'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left hfac)
      exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
        ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ hcos_eq

/-- Similar triangles have equal corresponding interior angles. -/
theorem angle_eq_of_similar_triangle {A B C A' B' C' : P}
    (h : Similar ![A, B, C] ![A', B', C']) :
    ∠ B A C = ∠ B' A' C' ∧ ∠ A B C = ∠ A' B' C' ∧ ∠ A C B = ∠ A' C' B' := by
  obtain ⟨k, hk, hab, hac, hbc⟩ := (similar_triangle_iff_exists_ratio A B C A' B' C').mp h
  refine ⟨?_, ?_, ?_⟩
  · exact angle_eq_of_dist_scale hk hab hac hbc
  · exact angle_eq_of_dist_scale hk (by simpa [dist_comm] using hab) hbc
      (by simpa [dist_comm] using hac)
  · exact angle_eq_of_dist_scale hk (by simpa [dist_comm] using hac)
      (by simpa [dist_comm] using hbc) (by simpa [dist_comm] using hab)

private lemma sin_angle_pos_of_not_collinear {X Y Z : P}
    (h : ¬Collinear ℝ ({X, Y, Z} : Set P)) :
    0 < Real.sin (∠ X Y Z) := by
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · exact lt_of_le_of_ne (angle_nonneg X Y Z) (fun h0 ↦ h (collinear_of_angle_eq_zero h0.symm))
  · exact lt_of_le_of_ne (angle_le_pi X Y Z) (fun hpi ↦ h (collinear_of_angle_eq_pi hpi))

private lemma dist_mul_sin_eq_of_sin_ne_zero {X Y Z : P}
    (hsinY : Real.sin (∠ X Y Z) ≠ 0) :
    dist X Y * Real.sin (∠ Z X Y) = dist Y Z * Real.sin (∠ Y Z X) := by
  have law1 := sin_angle_mul_dist_eq_sin_angle_mul_dist X Y Z
  have law2 := sin_angle_mul_dist_eq_sin_angle_mul_dist Y Z X
  have hmul :
      Real.sin (∠ X Y Z) * (dist X Y * Real.sin (∠ Z X Y) - dist Y Z * Real.sin (∠ Y Z X)) =
        0 := by
    calc
      Real.sin (∠ X Y Z) * (dist X Y * Real.sin (∠ Z X Y) - dist Y Z * Real.sin (∠ Y Z X))
        = (Real.sin (∠ X Y Z) * dist X Y) * Real.sin (∠ Z X Y) -
          Real.sin (∠ Y Z X) * (Real.sin (∠ X Y Z) * dist Y Z) := by ring
      _ = (Real.sin (∠ Y Z X) * dist Z X) * Real.sin (∠ Z X Y) -
          Real.sin (∠ Y Z X) * (Real.sin (∠ Z X Y) * dist Z X) := by rw [law1, law2]
      _ = 0 := by ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsinY)

private lemma mul_eq_mul_of_mul_eq_mul {a b a' b' s₁ s₂ : ℝ}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h : a * s₁ = b * s₂) (h' : a' * s₁ = b' * s₂) :
    a * b' = b * a' := by
  have hmul : (a * b' - b * a') * s₁ * s₂ = 0 := by
    calc
      (a * b' - b * a') * s₁ * s₂ = (a * s₁) * (b' * s₂) - (b * s₂) * (a' * s₁) := by ring
      _ = 0 := by rw [h, h']; ring
  have hmul1 : (a * b' - b * a') * s₁ = 0 := (mul_eq_zero.mp hmul).resolve_right hs₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul1).resolve_right hs₁)

/-- Angle-angle-angle similarity: two non-collinear triangles with two equal pairs of
corresponding interior angles (and hence all three) are similar. -/
theorem similar_triangle_of_angle_eq {A B C A' B' C' : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hnc' : ¬Collinear ℝ ({A', B', C'} : Set P))
    (hA : ∠ B A C = ∠ B' A' C') (hB : ∠ A B C = ∠ A' B' C') :
    Similar ![A, B, C] ![A', B', C'] := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAB' : A' ≠ B' := ne₁₂_of_not_collinear hnc'
  have hsum := angle_add_angle_add_angle_eq_pi C hAB.symm
  have hsum' := angle_add_angle_add_angle_eq_pi C' hAB'.symm
  have hC : ∠ B C A = ∠ B' C' A' := by
    have hA' : ∠ C A B = ∠ C' A' B' := by simpa [angle_comm] using hA
    linarith
  have hnc_cab : ¬Collinear ℝ ({C, A, B} : Set P) := by
    have hset : ({C, A, B} : Set P) = {A, B, C} := by ext; simp [or_left_comm, or_comm]
    rwa [hset]
  have hnc_bca : ¬Collinear ℝ ({B, C, A} : Set P) := by
    have hset : ({B, C, A} : Set P) = {A, B, C} := by ext; simp [or_left_comm, or_comm]
    rwa [hset]
  have hsinA : Real.sin (∠ C A B) ≠ 0 := (sin_angle_pos_of_not_collinear hnc_cab).ne'
  have hsinB : Real.sin (∠ A B C) ≠ 0 := (sin_angle_pos_of_not_collinear hnc).ne'
  have hsinC : Real.sin (∠ B C A) ≠ 0 := (sin_angle_pos_of_not_collinear hnc_bca).ne'
  have hA_eq : Real.sin (∠ C A B) = Real.sin (∠ C' A' B') := by
    rw [angle_comm C A B, hA, angle_comm B' A' C']
  have hB_eq : Real.sin (∠ A B C) = Real.sin (∠ A' B' C') := by rw [hB]
  have hC_eq : Real.sin (∠ B C A) = Real.sin (∠ B' C' A') := by rw [hC]
  refine similar_of_dist_mul_eq_dist_mul_eq (dist_ne_zero.mpr hAB) (dist_ne_zero.mpr hAB') ?_ ?_
  · have h1 := dist_mul_sin_eq_of_sin_ne_zero hsinB
    have h1' := dist_mul_sin_eq_of_sin_ne_zero (X := A') (Y := B') (Z := C') (hB_eq ▸ hsinB)
    rw [← hA_eq, ← hC_eq] at h1'
    exact mul_eq_mul_of_mul_eq_mul hsinA hsinC h1 h1'
  · have law2 := sin_angle_mul_dist_eq_sin_angle_mul_dist B C A
    have law2' := sin_angle_mul_dist_eq_sin_angle_mul_dist B' C' A'
    have h2 : dist A B * Real.sin (∠ A B C) = dist C A * Real.sin (∠ B C A) := by linarith [law2]
    have h2' : dist A' B' * Real.sin (∠ A' B' C') =
        dist C' A' * Real.sin (∠ B' C' A') := by linarith [law2']
    rw [← hB_eq, ← hC_eq] at h2'
    exact mul_eq_mul_of_mul_eq_mul hsinB hsinC h2 h2'

/-- For non-collinear triangles, side-ratio similarity is equivalent to equality of all three
corresponding interior angles. -/
theorem similar_triangle_iff_angle_eq {A B C A' B' C' : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hnc' : ¬Collinear ℝ ({A', B', C'} : Set P)) :
    Similar ![A, B, C] ![A', B', C'] ↔
      (∠ B A C = ∠ B' A' C' ∧ ∠ A B C = ∠ A' B' C' ∧ ∠ A C B = ∠ A' C' B') := by
  exact ⟨angle_eq_of_similar_triangle, fun ⟨hA, hB, _⟩ ↦
    similar_triangle_of_angle_eq hnc hnc' hA hB⟩

/-- Side-angle-side triangle similarity: if two pairs of sides are proportional by a positive
factor `k > 0` and the included angles are equal, then the triangles are similar. -/
theorem similar_triangle_of_eq_angle_of_dist_ratio {A B C A' B' C' : P} {k : ℝ} (hk : 0 < k)
    (hA : ∠ B A C = ∠ B' A' C')
    (hAB : dist A B = k * dist A' B') (hAC : dist A C = k * dist A' C') :
    Similar ![A, B, C] ![A', B', C'] := by
  have hBA : dist B A = k * dist B' A' := by simpa [dist_comm] using hAB
  have hCA : dist C A = k * dist C' A' := by simpa [dist_comm] using hAC
  have hBC : dist B C = k * dist B' C' :=
    dist_mul_of_eq_angle_of_dist_mul B' A' C' B A C k hA hBA hCA
  exact (similar_triangle_iff_exists_ratio A B C A' B' C').mpr ⟨k, hk, hAB, hAC, hBC⟩

end Similarity

section Intercept
variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private lemma exists_nonzero_smul_of_finrank_one {L : AffineSubspace ℝ P}
    (hdim : Module.finrank ℝ L.direction = 1) {O A B : P}
    (hO : O ∈ L) (hA : A ∈ L) (hB : B ∈ L) (hAO : A ≠ O) (hBO : B ≠ O) :
    ∃ α : ℝ, α ≠ 0 ∧ B -ᵥ O = α • (A -ᵥ O) := by
  have hvA : A -ᵥ O ∈ L.direction := AffineSubspace.vsub_mem_direction hA hO
  have hvB : B -ᵥ O ∈ L.direction := AffineSubspace.vsub_mem_direction hB hO
  have hvA_ne : (⟨A -ᵥ O, hvA⟩ : L.direction) ≠ 0 := by
    intro h0
    apply hAO
    exact vsub_eq_zero_iff_eq.mp (congrArg Subtype.val h0)
  have hfin : FiniteDimensional ℝ L.direction :=
    Module.finite_of_finrank_pos (by omega)
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {(⟨A -ᵥ O, hvA⟩ : L.direction)}) = 1 :=
    finrank_span_singleton hvA_ne
  have hspan : Submodule.span ℝ {(⟨A -ᵥ O, hvA⟩ : L.direction)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan_dim.trans hdim.symm)
  have hmem : (⟨B -ᵥ O, hvB⟩ : L.direction) ∈ Submodule.span ℝ {(⟨A -ᵥ O, hvA⟩ : L.direction)} := by
    rw [hspan]
    trivial
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
  have hvec : B -ᵥ O = α • (A -ᵥ O) := (congrArg Subtype.val hα).symm
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hBO
    apply vsub_eq_zero_iff_eq.mp
    rw [hvec, h0, zero_smul]
  exact ⟨α, hα_ne, hvec⟩

/-- Scalar proportionality in Thales's intercept configuration: if lines `L₁, L₂` meet at `O` and
parallel subspaces `L'₁ ∥ L'₂` avoid `O` and meet `L₁` at `A, B` and `L₂` at `C, D`, then there
exists a unique `α ≠ 0` with `B -ᵥ O = α • (A -ᵥ O)` and `D -ᵥ O = α • (C -ᵥ O)`. -/
theorem intercept_theorem_scale {L₁ L₂ L'₁ L'₂ : AffineSubspace ℝ P} {O A B C D : P}
    (hdim₁ : Module.finrank ℝ L₁.direction = 1)
    (hdim₂ : Module.finrank ℝ L₂.direction = 1)
    (hO₁ : O ∈ L₁) (hO₂ : O ∈ L₂)
    (hpar : L'₁ ∥ L'₂)
    (hOn₁ : O ∉ L'₁) (hOn₂ : O ∉ L'₂)
    (hA₁ : A ∈ L₁) (hA'₁ : A ∈ L'₁)
    (hB₁ : B ∈ L₁) (hB'₂ : B ∈ L'₂)
    (hC₂ : C ∈ L₂) (hC'₁ : C ∈ L'₁)
    (hD₂ : D ∈ L₂) (hD'₂ : D ∈ L'₂) :
    ∃ α : ℝ, α ≠ 0 ∧ B -ᵥ O = α • (A -ᵥ O) ∧ D -ᵥ O = α • (C -ᵥ O) := by
  have hAO : A ≠ O := fun h ↦ hOn₁ (h ▸ hA'₁)
  have hBO : B ≠ O := fun h ↦ hOn₂ (h ▸ hB'₂)
  have hCO : C ≠ O := fun h ↦ hOn₁ (h ▸ hC'₁)
  have hDO : D ≠ O := fun h ↦ hOn₂ (h ▸ hD'₂)
  obtain ⟨α, hα, hAB⟩ := exists_nonzero_smul_of_finrank_one hdim₁ hO₁ hA₁ hB₁ hAO hBO
  obtain ⟨β, _, hCD⟩ := exists_nonzero_smul_of_finrank_one hdim₂ hO₂ hC₂ hD₂ hCO hDO
  have hCA_dir : C -ᵥ A ∈ L'₁.direction := AffineSubspace.vsub_mem_direction hC'₁ hA'₁
  have hDB_dir : D -ᵥ B ∈ L'₁.direction := by
    rw [hpar.direction_eq]
    exact AffineSubspace.vsub_mem_direction hD'₂ hB'₂
  have hdiff : (β - α) • (C -ᵥ O) = (D -ᵥ B) - α • (C -ᵥ A) := by
    have h1 : D -ᵥ B = (D -ᵥ O) - (B -ᵥ O) := (vsub_sub_vsub_cancel_right D B O).symm
    have h2 : C -ᵥ A = (C -ᵥ O) - (A -ᵥ O) := (vsub_sub_vsub_cancel_right C A O).symm
    rw [h1, h2, hAB, hCD, sub_smul, smul_sub]
    abel
  have hmem_dir : (β - α) • (C -ᵥ O) ∈ L'₁.direction := by
    rw [hdiff]
    exact L'₁.direction.sub_mem hDB_dir (L'₁.direction.smul_mem α hCA_dir)
  have hCO_not_dir : C -ᵥ O ∉ L'₁.direction := by
    intro hmem
    apply hOn₁
    have : -(C -ᵥ O) +ᵥ C ∈ L'₁ :=
      AffineSubspace.vadd_mem_of_mem_direction (L'₁.direction.neg_mem hmem) hC'₁
    simpa [neg_vsub_eq_vsub_rev] using this
  have hβα : β = α := by
    by_contra hne
    have hsub_ne : β - α ≠ 0 := sub_ne_zero.mpr hne
    have : C -ᵥ O ∈ L'₁.direction := by
      have hsm := L'₁.direction.smul_mem (β - α)⁻¹ hmem_dir
      simpa [smul_smul, inv_mul_cancel₀ hsub_ne] using hsm
    exact hCO_not_dir this
  rw [hβα] at hCD
  exact ⟨α, hα, hAB, hCD⟩

/-- Thales's intercept theorem: if two `1`-dimensional affine subspaces `L₁, L₂` intersect at `O`
and two parallel affine subspaces `L'₁ ∥ L'₂` not containing `O` meet `L₁` at `A, B` and `L₂` at
`C, D`, then
`dist O A / dist O B = dist O C / dist O D = dist A C / dist B D`
and `Similar ![A, O, C] ![B, O, D]`. -/
theorem intercept_theorem {L₁ L₂ L'₁ L'₂ : AffineSubspace ℝ P} {O A B C D : P}
    (hdim₁ : Module.finrank ℝ L₁.direction = 1)
    (hdim₂ : Module.finrank ℝ L₂.direction = 1)
    (hO₁ : O ∈ L₁) (hO₂ : O ∈ L₂)
    (hpar : L'₁ ∥ L'₂)
    (hOn₁ : O ∉ L'₁) (hOn₂ : O ∉ L'₂)
    (hA₁ : A ∈ L₁) (hA'₁ : A ∈ L'₁)
    (hB₁ : B ∈ L₁) (hB'₂ : B ∈ L'₂)
    (hC₂ : C ∈ L₂) (hC'₁ : C ∈ L'₁)
    (hD₂ : D ∈ L₂) (hD'₂ : D ∈ L'₂)
    (hAC : A ≠ C) :
    dist O A / dist O B = dist O C / dist O D ∧
      dist O A / dist O B = dist A C / dist B D ∧
      Similar ![A, O, C] ![B, O, D] := by
  have hAO : A ≠ O := fun h ↦ hOn₁ (h ▸ hA'₁)
  have hCO : C ≠ O := fun h ↦ hOn₁ (h ▸ hC'₁)
  obtain ⟨α, hα, hAB, hCD⟩ := intercept_theorem_scale hdim₁ hdim₂ hO₁ hO₂ hpar hOn₁ hOn₂
    hA₁ hA'₁ hB₁ hB'₂ hC₂ hC'₁ hD₂ hD'₂
  have hDB : D -ᵥ B = α • (C -ᵥ A) := by
    have h1 : D -ᵥ B = (D -ᵥ O) - (B -ᵥ O) := (vsub_sub_vsub_cancel_right D B O).symm
    have h2 : C -ᵥ A = (C -ᵥ O) - (A -ᵥ O) := (vsub_sub_vsub_cancel_right C A O).symm
    rw [h1, h2, hAB, hCD, smul_sub]
  have hdOB : dist O B = |α| * dist O A := by
    rw [dist_comm O B, dist_eq_norm_vsub V B O, hAB, norm_smul, Real.norm_eq_abs,
      dist_comm O A, dist_eq_norm_vsub V A O]
  have hdOD : dist O D = |α| * dist O C := by
    rw [dist_comm O D, dist_eq_norm_vsub V D O, hCD, norm_smul, Real.norm_eq_abs,
      dist_comm O C, dist_eq_norm_vsub V C O]
  have hdBD : dist B D = |α| * dist A C := by
    rw [dist_comm B D, dist_eq_norm_vsub V D B, hDB, norm_smul, Real.norm_eq_abs,
      dist_comm A C, dist_eq_norm_vsub V C A]
  have habs : |α| ≠ 0 := abs_ne_zero.mpr hα
  have habs_pos : 0 < |α| := abs_pos.mpr hα
  refine ⟨?_, ?_, ?_⟩
  · rw [hdOB, hdOD, mul_comm |α| (dist O A), mul_comm |α| (dist O C),
      div_mul_eq_div_div, div_mul_eq_div_div,
      div_self (dist_ne_zero.mpr hAO.symm), div_self (dist_ne_zero.mpr hCO.symm)]
  · rw [hdOB, hdBD, mul_comm |α| (dist O A), mul_comm |α| (dist A C),
      div_mul_eq_div_div, div_mul_eq_div_div,
      div_self (dist_ne_zero.mpr hAO.symm), div_self (dist_ne_zero.mpr hAC)]
  · refine (similar_triangle_iff_exists_ratio A O C B O D).mpr
        ⟨|α|⁻¹, inv_pos.mpr habs_pos, ?_, ?_, ?_⟩
    · rw [dist_comm A O, dist_comm B O, hdOB, inv_mul_cancel_left₀ habs]
    · rw [hdBD, inv_mul_cancel_left₀ habs]
    · rw [hdOD, inv_mul_cancel_left₀ habs]

/-- Converse to the intercept theorem: if `B -ᵥ O = α • (A -ᵥ O)` and `D -ᵥ O = α • (C -ᵥ O)`
with `α ≠ 0`, then the lines `line[ℝ, A, C]` and `line[ℝ, B, D]` are parallel. -/
theorem similar_triangle_of_intercept {O A B C D : P} {α : ℝ} (hα : α ≠ 0)
    (hAB : B -ᵥ O = α • (A -ᵥ O)) (hCD : D -ᵥ O = α • (C -ᵥ O)) :
    line[ℝ, A, C] ∥ line[ℝ, B, D] := by
  have hBD : B -ᵥ D = α • (A -ᵥ C) := by
    have h1 : B -ᵥ D = (B -ᵥ O) - (D -ᵥ O) := (vsub_sub_vsub_cancel_right B D O).symm
    have h2 : A -ᵥ C = (A -ᵥ O) - (C -ᵥ O) := (vsub_sub_vsub_cancel_right A C O).symm
    rw [h1, h2, hAB, hCD, smul_sub]
  refine AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mpr ⟨?_, ?_⟩
  · rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair, hBD]
    refine Submodule.span_singleton_eq_span_singleton.mpr ?_
    exact ⟨Units.mk0 α hα, rfl⟩
  · constructor
    · intro h
      have hA : A ∈ line[ℝ, A, C] := left_mem_affineSpan_pair ℝ A C
      rw [h] at hA
      exact False.elim (Set.notMem_empty A hA)
    · intro h
      have hB : B ∈ line[ℝ, B, D] := left_mem_affineSpan_pair ℝ B D
      rw [h] at hB
      exact False.elim (Set.notMem_empty B hB)

/-- Triangle transversal theorem: in a non-degenerate triangle `A, B, C`, if `D ∈ line[ℝ, A, B]`,
`E ∈ line[ℝ, A, C]`, and `line[ℝ, D, E] ∥ line[ℝ, B, C]`, then `Similar ![A, D, E] ![A, B, C]` and
`dist A D / dist A B = dist A E / dist A C = dist D E / dist B C`. -/
theorem triangle_transversal_similar {A B C D E : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hD : D ∈ line[ℝ, A, B]) (hE : E ∈ line[ℝ, A, C])
    (hpar : line[ℝ, D, E] ∥ line[ℝ, B, C]) :
    Similar ![A, D, E] ![A, B, C] ∧
      dist A D / dist A B = dist A E / dist A C ∧
      dist A D / dist A B = dist D E / dist B C := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hBC : B ≠ C := ne₂₃_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hDE : D ≠ E := by
    intro hde
    have hdir := hpar.direction_eq
    rw [hde, direction_affineSpan, vectorSpan_pair, vsub_self, Submodule.span_zero_singleton]
      at hdir
    have hBC_dir : C -ᵥ B ∈ (line[ℝ, B, C]).direction :=
      AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C)
        (left_mem_affineSpan_pair ℝ B C)
    rw [← hdir] at hBC_dir
    exact vsub_ne_zero.mpr hBC.symm ((Submodule.mem_bot ℝ).mp hBC_dir)
  have hdim₁ : Module.finrank ℝ (line[ℝ, A, B]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hAB)
  have hdim₂ : Module.finrank ℝ (line[ℝ, A, C]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hAC)
  have hAn₂ : A ∉ line[ℝ, B, C] := fun hA ↦ hnc (collinear_insert_of_mem_affineSpan_pair hA)
  have hAn₁ : A ∉ line[ℝ, D, E] := by
    intro hA
    by_cases hDA : D = A
    · have hBC_dir : C -ᵥ B ∈ (line[ℝ, D, E]).direction := by
        rw [hpar.direction_eq]
        exact AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C)
          (left_mem_affineSpan_pair ℝ B C)
      rw [hDA] at hBC_dir
      have hAE_le : line[ℝ, A, E] ≤ line[ℝ, A, C] :=
        affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A C) hE
      have hCB_AC : C -ᵥ B ∈ (line[ℝ, A, C]).direction :=
        AffineSubspace.direction_le hAE_le hBC_dir
      have hB_AC : B ∈ line[ℝ, A, C] := by
        have := AffineSubspace.vadd_mem_of_mem_direction ((line[ℝ, A, C]).direction.neg_mem hCB_AC)
          (right_mem_affineSpan_pair ℝ A C)
        simpa [neg_vsub_eq_vsub_rev] using this
      have hcol : Collinear ℝ ({B, A, C} : Set P) := collinear_insert_of_mem_affineSpan_pair hB_AC
      exact hnc (by rwa [Set.insert_comm A B])
    · have hDE_dir_eq : (line[ℝ, D, E]).direction = (line[ℝ, B, C]).direction :=
        hpar.direction_eq
      have hAD_le_DE : line[ℝ, A, D] ≤ line[ℝ, D, E] :=
        affineSpan_pair_le_of_mem_of_mem hA (left_mem_affineSpan_pair ℝ D E)
      have hAB_eq_AD : line[ℝ, A, B] = line[ℝ, A, D] := by
        refine (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ A B)
          (left_mem_affineSpan_pair ℝ A D)).mpr ?_
        have hle : line[ℝ, A, D] ≤ line[ℝ, A, B] :=
          affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A B) hD
        have hdimAD : Module.finrank ℝ (line[ℝ, A, D]).direction = 1 := by
          rw [direction_affineSpan, vectorSpan_pair]
          exact finrank_span_singleton (vsub_ne_zero.mpr (Ne.symm hDA))
        have hfinAB : FiniteDimensional ℝ (line[ℝ, A, B]).direction :=
          Module.finite_of_finrank_pos (by omega)
        exact (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
          (hdimAD.trans hdim₁.symm)).symm
      have hB_DE : B ∈ line[ℝ, D, E] :=
        hAD_le_DE (hAB_eq_AD ▸ right_mem_affineSpan_pair ℝ A B)
      have hDE_eq_BC : line[ℝ, D, E] = line[ℝ, B, C] :=
        (AffineSubspace.eq_iff_direction_eq_of_mem hB_DE
          (left_mem_affineSpan_pair ℝ B C)).mpr hDE_dir_eq
      exact hAn₂ (hDE_eq_BC ▸ hA)
  obtain ⟨hr1, hr2, hsim⟩ := intercept_theorem hdim₁ hdim₂
    (left_mem_affineSpan_pair ℝ A B) (left_mem_affineSpan_pair ℝ A C) hpar hAn₁ hAn₂
    hD (left_mem_affineSpan_pair ℝ D E) (right_mem_affineSpan_pair ℝ A B)
    (left_mem_affineSpan_pair ℝ B C) hE (right_mem_affineSpan_pair ℝ D E)
    (right_mem_affineSpan_pair ℝ A C) (right_mem_affineSpan_pair ℝ B C) hDE
  exact ⟨hsim.comm_left, hr1, hr2⟩

end Intercept
end EuclideanGeometry
