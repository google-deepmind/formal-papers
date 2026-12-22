module

public import PaperLib.Combinatorics.PointPlaneIncidence.AffineChart
public import PaperLib.Combinatorics.PointPlaneIncidence.Basic

/-!
# Dual Projective Rudnev Bounds and Affine Three-Dimensional Point–Plane Incidences

This module extends `PaperLib.Combinatorics.PointPlaneIncidence.Basic` and
`PaperLib.Combinatorics.PointPlaneIncidence.AffineChart` with:

1. **Dual and symmetric projective Rudnev bounds**: projective duality
   (`Projectivization.hyperplaneIncidences_comm`) yields `#Q ≤ #P` dual bounds and symmetric bounds
   combining `maxCollinear P * #Q + maxCollinear Q * #P`, both conditionally (in Lean with standard
   axioms) and
   unconditionally (`@[megatheorem_corollary]`) over characteristic-zero fields,
   positive-characteristic fields, and prime fields `ZMod p`.
2. **Affine 3D collinearity multiplicity and point–plane incidences**: over a division ring `K`,
   `Projectivization.affineMaxCollinear` measures the maximum affinely collinear subset of
   `P : Finset (K × K × K)`, coincides with `maxCollinear` in every standard affine chart
   `Projectivization.tupleChartEmbedding K i`, and satisfies sharp Cartesian-box bounds on
   `A ×ˢ B ×ˢ C`. Over a field `F`, `Projectivization.affinePlaneIncidences P Q` counts affine
   incidences `z = a * x + b * y + c`, matches projective `hyperplaneIncidences` via
   `Projectivization.affinePointEmbed` and `Projectivization.affinePlaneEmbed`, and is witnessed on
   `ℚ × ℚ × ℚ` with both positive and zero incidence counts.
3. **Affine 3D Rudnev incidence theorems**: conditional (under standard Lean axioms) and
   unconditional
   (`@[megatheorem_corollary]`) affine three-dimensional point–plane incidence bounds for general
   point sets and Cartesian boxes `A ×ˢ B ×ˢ C` in characteristic zero, positive characteristic,
   and `ZMod p`.

## Main declarations

- Dual and symmetric projective Rudnev bounds (`RudnevPointPlaneBound.apply_dual`,
  `PointPlaneBound.apply_dual`, `hyperplaneIncidences_le_of_rudnevPointPlaneBound_dual_symmetric`,
  `hyperplaneIncidences_le_of_pointPlaneBound_symmetric`) and their `@[megatheorem_corollary]`
  consequences in characteristic zero, positive characteristic, and `ZMod p`.
- Affine 3D collinearity multiplicity (`affineMaxCollinear`), chart equivalence
  (`affineMaxCollinear_eq_maxCollinear_tupleChartEmbedding`), and Cartesian-box bounds
  (`affineMaxCollinear_product_le`, `affineMaxCollinear_product_eq`).
- Affine 3D point–plane incidences (`affinePlaneIncidences`), projective chart bridge
  (`affinePointEmbed`, `affinePlaneEmbed`, `orthogonal_affinePointEmbed_affinePlaneEmbed_iff`,
  `maxCollinear_map_affinePointEmbed`, `affinePlaneIncidences_eq_hyperplaneIncidences`), and
  nontrivial rational witness (`exists_affinePlaneIncidences_pos_and_zero_rat`).
- Conditional and unconditional (`@[megatheorem_corollary]`) affine 3D Rudnev point–plane incidence
  bounds for general sets and Cartesian boxes `A ×ˢ B ×ˢ C`.
-/

@[expose] public section

open Finset

namespace Projectivization

open scoped LinearAlgebra.Projectivization

private lemma pointPlaneBound_of_charZero_bound {F : Type*} [Field F] [CharZero F] {C : ℝ}
    (hCpos : 0 < C)
    (hC : ∀ (p : ℕ) [CharP F p] (P Q : Finset (ℙ F (Fin 4 → F))),
      #P ≤ #Q → (p ≠ 0 → #P < p ^ 2) →
        (hyperplaneIncidences P Q : ℝ) ≤
          C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (maxCollinear P : ℝ) * (#Q : ℝ))) :
    PointPlaneBound F C := by
  have : CharP F 0 := CharP.ofCharZero F
  exact ⟨hCpos, fun P Q hPQ ↦ hC 0 P Q hPQ fun h ↦ (h rfl).elim⟩

/-! ### Dual and symmetric projective Rudnev bounds -/

section DualSymmetricBounds

/-- Dual elimination rule for `RudnevPointPlaneBound` via `hyperplaneIncidences_comm`: whenever
`#Q ≤ #P` and `#Q ≤ p ^ 2`, `I(P, Q) ≤ C_rud * (#P * √(#Q) + maxCollinear Q * #P)`. -/
theorem RudnevPointPlaneBound.apply_dual {F : Type*} [Field F] {p : ℕ} {C_rud : ℝ}
    (h : RudnevPointPlaneBound F p C_rud) {P Q : Finset (ℙ F (Fin 4 → F))}
    (hQP : #Q ≤ #P) (hQ : #Q ≤ p ^ 2) :
    (hyperplaneIncidences P Q : ℝ) ≤
      C_rud * ((#P : ℝ) * Real.sqrt (#Q : ℝ) + (maxCollinear Q : ℝ) * (#P : ℝ)) := by
  rw [hyperplaneIncidences_comm]; exact h.apply hQP hQ

/-- Dual elimination rule for `PointPlaneBound` via `hyperplaneIncidences_comm`: whenever
`#Q ≤ #P`, `I(P, Q) ≤ C_rud * (#P * √(#Q) + maxCollinear Q * #P)`. -/
theorem PointPlaneBound.apply_dual {F : Type*} [Field F] {C_rud : ℝ}
    (h : PointPlaneBound F C_rud) {P Q : Finset (ℙ F (Fin 4 → F))} (hQP : #Q ≤ #P) :
    (hyperplaneIncidences P Q : ℝ) ≤
      C_rud * ((#P : ℝ) * Real.sqrt (#Q : ℝ) + (maxCollinear Q : ℝ) * (#P : ℝ)) := by
  rw [hyperplaneIncidences_comm]; exact h.apply hQP

/-- Fully symmetric projective Rudnev point–plane incidence bound under `min (#P) (#Q) ≤ p ^ 2`. -/
theorem hyperplaneIncidences_le_of_rudnevPointPlaneBound_dual_symmetric
    {F : Type*} [Field F] {p : ℕ} {C_rud : ℝ}
    (h : RudnevPointPlaneBound F p C_rud) {P Q : Finset (ℙ F (Fin 4 → F))}
    (hmin : min (#P) (#Q) ≤ p ^ 2) :
    (hyperplaneIncidences P Q : ℝ) ≤
      C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
        (maxCollinear P : ℝ) * (#Q : ℝ) + (maxCollinear Q : ℝ) * (#P : ℝ)) := by
  rcases le_total #P #Q with hPQ | hQP
  · have hP : #P ≤ p ^ 2 := by rwa [Nat.min_eq_left hPQ] at hmin
    refine (h.apply hPQ hP).trans (mul_le_mul_of_nonneg_left ?_ h.pos.le)
    have h1 : 0 ≤ (#P : ℝ) * Real.sqrt (#Q : ℝ) := by positivity
    have h2 : 0 ≤ (maxCollinear Q : ℝ) * (#P : ℝ) := by positivity
    linarith
  · have hQ : #Q ≤ p ^ 2 := by rwa [Nat.min_eq_right hQP] at hmin
    refine (h.apply_dual hQP hQ).trans (mul_le_mul_of_nonneg_left ?_ h.pos.le)
    have h1 : 0 ≤ (#Q : ℝ) * Real.sqrt (#P : ℝ) := by positivity
    have h2 : 0 ≤ (maxCollinear P : ℝ) * (#Q : ℝ) := by positivity
    linarith

/-- Fully symmetric global projective Rudnev point–plane incidence bound from `PointPlaneBound`,
holding for all finite point and plane families `P, Q` with no cardinality cutoff. -/
theorem hyperplaneIncidences_le_of_pointPlaneBound_symmetric
    {F : Type*} [Field F] {C_rud : ℝ}
    (h : PointPlaneBound F C_rud) (P Q : Finset (ℙ F (Fin 4 → F))) :
    (hyperplaneIncidences P Q : ℝ) ≤
      C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
        (maxCollinear P : ℝ) * (#Q : ℝ) + (maxCollinear Q : ℝ) * (#P : ℝ)) :=
  hyperplaneIncidences_le_of_rudnevPointPlaneBound_dual_symmetric
    (h.rudnevPointPlaneBound (min (#P) (#Q))) (Nat.le_self_pow two_ne_zero _)

end DualSymmetricBounds

section DualSymmetricCorollaries

universe u

/-- Uniform dual Rudnev bound over characteristic-zero fields in `Type u` when `#Q ≤ #P`. -/
theorem exists_const_hyperplaneIncidences_le_dual_charZero :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [CharZero F] (P Q : Finset (ℙ F (Fin 4 → F))),
        #Q ≤ #P →
          (hyperplaneIncidences P Q : ℝ) ≤
            C * ((#P : ℝ) * Real.sqrt (#Q : ℝ) + (maxCollinear Q : ℝ) * (#P : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := rudnev_point_plane_incidence.{u}
  exact ⟨C, hCpos, fun F _ _ _ _ hQP ↦
    (pointPlaneBound_of_charZero_bound hCpos (hC F)).apply_dual hQP⟩

/-- Uniform dual Rudnev bound over positive-characteristic fields when `#Q ≤ #P`, `#Q ≤ p ^ 2`. -/
theorem exists_const_hyperplaneIncidences_le_dual_charP :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (P Q : Finset (ℙ F (Fin 4 → F))), #Q ≤ #P → #Q ≤ p ^ 2 →
          (hyperplaneIncidences P Q : ℝ) ≤
            C * ((#P : ℝ) * Real.sqrt (#Q : ℝ) + (maxCollinear Q : ℝ) * (#P : ℝ)) := by
  obtain ⟨C, hU⟩ := rudnevPointPlaneMegatheorem.{u}
  exact ⟨C, hU.pos, fun F _ p _ hp _ _ hQP hQ ↦
    (hU.rudnevPointPlaneBound F p hp).apply_dual hQP hQ⟩

/-- Uniform dual Rudnev bound over prime fields `ZMod p` when `#Q ≤ #P` and `#Q ≤ p ^ 2`. -/
theorem exists_const_hyperplaneIncidences_le_dual_zmod :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P Q : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))),
        #Q ≤ #P → #Q ≤ p ^ 2 →
          (hyperplaneIncidences P Q : ℝ) ≤
            C * ((#P : ℝ) * Real.sqrt (#Q : ℝ) + (maxCollinear Q : ℝ) * (#P : ℝ)) := by
  obtain ⟨C, hU⟩ := rudnevPointPlaneMegatheorem.{0}
  exact ⟨C, hU.pos, fun p _ _ _ hQP hQ ↦ (hU.rudnevPointPlaneBound_zmod p).apply_dual hQP hQ⟩

/-- Uniform fully symmetric Rudnev bound over characteristic-zero fields in `Type u`. -/
theorem exists_const_hyperplaneIncidences_le_dual_symmetric_charZero :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [CharZero F] (P Q : Finset (ℙ F (Fin 4 → F))),
        (hyperplaneIncidences P Q : ℝ) ≤
          C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
            (maxCollinear P : ℝ) * (#Q : ℝ) + (maxCollinear Q : ℝ) * (#P : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := rudnev_point_plane_incidence.{u}
  exact ⟨C, hCpos, fun F _ _ P Q ↦
    hyperplaneIncidences_le_of_pointPlaneBound_symmetric
      (pointPlaneBound_of_charZero_bound hCpos (hC F)) P Q⟩

/-- Uniform symmetric Rudnev bound over positive-characteristic fields when `min #P #Q ≤ p ^ 2`. -/
theorem exists_const_hyperplaneIncidences_le_dual_symmetric_charP :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (P Q : Finset (ℙ F (Fin 4 → F))), min (#P) (#Q) ≤ p ^ 2 →
          (hyperplaneIncidences P Q : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
              (maxCollinear P : ℝ) * (#Q : ℝ) + (maxCollinear Q : ℝ) * (#P : ℝ)) := by
  obtain ⟨C, hU⟩ := rudnevPointPlaneMegatheorem.{u}
  exact ⟨C, hU.pos, fun F _ p _ hp _ _ hmin ↦
    hyperplaneIncidences_le_of_rudnevPointPlaneBound_dual_symmetric
      (hU.rudnevPointPlaneBound F p hp) hmin⟩

/-- Uniform symmetric Rudnev bound over prime fields `ZMod p` when `min (#P) (#Q) ≤ p ^ 2`. -/
theorem exists_const_hyperplaneIncidences_le_dual_symmetric_zmod :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P Q : Finset (ℙ (ZMod p) (Fin 4 → ZMod p))),
        min (#P) (#Q) ≤ p ^ 2 →
          (hyperplaneIncidences P Q : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
              (maxCollinear P : ℝ) * (#Q : ℝ) + (maxCollinear Q : ℝ) * (#P : ℝ)) := by
  obtain ⟨C, hU⟩ := rudnevPointPlaneMegatheorem.{0}
  exact ⟨C, hU.pos, fun p _ _ _ hmin ↦
    hyperplaneIncidences_le_of_rudnevPointPlaneBound_dual_symmetric
      (hU.rudnevPointPlaneBound_zmod p) hmin⟩

end DualSymmetricCorollaries

/-! ### Affine three-dimensional collinearity multiplicity -/

section AffineMaxCollinear

variable {K : Type*} [DivisionRing K]

private lemma affineCollinearCardSet_nonempty (P : Finset (K × K × K)) :
    {k : ℕ | ∃ L : Finset (K × K × K),
      L ⊆ P ∧ Collinear K (L : Set (K × K × K)) ∧ #L = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset P, by simp [collinear_empty], Finset.card_empty⟩

private lemma affineCollinearCardSet_bddAbove (P : Finset (K × K × K)) :
    BddAbove {k : ℕ | ∃ L : Finset (K × K × K),
      L ⊆ P ∧ Collinear K (L : Set (K × K × K)) ∧ #L = k} :=
  ⟨#P, by rintro k ⟨L, hLP, -, rfl⟩; exact Finset.card_le_card hLP⟩

/-- Maximum affine collinearity multiplicity of `P : Finset (K × K × K)` over a division ring `K`:
the supremum (attained maximum) of `#L` over all affinely collinear subsets `L ⊆ P`. -/
noncomputable def affineMaxCollinear (P : Finset (K × K × K)) : ℕ :=
  sSup {k : ℕ | ∃ L : Finset (K × K × K), L ⊆ P ∧ Collinear K (L : Set (K × K × K)) ∧ #L = k}

/-- Definitional unfolding of `Projectivization.affineMaxCollinear`. -/
lemma affineMaxCollinear_def (P : Finset (K × K × K)) :
    affineMaxCollinear P =
      sSup {k : ℕ | ∃ L : Finset (K × K × K),
        L ⊆ P ∧ Collinear K (L : Set (K × K × K)) ∧ #L = k} := rfl

/-- `affineMaxCollinear P ≤ k` iff every affinely collinear subset `L ⊆ P` has `#L ≤ k`. -/
theorem affineMaxCollinear_le_iff {P : Finset (K × K × K)} {k : ℕ} :
    affineMaxCollinear P ≤ k ↔
      ∀ L : Finset (K × K × K), L ⊆ P → Collinear K (L : Set (K × K × K)) → #L ≤ k := by
  rw [affineMaxCollinear_def,
    csSup_le_iff (affineCollinearCardSet_bddAbove P) (affineCollinearCardSet_nonempty P)]
  exact ⟨fun h L hLP hL ↦ h #L ⟨L, hLP, hL, rfl⟩, fun h _ ⟨L, hLP, hL, hk⟩ ↦ hk ▸ h L hLP hL⟩

/-- Every affinely collinear subset `L ⊆ P` has cardinality at most `affineMaxCollinear P`. -/
theorem card_le_affineMaxCollinear {P L : Finset (K × K × K)} (hLP : L ⊆ P)
    (hL : Collinear K (L : Set (K × K × K))) : #L ≤ affineMaxCollinear P :=
  le_csSup (affineCollinearCardSet_bddAbove P) ⟨L, hLP, hL, rfl⟩

/-- The supremum defining `affineMaxCollinear P` is attained by a collinear subset `L ⊆ P`. -/
theorem exists_subset_collinear_card_eq (P : Finset (K × K × K)) :
    ∃ L ⊆ P, Collinear K (L : Set (K × K × K)) ∧ #L = affineMaxCollinear P :=
  Nat.sSup_mem (affineCollinearCardSet_nonempty P) (affineCollinearCardSet_bddAbove P)

/-- `affineMaxCollinear P` never exceeds `#P`. -/
theorem affineMaxCollinear_le_card (P : Finset (K × K × K)) : affineMaxCollinear P ≤ #P :=
  affineMaxCollinear_le_iff.mpr fun _ hLP _ ↦ Finset.card_le_card hLP

/-- `affineMaxCollinear P = #P` holds iff the entire point set `P` is affinely collinear. -/
theorem affineMaxCollinear_eq_card_iff {P : Finset (K × K × K)} :
    affineMaxCollinear P = #P ↔ Collinear K (P : Set (K × K × K)) := by
  refine ⟨fun h ↦ ?_, fun hP ↦ le_antisymm (affineMaxCollinear_le_card P)
    (card_le_affineMaxCollinear Subset.rfl hP)⟩
  obtain ⟨L, hLP, hLcol, hLcard⟩ := exists_subset_collinear_card_eq P
  obtain rfl : L = P := Finset.eq_of_subset_of_card_le hLP (hLcard.trans h).ge
  exact hLcol

/-- The empty point set has affine collinearity multiplicity `0`. -/
@[simp, grind =]
theorem affineMaxCollinear_empty : affineMaxCollinear (∅ : Finset (K × K × K)) = 0 := by
  simpa using nonpos_iff_eq_zero.mp (affineMaxCollinear_le_card (∅ : Finset (K × K × K)))

/-- A singleton point set has affine collinearity multiplicity `1`. -/
@[simp, grind =]
theorem affineMaxCollinear_singleton (a : K × K × K) :
    affineMaxCollinear ({a} : Finset (K × K × K)) = 1 := by
  rw [← Finset.card_singleton a]
  exact affineMaxCollinear_eq_card_iff.mpr (by simpa using collinear_singleton K a)

/-- Two distinct affine points span an affine line and therefore have `affineMaxCollinear = 2`. -/
theorem affineMaxCollinear_pair [DecidableEq (K × K × K)] {a b : K × K × K} (hab : a ≠ b) :
    affineMaxCollinear {a, b} = 2 := by
  rw [← Finset.card_pair hab]
  exact affineMaxCollinear_eq_card_iff.mpr (by simpa using collinear_pair K a b)

/-- A nonempty affine point set has collinearity multiplicity at least `1`. -/
theorem one_le_affineMaxCollinear {P : Finset (K × K × K)} (hP : P.Nonempty) :
    1 ≤ affineMaxCollinear P := by
  obtain ⟨a, ha⟩ := hP
  simpa using card_le_affineMaxCollinear (Finset.singleton_subset_iff.mpr ha)
    (by simpa using collinear_singleton K a)

/-- `affineMaxCollinear P = 0` holds if and only if `P` is empty. -/
@[simp]
theorem affineMaxCollinear_eq_zero_iff {P : Finset (K × K × K)} :
    affineMaxCollinear P = 0 ↔ P = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ affineMaxCollinear_empty⟩
  by_contra hne
  have h1 := one_le_affineMaxCollinear (Finset.ne_empty_iff_nonempty.mp hne); omega

/-- `affineMaxCollinear` is monotone under finset inclusion. -/
@[gcongr]
theorem affineMaxCollinear_mono {P₁ P₂ : Finset (K × K × K)} (hP : P₁ ⊆ P₂) :
    affineMaxCollinear P₁ ≤ affineMaxCollinear P₂ :=
  affineMaxCollinear_le_iff.mpr fun _ hLP₁ hL ↦ card_le_affineMaxCollinear (hLP₁.trans hP) hL

/-- In every standard affine chart `Projectivization.tupleChartEmbedding K i`, affine collinearity
multiplicity coincides with projective collinearity multiplicity `maxCollinear`. -/
theorem affineMaxCollinear_eq_maxCollinear_tupleChartEmbedding (i : Fin 4)
    (P : Finset (K × K × K)) :
    affineMaxCollinear P = maxCollinear (P.map (tupleChartEmbedding K i)) := by
  refine le_antisymm ?_ ?_
  · refine affineMaxCollinear_le_iff.mpr fun L hLP hL ↦ ?_
    rw [← Finset.card_map (tupleChartEmbedding K i)]
    refine card_le_maxCollinear (Finset.map_subset_map.mpr hLP) ?_
    rwa [Finset.coe_map, isCollinear_image_tupleChartEmbedding_iff]
  · classical
    refine maxCollinear_le_iff.mpr fun L hLP hL ↦ ?_
    let L₀ : Finset (K × K × K) := P.filter fun x ↦ tupleChartEmbedding K i x ∈ L
    have hmap : L₀.map (tupleChartEmbedding K i) = L := by
      ext p; simp only [L₀, Finset.mem_map, Finset.mem_filter]
      refine ⟨?_, fun hp ↦ ?_⟩
      · rintro ⟨_, ⟨-, hxL⟩, rfl⟩; exact hxL
      · obtain ⟨x, hxP, rfl⟩ := Finset.mem_map.mp (hLP hp); exact ⟨x, ⟨hxP, hp⟩, rfl⟩
    rw [← hmap, Finset.card_map]
    refine card_le_affineMaxCollinear (Finset.filter_subset _ _) ?_
    exact (isCollinear_image_tupleChartEmbedding_iff i _).mp (by rwa [← Finset.coe_map, hmap])

/-- The affine collinearity multiplicity of a Cartesian box `A ×ˢ B ×ˢ C` is at most
`max (#A) (max (#B) (#C))`. -/
theorem affineMaxCollinear_product_le (A B C : Finset K) :
    affineMaxCollinear (A ×ˢ B ×ˢ C) ≤ max (#A) (max (#B) (#C)) :=
  affineMaxCollinear_le_iff.mpr fun _ hsub hcol ↦ hcol.card_le_max_of_subset_product hsub

/-- Sharpness for Cartesian boxes: when `A`, `B`, `C` are nonempty,
`affineMaxCollinear (A ×ˢ B ×ˢ C) = max (#A) (max (#B) (#C))`. -/
theorem affineMaxCollinear_product_eq {A B C : Finset K}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    affineMaxCollinear (A ×ˢ B ×ˢ C) = max (#A) (max (#B) (#C)) := by
  refine le_antisymm (affineMaxCollinear_product_le A B C) ?_
  obtain ⟨L₁, hL₁sub, hL₁col, hL₁card⟩ := exists_collinear_subset_product_card_eq_left A hB hC
  obtain ⟨L₂, hL₂sub, hL₂col, hL₂card⟩ := exists_collinear_subset_product_card_eq_mid B hA hC
  obtain ⟨L₃, hL₃sub, hL₃col, hL₃card⟩ := exists_collinear_subset_product_card_eq_right C hA hB
  exact max_le (hL₁card ▸ card_le_affineMaxCollinear hL₁sub hL₁col)
    (max_le (hL₂card ▸ card_le_affineMaxCollinear hL₂sub hL₂col)
      (hL₃card ▸ card_le_affineMaxCollinear hL₃sub hL₃col))

end AffineMaxCollinear

/-! ### Affine three-dimensional point–plane incidences and projective chart bridge -/

section AffinePlaneIncidences

variable {F : Type*} [Field F]

/-- Number of affine 3D point–plane incidences between points `(x, y, z) ∈ P` and planes
`z = a * x + b * y + c` parameterized by `(a, b, c) ∈ Q`. -/
noncomputable def affinePlaneIncidences (P Q : Finset (F × F × F)) : ℕ :=
  {x : (F × F × F) × (F × F × F) |
    x.1 ∈ P ∧ x.2 ∈ Q ∧ x.1.2.2 = x.2.1 * x.1.1 + x.2.2.1 * x.1.2.1 + x.2.2.2}.ncard

/-- Definitional unfolding of `Projectivization.affinePlaneIncidences`. -/
lemma affinePlaneIncidences_def (P Q : Finset (F × F × F)) :
    affinePlaneIncidences P Q =
      {x : (F × F × F) × (F × F × F) |
        x.1 ∈ P ∧ x.2 ∈ Q ∧ x.1.2.2 = x.2.1 * x.1.1 + x.2.2.1 * x.1.2.1 + x.2.2.2}.ncard := rfl

/-- Under decidability, `affinePlaneIncidences P Q` equals the cardinality of the filtered product
`{x ∈ P ×ˢ Q | x.1.2.2 = x.2.1 * x.1.1 + x.2.2.1 * x.1.2.1 + x.2.2.2}`. -/
lemma affinePlaneIncidences_eq_card_filter (P Q : Finset (F × F × F))
    [DecidablePred fun x : (F × F × F) × (F × F × F) ↦
      x.1.2.2 = x.2.1 * x.1.1 + x.2.2.1 * x.1.2.1 + x.2.2.2] :
    affinePlaneIncidences P Q =
      #{x ∈ P ×ˢ Q | x.1.2.2 = x.2.1 * x.1.1 + x.2.2.1 * x.1.2.1 + x.2.2.2} := by
  have hset :
      {x : (F × F × F) × (F × F × F) |
        x.1 ∈ P ∧ x.2 ∈ Q ∧ x.1.2.2 = x.2.1 * x.1.1 + x.2.2.1 * x.1.2.1 + x.2.2.2} =
      ↑({x ∈ P ×ˢ Q | x.1.2.2 = x.2.1 * x.1.1 + x.2.2.1 * x.1.2.1 + x.2.2.2} :
        Finset ((F × F × F) × (F × F × F))) := by ext ⟨p, q⟩; simp [and_assoc]
  rw [affinePlaneIncidences_def, hset, Set.ncard_coe_finset]

/-- The empty point set has `0` affine point–plane incidences with any plane family `Q`. -/
@[simp, grind =]
lemma affinePlaneIncidences_empty_left (Q : Finset (F × F × F)) :
    affinePlaneIncidences ∅ Q = 0 := by
  classical rw [affinePlaneIncidences_eq_card_filter]; simp

/-- Any point set `P` has `0` affine point–plane incidences with the empty plane family. -/
@[simp, grind =]
lemma affinePlaneIncidences_empty_right (P : Finset (F × F × F)) :
    affinePlaneIncidences P ∅ = 0 := by
  classical rw [affinePlaneIncidences_eq_card_filter]; simp

/-- Trivial Cartesian product upper bound `affinePlaneIncidences P Q ≤ #P * #Q`. -/
theorem affinePlaneIncidences_le_card_mul_card (P Q : Finset (F × F × F)) :
    affinePlaneIncidences P Q ≤ #P * #Q := by
  classical rw [affinePlaneIncidences_eq_card_filter, ← card_product]; exact card_filter_le _ _

/-- `affinePlaneIncidences` is monotone in both point and plane finsets. -/
@[gcongr]
theorem affinePlaneIncidences_mono {P₁ P₂ Q₁ Q₂ : Finset (F × F × F)}
    (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) :
    affinePlaneIncidences P₁ Q₁ ≤ affinePlaneIncidences P₂ Q₂ := by
  classical
  rw [affinePlaneIncidences_eq_card_filter, affinePlaneIncidences_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP hQ))

end AffinePlaneIncidences

section AffinePlaneEmbeddings

/-- Projective embedding of affine points `(x, y, z)` as `tupleChartEmbedding F 0 (x, y, -z)`. -/
def affinePointEmbed (F : Type*) [Field F] : (F × F × F) ↪ ℙ F (Fin 4 → F) where
  toFun p := tupleChartEmbedding F 0 (p.1, p.2.1, -p.2.2)
  inj' p₁ p₂ h := by
    have h' := (tupleChartEmbedding F 0).injective h
    have h2 := Prod.mk.inj (Prod.mk.inj h').2
    exact Prod.ext (Prod.mk.inj h').1 (Prod.ext h2.1 (neg_injective h2.2))

/-- Definitional unfolding of `Projectivization.affinePointEmbed`. -/
lemma affinePointEmbed_def (F : Type*) [Field F] :
    affinePointEmbed F = ⟨fun p ↦ tupleChartEmbedding F 0 (p.1, p.2.1, -p.2.2),
      (affinePointEmbed F).inj'⟩ := rfl

/-- Evaluation of `Projectivization.affinePointEmbed` via `tupleChartEmbedding`. -/
@[simp, grind =]
lemma affinePointEmbed_apply (F : Type*) [Field F] (p : F × F × F) :
    affinePointEmbed F p = tupleChartEmbedding F 0 (p.1, p.2.1, -p.2.2) := rfl

/-- Projective embedding of affine planes `z = a * x + b * y + c` as
`tupleChartEmbedding F 3 (c, a, b)`. -/
def affinePlaneEmbed (F : Type*) [Field F] : (F × F × F) ↪ ℙ F (Fin 4 → F) where
  toFun q := tupleChartEmbedding F 3 (q.2.2, q.1, q.2.1)
  inj' q₁ q₂ h := by
    have h' := (tupleChartEmbedding F 3).injective h
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj h').2).1
      (Prod.ext (Prod.mk.inj (Prod.mk.inj h').2).2 (Prod.mk.inj h').1)

/-- Definitional unfolding of `Projectivization.affinePlaneEmbed`. -/
lemma affinePlaneEmbed_def (F : Type*) [Field F] :
    affinePlaneEmbed F = ⟨fun q ↦ tupleChartEmbedding F 3 (q.2.2, q.1, q.2.1),
      (affinePlaneEmbed F).inj'⟩ := rfl

/-- Evaluation of `Projectivization.affinePlaneEmbed` via `tupleChartEmbedding`. -/
@[simp, grind =]
lemma affinePlaneEmbed_apply (F : Type*) [Field F] (q : F × F × F) :
    affinePlaneEmbed F q = tupleChartEmbedding F 3 (q.2.2, q.1, q.2.1) := rfl

private def negLastCoordEquiv (F : Type*) [Field F] : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) where
  toFun v := ![v 0, v 1, v 2, -v 3]
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun v := ![v 0, v 1, v 2, -v 3]
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp

end AffinePlaneEmbeddings

section AffinePlaneBridge

variable {F : Type*} [Field F]

/-- Exact incidence equivalence: `affinePointEmbed F p` is orthogonal to `affinePlaneEmbed F q`
iff `p = (x, y, z)` lies on the plane `z = a * x + b * y + c` parameterized by `q = (a, b, c)`. -/
theorem orthogonal_affinePointEmbed_affinePlaneEmbed_iff (p q : F × F × F) :
    (affinePointEmbed F p).orthogonal (affinePlaneEmbed F q) ↔
      p.2.2 = q.1 * p.1 + q.2.1 * p.2.1 + q.2.2 := by
  rw [affinePointEmbed_apply, affinePlaneEmbed_apply, orthogonal_tupleChartEmbedding_zero_three_iff]
  have heq : q.2.2 + p.1 * q.1 + p.2.1 * q.2.1 + -p.2.2 =
      (q.1 * p.1 + q.2.1 * p.2.1 + q.2.2) - p.2.2 := by ring
  rw [heq, sub_eq_zero, eq_comm]

/-- `affinePointEmbed F` preserves collinearity multiplicity:
`maxCollinear (P.map (affinePointEmbed F)) = affineMaxCollinear P`. -/
theorem maxCollinear_map_affinePointEmbed (P : Finset (F × F × F)) :
    maxCollinear (P.map (affinePointEmbed F)) = affineMaxCollinear P := by
  let e : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) := negLastCoordEquiv F
  let emb : ℙ F (Fin 4 → F) ↪ ℙ F (Fin 4 → F) :=
    ⟨Projectivization.map e.toLinearMap e.injective,
      Projectivization.map_injective e.toLinearMap e.injective⟩
  have hcomp : P.map (affinePointEmbed F) = (P.map (tupleChartEmbedding F 0)).map emb := by
    rw [Finset.map_map]; congr 1; ext p
    change affinePointEmbed F p =
      Projectivization.map e.toLinearMap e.injective (tupleChartEmbedding F 0 p)
    rw [affinePointEmbed_apply, tupleChartEmbedding_apply, tupleChartEmbedding_apply,
      affineChartEmbedding_apply, affineChartEmbedding_apply, Projectivization.map_mk]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hcomp, maxCollinear_map_linearEquiv e, affineMaxCollinear_eq_maxCollinear_tupleChartEmbedding]

/-- Exact equality between affine and projective point–plane incidences under `affinePointEmbed`
and `affinePlaneEmbed`. -/
theorem affinePlaneIncidences_eq_hyperplaneIncidences (P Q : Finset (F × F × F)) :
    affinePlaneIncidences P Q =
      hyperplaneIncidences (P.map (affinePointEmbed F)) (Q.map (affinePlaneEmbed F)) := by
  classical
  rw [affinePlaneIncidences_eq_card_filter, hyperplaneIncidences_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ (affinePointEmbed F x.1, affinePlaneEmbed F x.2))
    (fun ⟨p, q⟩ hx ↦ ?_) (fun ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h ↦ ?_) (fun ⟨u, v⟩ hx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨Finset.mem_map_of_mem _ hx.1.1, Finset.mem_map_of_mem _ hx.1.2⟩,
      (orthogonal_affinePointEmbed_affinePlaneEmbed_iff p q).mpr hx.2⟩
  · exact Prod.ext ((affinePointEmbed F).injective (Prod.mk.inj h).1)
      ((affinePlaneEmbed F).injective (Prod.mk.inj h).2)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hx
    obtain ⟨⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, horth⟩ := hx
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩,
      (orthogonal_affinePointEmbed_affinePlaneEmbed_iff p q).mp horth⟩, rfl⟩

end AffinePlaneBridge

section AffineIncidenceWitnesses

/-- Nontrivial rational witness on `ℚ × ℚ × ℚ`: the non-collinear points `(0, 0, 0)`, `(1, 0, 0)`,
`(0, 1, 0)` satisfy `#P = 3`, `affineMaxCollinear P = 2`, `affinePlaneIncidences P {(0, 0, 0)} = 3`,
and `affinePlaneIncidences P {(0, 0, 1)} = 0`. -/
theorem exists_affinePlaneIncidences_pos_and_zero_rat :
    ∃ P Q₁ Q₂ : Finset (ℚ × ℚ × ℚ),
      #P = 3 ∧ affineMaxCollinear P = 2 ∧
        affinePlaneIncidences P Q₁ = 3 ∧ affinePlaneIncidences P Q₂ = 0 := by
  let P : Finset (ℚ × ℚ × ℚ) := {(0, 0, 0), (1, 0, 0), (0, 1, 0)}
  have hPcard : #P = 3 := by decide
  have hge : 2 ≤ affineMaxCollinear P :=
    (affineMaxCollinear_pair (by decide : ((0 : ℚ), (0 : ℚ), (0 : ℚ)) ≠ (1, 0, 0))) ▸
      affineMaxCollinear_mono (by decide : ({(0, 0, 0), (1, 0, 0)} : Finset (ℚ × ℚ × ℚ)) ⊆ P)
  have hle : affineMaxCollinear P ≤ 3 := hPcard ▸ affineMaxCollinear_le_card P
  have hnotcol : ¬ Collinear ℚ (P : Set (ℚ × ℚ × ℚ)) := by
    intro hcol
    obtain ⟨v, hv⟩ :=
      (collinear_iff_of_mem (p₀ := ((0 : ℚ), (0 : ℚ), (0 : ℚ))) (by simp [P])).mp hcol
    obtain ⟨r₁, hr₁⟩ := hv (1, 0, 0) (by simp [P])
    obtain ⟨r₂, hr₂⟩ := hv (0, 1, 0) (by simp [P])
    have hr₁0 : (1 : ℚ) = r₁ * v.1 := by simpa [vadd_eq_add] using congrArg Prod.fst hr₁
    have hr₁1 : (0 : ℚ) = r₁ * v.2.1 := by simpa [vadd_eq_add] using congrArg (fun x ↦ x.2.1) hr₁
    have hr₂1 : (1 : ℚ) = r₂ * v.2.1 := by simpa [vadd_eq_add] using congrArg (fun x ↦ x.2.1) hr₂
    have hv1 : v.2.1 = 0 := (mul_eq_zero.mp hr₁1.symm).resolve_left fun h0 ↦ by simp [h0] at hr₁0
    simp [hv1] at hr₂1
  have hne : affineMaxCollinear P ≠ 3 := hPcard ▸ mt affineMaxCollinear_eq_card_iff.mp hnotcol
  refine ⟨P, {(0, 0, 0)}, {(0, 0, 1)}, hPcard, by omega, ?_, ?_⟩
  · rw [affinePlaneIncidences_eq_card_filter, Finset.filter_true_of_mem, Finset.card_product,
      hPcard, Finset.card_singleton, mul_one]
    rintro ⟨p, q⟩ hx
    simp only [P, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl | rfl | rfl, rfl⟩ <;> norm_num
  · rw [affinePlaneIncidences_eq_card_filter, Finset.filter_false_of_mem, Finset.card_empty]
    rintro ⟨p, q⟩ hx
    simp only [P, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl | rfl | rfl, rfl⟩ <;> norm_num

end AffineIncidenceWitnesses

/-! ### Affine three-dimensional point–plane incidence theorems -/

section AffineRudnevConditional

/-- Conditional affine 3D point–plane incidence bound from `RudnevPointPlaneBound F p C_rud`. -/
theorem affinePlaneIncidences_le_of_rudnevPointPlaneBound {F : Type*} [Field F]
    {p : ℕ} {C_rud : ℝ} (h : RudnevPointPlaneBound F p C_rud)
    {P Q : Finset (F × F × F)} (hPQ : #P ≤ #Q) (hP : #P ≤ p ^ 2) :
    (affinePlaneIncidences P Q : ℝ) ≤
      C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (affineMaxCollinear P : ℝ) * (#Q : ℝ)) := by
  rw [affinePlaneIncidences_eq_hyperplaneIncidences, ← maxCollinear_map_affinePointEmbed P]
  simpa only [Finset.card_map] using
    h.apply (P := P.map (affinePointEmbed F)) (Q := Q.map (affinePlaneEmbed F))
      (by simpa only [Finset.card_map] using hPQ) (by simpa only [Finset.card_map] using hP)

/-- Conditional affine 3D point–plane incidence bound from `PointPlaneBound` when `#P ≤ #Q`. -/
theorem affinePlaneIncidences_le_of_pointPlaneBound {F : Type*} [Field F]
    {C_rud : ℝ} (h : PointPlaneBound F C_rud)
    {P Q : Finset (F × F × F)} (hPQ : #P ≤ #Q) :
    (affinePlaneIncidences P Q : ℝ) ≤
      C_rud * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (affineMaxCollinear P : ℝ) * (#Q : ℝ)) :=
  affinePlaneIncidences_le_of_rudnevPointPlaneBound
    (h.rudnevPointPlaneBound #P) hPQ (Nat.le_self_pow two_ne_zero _)

/-- Partitioned affine 3D point–plane incidence bound under `#P ≤ C₀ * p ^ 2` (`0 ≤ C₀`). -/
theorem affinePlaneIncidences_le_of_rudnevPointPlaneBound_of_card_le_mul_sq
    {F : Type*} [Field F] {p : ℕ} {C_rud C₀ : ℝ}
    (h : RudnevPointPlaneBound F p C_rud) (hC₀ : 0 ≤ C₀)
    {P Q : Finset (F × F × F)} (hP : (#P : ℝ) ≤ C₀ * (p : ℝ) ^ 2) :
    (affinePlaneIncidences P Q : ℝ) ≤
      rudnevPartitionConst C_rud C₀ *
        ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (#P : ℝ) * Real.sqrt (#Q : ℝ) +
          (affineMaxCollinear P : ℝ) * ((#P : ℝ) + (#Q : ℝ))) := by
  rw [affinePlaneIncidences_eq_hyperplaneIncidences, ← maxCollinear_map_affinePointEmbed P]
  simpa only [Finset.card_map] using
    hyperplaneIncidences_le_of_rudnevPointPlaneBound_of_card_le_mul_sq h hC₀
      (P := P.map (affinePointEmbed F)) (Q := Q.map (affinePlaneEmbed F))
      (by simpa only [Finset.card_map] using hP)

end AffineRudnevConditional

section AffineRudnevCorollaries

universe u

private lemma affinePlaneIncidences_product_le_of_bound {F : Type*} [Field F]
    {C_rud : ℝ} (hCpos : 0 < C_rud) {A B C : Finset F} {Q : Finset (F × F × F)}
    (hinc : (affinePlaneIncidences (A ×ˢ B ×ˢ C) Q : ℝ) ≤
      C_rud * ((#Q : ℝ) * Real.sqrt (#(A ×ˢ B ×ˢ C) : ℝ) +
        (affineMaxCollinear (A ×ˢ B ×ˢ C) : ℝ) * (#Q : ℝ))) :
    (affinePlaneIncidences (A ×ˢ B ×ˢ C) Q : ℝ) ≤
      C_rud * ((#Q : ℝ) * Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) +
        (max (#A) (max (#B) (#C)) : ℝ) * (#Q : ℝ)) := by
  have hcard : (#(A ×ˢ B ×ˢ C) : ℝ) = (#A : ℝ) * (#B : ℝ) * (#C : ℝ) := by
    rw [Finset.card_product, Finset.card_product]; push_cast; ring
  have hcoll : (affineMaxCollinear (A ×ˢ B ×ˢ C) : ℝ) ≤ (max (#A) (max (#B) (#C)) : ℝ) := by
    exact_mod_cast affineMaxCollinear_product_le A B C
  rw [hcard] at hinc
  exact hinc.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hcoll (Nat.cast_nonneg _)) _) hCpos.le)

/-- Uniform affine 3D Rudnev bound over characteristic-zero fields in `Type u` when `#P ≤ #Q`. -/
theorem exists_const_affinePlaneIncidences_le_charZero :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [CharZero F] (P Q : Finset (F × F × F)),
        #P ≤ #Q →
          (affinePlaneIncidences P Q : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (affineMaxCollinear P : ℝ) * (#Q : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := rudnev_point_plane_incidence.{u}
  exact ⟨C, hCpos, fun F _ _ _ _ hPQ ↦
    affinePlaneIncidences_le_of_pointPlaneBound
      (pointPlaneBound_of_charZero_bound hCpos (hC F)) hPQ⟩

/-- Uniform affine 3D Rudnev bound over `CharP F p` (`p ≠ 0`) when `#P ≤ #Q` and `#P ≤ p ^ 2`. -/
theorem exists_const_affinePlaneIncidences_le_charP :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (P Q : Finset (F × F × F)), #P ≤ #Q → #P ≤ p ^ 2 →
          (affinePlaneIncidences P Q : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (affineMaxCollinear P : ℝ) * (#Q : ℝ)) := by
  obtain ⟨C, hU⟩ := rudnevPointPlaneMegatheorem.{u}
  exact ⟨C, hU.pos, fun F _ p _ hp _ _ hPQ hP ↦
    affinePlaneIncidences_le_of_rudnevPointPlaneBound
      (hU.rudnevPointPlaneBound F p hp) hPQ hP⟩

/-- Uniform affine 3D Rudnev bound over `ZMod p` when `#P ≤ #Q` and `#P ≤ p ^ 2`. -/
theorem exists_const_affinePlaneIncidences_le_zmod :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P Q : Finset (ZMod p × ZMod p × ZMod p)),
        #P ≤ #Q → #P ≤ p ^ 2 →
          (affinePlaneIncidences P Q : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (affineMaxCollinear P : ℝ) * (#Q : ℝ)) := by
  obtain ⟨C, hU⟩ := rudnevPointPlaneMegatheorem.{0}
  exact ⟨C, hU.pos, fun p _ _ _ hPQ hP ↦
    affinePlaneIncidences_le_of_rudnevPointPlaneBound
      (hU.rudnevPointPlaneBound_zmod p) hPQ hP⟩

/-- Uniform affine 3D Cartesian-box Rudnev bound over characteristic-zero fields in `Type u`. -/
theorem exists_const_affinePlaneIncidences_le_product_charZero :
    ∃ C_rud : ℝ, 0 < C_rud ∧
      ∀ (F : Type u) [Field F] [CharZero F] (A B C : Finset F) (Q : Finset (F × F × F)),
        #A * #B * #C ≤ #Q →
          (affinePlaneIncidences (A ×ˢ B ×ˢ C) Q : ℝ) ≤
            C_rud * ((#Q : ℝ) * Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) +
              (max (#A) (max (#B) (#C)) : ℝ) * (#Q : ℝ)) := by
  obtain ⟨C_rud, hCpos, hC⟩ := exists_const_affinePlaneIncidences_le_charZero.{u}
  refine ⟨C_rud, hCpos, fun F _ _ A B C Q hQ ↦ ?_⟩
  have hcard : #(A ×ˢ B ×ˢ C) = #A * #B * #C := by simp [Nat.mul_assoc]
  exact affinePlaneIncidences_product_le_of_bound hCpos (hC F (A ×ˢ B ×ˢ C) Q (hcard ▸ hQ))

/-- Uniform affine 3D Cartesian-box Rudnev bound over prime fields `ZMod p`. -/
theorem exists_const_affinePlaneIncidences_le_product_zmod :
    ∃ C_rud : ℝ, 0 < C_rud ∧
      ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p))
        (Q : Finset (ZMod p × ZMod p × ZMod p)),
        #A * #B * #C ≤ #Q → #A * #B * #C ≤ p ^ 2 →
          (affinePlaneIncidences (A ×ˢ B ×ˢ C) Q : ℝ) ≤
            C_rud * ((#Q : ℝ) * Real.sqrt ((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) +
              (max (#A) (max (#B) (#C)) : ℝ) * (#Q : ℝ)) := by
  obtain ⟨C_rud, hCpos, hC⟩ := exists_const_affinePlaneIncidences_le_zmod
  refine ⟨C_rud, hCpos, fun p _ A B C Q hQ hp ↦ ?_⟩
  have hcard : #(A ×ˢ B ×ˢ C) = #A * #B * #C := by simp [Nat.mul_assoc]
  exact affinePlaneIncidences_product_le_of_bound hCpos
    (hC p (A ×ˢ B ×ˢ C) Q (hcard ▸ hQ) (hcard ▸ hp))

end AffineRudnevCorollaries

end Projectivization
