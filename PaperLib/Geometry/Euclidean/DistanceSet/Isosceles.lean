/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.DistanceSet.Basic

/-!
# Isosceles Triples and Isosceles Point Sets in Pseudometric Spaces

Foundational predicates, symmetry properties, similarity invariance, small-set characterizations,
two-distance criteria, and planar witnesses for isosceles triples (`Set.IsIsoscelesTriple`) and
isosceles point sets (`Set.IsIsoscelesSet`) in pseudometric spaces, proved under standard Lean
axioms.

## Main definitions

* `Set.IsIsoscelesTriple`: three points `u, v, w` in a pseudometric space form an isosceles triple
  if at least two of the three pairwise distances `dist u v`, `dist v w`, `dist w u` coincide.
* `Set.IsIsoscelesSet`: a subset `S` of a pseudometric space is an isosceles point set if every
  triple of pairwise distinct points in `S` satisfies `Set.IsIsoscelesTriple`.

## Main results

* `Set.IsIsoscelesTriple.rotate`, `Set.IsIsoscelesTriple.swap_left`,
  `Set.IsIsoscelesTriple.swap_right`: permutation invariance of isosceles triples.
* `Set.IsIsoscelesSet.subset`, `Set.IsIsoscelesSet.of_areSimilar`,
  `Set.IsIsoscelesSet.of_areCongruent`: heredity under subsets and invariance under similarities
  and congruences.
* `Set.isIsoscelesSet_empty`, `Set.isIsoscelesSet_singleton`, `Set.isIsoscelesSet_pair`,
  `Set.isIsoscelesSet_triple_iff`: small-set characterizations.
* `Set.IsIsoscelesSet.of_sqDistances_ncard_le_two`,
  `Set.IsIsoscelesSet.of_distances_ncard_le_two`, `Set.IsIsoscelesSet.of_isDistanceSet_two`:
  every finite set with at most two distinct pairwise distances is an isosceles point set.
* `Set.isIsoscelesSet_rightIsoscelesWitness`,
  `Set.not_isIsoscelesSet_collinearOneThreeWitness`: positive and negative planar witnesses in
  `EuclideanSpace ℝ (Fin 2)`.

## References

* L. M. Kelly, *Isosceles $n$-points*, Amer. Math. Monthly **54** (1947), 227–229.
* Zoltán Kovács, *A note on Erd\H{o}s's mysterious remark*, arXiv:2412.05190 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace Set

section PseudoMetric

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Three points `u, v, w` in a pseudometric space form an isosceles triple if at least two of the
three pairwise distances `dist u v`, `dist v w`, `dist w u` are equal. -/
@[expose]
def IsIsoscelesTriple (u v w : E) : Prop :=
  dist u v = dist v w ∨ dist v w = dist w u ∨ dist w u = dist u v

/-- Definitional unfolding of `Set.IsIsoscelesTriple`. -/
theorem isIsoscelesTriple_def (u v w : E) :
    IsIsoscelesTriple u v w ↔
      dist u v = dist v w ∨ dist v w = dist w u ∨ dist w u = dist u v :=
  Iff.rfl

/-- Disjunctive distance characterization of `Set.IsIsoscelesTriple`. -/
@[simp, grind =]
theorem isIsoscelesTriple_iff (u v w : E) :
    IsIsoscelesTriple u v w ↔
      dist u v = dist v w ∨ dist v w = dist w u ∨ dist w u = dist u v :=
  Iff.rfl

private lemma dist_sq_eq_dist_sq_iff {a b c d : E} :
    dist a b ^ 2 = dist c d ^ 2 ↔ dist a b = dist c d := by
  constructor
  · intro h
    nlinarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := c) (y := d)]
  · intro h
    rw [h]

/-- Squared-distance characterization of `Set.IsIsoscelesTriple`. -/
theorem isIsoscelesTriple_iff_sq (u v w : E) :
    IsIsoscelesTriple u v w ↔
      dist u v ^ 2 = dist v w ^ 2 ∨ dist v w ^ 2 = dist w u ^ 2 ∨ dist w u ^ 2 = dist u v ^ 2 := by
  simp only [isIsoscelesTriple_iff, dist_sq_eq_dist_sq_iff]

/-- `Set.IsIsoscelesTriple` is invariant under cyclic permutation of vertices. -/
theorem IsIsoscelesTriple.rotate {u v w : E} (h : IsIsoscelesTriple u v w) :
    IsIsoscelesTriple v w u := by
  rw [isIsoscelesTriple_iff] at h ⊢
  rcases h with h1 | h2 | h3
  · exact Or.inr (Or.inr h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inl h3)

/-- `Set.IsIsoscelesTriple` is invariant under swapping the first two vertices. -/
theorem IsIsoscelesTriple.swap_left {u v w : E} (h : IsIsoscelesTriple u v w) :
    IsIsoscelesTriple v u w := by
  rw [isIsoscelesTriple_iff] at h ⊢
  rw [dist_comm v u, dist_comm u w, dist_comm w v]
  rcases h with h1 | h2 | h3
  · exact Or.inr (Or.inr h1.symm)
  · exact Or.inr (Or.inl h2.symm)
  · exact Or.inl h3.symm

/-- `Set.IsIsoscelesTriple` is invariant under swapping the second and third vertices. -/
theorem IsIsoscelesTriple.swap_right {u v w : E} (h : IsIsoscelesTriple u v w) :
    IsIsoscelesTriple u w v :=
  h.rotate.rotate.swap_left

/-- A subset `S` of a pseudometric space is an isosceles point set if every triple of pairwise
distinct points in `S` forms an isosceles triple. -/
@[expose]
def IsIsoscelesSet (S : Set E) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S →
    u ≠ v → u ≠ w → v ≠ w → IsIsoscelesTriple u v w

/-- Definitional unfolding of `Set.IsIsoscelesSet`. -/
theorem isIsoscelesSet_def (S : Set E) :
    IsIsoscelesSet S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S →
        u ≠ v → u ≠ w → v ≠ w → IsIsoscelesTriple u v w :=
  Iff.rfl

/-- Characterization of `Set.IsIsoscelesSet`. -/
theorem isIsoscelesSet_iff (S : Set E) :
    IsIsoscelesSet S ↔
      ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ∀ ⦃w⦄, w ∈ S →
        u ≠ v → u ≠ w → v ≠ w → IsIsoscelesTriple u v w :=
  Iff.rfl

/-- Every subset of an isosceles point set is an isosceles point set. -/
theorem IsIsoscelesSet.subset {S T : Set E} (hT : IsIsoscelesSet T) (hST : S ⊆ T) :
    IsIsoscelesSet S :=
  fun _ hu _ hv _ hw huv huw hvw ↦ hT (hST hu) (hST hv) (hST hw) huv huw hvw

/-- `Set.IsIsoscelesSet` is invariant under similarity (`Set.AreSimilar`). -/
theorem IsIsoscelesSet.of_areSimilar {S : Set E} {T : Set F}
    (hsim : S.AreSimilar T) (hS : IsIsoscelesSet S) : IsIsoscelesSet T := by
  obtain ⟨e, r, hr, hdist⟩ := hsim
  have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
  have hscale : ∀ x y : T, dist (e.symm x : E) (e.symm y) = (r : ℝ) * dist (x : F) y := by
    intro x y
    have hed := congrArg ENNReal.toReal (hdist (e.symm x) (e.symm y))
    simpa [ENNReal.toReal_mul, edist_dist] using hed
  intro u hu v hv w hw huv huw hvw
  let u' := e.symm ⟨u, hu⟩
  let v' := e.symm ⟨v, hv⟩
  let w' := e.symm ⟨w, hw⟩
  have hu'v' : (u' : E) ≠ v' := fun h ↦
    huv (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
  have hu'w' : (u' : E) ≠ w' := fun h ↦
    huw (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
  have hv'w' : (v' : E) ≠ w' := fun h ↦
    hvw (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
  have htri := hS u'.property v'.property w'.property hu'v' hu'w' hv'w'
  rw [isIsoscelesTriple_iff] at htri ⊢
  rw [hscale ⟨u, hu⟩ ⟨v, hv⟩, hscale ⟨v, hv⟩ ⟨w, hw⟩, hscale ⟨w, hw⟩ ⟨u, hu⟩] at htri
  rcases htri with h | h | h
  · exact Or.inl (mul_left_cancel₀ hr0 h)
  · exact Or.inr (Or.inl (mul_left_cancel₀ hr0 h))
  · exact Or.inr (Or.inr (mul_left_cancel₀ hr0 h))

/-- `Set.IsIsoscelesSet` is invariant under congruence (`Set.AreCongruent`). -/
theorem IsIsoscelesSet.of_areCongruent {S : Set E} {T : Set F}
    (hcong : S.AreCongruent T) (hS : IsIsoscelesSet S) : IsIsoscelesSet T :=
  hS.of_areSimilar hcong.similar

/-- The empty set is an isosceles point set. -/
@[simp]
theorem isIsoscelesSet_empty : (∅ : Set E).IsIsoscelesSet :=
  fun _ hu ↦ hu.elim

/-- Every singleton set is an isosceles point set. -/
@[simp]
theorem isIsoscelesSet_singleton (x : E) : ({x} : Set E).IsIsoscelesSet := by
  intro u hu v hv _ _ huv _ _
  rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv] at huv
  exact absurd rfl huv

/-- Every two-element set is an isosceles point set. -/
@[simp]
theorem isIsoscelesSet_pair (x y : E) : ({x, y} : Set E).IsIsoscelesSet := by
  intro u hu v hv w hw huv huw hvw
  simp only [mem_insert_iff, mem_singleton_iff] at hu hv hw
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    contradiction

/-- A triple `{u, v, w}` of pairwise distinct points is an isosceles point set if and only if
`Set.IsIsoscelesTriple u v w`. -/
theorem isIsoscelesSet_triple_iff {u v w : E} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w} : Set E).IsIsoscelesSet ↔ IsIsoscelesTriple u v w := by
  constructor
  · intro h
    exact h (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))
      (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))) huv huw hvw
  · intro h a ha b hb c hc hab hac hbc
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | exact h
      | exact h.rotate
      | exact h.rotate.rotate
      | exact h.swap_left
      | exact h.swap_right
      | exact h.rotate.swap_left

/-- Any finite set with at most `2` distinct pairwise squared distances is an isosceles point
set. -/
theorem IsIsoscelesSet.of_sqDistances_ncard_le_two {S : Set E}
    (hfin : S.Finite) (hcard : S.sqDistances.ncard ≤ 2) : IsIsoscelesSet S := by
  intro u hu v hv w hw huv huw hvw
  rw [isIsoscelesTriple_iff_sq]
  by_contra hne
  push Not at hne
  obtain ⟨h12, h23, h31⟩ := hne
  have hsub : ({dist u v ^ 2, dist v w ^ 2, dist w u ^ 2} : Set ℝ) ⊆ S.sqDistances := by
    intro r hr
    simp only [mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · exact mem_sqDistances_iff.mpr ⟨u, hu, v, hv, huv, rfl⟩
    · exact mem_sqDistances_iff.mpr ⟨v, hv, w, hw, hvw, rfl⟩
    · exact mem_sqDistances_iff.mpr ⟨w, hw, u, hu, huw.symm, rfl⟩
  have h3 : ({dist u v ^ 2, dist v w ^ 2, dist w u ^ 2} : Set ℝ).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [h12, h31.symm]),
      ncard_insert_of_notMem (by simp [h23]), ncard_singleton]
  have hle := ncard_le_ncard hsub hfin.sqDistances_finite
  omega

/-- Any finite set with at most `2` distinct pairwise distances is an isosceles point set. -/
theorem IsIsoscelesSet.of_distances_ncard_le_two {S : Set E}
    (hfin : S.Finite) (hcard : S.distances.ncard ≤ 2) : IsIsoscelesSet S := by
  rw [ncard_distances_eq_ncard_sqDistances] at hcard
  exact IsIsoscelesSet.of_sqDistances_ncard_le_two hfin hcard

/-- Every finite `2`-distance set (`Set.IsDistanceSet 2`) is an isosceles point set. -/
theorem IsIsoscelesSet.of_isDistanceSet_two {S : Set E} (h : S.IsDistanceSet 2) :
    IsIsoscelesSet S :=
  IsIsoscelesSet.of_sqDistances_ncard_le_two h.finite (le_of_eq h.ncard_sqDistances)

end PseudoMetric

section Witnesses

private lemma fin_two_ne_of_coord {x y : EuclideanSpace ℝ (Fin 2)} (i : Fin 2)
    (h : x i ≠ y i) : x ≠ y :=
  fun hxy ↦ h (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hxy)

private lemma dist_fin_two_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Positive planar witness: the right isosceles triangle `{(0, 0), (1, 0), (0, 1)}` in
`EuclideanSpace ℝ (Fin 2)` is an isosceles point set. -/
theorem isIsoscelesSet_rightIsoscelesWitness :
    ({!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]} :
      Set (EuclideanSpace ℝ (Fin 2))).IsIsoscelesSet := by
  rw [isIsoscelesSet_triple_iff (fin_two_ne_of_coord 0 (by norm_num))
    (fin_two_ne_of_coord 1 (by norm_num)) (fin_two_ne_of_coord 0 (by norm_num)),
    isIsoscelesTriple_iff_sq]
  simp only [dist_fin_two_sq, Matrix.cons_val_zero, Matrix.cons_val_one]
  right; right; norm_num

/-- Negative planar witness: the collinear triple `{(0, 0), (1, 0), (3, 0)}` in
`EuclideanSpace ℝ (Fin 2)` has pairwise distances `1`, `2`, `3` and is not an isosceles point
set. -/
theorem not_isIsoscelesSet_collinearOneThreeWitness :
    ¬ ({!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(3 : ℝ), 0]} :
      Set (EuclideanSpace ℝ (Fin 2))).IsIsoscelesSet := by
  rw [isIsoscelesSet_triple_iff (fin_two_ne_of_coord 0 (by norm_num))
    (fin_two_ne_of_coord 0 (by norm_num)) (fin_two_ne_of_coord 0 (by norm_num)),
    isIsoscelesTriple_iff_sq]
  simp only [dist_fin_two_sq, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Witnesses

end Set
