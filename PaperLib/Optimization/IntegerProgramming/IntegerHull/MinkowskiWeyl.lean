module

public import PaperLib.Optimization.IntegerProgramming.IntegerHull.ConeDuality

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Rational Affine Minkowski–Weyl Decomposition and Extreme-Point Attainment

This module establishes the rational affine Minkowski–Weyl decomposition for rational polyhedra in
`n → ℝ`, together with bounded polytope specializations and rational extreme-point LP attainment:

- Forward and converse rational affine Minkowski–Weyl decomposition
  (`exists_finset_conv_add_cone_of_isRationalPolyhedron`,
  `isRationalPolyhedron_convexHull_add_cone`, `recessionCone_convexHull_add_cone`,
  `isRationalPolyhedron_nonempty_iff_exists_conv_add_cone`).
- Bounded rational polytopes (`exists_finset_convexHull_of_isRationalPolyhedron_of_isBounded`),
  finiteness and rationality of extreme points (`extremePoints_finite_of_isRationalPolyhedron`,
  `extremePoints_subset_ratPoints_of_isRationalPolyhedron`), Krein–Milman recovery
  (`convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded`), and linear objective
  attainment at rational extreme points
  (`exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron`).

## Main declarations

- `exists_finset_conv_add_cone_of_isRationalPolyhedron`,
  `isRationalPolyhedron_convexHull_add_cone`, `recessionCone_convexHull_add_cone`,
  `isRationalPolyhedron_nonempty_iff_exists_conv_add_cone`: rational affine Minkowski–Weyl
  decomposition and recession cone identification.
- `exists_finset_convexHull_of_isRationalPolyhedron_of_isBounded`,
  `extremePoints_finite_of_isRationalPolyhedron`,
  `extremePoints_subset_ratPoints_of_isRationalPolyhedron`,
  `convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded`,
  `exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron`: bounded rational polytopes, extreme
  points, and linear objective attainment.
-/

public section

open scoped Matrix Pointwise

/-! ### Rational affine Minkowski–Weyl decomposition -/

section MinkowskiWeyl

private def sumUnitLinearEquiv (K : Type*) [Semiring K] (n : Type*) :
    ((n ⊕ Unit) → K) ≃ₗ[K] (n → K) × K where
  toFun z := (fun j ↦ z (Sum.inl j), z (Sum.inr ()))
  invFun p := Sum.elim p.1 (fun _ ↦ p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    ext k
    rcases k with j | ⟨⟩ <;> rfl
  right_inv _ := rfl

@[simp]
private lemma sumUnitLinearEquiv_apply {K n : Type*} [Semiring K] (z : (n ⊕ Unit) → K) :
    sumUnitLinearEquiv K n z = (fun j ↦ z (Sum.inl j), z (Sum.inr ())) :=
  rfl

@[simp]
private lemma sumUnitLinearEquiv_symm_apply {K n : Type*} [Semiring K] (p : (n → K) × K) :
    (sumUnitLinearEquiv K n).symm p = Sum.elim p.1 (fun _ ↦ p.2) :=
  rfl

private lemma mem_hull_image_linearEquiv_iff {K M N : Type*}
    [Semiring K] [PartialOrder K] [IsOrderedRing K]
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    (e : M ≃ₗ[K] N) (S : Set M) (y : N) :
    y ∈ PointedCone.hull K (e '' S) ↔ e.symm y ∈ PointedCone.hull K S := by
  constructor
  · intro hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, hx, rfl⟩
      simpa using PointedCone.subset_hull hx
    · simp
    · intro y₁ y₂ _ _ ih₁ ih₂
      rw [map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    · intro t y₀ _ ih
      rw [← Nonneg.coe_smul, map_smul]
      exact PointedCone.smul_mem _ t.val_nonneg ih
  · intro hx
    have hy : e (e.symm y) ∈ PointedCone.hull K (e '' S) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro x hxS
        exact PointedCone.subset_hull ⟨x, hxS, rfl⟩
      · simp
      · intro x₁ x₂ _ _ ih₁ ih₂
        rw [map_add]
        exact Submodule.add_mem _ ih₁ ih₂
      · intro t x₀ _ ih
        rw [← Nonneg.coe_smul, map_smul]
        exact PointedCone.smul_mem _ t.val_nonneg ih
    simpa using hy

/-- **Forward rational affine Minkowski–Weyl decomposition.** Every nonempty rational polyhedron
`P` in `n → ℝ` decomposes as `convexHull ℝ V + PointedCone.hull ℝ R` for a nonempty finite set
`V` of rational points and a finite set `R` of integer recession rays generating
`Set.recessionCone ℝ P`. -/
theorem exists_finset_conv_add_cone_of_isRationalPolyhedron {n : Type*} [Finite n]
    {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hne : P.Nonempty) :
    ∃ V R : Finset (n → ℝ),
      V.Nonempty ∧
      (V : Set (n → ℝ)) ⊆ ratPoints n ∧
      (R : Set (n → ℝ)) ⊆ intPoints n ∧
      P = convexHull ℝ (V : Set (n → ℝ)) + (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) ∧
      (Set.recessionCone ℝ P : Set (n → ℝ)) =
        (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨k, A, b, rfl⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp hP
  let B : Matrix (Fin k ⊕ Unit) (n ⊕ Unit) ℚ :=
    Matrix.of fun i j ↦
      match i, j with
      | Sum.inl i, Sum.inl j => A i j
      | Sum.inl i, Sum.inr () => -b i
      | Sum.inr (), Sum.inl _ => 0
      | Sum.inr (), Sum.inr () => -1
  obtain ⟨G_int, _, hG_real⟩ := exists_finset_int_pointedCone_hull_eq B
  let e := sumUnitLinearEquiv ℝ n
  let castInt : ((n ⊕ Unit) → ℤ) → ((n ⊕ Unit) → ℝ) := fun g j ↦ (g j : ℝ)
  let s : Finset ((n → ℝ) × ℝ) := G_int.image (fun g ↦ e (castInt g))
  have hs_coe : (s : Set ((n → ℝ) × ℝ)) = e '' (castInt '' (G_int : Set ((n ⊕ Unit) → ℤ))) := by
    simp [s, Set.image_image]
  have hmem_s (x : n → ℝ) (t : ℝ) :
      (x, t) ∈ PointedCone.hull ℝ (s : Set ((n → ℝ) × ℝ)) ↔
        A.map (Rat.cast : ℚ → ℝ) *ᵥ x ≤ t • (fun i ↦ (b i : ℝ)) ∧ 0 ≤ t := by
    rw [hs_coe, mem_hull_image_linearEquiv_iff]
    have hmem : e.symm (x, t) ∈ PointedCone.hull ℝ (castInt '' (G_int : Set ((n ⊕ Unit) → ℤ))) ↔
        B.map (Rat.cast : ℚ → ℝ) *ᵥ e.symm (x, t) ≤ 0 := by
      simpa using (congrArg (e.symm (x, t) ∈ ·) hG_real).symm
    rw [hmem]
    simp only [Pi.le_def, Pi.zero_apply, Sum.forall, Unique.forall_iff]
    constructor
    · rintro ⟨hinl, hinr⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := hinl i
        simp only [B, e, sumUnitLinearEquiv_symm_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_unique, Matrix.map_apply, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, Rat.cast_neg, neg_mul] at hi
        change (A.map (Rat.cast : ℚ → ℝ) *ᵥ x) i ≤ t * (b i : ℝ)
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        linarith
      · simp only [B, e, sumUnitLinearEquiv_symm_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_unique, Matrix.map_apply, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add,
          Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at hinr
        linarith
    · rintro ⟨hAx, ht⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi : (A.map (Rat.cast : ℚ → ℝ) *ᵥ x) i ≤ t * (b i : ℝ) := hAx i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
        simp only [B, e, sumUnitLinearEquiv_symm_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_unique, Matrix.map_apply, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, Rat.cast_neg, neg_mul]
        linarith
      · simp only [B, e, sumUnitLinearEquiv_symm_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_unique, Matrix.map_apply, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add,
          Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
        linarith
  have hs_nonneg : ∀ p ∈ s, 0 ≤ p.2 := fun p hp ↦
    ((hmem_s p.1 p.2).mp (PointedCone.subset_hull hp)).2
  let V : Finset (n → ℝ) := s.positiveSliceGenerators
  let R : Finset (n → ℝ) := s.zeroSliceGenerators
  have hP_eq : (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) =
      convexHull ℝ (V : Set (n → ℝ)) + (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) := by
    rw [← Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hs_nonneg]
    ext x
    rw [Matrix.mem_halfspacePolyhedron_iff, Set.mem_ofPred_eq, hmem_s, one_smul]
    exact ⟨fun h ↦ ⟨h, zero_le_one⟩, fun h ↦ h.1⟩
  have hrec_eq :
      (Set.recessionCone ℝ
        ((A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) : Set (n → ℝ)) =
        (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) := by
    rw [Matrix.recessionCone_halfspacePolyhedron hne]
    have hzero := congrArg (fun C : PointedCone ℝ (n → ℝ) ↦ (C : Set (n → ℝ)))
      (Finset.comap_inl_hull_eq_hull_zeroSliceGenerators s hs_nonneg)
    rw [← hzero]
    ext d
    change d ∈ (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron 0 ↔
      (d, (0 : ℝ)) ∈ PointedCone.hull ℝ (s : Set ((n → ℝ) × ℝ))
    rw [Matrix.mem_halfspacePolyhedron_iff, hmem_s, zero_smul]
    exact ⟨fun h ↦ ⟨h, le_rfl⟩, fun h ↦ h.1⟩
  have hVne : V.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hV0
    obtain ⟨x₀, hx₀⟩ := hne
    rw [hP_eq, hV0] at hx₀
    simp at hx₀
  have hV_rat : (V : Set (n → ℝ)) ⊆ ratPoints n := by
    intro v hv
    obtain ⟨p, hp, _, rfl⟩ := Finset.mem_positiveSliceGenerators.mp hv
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
    rw [mem_ratPoints_iff]
    intro j
    exact ⟨(g (Sum.inr ()) : ℚ)⁻¹ * (g (Sum.inl j) : ℚ), by simp [e, castInt]⟩
  have hR_int : (R : Set (n → ℝ)) ⊆ intPoints n := by
    intro r hr
    obtain ⟨p, hp, _, rfl⟩ := Finset.mem_zeroSliceGenerators.mp hr
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
    exact intCast_mem_intPoints fun j ↦ g (Sum.inl j)
  exact ⟨V, R, hVne, hV_rat, hR_int, hP_eq, hrec_eq⟩

private lemma exists_rat_matrix_convexHull_add_cone {n : Type*} [Fintype n]
    {V R : Finset (n → ℝ)} (hV : (V : Set (n → ℝ)) ⊆ ratPoints n)
    (hR : (R : Set (n → ℝ)) ⊆ ratPoints n) :
    ∃ (k : ℕ) (A : Matrix (Fin k) n ℚ) (b : Fin k → ℚ),
      convexHull ℝ (V : Set (n → ℝ)) + (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) =
        (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∧
      (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) =
        (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron 0 := by
  classical
  choose qV hqV using fun (v : V) j ↦ mem_ratPoints_iff.mp (hV v.property) j
  choose qR hqR using fun (r : R) j ↦ mem_ratPoints_iff.mp (hR r.property) j
  let G_hat : Finset ((n ⊕ Unit) → ℚ) :=
    V.attach.image (fun v ↦ Sum.elim (qV v) (fun _ ↦ 1)) ∪
      R.attach.image (fun r ↦ Sum.elim (qR r) (fun _ ↦ 0))
  obtain ⟨k, H, _, hH_real⟩ := exists_rat_matrix_pointedCone_hull_eq G_hat
  let A : Matrix (Fin k) n ℚ := Matrix.of fun i j ↦ H i (Sum.inl j)
  let b : Fin k → ℚ := fun i ↦ -H i (Sum.inr ())
  let e := sumUnitLinearEquiv ℝ n
  let s : Finset ((n → ℝ) × ℝ) :=
    V.image (fun v ↦ (v, (1 : ℝ))) ∪ R.image (fun r ↦ (r, (0 : ℝ)))
  have hs_coe : (s : Set ((n → ℝ) × ℝ)) =
      e '' ((fun g : (n ⊕ Unit) → ℚ ↦ fun j ↦ (g j : ℝ)) '' (G_hat : Set ((n ⊕ Unit) → ℚ))) := by
    ext p
    simp only [s, G_hat, e, Finset.coe_union, Finset.coe_image, Finset.coe_attach,
      Set.image_union, Set.image_image, Set.mem_union, Set.mem_image, Set.mem_univ, true_and,
      Subtype.exists, sumUnitLinearEquiv_apply, Sum.elim_inl, Sum.elim_inr, Rat.cast_one,
      Rat.cast_zero]
    have hV_eq (v : n → ℝ) (hv : v ∈ V) : (fun j ↦ (qV ⟨v, hv⟩ j : ℝ)) = v := funext (hqV ⟨v, hv⟩)
    have hR_eq (r : n → ℝ) (hr : r ∈ R) : (fun j ↦ (qR ⟨r, hr⟩ j : ℝ)) = r := funext (hqR ⟨r, hr⟩)
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact Or.inl ⟨v, hv, by rw [hV_eq v hv]⟩
      · exact Or.inr ⟨r, hr, by rw [hR_eq r hr]⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact Or.inl ⟨v, hv, by rw [hV_eq v hv]⟩
      · exact Or.inr ⟨r, hr, by rw [hR_eq r hr]⟩
  have hmem_s (x : n → ℝ) (t : ℝ) :
      (x, t) ∈ PointedCone.hull ℝ (s : Set ((n → ℝ) × ℝ)) ↔
        A.map (Rat.cast : ℚ → ℝ) *ᵥ x ≤ t • (fun i ↦ (b i : ℝ)) := by
    rw [hs_coe, mem_hull_image_linearEquiv_iff]
    have hmem : e.symm (x, t) ∈
        PointedCone.hull ℝ
          ((fun g : (n ⊕ Unit) → ℚ ↦ fun j ↦ (g j : ℝ)) '' (G_hat : Set ((n ⊕ Unit) → ℚ))) ↔
        H.map (Rat.cast : ℚ → ℝ) *ᵥ e.symm (x, t) ≤ 0 := by
      simpa using congrArg (e.symm (x, t) ∈ ·) hH_real
    rw [hmem]
    simp only [Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    refine forall_congr' fun i ↦ ?_
    simp only [A, b, e, sumUnitLinearEquiv_symm_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_unique, Matrix.map_apply, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Rat.cast_neg]
    constructor <;> intro hi <;> linarith
  have hs_nonneg : ∀ p ∈ s, 0 ≤ p.2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpV | hpR
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpV
      exact zero_le_one
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpR
      exact le_rfl
  have hs_pos : s.positiveSliceGenerators = V := by
    ext x
    rw [Finset.mem_positiveSliceGenerators]
    simp only [s, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨p, (⟨v, hv, rfl⟩ | ⟨r, _, rfl⟩), hpos, rfl⟩
      · simpa using hv
      · exact False.elim (lt_irrefl (0 : ℝ) hpos)
    · intro hx
      exact ⟨(x, 1), Or.inl ⟨x, hx, rfl⟩, zero_lt_one, by simp⟩
  have hs_zero : s.zeroSliceGenerators = R := by
    ext x
    rw [Finset.mem_zeroSliceGenerators]
    simp only [s, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨p, (⟨v, _, rfl⟩ | ⟨r, hr, rfl⟩), hz0, rfl⟩
      · exact False.elim (one_ne_zero hz0)
      · exact hr
    · intro hx
      exact ⟨(x, 0), Or.inr ⟨x, hx, rfl⟩, rfl, rfl⟩
  refine ⟨k, A, b, ?_, ?_⟩
  · rw [← hs_pos, ← hs_zero, ← Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hs_nonneg]
    ext x
    rw [Set.mem_ofPred_eq, hmem_s, one_smul, Matrix.mem_halfspacePolyhedron_iff]
  · have hzero := congrArg (fun C : PointedCone ℝ (n → ℝ) ↦ (C : Set (n → ℝ)))
      (Finset.comap_inl_hull_eq_hull_zeroSliceGenerators s hs_nonneg)
    rw [← hs_zero, ← hzero]
    ext d
    change (d, (0 : ℝ)) ∈ PointedCone.hull ℝ (s : Set ((n → ℝ) × ℝ)) ↔
      d ∈ (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron 0
    rw [hmem_s, zero_smul, Matrix.mem_halfspacePolyhedron_iff]

/-- **Converse rational affine Minkowski–Weyl theorem.** For any finite set `V` of rational
points and any finite set `R` of rational rays in `n → ℝ`, the Minkowski sum
`convexHull ℝ V + PointedCone.hull ℝ R` is a rational polyhedron. -/
theorem isRationalPolyhedron_convexHull_add_cone {n : Type*} [Finite n]
    {V R : Finset (n → ℝ)} (hV : (V : Set (n → ℝ)) ⊆ ratPoints n)
    (hR : (R : Set (n → ℝ)) ⊆ ratPoints n) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      (convexHull ℝ (V : Set (n → ℝ)) + (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ))) := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨k, A, b, hP_eq, _⟩ := exists_rat_matrix_convexHull_add_cone hV hR
  rw [hP_eq]
  exact isRationalPolyhedron_rat_halfspacePolyhedron A b

/-- For any nonempty finite set `V` of rational points and finite set `R` of rational rays in
`n → ℝ`, the recession cone of `convexHull ℝ V + PointedCone.hull ℝ R` is `PointedCone.hull ℝ R`. -/
theorem recessionCone_convexHull_add_cone {n : Type*} [Finite n]
    {V R : Finset (n → ℝ)} (hVne : V.Nonempty) (hV : (V : Set (n → ℝ)) ⊆ ratPoints n)
    (hR : (R : Set (n → ℝ)) ⊆ ratPoints n) :
    (Set.recessionCone ℝ
      (convexHull ℝ (V : Set (n → ℝ)) +
        (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ))) : Set (n → ℝ)) =
      (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨v₀, hv₀⟩ := hVne
  obtain ⟨k, A, b, hP_eq, hR_eq⟩ := exists_rat_matrix_convexHull_add_cone hV hR
  have hne : ((A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))).Nonempty := by
    rw [← hP_eq]
    exact ⟨v₀, Set.mem_add.mpr ⟨v₀, subset_convexHull ℝ _ hv₀, 0, Submodule.zero_mem _,
      add_zero v₀⟩⟩
  rw [hP_eq, Matrix.recessionCone_halfspacePolyhedron hne, ← hR_eq]

/-- **Rational affine Minkowski–Weyl characterization.** A nonempty subset `P` of `n → ℝ` is a
rational polyhedron if and only if `P = convexHull ℝ V + PointedCone.hull ℝ R` for some nonempty
finite set `V` of rational points and some finite set `R` of integer rays. -/
theorem isRationalPolyhedron_nonempty_iff_exists_conv_add_cone {n : Type*} [Finite n]
    {P : Set (n → ℝ)} (hne : P.Nonempty) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P ↔
      ∃ V R : Finset (n → ℝ),
        V.Nonempty ∧
        (V : Set (n → ℝ)) ⊆ ratPoints n ∧
        (R : Set (n → ℝ)) ⊆ intPoints n ∧
        P = convexHull ℝ (V : Set (n → ℝ)) +
          (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) := by
  constructor
  · intro hP
    obtain ⟨V, R, hVne, hV, hR, hP_eq, _⟩ :=
      exists_finset_conv_add_cone_of_isRationalPolyhedron hP hne
    exact ⟨V, R, hVne, hV, hR, hP_eq⟩
  · rintro ⟨V, R, _, hV, hR, rfl⟩
    exact isRationalPolyhedron_convexHull_add_cone hV (hR.trans (intPoints_subset_ratPoints n))

private lemma recessionCone_eq_bot_of_isBounded {n : Type*} [Finite n] {P : Set (n → ℝ)}
    (hbdd : Bornology.IsBounded P) (hne : P.Nonempty) :
    Set.recessionCone ℝ P = ⊥ := by
  let _ := Fintype.ofFinite n
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall x₀
  ext d
  simp only [Set.mem_recessionCone, Submodule.mem_bot]
  refine ⟨fun hd ↦ ?_, fun hd x hx t _ ↦ by simpa [hd] using hx⟩
  ext j
  by_contra hdj
  have hpos : 0 < |d j| := abs_pos.mpr hdj
  let t : ℝ := (max C 0 + 1) / |d j|
  have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
  have hmem : x₀ + t • d ∈ Metric.closedBall x₀ C := hC (hd x₀ hx₀ t ht)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hmem
  have hcoord : ‖(t • d) j‖ ≤ ‖t • d‖ := norm_le_pi_norm (t • d) j
  have heval : ‖(t • d) j‖ = max C 0 + 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hpos.ne'
  have hle : max C 0 + 1 ≤ C := (heval ▸ hcoord).trans hmem
  linarith [le_max_left C 0]

/-- Every nonempty bounded rational polyhedron in `n → ℝ` is the convex hull of a nonempty finite
set of rational points. -/
theorem exists_finset_convexHull_of_isRationalPolyhedron_of_isBounded {n : Type*} [Finite n]
    {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hbdd : Bornology.IsBounded P) (hne : P.Nonempty) :
    ∃ V : Finset (n → ℝ),
      V.Nonempty ∧ (V : Set (n → ℝ)) ⊆ ratPoints n ∧ P = convexHull ℝ (V : Set (n → ℝ)) := by
  obtain ⟨V, R, hVne, hV, _, hP_eq, hrec⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron hP hne
  have hbot : (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) = {0} := by
    rw [← hrec, recessionCone_eq_bot_of_isBounded hbdd hne]
    rfl
  refine ⟨V, hVne, hV, ?_⟩
  rw [hP_eq, hbot]
  simp

private lemma extremePoints_subset_finset_of_eq_conv_add_cone {n : Type*}
    {P : Set (n → ℝ)} {V : Finset (n → ℝ)} {C : PointedCone ℝ (n → ℝ)}
    (hP : P = convexHull ℝ (V : Set (n → ℝ)) + (C : Set (n → ℝ))) :
    Set.extremePoints ℝ P ⊆ (V : Set (n → ℝ)) := by
  intro x hx
  have hxP : x ∈ P := hx.1
  rw [hP] at hxP
  rcases hxP with ⟨v, hv, r, hr, rfl⟩
  have hvP : v ∈ P := by
    rw [hP]
    exact ⟨v, hv, 0, C.zero_mem, add_zero v⟩
  have hv2P : v + (2 : ℝ) • r ∈ P := by
    rw [hP]
    exact ⟨v, hv, (2 : ℝ) • r, PointedCone.smul_mem C (by norm_num) hr, rfl⟩
  have hseg : v + r ∈ openSegment ℝ v (v + (2 : ℝ) • r) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hv_eq : v = v + r := hx.2 hvP hv2P hseg
  have hconv_sub : convexHull ℝ (V : Set (n → ℝ)) ⊆ P := by
    intro u hu
    rw [hP]
    exact ⟨u, hu, 0, C.zero_mem, add_zero u⟩
  have hx_conv : v + r ∈ convexHull ℝ (V : Set (n → ℝ)) := hv_eq ▸ hv
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hconv_sub ⟨hx_conv, hx⟩)

/-- Every rational polyhedron in `n → ℝ` has finitely many extreme points. -/
theorem extremePoints_finite_of_isRationalPolyhedron {n : Type*} [Finite n]
    {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P) :
    (Set.extremePoints ℝ P).Finite := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨V, R, _, _, _, hP_eq, _⟩ := exists_finset_conv_add_cone_of_isRationalPolyhedron hP hne
    exact V.finite_toSet.subset (extremePoints_subset_finset_of_eq_conv_add_cone hP_eq)

/-- Every extreme point of a rational polyhedron in `n → ℝ` has rational coordinates. -/
theorem extremePoints_subset_ratPoints_of_isRationalPolyhedron {n : Type*} [Finite n]
    {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P) :
    Set.extremePoints ℝ P ⊆ ratPoints n := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨V, R, _, hV, _, hP_eq, _⟩ := exists_finset_conv_add_cone_of_isRationalPolyhedron hP hne
    exact (extremePoints_subset_finset_of_eq_conv_add_cone hP_eq).trans hV

/-- Every nonempty bounded rational polyhedron in `n → ℝ` equals the convex hull of its extreme
points, and its extreme point set is nonempty. -/
theorem convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded {n : Type*} [Finite n]
    {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hbdd : Bornology.IsBounded P) (hne : P.Nonempty) :
    (Set.extremePoints ℝ P).Nonempty ∧ convexHull ℝ (Set.extremePoints ℝ P) = P := by
  let _ := Fintype.ofFinite n
  have hcomp : IsCompact P :=
    Metric.isCompact_of_isClosed_isBounded hP.isRationalNormalPolyhedron.isClosed hbdd
  refine ⟨hcomp.extremePoints_nonempty hne, ?_⟩
  have hclosed : IsClosed (convexHull ℝ (Set.extremePoints ℝ P)) :=
    ((extremePoints_finite_of_isRationalPolyhedron hP).isCompact_convexHull ℝ).isClosed
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints hcomp hP.isRationalNormalPolyhedron.convex

/-- **Rational extreme-point attainment on bounded rational polytopes.** For any nonempty bounded
rational polyhedron `P` in `n → ℝ` and any objective vector `w : n → ℝ`, the linear functional
`y ↦ w ⬝ᵥ y` attains its maximum over `P` at an extreme point of `P` with rational coordinates. -/
theorem exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron {n : Type*} [Fintype n]
    {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hbdd : Bornology.IsBounded P) (hne : P.Nonempty) (w : n → ℝ) :
    ∃ x ∈ Set.extremePoints ℝ P, x ∈ ratPoints n ∧ IsMaxOn (fun y ↦ w ⬝ᵥ y) P x := by
  classical
  have hfin := extremePoints_finite_of_isRationalPolyhedron hP
  obtain ⟨hext_ne, hconv⟩ :=
    convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded hP hbdd hne
  obtain ⟨x, hx_mem, hxmax⟩ :=
    hfin.toFinset.exists_max_image (fun y ↦ w ⬝ᵥ y) (hfin.toFinset_nonempty.mpr hext_ne)
  have hx_ext : x ∈ Set.extremePoints ℝ P := hfin.mem_toFinset.mp hx_mem
  refine ⟨x, hx_ext, extremePoints_subset_ratPoints_of_isRationalPolyhedron hP hx_ext, ?_⟩
  have hhalf_conv : Convex ℝ {y : n → ℝ | w ⬝ᵥ y ≤ w ⬝ᵥ x} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hy₁ hy₂ ⊢
    calc
      a * (w ⬝ᵥ y₁) + b * (w ⬝ᵥ y₂) ≤ a * (w ⬝ᵥ x) + b * (w ⬝ᵥ x) :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
      _ = (a + b) * (w ⬝ᵥ x) := (add_mul a b _).symm
      _ = w ⬝ᵥ x := by rw [hab, one_mul]
  have hsub : P ⊆ {y : n → ℝ | w ⬝ᵥ y ≤ w ⬝ᵥ x} := by
    rw [← hconv]
    exact convexHull_min (fun z hz ↦ hxmax z (hfin.mem_toFinset.mpr hz)) hhalf_conv
  exact fun y hy ↦ hsub hy

end MinkowskiWeyl
