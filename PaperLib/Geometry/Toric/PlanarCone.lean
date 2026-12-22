module

public import PaperLib.Algebra.AffineMonoid.Gordan
public import PaperLib.AlgebraicGeometry.Toric.OrbitClosure

import TauCeti.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed

/-!
# Planar Two-Ray Cones and Computable Hilbert Bases

Convex-geometric and lattice-monoid theory of planar two-ray rational cones in `ℝ²` (`Fin 2 → ℝ`)
and their saturated lattice monoids in `ℤ²` (`Fin 2 → ℤ`), culminating in a computable `Finset`
enumeration of the Hilbert basis via the finite Gordan box.

## Main declarations

- **Determinant & embedding**: `finTwoDet`, `finTwoDet_smul_eq`, `finTwoDetLeftHom`,
  `finTwoDetRightHom`, `intCastVec`, `intCastVec_injective`, `finTwoDet_intCastVec`.
- **Two-ray cones**: `planarTwoRayCone`, `planarTwoRayCone_comm`, `planarTwoRayCone_le_iff`,
  `mem_planarTwoRayCone_iff_exists`, `mem_planarTwoRayCone_iff_det`,
  `mem_planarTwoRayCone_iff_of_nonneg`, `planarTwoRayCone_eq_hull_singleton_of_det_zero`,
  `planarTwoRayCone_le_quadrantCone2`, `salient_planarTwoRayCone_of_nonneg`,
  `salient_planarTwoRayCone_of_det_ne_zero`, `isLatticeRational_planarTwoRayCone`,
  `isToricCone_planarTwoRayCone_of_nonneg`, `isToricCone_planarTwoRayCone_of_det_ne_zero`,
  `hull_singleton_fst_isFaceOf_planarTwoRayCone`, `hull_singleton_snd_isFaceOf_planarTwoRayCone`,
  `isFaceOf_planarTwoRayCone_iff`, `planarTwoRayCone_inf_eq_ray`,
  `planarTwoRayCone_inf_eq_ray_of_neg`.
- **Lattice monoid**: `planarTwoRayMonoid`, `nsmulSaturated_planarTwoRayMonoid`,
  `mem_planarTwoRayMonoid_iff_det`, `mem_planarTwoRayMonoid_iff_of_nonneg`,
  `planarTwoRayMonoid_eq_nonnegSubmonoid`, `fg_planarTwoRayMonoid_of_det_ne_zero`,
  `isAffineAddMonoid_planarTwoRayMonoid_of_det_ne_zero`,
  `hasPositiveGrading_planarTwoRayMonoid_of_nonneg`,
  `subsingleton_addUnits_planarTwoRayMonoid_of_nonneg`,
  `subsingleton_addUnits_planarTwoRayMonoid_of_det_ne_zero`.
- **Computable Hilbert basis**: `natPairToFinTwoInt`, `isInPlanarTwoRay`, `twoRayConeBox`,
  `closure_twoRayConeBox_eq_planarTwoRayMonoid`, `fg_planarTwoRayMonoid_of_nonneg`,
  `isAffineAddMonoid_planarTwoRayMonoid_of_nonneg`, `twoRayHilbertFinset`,
  `mem_twoRayHilbertFinset_iff_addIrreducible`, `coe_twoRayHilbertFinset_eq_hilbertBasis`,
  `image_val_hilbertBasis_eq_twoRayHilbertFinset`, `card_twoRayHilbertFinset_eq_card_hilbertBasis`,
  `closure_twoRayHilbertFinset_eq_planarTwoRayMonoid`, `twoRayHilbertFinset_minimal`.
- **Witnesses**: quadrant `(1, 0), (0, 1)`, non-unimodular `(2, 5), (3, 2)`, collinear
  `(2, 4), (1, 2)`, zero cone, negative membership, reducible element, sharpness, non-salience.
-/

@[expose] public section

namespace TauCeti.Toric

/-! ### 1. Planar $2 \times 2$ Determinant -/

section PlanarDet
section Ring
variable {R : Type*} [Ring R]

/-- The $2 \times 2$ determinant `u 0 * v 1 - u 1 * v 0` of planar vectors `u, v : Fin 2 → R`. -/
def finTwoDet (u v : Fin 2 → R) : R := u 0 * v 1 - u 1 * v 0

lemma finTwoDet_def : finTwoDet (R := R) = fun u v ↦ u 0 * v 1 - u 1 * v 0 := rfl

@[grind =] lemma finTwoDet_apply (u v : Fin 2 → R) : finTwoDet u v = u 0 * v 1 - u 1 * v 0 := rfl

@[simp] lemma finTwoDet_zero_left (v : Fin 2 → R) : finTwoDet 0 v = 0 := by simp [finTwoDet_apply]

@[simp] lemma finTwoDet_zero_right (u : Fin 2 → R) : finTwoDet u 0 = 0 := by simp [finTwoDet_apply]

@[simp] lemma finTwoDet_vecCons (a b c d : R) : finTwoDet ![a, b] ![c, d] = a * d - b * c := rfl

lemma finTwoDet_add_left (u₁ u₂ v : Fin 2 → R) :
    finTwoDet (u₁ + u₂) v = finTwoDet u₁ v + finTwoDet u₂ v := by
  simp only [finTwoDet_apply, Pi.add_apply, add_mul]; abel

lemma finTwoDet_add_right (u v₁ v₂ : Fin 2 → R) :
    finTwoDet u (v₁ + v₂) = finTwoDet u v₁ + finTwoDet u v₂ := by
  simp only [finTwoDet_apply, Pi.add_apply, mul_add]; abel

@[simp] lemma finTwoDet_neg_left (u v : Fin 2 → R) : finTwoDet (-u) v = -finTwoDet u v := by
  simp only [finTwoDet_apply, Pi.neg_apply, neg_mul]; abel

@[simp] lemma finTwoDet_neg_right (u v : Fin 2 → R) : finTwoDet u (-v) = -finTwoDet u v := by
  simp only [finTwoDet_apply, Pi.neg_apply, mul_neg]; abel

@[simp] lemma finTwoDet_smul_left (c : R) (u v : Fin 2 → R) :
    finTwoDet (c • u) v = c * finTwoDet u v := by
  simp only [finTwoDet_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_assoc]

/-- Fixing `u`, the additive homomorphism `x ↦ finTwoDet u x`. -/
def finTwoDetLeftHom (u : Fin 2 → R) : (Fin 2 → R) →+ R where
  toFun := finTwoDet u
  map_zero' := finTwoDet_zero_right u
  map_add' := finTwoDet_add_right u

lemma finTwoDetLeftHom_def (u : Fin 2 → R) :
    (finTwoDetLeftHom u : (Fin 2 → R) → R) = finTwoDet u := rfl

@[simp, grind =] lemma finTwoDetLeftHom_apply (u x : Fin 2 → R) :
    finTwoDetLeftHom u x = finTwoDet u x := rfl

/-- Fixing `v`, the additive homomorphism `x ↦ finTwoDet x v`. -/
def finTwoDetRightHom (v : Fin 2 → R) : (Fin 2 → R) →+ R where
  toFun x := finTwoDet x v
  map_zero' := finTwoDet_zero_left v
  map_add' x y := finTwoDet_add_left x y v

lemma finTwoDetRightHom_def (v : Fin 2 → R) :
    (finTwoDetRightHom v : (Fin 2 → R) → R) = fun x ↦ finTwoDet x v := rfl

@[simp, grind =] lemma finTwoDetRightHom_apply (v x : Fin 2 → R) :
    finTwoDetRightHom v x = finTwoDet x v := rfl
end Ring

section CommRing
variable {R : Type*} [CommRing R]

@[simp] lemma finTwoDet_self (u : Fin 2 → R) : finTwoDet u u = 0 := by rw [finTwoDet_apply]; ring

lemma finTwoDet_swap (u v : Fin 2 → R) : finTwoDet v u = -finTwoDet u v := by
  rw [finTwoDet_apply, finTwoDet_apply]; ring

@[simp] lemma finTwoDet_smul_right (c : R) (u v : Fin 2 → R) :
    finTwoDet u (c • v) = c * finTwoDet u v := by
  simp only [finTwoDet_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Planar Cramer identity**: `finTwoDet u v • x = finTwoDet x v • u + finTwoDet u x • v`. -/
theorem finTwoDet_smul_eq (u v x : Fin 2 → R) :
    finTwoDet u v • x = finTwoDet x v • u + finTwoDet u x • v := by
  ext i; fin_cases i <;> simp [finTwoDet_apply] <;> ring
end CommRing
end PlanarDet

/-! ### 2. Real Embedding of Integer Lattice Vectors -/

section IntCastVec

/-- The coordinatewise additive inclusion `ℤᵈ →+ ℝᵈ` sending `w` to `fun i ↦ (w i : ℝ)`. -/
def intCastVec {d : ℕ} : (Fin d → ℤ) →+ (Fin d → ℝ) := (Int.castAddHom ℝ).compLeft (Fin d)

lemma intCastVec_def {d : ℕ} : intCastVec (d := d) = (Int.castAddHom ℝ).compLeft (Fin d) := rfl

@[simp, grind =] lemma intCastVec_apply {d : ℕ} (w : Fin d → ℤ) (i : Fin d) :
    intCastVec w i = (w i : ℝ) := rfl

/-- The coordinatewise embedding `intCastVec : (Fin d → ℤ) →+ (Fin d → ℝ)` is injective. -/
theorem intCastVec_injective {d : ℕ} : Function.Injective (intCastVec (d := d)) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrFun h i)

@[simp] lemma intCastVec_inj {d : ℕ} {u v : Fin d → ℤ} : intCastVec u = intCastVec v ↔ u = v :=
  intCastVec_injective.eq_iff

@[simp] lemma intCastVec_eq_zero_iff {d : ℕ} {w : Fin d → ℤ} : intCastVec w = 0 ↔ w = 0 := by
  rw [← map_zero intCastVec, intCastVec_inj]

lemma intCastVec_nsmul {d : ℕ} (n : ℕ) (w : Fin d → ℤ) :
    intCastVec (n • w) = (n : ℝ) • intCastVec w := by ext i; simp

lemma intCastVec_zsmul {d : ℕ} (k : ℤ) (w : Fin d → ℤ) :
    intCastVec (k • w) = (k : ℝ) • intCastVec w := by ext i; simp

/-- The $2 \times 2$ determinant commutes with `intCastVec`. -/
@[simp] lemma finTwoDet_intCastVec (u v : Fin 2 → ℤ) :
    finTwoDet (intCastVec u) (intCastVec v) = ((finTwoDet u v : ℤ) : ℝ) := by
  simp only [finTwoDet_apply, intCastVec_apply]; push_cast; rfl

private lemma intCastVec_nonneg {d : ℕ} {u : Fin d → ℤ} (hu : ∀ c, 0 ≤ u c) (c : Fin d) :
    0 ≤ intCastVec u c := Int.cast_nonneg (hu c)

end IntCastVec

/-! ### 3. Planar Two-Ray Pointed Cones -/

section PlanarTwoRayCone

/-- The pointed convex cone in `ℝ²` generated over `ℝ≥0` by two vectors `u, v : Fin 2 → ℝ`. -/
noncomputable def planarTwoRayCone (u v : Fin 2 → ℝ) : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ {u, v}

lemma planarTwoRayCone_def (u v : Fin 2 → ℝ) : planarTwoRayCone u v = PointedCone.hull ℝ {u, v} :=
  rfl

/-- `planarTwoRayCone` is symmetric in its two generating rays. -/
theorem planarTwoRayCone_comm (u v : Fin 2 → ℝ) : planarTwoRayCone u v = planarTwoRayCone v u := by
  simp only [planarTwoRayCone_def, Set.pair_comm]

@[simp] lemma fst_mem_planarTwoRayCone (u v : Fin 2 → ℝ) : u ∈ planarTwoRayCone u v :=
  PointedCone.subset_hull (by simp)

@[simp] lemma snd_mem_planarTwoRayCone (u v : Fin 2 → ℝ) : v ∈ planarTwoRayCone u v :=
  PointedCone.subset_hull (by simp)

/-- A pointed cone `C` contains `planarTwoRayCone u v` iff it contains both `u` and `v`. -/
theorem planarTwoRayCone_le_iff {u v : Fin 2 → ℝ} {C : PointedCone ℝ (Fin 2 → ℝ)} :
    planarTwoRayCone u v ≤ C ↔ u ∈ C ∧ v ∈ C := by
  rw [planarTwoRayCone_def, PointedCone.hull, Submodule.span_le]; exact Set.pair_subset_iff

/-- Explicit nonnegative linear combination characterization of `planarTwoRayCone u v`. -/
theorem mem_planarTwoRayCone_iff_exists {u v x : Fin 2 → ℝ} :
    x ∈ planarTwoRayCone u v ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • u + t • v := by
  rw [planarTwoRayCone_def, PointedCone.hull, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a.val, b.val, a.val_nonneg, b.val_nonneg, by simpa using h.symm⟩,
    fun ⟨s, t, hs, ht, h⟩ ↦ ⟨⟨s, hs⟩, ⟨t, ht⟩, by simpa using h.symm⟩⟩

@[simp] lemma planarTwoRayCone_self (u : Fin 2 → ℝ) :
    planarTwoRayCone u u = PointedCone.hull ℝ {u} := by simp [planarTwoRayCone_def]

@[simp] lemma planarTwoRayCone_zero_left (v : Fin 2 → ℝ) :
    planarTwoRayCone 0 v = PointedCone.hull ℝ {v} := by
  ext x; rw [mem_planarTwoRayCone_iff_exists, PointedCone.mem_hull_singleton]
  exact ⟨fun ⟨_, t, _, ht, hx⟩ ↦ ⟨t, ht, by simpa using hx.symm⟩,
    fun ⟨t, ht, hx⟩ ↦ ⟨0, t, le_rfl, ht, by simpa using hx.symm⟩⟩

@[simp] lemma planarTwoRayCone_zero_right (u : Fin 2 → ℝ) :
    planarTwoRayCone u 0 = PointedCone.hull ℝ {u} := by
  rw [planarTwoRayCone_comm, planarTwoRayCone_zero_left]

/-- The cone spanned by `(1, 0)` and `(0, 1)` is `quadrantCone2`. -/
theorem planarTwoRayCone_quadrant :
    planarTwoRayCone (Pi.single 0 1) (Pi.single 1 1) = quadrantCone2 := by
  rw [planarTwoRayCone_def, quadrantCone2_def]

/-- Half-space determinant characterization for a strictly positively oriented pair `u, v`
(`0 < finTwoDet u v`): `x ∈ planarTwoRayCone u v ↔ 0 ≤ finTwoDet u x ∧ 0 ≤ finTwoDet x v`. -/
theorem mem_planarTwoRayCone_iff_det {u v x : Fin 2 → ℝ} (hdet : 0 < finTwoDet u v) :
    x ∈ planarTwoRayCone u v ↔ 0 ≤ finTwoDet u x ∧ 0 ≤ finTwoDet x v := by
  rw [mem_planarTwoRayCone_iff_exists]
  refine ⟨fun ⟨s, t, hs, ht, hx⟩ ↦ ?_, fun ⟨hux, hxv⟩ ↦ ?_⟩
  · subst hx
    rw [finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_smul_right, finTwoDet_self,
      mul_zero, zero_add, finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left,
      finTwoDet_self, mul_zero, add_zero]
    exact ⟨mul_nonneg ht hdet.le, mul_nonneg hs hdet.le⟩
  · refine ⟨finTwoDet x v / finTwoDet u v, finTwoDet u x / finTwoDet u v,
      div_nonneg hxv hdet.le, div_nonneg hux hdet.le, ?_⟩
    ext i; have hi := congrFun (finTwoDet_smul_eq u v x) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; field_simp [hdet.ne']; linarith

/-- Half-space determinant characterization for a strictly negatively oriented pair `u, v`. -/
theorem mem_planarTwoRayCone_iff_det_of_neg {u v x : Fin 2 → ℝ} (hdet : finTwoDet u v < 0) :
    x ∈ planarTwoRayCone u v ↔ 0 ≤ finTwoDet v x ∧ 0 ≤ finTwoDet x u := by
  rw [planarTwoRayCone_comm]
  exact mem_planarTwoRayCone_iff_det (by rw [finTwoDet_swap]; linarith)

private lemma sum_pos_of_nonneg_ne_zero {u : Fin 2 → ℝ} (hu : ∀ c, 0 ≤ u c) (hu0 : u ≠ 0) :
    0 < u 0 + u 1 := by
  have h0 := hu 0; have h1 := hu 1
  by_contra hle; push Not at hle; apply hu0; ext i; fin_cases i <;> simp <;> linarith

private lemma smul_eq_smul_of_finTwoDet_eq_zero {R : Type*} [CommRing R] {u x : Fin 2 → R}
    (h : finTwoDet u x = 0) : (u 0 + u 1) • x = (x 0 + x 1) • u := by
  rw [finTwoDet_apply] at h; ext i; fin_cases i
  · change (u 0 + u 1) * x 0 = (x 0 + x 1) * u 0; linear_combination -h
  · change (u 0 + u 1) * x 1 = (x 0 + x 1) * u 1; linear_combination h

/-- Membership in a single nonnegative ray `PointedCone.hull ℝ {u}` (`u ≠ 0`) is characterized by
nonnegative coordinates and `finTwoDet u x = 0`. -/
theorem mem_hull_singleton_iff_det_eq_zero {u x : Fin 2 → ℝ} (hu : ∀ c, 0 ≤ u c) (hu0 : u ≠ 0) :
    x ∈ PointedCone.hull ℝ {u} ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ finTwoDet u x = 0 := by
  rw [PointedCone.mem_hull_singleton]
  refine ⟨fun ⟨r, hr, hx⟩ ↦ hx ▸ ⟨mul_nonneg hr (hu 0), mul_nonneg hr (hu 1), by simp⟩,
    fun ⟨hx0, hx1, hdet⟩ ↦ ?_⟩
  have hsum := sum_pos_of_nonneg_ne_zero hu hu0
  refine ⟨(x 0 + x 1) / (u 0 + u 1), div_nonneg (by linarith) hsum.le, ?_⟩
  ext i; have hi := congrFun (smul_eq_smul_of_finTwoDet_eq_zero hdet) i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢; field_simp [hsum.ne']; linarith

/-- In the collinear case (`finTwoDet u v = 0`) with `u, v ∈ ℝ≥0²` and `u ≠ 0`,
`planarTwoRayCone u v` collapses to the single ray `PointedCone.hull ℝ {u}`. -/
theorem planarTwoRayCone_eq_hull_singleton_of_det_zero {u v : Fin 2 → ℝ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (hu0 : u ≠ 0) (hdet : finTwoDet u v = 0) :
    planarTwoRayCone u v = PointedCone.hull ℝ {u} :=
  le_antisymm (planarTwoRayCone_le_iff.mpr ⟨PointedCone.subset_hull (by simp),
    (mem_hull_singleton_iff_det_eq_zero hu hu0).mpr ⟨hv 0, hv 1, hdet⟩⟩)
    (by rw [PointedCone.hull, Submodule.span_le]; simp [fst_mem_planarTwoRayCone])

/-- Unified determinant characterization in the first quadrant (`u, v ∈ ℝ≥0² \ {0}`,
`0 ≤ finTwoDet u v`), handling both strictly positive and collinear rays. -/
theorem mem_planarTwoRayCone_iff_of_nonneg {u v x : Fin 2 → ℝ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hdet : 0 ≤ finTwoDet u v) :
    x ∈ planarTwoRayCone u v ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ finTwoDet u x ∧ 0 ≤ finTwoDet x v := by
  rcases hdet.lt_or_eq with hpos | hzero
  · rw [mem_planarTwoRayCone_iff_det hpos]
    refine ⟨fun h ↦ ?_, fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    obtain ⟨s, t, hs, ht, rfl⟩ := mem_planarTwoRayCone_iff_exists.mp
      ((mem_planarTwoRayCone_iff_det hpos).mpr h)
    exact ⟨add_nonneg (mul_nonneg hs (hu 0)) (mul_nonneg ht (hv 0)),
      add_nonneg (mul_nonneg hs (hu 1)) (mul_nonneg ht (hv 1)), h.1, h.2⟩
  · have hz : finTwoDet u v = 0 := hzero.symm
    rw [planarTwoRayCone_eq_hull_singleton_of_det_zero hu hv hu0 hz,
      mem_hull_singleton_iff_det_eq_zero hu hu0]
    have hv_sum := sum_pos_of_nonneg_ne_zero hv hv0
    have hu_sum := sum_pos_of_nonneg_ne_zero hu hu0
    have hmul : (u 0 + u 1) * finTwoDet x v = -(v 0 + v 1) * finTwoDet u x := by
      have hrel := congrArg (fun z ↦ finTwoDet x z) (smul_eq_smul_of_finTwoDet_eq_zero hz)
      simp only [finTwoDet_smul_right] at hrel; rw [finTwoDet_swap u x] at hrel; linarith
    refine ⟨fun ⟨hx0, hx1, hux⟩ ↦ ⟨hx0, hx1, hux.ge, ?_⟩,
      fun ⟨hx0, hx1, hux, hxv⟩ ↦ ⟨hx0, hx1, le_antisymm (by nlinarith) hux⟩⟩
    exact ((mul_eq_zero.mp (by rw [hmul, hux, mul_zero])).resolve_left hu_sum.ne').ge

/-- Any planar two-ray cone generated by vectors with nonnegative entries lies in `quadrantCone2`.
-/
theorem planarTwoRayCone_le_quadrantCone2 {u v : Fin 2 → ℝ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) : planarTwoRayCone u v ≤ quadrantCone2 := by
  rw [planarTwoRayCone_le_iff, mem_quadrantCone2_iff, mem_quadrantCone2_iff]
  exact ⟨⟨hu 0, hu 1⟩, ⟨hv 0, hv 1⟩⟩

/-- Every planar two-ray cone generated by vectors in the first quadrant is salient. -/
theorem salient_planarTwoRayCone_of_nonneg {u v : Fin 2 → ℝ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) :
    (planarTwoRayCone u v : ConvexCone ℝ (Fin 2 → ℝ)).Salient :=
  salient_quadrantCone2.anti (planarTwoRayCone_le_quadrantCone2 hu hv)

/-- Every non-degenerate planar two-ray cone (`finTwoDet u v ≠ 0`) is salient. -/
theorem salient_planarTwoRayCone_of_det_ne_zero {u v : Fin 2 → ℝ} (hdet : finTwoDet u v ≠ 0) :
    (planarTwoRayCone u v : ConvexCone ℝ (Fin 2 → ℝ)).Salient := by
  intro x hx hx0 hneg
  obtain ⟨s₁, t₁, hs₁, ht₁, hxe⟩ := mem_planarTwoRayCone_iff_exists.mp hx
  obtain ⟨s₂, t₂, hs₂, ht₂, hnege⟩ := mem_planarTwoRayCone_iff_exists.mp hneg
  have hsum : (s₁ + s₂) • u + (t₁ + t₂) • v = 0 := calc
    (s₁ + s₂) • u + (t₁ + t₂) • v = (s₁ • u + t₁ • v) + (s₂ • u + t₂ • v) := by module
    _ = 0 := by rw [← hxe, ← hnege, add_neg_cancel]
  have hs0 : s₁ + s₂ = 0 := (mul_eq_zero.mp (by
    simpa [finTwoDet_add_left] using congrArg (fun z ↦ finTwoDet z v) hsum)).resolve_right hdet
  have ht0 : t₁ + t₂ = 0 := (mul_eq_zero.mp (by
    simpa [finTwoDet_add_right] using congrArg (fun z ↦ finTwoDet u z) hsum)).resolve_right hdet
  exact hx0 (by simp [hxe, show s₁ = 0 by linarith, show t₁ = 0 by linarith])

/-- For any lattice vectors `u, v : Fin 2 → ℤ`, `planarTwoRayCone (intCastVec u) (intCastVec v)`
is lattice-rational with respect to `ℤ² ↪ ℝ²`. -/
theorem isLatticeRational_planarTwoRayCone (u v : Fin 2 → ℤ) :
    IsLatticeRational ((Int.castAddHom ℝ).compLeft (Fin 2))
      (planarTwoRayCone (intCastVec u) (intCastVec v)) := by
  rw [isLatticeRational_iff]; refine ⟨{u, v}, ?_⟩
  rw [planarTwoRayCone_def]; congr 1; ext x; simp [intCastVec_def]

/-- Any planar two-ray cone spanned by lattice vectors in the first quadrant is a toric cone. -/
theorem isToricCone_planarTwoRayCone_of_nonneg {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) :
    IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2))
      (planarTwoRayCone (intCastVec u) (intCastVec v)) :=
  ⟨isLatticeRational_planarTwoRayCone u v,
    salient_planarTwoRayCone_of_nonneg (intCastVec_nonneg hu) (intCastVec_nonneg hv)⟩

/-- Any non-degenerate planar two-ray lattice cone (`finTwoDet u v ≠ 0`) is a toric cone. -/
theorem isToricCone_planarTwoRayCone_of_det_ne_zero {u v : Fin 2 → ℤ} (hdet : finTwoDet u v ≠ 0) :
    IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2))
      (planarTwoRayCone (intCastVec u) (intCastVec v)) :=
  ⟨isLatticeRational_planarTwoRayCone u v,
    salient_planarTwoRayCone_of_det_ne_zero (by rw [finTwoDet_intCastVec]; exact_mod_cast hdet)⟩

/-- When `finTwoDet u v ≠ 0`, the first ray `ℝ≥0 u` is a face of `planarTwoRayCone u v`. -/
theorem hull_singleton_fst_isFaceOf_planarTwoRayCone {u v : Fin 2 → ℝ} (hdet : finTwoDet u v ≠ 0) :
    (PointedCone.hull ℝ {u}).IsFaceOf (planarTwoRayCone u v) := by
  let sgn : ℝ := if 0 < finTwoDet u v then 1 else -1
  have hsgn_ne : sgn ≠ 0 := by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_mul : 0 ≤ sgn * finTwoDet u v := by
    simp only [sgn]; split_ifs with h <;> linarith [hdet.lt_or_gt]
  let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ sgn * finTwoDet u x,
      map_add' := fun a b ↦ by rw [finTwoDet_add_right, mul_add],
      map_smul' := fun c x ↦ by
        simp only [finTwoDet_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
  have hnonneg : ∀ x ∈ planarTwoRayCone u v, 0 ≤ φ x := fun x hx ↦ by
    obtain ⟨s, t, _, ht, rfl⟩ := mem_planarTwoRayCone_iff_exists.mp hx
    have hval : φ (s • u + t • v) = t * (sgn * finTwoDet u v) := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, finTwoDet_add_right, finTwoDet_smul_right,
        finTwoDet_self, mul_zero, zero_add]; ring
    rw [hval]; exact mul_nonneg ht hsgn_mul
  convert PointedCone.isFaceOf_inf_ker (C := planarTwoRayCone u v) (φ := φ) hnonneg using 1
  ext x; simp only [PointedCone.mem_hull_singleton, Submodule.mem_inf,
    PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, φ]
  refine ⟨fun ⟨r, hr, hx⟩ ↦ ⟨mem_planarTwoRayCone_iff_exists.mpr ⟨r, 0, hr, le_rfl, by
    simpa using hx.symm⟩, by subst hx; simp⟩, fun ⟨hx, hux⟩ ↦ ?_⟩
  obtain ⟨s, t, hs, _, rfl⟩ := mem_planarTwoRayCone_iff_exists.mp hx
  have hdet0 : finTwoDet u (s • u + t • v) = 0 := (mul_eq_zero.mp hux).resolve_left hsgn_ne
  have ht0 : t = 0 := (mul_eq_zero.mp (by
    simpa [finTwoDet_add_right] using hdet0)).resolve_right hdet
  exact ⟨s, hs, by simp [ht0]⟩

/-- When `finTwoDet u v ≠ 0`, the second ray `ℝ≥0 v` is a face of `planarTwoRayCone u v`. -/
theorem hull_singleton_snd_isFaceOf_planarTwoRayCone {u v : Fin 2 → ℝ} (hdet : finTwoDet u v ≠ 0) :
    (PointedCone.hull ℝ {v}).IsFaceOf (planarTwoRayCone u v) := by
  rw [planarTwoRayCone_comm]
  exact hull_singleton_fst_isFaceOf_planarTwoRayCone
    (by rw [finTwoDet_swap]; exact neg_ne_zero.mpr hdet)

/-- Complete classification of faces of a non-degenerate planar two-ray cone: its faces are
precisely `⊥`, `ℝ≥0 u`, `ℝ≥0 v`, and `planarTwoRayCone u v`. -/
theorem isFaceOf_planarTwoRayCone_iff {u v : Fin 2 → ℝ} (hdet : finTwoDet u v ≠ 0)
    {τ : PointedCone ℝ (Fin 2 → ℝ)} :
    τ.IsFaceOf (planarTwoRayCone u v) ↔
      τ = ⊥ ∨ τ = PointedCone.hull ℝ {u} ∨ τ = PointedCone.hull ℝ {v} ∨
        τ = planarTwoRayCone u v := by
  refine ⟨fun hτ ↦ ?_, ?_⟩
  · have heq := hτ.eq_hull_inter_of_eq_hull (planarTwoRayCone_def u v)
    by_cases hu : u ∈ τ <;> by_cases hv : v ∈ τ
    · exact Or.inr <| Or.inr <| Or.inr <| heq.trans (by
        rw [planarTwoRayCone_def]; congr 1; ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe,
          and_iff_left_iff_imp]; rintro (rfl | rfl) <;> assumption)
    · exact Or.inr <| Or.inl <| heq.trans (by
        congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨rfl | rfl, hx⟩; exacts [rfl, (hv hx).elim], fun h ↦ ⟨Or.inl h, h ▸ hu⟩⟩)
    · exact Or.inr <| Or.inr <| Or.inl <| heq.trans (by
        congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨rfl | rfl, hx⟩; exacts [(hu hx).elim, rfl], fun h ↦ ⟨Or.inr h, h ▸ hv⟩⟩)
    · exact Or.inl <| heq.trans (by
        rw [show ({u, v} ∩ (τ : Set (Fin 2 → ℝ))) = ∅ from Set.eq_empty_iff_forall_notMem.mpr
          fun x ⟨h1, h2⟩ ↦ by rcases h1 with rfl | rfl <;> contradiction,
          PointedCone.hull, Submodule.span_empty])
  · rintro (rfl | rfl | rfl | rfl)
    exacts [(salient_planarTwoRayCone_of_det_ne_zero hdet).bot_isFaceOf,
      hull_singleton_fst_isFaceOf_planarTwoRayCone hdet,
      hull_singleton_snd_isFaceOf_planarTwoRayCone hdet, .refl _]

/-- Adjacent positively oriented planar two-ray cones sharing `v` intersect along `ℝ≥0 v`. -/
theorem planarTwoRayCone_inf_eq_ray {u v w : Fin 2 → ℝ}
    (huv : 0 < finTwoDet u v) (hvw : 0 < finTwoDet v w) :
    planarTwoRayCone u v ⊓ planarTwoRayCone v w = PointedCone.hull ℝ {v} := by
  ext x; simp only [Submodule.mem_inf, PointedCone.mem_hull_singleton]
  refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun ⟨r, hr, hx⟩ ↦ ⟨mem_planarTwoRayCone_iff_exists.mpr
    ⟨0, r, le_rfl, hr, by simpa using hx.symm⟩,
    mem_planarTwoRayCone_iff_exists.mpr ⟨r, 0, hr, le_rfl, by simpa using hx.symm⟩⟩⟩
  have hxv_ge := ((mem_planarTwoRayCone_iff_det huv).mp hx1).2
  have hvx_ge := ((mem_planarTwoRayCone_iff_det hvw).mp hx2).1
  have hxv0 : finTwoDet x v = 0 := by rw [finTwoDet_swap] at hvx_ge; linarith
  obtain ⟨s, t, _, ht, rfl⟩ := mem_planarTwoRayCone_iff_exists.mp hx1
  have hs0 : s = 0 := (mul_eq_zero.mp (by
    simpa [finTwoDet_add_left] using hxv0)).resolve_right huv.ne'
  exact ⟨t, ht, by simp [hs0]⟩

/-- Adjacent negatively oriented planar two-ray cones sharing `v` intersect along `ℝ≥0 v`. -/
theorem planarTwoRayCone_inf_eq_ray_of_neg {u v w : Fin 2 → ℝ}
    (huv : finTwoDet u v < 0) (hvw : finTwoDet v w < 0) :
    planarTwoRayCone u v ⊓ planarTwoRayCone v w = PointedCone.hull ℝ {v} := by
  rw [inf_comm, planarTwoRayCone_comm v w, planarTwoRayCone_comm u v]
  exact planarTwoRayCone_inf_eq_ray (by rw [finTwoDet_swap]; linarith)
    (by rw [finTwoDet_swap]; linarith)

end PlanarTwoRayCone

/-! ### 4. Saturated Planar Two-Ray Lattice Monoid -/

section PlanarTwoRayMonoid

/-- The saturated lattice monoid `ℤ² ∩ planarTwoRayCone (intCastVec u) (intCastVec v)`. -/
noncomputable def planarTwoRayMonoid (u v : Fin 2 → ℤ) : AddSubmonoid (Fin 2 → ℤ) where
  carrier := {w : Fin 2 → ℤ | intCastVec w ∈ planarTwoRayCone (intCastVec u) (intCastVec v)}
  zero_mem' := by simp
  add_mem' hw₁ hw₂ := by rw [Set.mem_ofPred_eq, map_add]; exact Submodule.add_mem _ hw₁ hw₂

lemma planarTwoRayMonoid_def (u v : Fin 2 → ℤ) :
    (planarTwoRayMonoid u v : Set (Fin 2 → ℤ)) =
      {w : Fin 2 → ℤ | intCastVec w ∈ planarTwoRayCone (intCastVec u) (intCastVec v)} := rfl

@[simp, grind =] lemma mem_planarTwoRayMonoid_iff {u v w : Fin 2 → ℤ} :
    w ∈ planarTwoRayMonoid u v ↔
      intCastVec w ∈ planarTwoRayCone (intCastVec u) (intCastVec v) := Iff.rfl

/-- `planarTwoRayMonoid` is symmetric in its two generating rays. -/
theorem planarTwoRayMonoid_comm (u v : Fin 2 → ℤ) :
    planarTwoRayMonoid u v = planarTwoRayMonoid v u := by
  ext w; rw [mem_planarTwoRayMonoid_iff, mem_planarTwoRayMonoid_iff, planarTwoRayCone_comm]

lemma fst_mem_planarTwoRayMonoid (u v : Fin 2 → ℤ) : u ∈ planarTwoRayMonoid u v :=
  fst_mem_planarTwoRayCone (intCastVec u) (intCastVec v)

lemma snd_mem_planarTwoRayMonoid (u v : Fin 2 → ℤ) : v ∈ planarTwoRayMonoid u v :=
  snd_mem_planarTwoRayCone (intCastVec u) (intCastVec v)

@[simp] lemma planarTwoRayMonoid_zero_zero : planarTwoRayMonoid 0 0 = ⊥ := by
  ext w; rw [mem_planarTwoRayMonoid_iff, AddSubmonoid.mem_bot, map_zero, planarTwoRayCone_zero_left]
  simp only [PointedCone.mem_hull_singleton, smul_zero, exists_and_right]
  exact ⟨fun ⟨_, h⟩ ↦ intCastVec_eq_zero_iff.mp h.symm, fun hw ↦ ⟨⟨0, le_rfl⟩, by simp [hw]⟩⟩

/-- `planarTwoRayMonoid u v` is saturated under positive natural multiples. -/
theorem nsmulSaturated_planarTwoRayMonoid (u v : Fin 2 → ℤ) :
    (planarTwoRayMonoid u v).NSMulSaturated := by
  intro n w hnw; by_cases hn : n = 0
  · exact Or.inl hn
  · right; rw [mem_planarTwoRayMonoid_iff, intCastVec_nsmul] at hnw
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hmem := Submodule.smul_mem (planarTwoRayCone (intCastVec u) (intCastVec v))
      (⟨(n : ℝ)⁻¹, inv_nonneg.mpr hpos.le⟩ : Nonneg ℝ) hnw
    rw [mem_planarTwoRayMonoid_iff]; simpa [smul_smul, hpos.ne'] using hmem

/-- Pure integer determinant characterization for `0 < finTwoDet u v`. -/
theorem mem_planarTwoRayMonoid_iff_det {u v w : Fin 2 → ℤ} (hdet : 0 < finTwoDet u v) :
    w ∈ planarTwoRayMonoid u v ↔ 0 ≤ finTwoDet u w ∧ 0 ≤ finTwoDet w v := by
  rw [mem_planarTwoRayMonoid_iff,
    mem_planarTwoRayCone_iff_det (by rw [finTwoDet_intCastVec]; exact_mod_cast hdet),
    finTwoDet_intCastVec, finTwoDet_intCastVec]
  simp only [Int.cast_nonneg_iff]

/-- Pure integer determinant characterization in the first quadrant (`u, v ∈ ℕ² \ {0}`,
`0 ≤ finTwoDet u v`), covering both strictly positive and collinear rays. -/
theorem mem_planarTwoRayMonoid_iff_of_nonneg {u v w : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hdet : 0 ≤ finTwoDet u v) :
    w ∈ planarTwoRayMonoid u v ↔
      0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ finTwoDet u w ∧ 0 ≤ finTwoDet w v := by
  rw [mem_planarTwoRayMonoid_iff, mem_planarTwoRayCone_iff_of_nonneg (intCastVec_nonneg hu)
    (intCastVec_nonneg hv) (mt intCastVec_eq_zero_iff.mp hu0) (mt intCastVec_eq_zero_iff.mp hv0)
    (by rw [finTwoDet_intCastVec]; exact Int.cast_nonneg hdet)]
  simp only [intCastVec_apply, finTwoDet_intCastVec, Int.cast_nonneg_iff]

/-- When `0 < finTwoDet u v`, `planarTwoRayMonoid u v` coincides with
`AddMonoidHom.nonnegSubmonoid ![finTwoDetLeftHom u, finTwoDetRightHom v]`. -/
theorem planarTwoRayMonoid_eq_nonnegSubmonoid {u v : Fin 2 → ℤ} (hdet : 0 < finTwoDet u v) :
    planarTwoRayMonoid u v =
      AddMonoidHom.nonnegSubmonoid ![finTwoDetLeftHom u, finTwoDetRightHom v] := by
  ext w; rw [mem_planarTwoRayMonoid_iff_det hdet, AddMonoidHom.mem_nonnegSubmonoid_iff]
  simp [Fin.forall_fin_two]

/-- Every non-degenerate planar two-ray lattice monoid (`finTwoDet u v ≠ 0`) is finitely generated,
via Diophantine Gordan's lemma (`AddMonoidHom.fg_nonnegSubmonoid`). -/
theorem fg_planarTwoRayMonoid_of_det_ne_zero {u v : Fin 2 → ℤ} (hdet : finTwoDet u v ≠ 0) :
    (planarTwoRayMonoid u v).FG := by
  rcases hdet.lt_or_gt with hneg | hpos
  · rw [planarTwoRayMonoid_comm,
      planarTwoRayMonoid_eq_nonnegSubmonoid (by rw [finTwoDet_swap]; omega)]
    exact AddMonoidHom.fg_nonnegSubmonoid _
  · rw [planarTwoRayMonoid_eq_nonnegSubmonoid hpos]; exact AddMonoidHom.fg_nonnegSubmonoid _

/-- Every non-degenerate planar two-ray lattice monoid (`finTwoDet u v ≠ 0`) is affine. -/
theorem isAffineAddMonoid_planarTwoRayMonoid_of_det_ne_zero {u v : Fin 2 → ℤ}
    (hdet : finTwoDet u v ≠ 0) : IsAffineAddMonoid (planarTwoRayMonoid u v) :=
  (fg_planarTwoRayMonoid_of_det_ne_zero hdet).isAffineAddMonoid

private lemma subsingleton_addUnits_of_salient {u v : Fin 2 → ℤ}
    (hsal : (planarTwoRayCone (intCastVec u) (intCastVec v) :
      ConvexCone ℝ (Fin 2 → ℝ)).Salient) :
    Subsingleton (AddUnits (planarTwoRayMonoid u v)) := by
  rw [AddCommMonoid.subsingleton_addUnits_iff]; intro x y hxy; ext1
  have hneg : -intCastVec x.val = intCastVec y.val := by
    rw [← map_neg]; congr 1; exact (eq_neg_of_add_eq_zero_right (congrArg Subtype.val hxy)).symm
  by_contra hx0
  exact hsal (intCastVec x.val) x.property (mt intCastVec_eq_zero_iff.mp hx0)
      (hneg.symm ▸ y.property)

/-- Every element of `planarTwoRayMonoid u v` has nonnegative coordinates when `u, v ∈ ℕ²`. -/
lemma coord_nonneg_of_mem_planarTwoRayMonoid {u v w : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (hw : w ∈ planarTwoRayMonoid u v) (c : Fin 2) :
    0 ≤ w c := by
  have hpair := mem_quadrantCone2_iff.mp (planarTwoRayCone_le_quadrantCone2
    (intCastVec_nonneg hu) (intCastVec_nonneg hv) hw)
  fin_cases c <;> first | simpa using hpair.1 | simpa using hpair.2

/-- For `u, v ∈ ℕ²`, `planarTwoRayMonoid u v` admits the positive grading `w ↦ w 0 + w 1`. -/
theorem hasPositiveGrading_planarTwoRayMonoid_of_nonneg {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) :
    AddCommMonoid.HasPositiveGrading (planarTwoRayMonoid u v) := by
  let δ : planarTwoRayMonoid u v →+ ℤ :=
    { toFun := fun w ↦ w.val 0 + w.val 1, map_zero' := by simp,
      map_add' := fun a b ↦ by simp only [AddSubmonoid.coe_add, Pi.add_apply]; ring }
  refine ⟨⟨δ, fun w hw ↦ ?_⟩⟩
  have h0 := coord_nonneg_of_mem_planarTwoRayMonoid hu hv w.property 0
  have h1 := coord_nonneg_of_mem_planarTwoRayMonoid hu hv w.property 1
  change 0 < w.val 0 + w.val 1; by_contra hle; apply hw; ext i; fin_cases i <;> simp <;> omega

/-- For `u, v ∈ ℕ²`, `planarTwoRayMonoid u v` is pointed. -/
theorem subsingleton_addUnits_planarTwoRayMonoid_of_nonneg {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) :
    Subsingleton (AddUnits (planarTwoRayMonoid u v)) :=
  (hasPositiveGrading_planarTwoRayMonoid_of_nonneg hu hv).subsingleton_addUnits

/-- Every non-degenerate planar two-ray lattice monoid (`finTwoDet u v ≠ 0`) is pointed. -/
theorem subsingleton_addUnits_planarTwoRayMonoid_of_det_ne_zero {u v : Fin 2 → ℤ}
    (hdet : finTwoDet u v ≠ 0) : Subsingleton (AddUnits (planarTwoRayMonoid u v)) :=
  subsingleton_addUnits_of_salient
    (salient_planarTwoRayCone_of_det_ne_zero (by rw [finTwoDet_intCastVec]; exact_mod_cast hdet))

end PlanarTwoRayMonoid

/-! ### 5. Computable Gordan-Box Hilbert Basis Enumeration -/

section ComputableHilbertBasis

/-- Computable embedding `(a, b) ↦ ![(a : ℤ), (b : ℤ)]` from `ℕ × ℕ` into `Fin 2 → ℤ`. -/
def natPairToFinTwoInt : (ℕ × ℕ) ↪ (Fin 2 → ℤ) where
  toFun p := ![(p.1 : ℤ), (p.2 : ℤ)]
  inj' _ _ h := Prod.ext
    (Int.ofNat.inj (by simpa using congrFun h 0)) (Int.ofNat.inj (by simpa using congrFun h 1))

@[simp, grind =] lemma natPairToFinTwoInt_apply (p : ℕ × ℕ) :
    natPairToFinTwoInt p = ![(p.1 : ℤ), (p.2 : ℤ)] := rfl

/-- Computable determinant-based membership predicate for `w : Fin 2 → ℤ` in the nonnegative
planar two-ray cone generated by `u, v : Fin 2 → ℤ`, handling both strict orientations, collinear
nonzero rays, and the zero cone symmetrically. -/
def isInPlanarTwoRay (u v w : Fin 2 → ℤ) : Prop :=
  0 ≤ w 0 ∧ 0 ≤ w 1 ∧
    if 0 < finTwoDet u v then 0 ≤ finTwoDet u w ∧ 0 ≤ finTwoDet w v
    else if finTwoDet u v < 0 then 0 ≤ finTwoDet v w ∧ 0 ≤ finTwoDet w u
    else if u 0 = 0 ∧ u 1 = 0 ∧ v 0 = 0 ∧ v 1 = 0 then w 0 = 0 ∧ w 1 = 0
    else finTwoDet u w = 0 ∧ finTwoDet v w = 0

/-- Computable `Decidable` instance for `isInPlanarTwoRay`. -/
instance instDecidableIsInPlanarTwoRay (u v w : Fin 2 → ℤ) :
    Decidable (isInPlanarTwoRay u v w) := by unfold isInPlanarTwoRay; infer_instance

lemma isInPlanarTwoRay_def (u v w : Fin 2 → ℤ) :
    isInPlanarTwoRay u v w ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧
      if 0 < finTwoDet u v then 0 ≤ finTwoDet u w ∧ 0 ≤ finTwoDet w v
      else if finTwoDet u v < 0 then 0 ≤ finTwoDet v w ∧ 0 ≤ finTwoDet w u
      else if u 0 = 0 ∧ u 1 = 0 ∧ v 0 = 0 ∧ v 1 = 0 then w 0 = 0 ∧ w 1 = 0
      else finTwoDet u w = 0 ∧ finTwoDet v w = 0 := Iff.rfl

/-- `isInPlanarTwoRay` is unconditionally symmetric in `u` and `v`. -/
theorem isInPlanarTwoRay_comm (u v w : Fin 2 → ℤ) :
    isInPlanarTwoRay u v w ↔ isInPlanarTwoRay v u w := by
  simp only [isInPlanarTwoRay_def]; have hswap := finTwoDet_swap u v; split_ifs <;> omega

private lemma eq_zero_iff_coords_zero {a : Fin 2 → ℤ} : a = 0 ↔ a 0 = 0 ∧ a 1 = 0 :=
  ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma isInPlanarTwoRay_iff_of_pos {u v w : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (hpos : 0 < finTwoDet u v) :
    isInPlanarTwoRay u v w ↔ w ∈ planarTwoRayMonoid u v := by
  simp only [isInPlanarTwoRay_def, hpos, ↓reduceIte]; rw [mem_planarTwoRayMonoid_iff_det hpos]
  refine ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hw := (mem_planarTwoRayMonoid_iff_det hpos).mpr ⟨h1, h2⟩
  exact ⟨coord_nonneg_of_mem_planarTwoRayMonoid hu hv hw 0,
    coord_nonneg_of_mem_planarTwoRayMonoid hu hv hw 1, h1, h2⟩

private lemma isInPlanarTwoRay_iff_of_det_zero_ne {u v w : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (hu0 : u ≠ 0) (hz : finTwoDet u v = 0) :
    isInPlanarTwoRay u v w ↔ w ∈ planarTwoRayMonoid u v := by
  have hnot0 : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ v 0 = 0 ∧ v 1 = 0) := fun h ↦
    hu0 (eq_zero_iff_coords_zero.mpr ⟨h.1, h.2.1⟩)
  rw [isInPlanarTwoRay_def]; simp only [hz, lt_self_iff_false, ↓reduceIte, hnot0]
  rw [mem_planarTwoRayMonoid_iff, planarTwoRayCone_eq_hull_singleton_of_det_zero
    (intCastVec_nonneg hu) (intCastVec_nonneg hv) (mt intCastVec_eq_zero_iff.mp hu0)
    (by rw [finTwoDet_intCastVec, hz]; simp),
    mem_hull_singleton_iff_det_eq_zero (intCastVec_nonneg hu) (mt intCastVec_eq_zero_iff.mp hu0)]
  simp only [intCastVec_apply, finTwoDet_intCastVec, Int.cast_nonneg_iff, Int.cast_eq_zero]
  have hu_sum : 0 < u 0 + u 1 := by
    have := hu 0; have := hu 1; by_contra hle
    exact hu0 (eq_zero_iff_coords_zero.mpr ⟨by omega, by omega⟩)
  refine ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, ?_⟩⟩
  have hmul := congrArg (fun z ↦ finTwoDet z w) (smul_eq_smul_of_finTwoDet_eq_zero hz)
  rw [finTwoDet_smul_left, finTwoDet_smul_left, h3, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (by omega)

/-- For any `u, v ∈ ℕ²`, `isInPlanarTwoRay u v w` agrees with membership in
`planarTwoRayMonoid u v`. -/
theorem isInPlanarTwoRay_iff_mem_planarTwoRayMonoid {u v w : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) :
    isInPlanarTwoRay u v w ↔ w ∈ planarTwoRayMonoid u v := by
  rcases lt_trichotomy 0 (finTwoDet u v) with hpos | hzero | hneg
  · exact isInPlanarTwoRay_iff_of_pos hu hv hpos
  · have hz : finTwoDet u v = 0 := hzero.symm
    by_cases hu0 : u = 0
    · by_cases hv0 : v = 0
      · subst hu0; subst hv0
        rw [isInPlanarTwoRay_def, planarTwoRayMonoid_zero_zero, AddSubmonoid.mem_bot,
          eq_zero_iff_coords_zero]
        simp only [finTwoDet_zero_left, lt_self_iff_false, Pi.zero_apply, and_self, ↓reduceIte]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨h1.ge, h2.ge, h1, h2⟩⟩
      · rw [isInPlanarTwoRay_comm, planarTwoRayMonoid_comm]
        exact isInPlanarTwoRay_iff_of_det_zero_ne hv hu hv0 (by rw [finTwoDet_swap, hz]; simp)
    · exact isInPlanarTwoRay_iff_of_det_zero_ne hu hv hu0 hz
  · rw [isInPlanarTwoRay_comm, planarTwoRayMonoid_comm]
    exact isInPlanarTwoRay_iff_of_pos hv hu (by rw [finTwoDet_swap]; omega)

/-- The finite Gordan box `twoRayConeBox u v : Finset (Fin 2 → ℤ)`, computed over
`[0, (u 0 + v 0).toNat] × [0, (u 1 + v 1).toNat]` via `Finset.map` without `Classical` or `ℝ`. -/
def twoRayConeBox (u v : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  (((Finset.range ((u 0 + v 0).toNat + 1)) ×ˢ (Finset.range ((u 1 + v 1).toNat + 1))).filter
    (fun p ↦ isInPlanarTwoRay u v ![(p.1 : ℤ), (p.2 : ℤ)])).map natPairToFinTwoInt

lemma twoRayConeBox_def (u v : Fin 2 → ℤ) :
    twoRayConeBox u v =
      (((Finset.range ((u 0 + v 0).toNat + 1)) ×ˢ (Finset.range ((u 1 + v 1).toNat + 1))).filter
        (fun p ↦ isInPlanarTwoRay u v ![(p.1 : ℤ), (p.2 : ℤ)])).map natPairToFinTwoInt := rfl

lemma mem_twoRayConeBox_iff {u v w : Fin 2 → ℤ} :
    w ∈ twoRayConeBox u v ↔
      0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 ≤ ((u 0 + v 0).toNat : ℤ) ∧ w 1 ≤ ((u 1 + v 1).toNat : ℤ) ∧
        isInPlanarTwoRay u v w := by
  simp only [twoRayConeBox_def, Finset.mem_map, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, natPairToFinTwoInt_apply]
  refine ⟨fun ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hp⟩, h⟩ ↦ ?_, fun ⟨hw0, hw1, hle0, hle1, hp⟩ ↦ ?_⟩
  · subst h; refine ⟨Int.natCast_nonneg a, Int.natCast_nonneg b, ?_, ?_, hp⟩ <;>
      (simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
  · have hvec : ![((w 0).toNat : ℤ), ((w 1).toNat : ℤ)] = w := by
      ext i; fin_cases i <;> simp [Int.toNat_of_nonneg hw0, Int.toNat_of_nonneg hw1]
    exact ⟨((w 0).toNat, (w 1).toNat), ⟨⟨by omega, by omega⟩, hvec.symm ▸ hp⟩, hvec⟩

/-- `twoRayConeBox` is unconditionally symmetric in `u` and `v`. -/
theorem twoRayConeBox_comm (u v : Fin 2 → ℤ) : twoRayConeBox u v = twoRayConeBox v u := by
  ext w; rw [mem_twoRayConeBox_iff, mem_twoRayConeBox_iff, add_comm (u 0) (v 0),
    add_comm (u 1) (v 1), isInPlanarTwoRay_comm]

/-- For `u, v ∈ ℕ²`, `w ∈ twoRayConeBox u v` iff `w ∈ planarTwoRayMonoid u v` with
`w 0 ≤ u 0 + v 0` and `w 1 ≤ u 1 + v 1`. -/
theorem mem_twoRayConeBox_iff_of_nonneg {u v w : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) :
    w ∈ twoRayConeBox u v ↔ w ∈ planarTwoRayMonoid u v ∧ w 0 ≤ u 0 + v 0 ∧ w 1 ≤ u 1 + v 1 := by
  rw [mem_twoRayConeBox_iff, Int.toNat_of_nonneg (add_nonneg (hu 0) (hv 0)),
    Int.toNat_of_nonneg (add_nonneg (hu 1) (hv 1)),
    isInPlanarTwoRay_iff_mem_planarTwoRayMonoid hu hv]
  exact ⟨fun ⟨_, _, hle0, hle1, hw⟩ ↦ ⟨hw, hle0, hle1⟩, fun ⟨hw, hle0, hle1⟩ ↦
    ⟨coord_nonneg_of_mem_planarTwoRayMonoid hu hv hw 0,
     coord_nonneg_of_mem_planarTwoRayMonoid hu hv hw 1, hle0, hle1, hw⟩⟩

/-- **Gordan-box generation**: for any `u, v ∈ ℕ²`, `twoRayConeBox u v` generates
`planarTwoRayMonoid u v` as an additive submonoid of `ℤ²`. -/
theorem closure_twoRayConeBox_eq_planarTwoRayMonoid {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) :
    AddSubmonoid.closure (twoRayConeBox u v : Set (Fin 2 → ℤ)) = planarTwoRayMonoid u v := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun w hw ↦
    ((mem_twoRayConeBox_iff_of_nonneg hu hv).mp hw).1) fun w hw ↦ ?_
  have hu_box : u ∈ twoRayConeBox u v := (mem_twoRayConeBox_iff_of_nonneg hu hv).mpr
    ⟨fst_mem_planarTwoRayMonoid u v, by linarith [hv 0], by linarith [hv 1]⟩
  have hv_box : v ∈ twoRayConeBox u v := (mem_twoRayConeBox_iff_of_nonneg hu hv).mpr
    ⟨snd_mem_planarTwoRayMonoid u v, by linarith [hu 0], by linarith [hu 1]⟩
  obtain ⟨s, t, hs, ht, hst⟩ := mem_planarTwoRayCone_iff_exists.mp hw
  let a : ℕ := Nat.floor s; let b : ℕ := Nat.floor t; let r : Fin 2 → ℤ := w - a • u - b • v
  have hsa0 : 0 ≤ s - (a : ℝ) := sub_nonneg.mpr (Nat.floor_le hs)
  have htb0 : 0 ≤ t - (b : ℝ) := sub_nonneg.mpr (Nat.floor_le ht)
  have hsa1 : s - (a : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one s]
  have htb1 : t - (b : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have hr_cast : intCastVec r = (s - a) • intCastVec u + (t - b) • intCastVec v := by
    simp only [r, map_sub, intCastVec_nsmul, hst]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hr_le : ∀ c : Fin 2, r c ≤ u c + v c := fun c ↦ by
    have hrc : (r c : ℝ) = (s - a) * (u c : ℝ) + (t - b) * (v c : ℝ) := by
      simpa [intCastVec_apply] using congrFun hr_cast c
    have huc : (0 : ℝ) ≤ u c := Int.cast_nonneg (hu c)
    have hvc : (0 : ℝ) ≤ v c := Int.cast_nonneg (hv c)
    exact_mod_cast (show (r c : ℝ) ≤ (u c : ℝ) + (v c : ℝ) by nlinarith)
  have hr_box : r ∈ twoRayConeBox u v := (mem_twoRayConeBox_iff_of_nonneg hu hv).mpr
    ⟨mem_planarTwoRayCone_iff_exists.mpr ⟨s - a, t - b, hsa0, htb0, hr_cast⟩, hr_le 0, hr_le 1⟩
  rw [show w = a • u + b • v + r by simp only [r]; abel]
  exact add_mem (add_mem (nsmul_mem (AddSubmonoid.subset_closure hu_box) a)
    (nsmul_mem (AddSubmonoid.subset_closure hv_box) b)) (AddSubmonoid.subset_closure hr_box)

/-- For any `u, v ∈ ℕ²`, `planarTwoRayMonoid u v` is finitely generated via `twoRayConeBox u v`. -/
theorem fg_planarTwoRayMonoid_of_nonneg {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) : (planarTwoRayMonoid u v).FG :=
  AddSubmonoid.isAddFG_iff.mpr
    ⟨twoRayConeBox u v, closure_twoRayConeBox_eq_planarTwoRayMonoid hu hv⟩

/-- For any `u, v ∈ ℕ²`, `planarTwoRayMonoid u v` is an affine additive monoid. -/
theorem isAffineAddMonoid_planarTwoRayMonoid_of_nonneg {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) : IsAffineAddMonoid (planarTwoRayMonoid u v) :=
  (fg_planarTwoRayMonoid_of_nonneg hu hv).isAffineAddMonoid

/-- Computable `Finset` enumeration of the Hilbert basis of `planarTwoRayMonoid u v` for
`u, v ∈ ℕ²`. -/
def twoRayHilbertFinset (u v : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  let B := twoRayConeBox u v
  B.filter fun w ↦
    (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧
      ∀ a ∈ B, (a 0 ≠ 0 ∨ a 1 ≠ 0) → (a 0 ≠ w 0 ∨ a 1 ≠ w 1) → ¬ isInPlanarTwoRay u v (w - a)

lemma twoRayHilbertFinset_def (u v : Fin 2 → ℤ) :
    twoRayHilbertFinset u v =
      (twoRayConeBox u v).filter fun w ↦ (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧
        ∀ a ∈ twoRayConeBox u v, (a 0 ≠ 0 ∨ a 1 ≠ 0) → (a 0 ≠ w 0 ∨ a 1 ≠ w 1) →
          ¬ isInPlanarTwoRay u v (w - a) := rfl

/-- `twoRayHilbertFinset` is unconditionally symmetric in `u` and `v`. -/
theorem twoRayHilbertFinset_comm (u v : Fin 2 → ℤ) :
    twoRayHilbertFinset u v = twoRayHilbertFinset v u := by
  ext w; simp only [twoRayHilbertFinset_def, Finset.mem_filter, twoRayConeBox_comm u v,
    isInPlanarTwoRay_comm u v]

/-- `twoRayHilbertFinset u v` is a subset of the Gordan box `twoRayConeBox u v`. -/
theorem twoRayHilbertFinset_subset_twoRayConeBox (u v : Fin 2 → ℤ) :
    twoRayHilbertFinset u v ⊆ twoRayConeBox u v := Finset.filter_subset _ _

@[simp] lemma zero_notMem_twoRayHilbertFinset (u v : Fin 2 → ℤ) :
    (0 : Fin 2 → ℤ) ∉ twoRayHilbertFinset u v := by simp [twoRayHilbertFinset_def]

/-- Every element of `twoRayHilbertFinset u v` lies in `planarTwoRayMonoid u v` (`u, v ∈ ℕ²`). -/
theorem mem_planarTwoRayMonoid_of_mem_twoRayHilbertFinset {u v w : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (hw : w ∈ twoRayHilbertFinset u v) :
    w ∈ planarTwoRayMonoid u v :=
  ((mem_twoRayConeBox_iff_of_nonneg hu hv).mp
    (twoRayHilbertFinset_subset_twoRayConeBox u v hw)).1

private lemma closure_preimage_eq_top {M : Type*} [AddCommMonoid M] {P : AddSubmonoid M}
    {S : Set M} (hS : AddSubmonoid.closure S = P) :
    AddSubmonoid.closure {x : P | (x : M) ∈ S} = ⊤ := by
  have himg : P.subtype '' {x : P | (x : M) ∈ S} = S := by
    ext z; simp only [Set.mem_image, AddSubmonoid.coe_subtype, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hy, hyz⟩ ↦ hyz ▸ hy,
      fun hz ↦ ⟨⟨z, (hS ▸ AddSubmonoid.subset_closure) hz⟩, hz, rfl⟩⟩
  rw [eq_top_iff]; intro y _
  have hy : (y : M) ∈ (AddSubmonoid.closure {x : P | (x : M) ∈ S}).map P.subtype := by
    rw [AddMonoidHom.map_mclosure, himg, hS]; exact y.property
  obtain ⟨z, hz, hzy⟩ := AddSubmonoid.mem_map.mp hy; exact (Subtype.ext hzy) ▸ hz

/-- An element `w : planarTwoRayMonoid u v` lies in `twoRayHilbertFinset u v` iff `w` is
additively irreducible in `planarTwoRayMonoid u v`. -/
theorem mem_twoRayHilbertFinset_iff_addIrreducible {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (w : planarTwoRayMonoid u v) :
    (w : Fin 2 → ℤ) ∈ twoRayHilbertFinset u v ↔ AddIrreducible w := by
  let _ := subsingleton_addUnits_planarTwoRayMonoid_of_nonneg hu hv
  have hne_iff : ∀ z : Fin 2 → ℤ, z ≠ 0 ↔ z 0 ≠ 0 ∨ z 1 ≠ 0 := fun z ↦ by
    rw [ne_eq, eq_zero_iff_coords_zero, not_and_or]
  have hne_pair : ∀ a b : Fin 2 → ℤ, a ≠ b ↔ a 0 ≠ b 0 ∨ a 1 ≠ b 1 := fun a b ↦ by
    rw [ne_eq, funext_iff, Fin.forall_fin_two, not_and_or]
  rw [addIrreducible_iff, isAddUnit_iff_eq_zero]
  simp only [twoRayHilbertFinset_def, Finset.mem_filter, ← hne_iff, ← hne_pair,
    isInPlanarTwoRay_iff_mem_planarTwoRayMonoid hu hv]
  constructor
  · rintro ⟨hwB, hw0, hirr⟩
    refine ⟨fun h ↦ hw0 (congrArg Subtype.val h), fun a b hab ↦ ?_⟩
    rw [isAddUnit_iff_eq_zero, isAddUnit_iff_eq_zero]
    by_contra! hne; obtain ⟨ha0, hb0⟩ := hne
    have hab' : w.val = a.val + b.val := congrArg Subtype.val hab
    have h0 : w.val 0 = a.val 0 + b.val 0 := congrFun hab' 0
    have h1 : w.val 1 = a.val 1 + b.val 1 := congrFun hab' 1
    have hw_le := ((mem_twoRayConeBox_iff_of_nonneg hu hv).mp hwB).2
    have haB : a.val ∈ twoRayConeBox u v := (mem_twoRayConeBox_iff_of_nonneg hu hv).mpr
      ⟨a.property, by linarith [coord_nonneg_of_mem_planarTwoRayMonoid hu hv b.property 0],
        by linarith [coord_nonneg_of_mem_planarTwoRayMonoid hu hv b.property 1]⟩
    have ha_new : a.val ≠ w.val := fun h ↦ hb0 (Subtype.ext (add_eq_left.mp (h.symm ▸ hab').symm))
    exact hirr a.val haB (fun h ↦ ha0 (Subtype.ext h)) ha_new
      ((show w.val - a.val = b.val by rw [hab']; abel).symm ▸ b.property)
  · rintro ⟨hw0, hirr⟩
    have htop := closure_preimage_eq_top (closure_twoRayConeBox_eq_planarTwoRayMonoid hu hv)
    have hwB : w.val ∈ twoRayConeBox u v :=
      addIrreducible_subset_of_addSubmonoidClosure_eq_top htop
        ⟨by simpa [isAddUnit_iff_eq_zero] using hw0, hirr⟩
    refine ⟨hwB, fun h ↦ hw0 (Subtype.ext h), fun a haB ha0 haw hsub ↦ ?_⟩
    have ha_mem := ((mem_twoRayConeBox_iff_of_nonneg hu hv).mp haB).1
    have hsplit : w = (⟨a, ha_mem⟩ : planarTwoRayMonoid u v) + ⟨w.val - a, hsub⟩ :=
      Subtype.ext (show w.val = a + (w.val - a) by abel)
    rcases hirr hsplit with ha_u | hb_u
    · exact ha0 (congrArg Subtype.val (isAddUnit_iff_eq_zero.mp ha_u))
    · exact haw (sub_eq_zero.mp (congrArg Subtype.val (isAddUnit_iff_eq_zero.mp hb_u))).symm

/-- **Main computable Hilbert basis theorem**: for any `u, v ∈ ℕ²` (regardless of the sign of
`finTwoDet u v` and including degenerate collinear or zero rays), `twoRayHilbertFinset u v` equals
the image of `AffineAddMonoid.hilbertBasis (planarTwoRayMonoid u v)` in `ℤ²`. -/
theorem coe_twoRayHilbertFinset_eq_hilbertBasis {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c)
    [Subsingleton (AddUnits (planarTwoRayMonoid u v))] [AddMonoid.FG (planarTwoRayMonoid u v)] :
    (twoRayHilbertFinset u v : Set (Fin 2 → ℤ)) =
      Subtype.val '' (AffineAddMonoid.hilbertBasis (planarTwoRayMonoid u v) :
        Set (planarTwoRayMonoid u v)) := by
  ext x; simp only [Finset.mem_coe, Set.mem_image, AffineAddMonoid.mem_hilbertBasis_iff]
  exact ⟨fun hx ↦ let hxm := mem_planarTwoRayMonoid_of_mem_twoRayHilbertFinset hu hv hx
    ⟨⟨x, hxm⟩, (mem_twoRayHilbertFinset_iff_addIrreducible hu hv ⟨x, hxm⟩).mp hx, rfl⟩,
    fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (mem_twoRayHilbertFinset_iff_addIrreducible hu hv y).mpr hy⟩

/-- `Finset`-level equality between `twoRayHilbertFinset u v` and the image of `hilbertBasis`. -/
theorem image_val_hilbertBasis_eq_twoRayHilbertFinset {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c)
    [Subsingleton (AddUnits (planarTwoRayMonoid u v))] [AddMonoid.FG (planarTwoRayMonoid u v)] :
    (AffineAddMonoid.hilbertBasis (planarTwoRayMonoid u v)).image Subtype.val =
      twoRayHilbertFinset u v :=
  Finset.coe_injective (by rw [Finset.coe_image, coe_twoRayHilbertFinset_eq_hilbertBasis hu hv])

/-- Cardinality equality between `twoRayHilbertFinset u v` and `hilbertBasis`. -/
theorem card_twoRayHilbertFinset_eq_card_hilbertBasis {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c)
    [Subsingleton (AddUnits (planarTwoRayMonoid u v))] [AddMonoid.FG (planarTwoRayMonoid u v)] :
    (twoRayHilbertFinset u v).card =
      (AffineAddMonoid.hilbertBasis (planarTwoRayMonoid u v)).card := by
  rw [← image_val_hilbertBasis_eq_twoRayHilbertFinset hu hv,
    Finset.card_image_of_injective _ Subtype.val_injective]

/-- `twoRayHilbertFinset u v` generates `planarTwoRayMonoid u v` inside `ℤ²`. -/
theorem closure_twoRayHilbertFinset_eq_planarTwoRayMonoid {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) :
    AddSubmonoid.closure (twoRayHilbertFinset u v : Set (Fin 2 → ℤ)) = planarTwoRayMonoid u v := by
  let _ := subsingleton_addUnits_planarTwoRayMonoid_of_nonneg hu hv
  let _ := (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (fg_planarTwoRayMonoid_of_nonneg hu hv)
  rw [coe_twoRayHilbertFinset_eq_hilbertBasis hu hv]
  have hmap := congrArg (AddSubmonoid.map (planarTwoRayMonoid u v).subtype)
    (AffineAddMonoid.closure_hilbertBasis (planarTwoRayMonoid u v))
  rwa [AddMonoidHom.map_mclosure, ← AddMonoidHom.mrange_eq_map, AddSubmonoid.mrange_subtype] at hmap

/-- `twoRayHilbertFinset u v` is the unique inclusion-minimal generating set of
`planarTwoRayMonoid u v`. -/
theorem twoRayHilbertFinset_minimal {u v : Fin 2 → ℤ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c)
    {S : Set (Fin 2 → ℤ)} (hS : AddSubmonoid.closure S = planarTwoRayMonoid u v) :
    (twoRayHilbertFinset u v : Set (Fin 2 → ℤ)) ⊆ S := by
  let _ := subsingleton_addUnits_planarTwoRayMonoid_of_nonneg hu hv
  let _ := (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (fg_planarTwoRayMonoid_of_nonneg hu hv)
  intro x hx
  have hxm := mem_planarTwoRayMonoid_of_mem_twoRayHilbertFinset hu hv hx
  exact AffineAddMonoid.hilbertBasis_subset_of_closure_eq_top (closure_preimage_eq_top hS)
    (AffineAddMonoid.mem_hilbertBasis_iff.mpr
      ((mem_twoRayHilbertFinset_iff_addIrreducible hu hv ⟨x, hxm⟩).mp hx))

end ComputableHilbertBasis

/-! ### 6. Domain-Authentic Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Standard first-quadrant witness: `twoRayHilbertFinset (1, 0) (0, 1) = {(1, 0), (0, 1)}`. -/
theorem twoRayHilbertFinset_quadrant :
    twoRayHilbertFinset ![1, 0] ![0, 1] = {![1, 0], ![0, 1]} := by decide

/-- Non-unimodular witness (`finTwoDet ![2, 5] ![3, 2] = -11`):
the Hilbert basis of `Cone((2, 5), (3, 2)) ∩ ℤ²` is `{(1, 1), (1, 2), (2, 5), (3, 2)}`. -/
theorem twoRayHilbertFinset_example_25_32 :
    twoRayHilbertFinset ![2, 5] ![3, 2] = {![1, 1], ![1, 2], ![2, 5], ![3, 2]} := by decide

/-- Positive-determinant orientation of the same cone (`finTwoDet ![3, 2] ![2, 5] = 11`). -/
theorem twoRayHilbertFinset_example_32_25 :
    twoRayHilbertFinset ![3, 2] ![2, 5] = {![1, 1], ![1, 2], ![2, 5], ![3, 2]} := by
  rw [twoRayHilbertFinset_comm, twoRayHilbertFinset_example_25_32]

/-- Scoped pointedness instance for `planarTwoRayMonoid ![2, 5] ![3, 2]`. -/
scoped instance instSubsingletonAddUnitsExample2532 :
    Subsingleton (AddUnits (planarTwoRayMonoid ![2, 5] ![3, 2])) :=
  subsingleton_addUnits_planarTwoRayMonoid_of_nonneg (by decide) (by decide)

/-- Scoped finite-generation instance for `planarTwoRayMonoid ![2, 5] ![3, 2]`. -/
scoped instance instFGExample2532 : AddMonoid.FG (planarTwoRayMonoid ![2, 5] ![3, 2]) :=
  (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (fg_planarTwoRayMonoid_of_nonneg (by decide) (by decide))

/-- The abstract Hilbert basis of `planarTwoRayMonoid ![2, 5] ![3, 2]` has cardinality `4`. -/
theorem card_hilbertBasis_example_25_32 :
    (AffineAddMonoid.hilbertBasis (planarTwoRayMonoid ![2, 5] ![3, 2])).card = 4 := by
  rw [← card_twoRayHilbertFinset_eq_card_hilbertBasis (by decide) (by decide),
    twoRayHilbertFinset_example_25_32]; decide

/-- Collinear degenerate witness (`finTwoDet ![2, 4] ![1, 2] = 0`):
the Hilbert basis of `Cone((2, 4), (1, 2)) ∩ ℤ²` is `{(1, 2)}`. -/
theorem twoRayHilbertFinset_collinear_24_12 :
    twoRayHilbertFinset ![2, 4] ![1, 2] = {![1, 2]} := by decide

/-- Zero-cone witness: `twoRayHilbertFinset 0 0 = ∅`. -/
theorem twoRayHilbertFinset_zero : twoRayHilbertFinset 0 0 = ∅ := by decide

/-- Negative membership witness: `(1, 0)` does not lie in `planarTwoRayMonoid ![2, 5] ![3, 2]`. -/
theorem notMem_planarTwoRayMonoid_example_25_32 :
    (![1, 0] : Fin 2 → ℤ) ∉ planarTwoRayMonoid ![2, 5] ![3, 2] := by
  rw [← isInPlanarTwoRay_iff_mem_planarTwoRayMonoid (by decide) (by decide)]; decide

/-- Reducible interior witness: `(2, 3) = (1, 1) + (1, 2)` lies in
`planarTwoRayMonoid ![2, 5] ![3, 2]` yet not in `twoRayHilbertFinset ![2, 5] ![3, 2]`. -/
theorem reducible_example_25_32 :
    (![2, 3] : Fin 2 → ℤ) ∈ planarTwoRayMonoid ![2, 5] ![3, 2] ∧
      (![2, 3] : Fin 2 → ℤ) ∉ twoRayHilbertFinset ![2, 5] ![3, 2] := by
  rw [← isInPlanarTwoRay_iff_mem_planarTwoRayMonoid (by decide) (by decide)]; decide

/-- Sharpness witness for `mem_planarTwoRayCone_iff_of_nonneg`: for `u = (1, 0)` and `v = (0, 0)`,
`x = (0, 1)` satisfies all four inequalities yet `x ∉ planarTwoRayCone u v`. -/
theorem sharp_mem_planarTwoRayCone_zero_ray :
    let u : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := 0
    let x : Fin 2 → ℝ := ![0, 1]
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ finTwoDet u x ∧ 0 ≤ finTwoDet x v ∧ x ∉ planarTwoRayCone u v := by
  refine ⟨by norm_num, by norm_num, by simp [finTwoDet_apply], by simp, ?_⟩
  rw [planarTwoRayCone_zero_right, PointedCone.mem_hull_singleton]
  rintro ⟨r, _, hr⟩; have h1 := congrFun hr 1; simp at h1

/-- Non-salience witness when nonnegativity fails and `finTwoDet u v = 0`:
`planarTwoRayCone ![1, 0] ![-1, 0]` is the full horizontal line, hence is not salient. -/
theorem not_salient_planarTwoRayCone_line :
    ¬ (planarTwoRayCone (![1, 0] : Fin 2 → ℝ) ![-1, 0] : ConvexCone ℝ (Fin 2 → ℝ)).Salient := by
  intro hsal
  have hneg : - (![1, 0] : Fin 2 → ℝ) ∈ planarTwoRayCone ![1, 0] ![-1, 0] := by
    convert snd_mem_planarTwoRayCone (![1, 0] : Fin 2 → ℝ) ![-1, 0] using 1
    ext i; fin_cases i <;> norm_num
  exact hsal ![1, 0] (fst_mem_planarTwoRayCone _ _)
    (fun h ↦ by have := congrFun h 0; norm_num at this) hneg

end Witnesses

end TauCeti.Toric
