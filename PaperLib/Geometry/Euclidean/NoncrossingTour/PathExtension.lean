module

public import PaperLib.Geometry.Euclidean.NoncrossingTour.Basic

import Mathlib.Data.Finset.Sort

/-!
# Rectangular Planar Path Extension and Block-Tour Gluing

Half-plane weak linear separation criteria, open interiors and full-edge adjacency for
axis-aligned rectangles, planar noncrossing path extension across adjacent or opposite
rectangular cells, ordered vertical-strip path construction, and gluing of noncrossing
vertex-disjoint path blocks into closed noncrossing Hamiltonian tours.

## Main declarations

* `EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_le_shared`,
  `EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_le_of_not_mem`.
* `EuclideanGeometry.PlanarBox.interior`, `EuclideanGeometry.PlanarBox.interior_def`,
  `EuclideanGeometry.PlanarBox.mem_interior_iff`,
  `EuclideanGeometry.PlanarBox.interior_subset`,
  `EuclideanGeometry.PlanarBox.isOpen_interior`,
  `EuclideanGeometry.PlanarBox.interior_eq_interior`,
  `EuclideanGeometry.PlanarBox.measurableSet_interior`,
  `EuclideanGeometry.PlanarBox.interior_nonempty`,
  `EuclideanGeometry.PlanarBox.SharesFullEdge`,
  `EuclideanGeometry.PlanarBox.sharesFullEdge_def`,
  `EuclideanGeometry.PlanarBox.sharesFullEdge_iff`,
  `EuclideanGeometry.PlanarBox.sharesFullEdge_left_iff`,
  `EuclideanGeometry.PlanarBox.sharesFullEdge_right_iff`,
  `EuclideanGeometry.PlanarBox.sharesFullEdge_bottom_iff`,
  `EuclideanGeometry.PlanarBox.sharesFullEdge_top_iff`,
  `EuclideanGeometry.PlanarBox.exists_sharesFullEdge`.
* `EuclideanGeometry.PlanarBox.segmentsNoncrossing_bridges`,
  `EuclideanGeometry.PlanarBox.segmentsNoncrossing_bridge_interior_segment`,
  `EuclideanGeometry.PlanarBox.snocPerm`, `EuclideanGeometry.PlanarBox.extendPathPerm`,
  `EuclideanGeometry.PlanarBox.extendPathPerm_apply`,
  `EuclideanGeometry.PlanarBox.extendPathPerm_zero`,
  `EuclideanGeometry.PlanarBox.extendPathPerm_last`,
  `EuclideanGeometry.PlanarBox.extendPathPerm_castSucc_succ`,
  `EuclideanGeometry.PlanarBox.pathLength_cons_snoc_extendPathPerm`,
  `EuclideanGeometry.PlanarBox.isNoncrossingPath_extend`.
* `EuclideanGeometry.isNoncrossingTour_of_block_equiv`, `EuclideanGeometry.stripPoints`,
  `EuclideanGeometry.stripPoints_def`, `EuclideanGeometry.mem_stripPoints_iff`,
  `EuclideanGeometry.stripPairDist`, `EuclideanGeometry.stripPairDist_def`,
  `EuclideanGeometry.stripPairDist_nonneg`, `EuclideanGeometry.dist_le_stripPairDist`,
  `EuclideanGeometry.exists_stripPairDist_eq`,
  `EuclideanGeometry.stripPairDist_eq_zero_of_card_le_one`, `EuclideanGeometry.stripPathLength`,
  `EuclideanGeometry.stripPathLength_def`, `EuclideanGeometry.stripPathLength_nonneg`,
  `EuclideanGeometry.sum_stripPathLength_le_pathLength`,
  `EuclideanGeometry.exists_ordered_strips_block_path`,
  `EuclideanGeometry.exists_isNoncrossingPath_extend_unitSquare`.

## References

* Bodo Manthey, Jesse van Rhijn, *Approximation Ineffectiveness of a Tour-Untangling Heuristic*,
  arXiv:2302.11264 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set

namespace EuclideanGeometry

/-! ### Private coordinate and separation helpers -/

private noncomputable def coordLinear (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj i).toLinearMap

@[simp]
private lemma coordLinear_apply (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    coordLinear i p = p.ofLp i := rfl

private lemma linearFunctional_combo_eq (u v : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) {a b : ℝ} (hab : a + b = 1) :
    f (a • u + b • v) = f u + b * (f v - f u) ∧
    f (a • u + b • v) = f v - a * (f v - f u) := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact ⟨by rw [show a = 1 - b by linarith]; ring, by rw [show b = 1 - a by linarith]; ring⟩

private lemma linearFunctional_mem_segment_bounds {u v p : EuclideanSpace ℝ (Fin 2)}
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (hp : p ∈ segment ℝ u v) :
    min (f u) (f v) ≤ f p ∧ f p ≤ max (f u) (f v) := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact ⟨Convex.min_le_combo (f u) (f v) ha hb hab, Convex.combo_le_max (f u) (f v) ha hb hab⟩

private lemma endpoint_not_mem_other_edge {c : ℕ} (hc : 2 ≤ c)
    (w : Fin c → EuclideanSpace ℝ (Fin 2)) (hw_inj : Function.Injective w)
    (hw_nc : ∀ j₁ j₂ : Fin (c - 1), j₁ ≠ j₂ →
      SegmentsNoncrossing
        (w ⟨j₁.val, by omega⟩) (w ⟨j₁.val + 1, by omega⟩)
        (w ⟨j₂.val, by omega⟩) (w ⟨j₂.val + 1, by omega⟩))
    (j : Fin (c - 1)) :
    (w ⟨0, by omega⟩ ∉ segment ℝ (w ⟨j.val, by omega⟩) (w ⟨j.val + 1, by omega⟩) ∨ j.val = 0) ∧
    (w ⟨c - 1, by omega⟩ ∉ segment ℝ (w ⟨j.val, by omega⟩) (w ⟨j.val + 1, by omega⟩) ∨
      j.val + 1 = c - 1) := by
  have hj_lt := j.isLt
  have hv : ∀ {a b : ℕ} (ha : a < c) (hb : b < c), w ⟨a, ha⟩ = w ⟨b, hb⟩ → a = b :=
    fun _ _ h ↦ Fin.mk.inj (hw_inj h)
  refine ⟨if hj0 : j.val = 0 then Or.inr hj0 else Or.inl fun hmem ↦ ?_,
    if hje : j.val + 1 = c - 1 then Or.inr hje else Or.inl fun hmem ↦ ?_⟩
  · have hnc := hw_nc ⟨0, by omega⟩ j (fun h ↦ hj0 (congrArg Fin.val h).symm)
    rw [segmentsNoncrossing_iff] at hnc
    have hpair := (hnc ⟨left_mem_segment ℝ _ _, hmem⟩).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
    exact hpair.elim (fun h ↦ hj0 (hv _ _ h).symm) (fun h ↦ by have := hv _ _ h; omega)
  · have hnc := hw_nc j ⟨c - 2, by omega⟩
      (fun h ↦ hje (by have hval : j.val = c - 2 := congrArg Fin.val h; omega))
    rw [segmentsNoncrossing_iff] at hnc
    have hright : w ⟨c - 1, by omega⟩ ∈
        segment ℝ (w ⟨c - 2, by omega⟩) (w ⟨c - 2 + 1, by omega⟩) := by
      rw [show (⟨c - 2 + 1, by omega⟩ : Fin c) = ⟨c - 1, by omega⟩ from
        Fin.ext (by dsimp only; omega)]
      exact right_mem_segment ℝ _ _
    have hpair := (hnc ⟨hmem, hright⟩).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
    exact hpair.elim (fun h ↦ by have := hv _ _ h; omega) (fun h ↦ hje (hv _ _ h).symm)

/-! ### Section 1: Half-Plane and Weak Linear Separation Lemmas -/

section WeakLinearSeparation

/-- Two planar segments sharing an endpoint `u₁` such that a real linear functional `f` satisfies
`f v₁ < f u₁ ≤ f v₂` intersect only at `{u₁}` and are noncrossing. -/
theorem segmentsNoncrossing_of_linearFunctional_le_shared
    {u₁ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hv₁ : f v₁ < f u₁) (hv₂ : f u₁ ≤ f v₂) :
    segment ℝ u₁ v₁ ∩ segment ℝ u₁ v₂ = {u₁} ∧ SegmentsNoncrossing u₁ v₁ u₁ v₂ := by
  have heq : segment ℝ u₁ v₁ ∩ segment ℝ u₁ v₂ = {u₁} := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨⟨a₁, b₁, _, hb₁0, hab₁, rfl⟩, ⟨a₂, b₂, _, hb₂0, hab₂, hp₂⟩⟩
      have hf₁ := (linearFunctional_combo_eq u₁ v₁ f hab₁).1
      have hf₂ := (linearFunctional_combo_eq u₁ v₂ f hab₂).1
      have hfeq := congrArg f hp₂.symm
      have h1 : 0 < f u₁ - f v₁ := sub_pos.mpr hv₁
      have hb₁_ge : 0 ≤ b₁ * (f u₁ - f v₁) := mul_nonneg hb₁0 h1.le
      have hb₂_ge : 0 ≤ b₂ * (f v₂ - f u₁) := mul_nonneg hb₂0 (sub_nonneg.mpr hv₂)
      have hb₁ : b₁ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right h1.ne'
      rw [show a₁ = 1 by linarith, hb₁, one_smul, zero_smul, add_zero]
    · intro hp; rw [hp]; exact ⟨left_mem_segment ℝ u₁ v₁, left_mem_segment ℝ u₁ v₂⟩
  exact ⟨heq, by
    rw [segmentsNoncrossing_iff]; intro p hp; rw [heq, Set.mem_singleton_iff] at hp; simp [hp]⟩

/-- If a real linear functional `f` satisfies `f v₁ < f u₁`, every point `p ∈ segment ℝ u₂ v₂`
satisfies `f u₁ ≤ f p`, and `u₁ ∉ segment ℝ u₂ v₂`, then `segment ℝ u₁ v₁` and `segment ℝ u₂ v₂`
are disjoint and noncrossing. -/
theorem segmentsNoncrossing_of_linearFunctional_le_of_not_mem
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)} (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hv₁ : f v₁ < f u₁) (hseg : ∀ p ∈ segment ℝ u₂ v₂, f u₁ ≤ f p)
    (hu₁ : u₁ ∉ segment ℝ u₂ v₂) :
    segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ = ∅ ∧ SegmentsNoncrossing u₁ v₁ u₂ v₂ := by
  have hemp : segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ = ∅ := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨a₁, b₁, _, hb₁0, hab₁, rfl⟩ hp₂
    have hfp := hseg _ hp₂; have hf₁ := (linearFunctional_combo_eq u₁ v₁ f hab₁).1
    have h1 : 0 < f u₁ - f v₁ := sub_pos.mpr hv₁
    have hb₁ : b₁ = 0 :=
      (mul_eq_zero.mp (le_antisymm (by linarith) (mul_nonneg hb₁0 h1.le))).resolve_right h1.ne'
    exact hu₁ ((show a₁ • u₁ + b₁ • v₁ = u₁ by
      rw [show a₁ = 1 by linarith, hb₁, one_smul, zero_smul, add_zero]) ▸ hp₂)
  exact ⟨hemp, by rw [segmentsNoncrossing_iff]; intro p hp; rw [hemp] at hp; exact hp.elim⟩

private lemma segmentsNoncrossing_of_linearFunctional_le_endpoint
    {yA xA u v : EuclideanSpace ℝ (Fin 2)} (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hyA : f yA < f xA) (hu : f xA ≤ f u) (hv : f xA ≤ f v)
    (hnot : xA ∉ segment ℝ u v ∨ xA = u ∨ xA = v) : SegmentsNoncrossing yA xA u v := by
  rcases hnot with hnot | rfl | rfl
  · exact (segmentsNoncrossing_of_linearFunctional_le_of_not_mem f hyA
      (fun p hp ↦ (le_min hu hv).trans (linearFunctional_mem_segment_bounds f hp).1)
      hnot).2.swap_left
  · exact (segmentsNoncrossing_of_linearFunctional_le_shared f hyA hv).2.swap_left
  · exact (segmentsNoncrossing_of_linearFunctional_le_shared f hyA hu).2.swap_left.swap_right

private lemma segmentsNoncrossing_of_linearFunctional_lt_le_lt_ne
    {yA xA xC yC : EuclideanSpace ℝ (Fin 2)} (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hyA : f yA < f xA) (hAC : f xA ≤ f xC) (hyC : f xC < f yC) (hxAC : xA ≠ xC) :
    segment ℝ yA xA ∩ segment ℝ yC xC = ∅ ∧ SegmentsNoncrossing yA xA yC xC := by
  have h := segmentsNoncrossing_of_linearFunctional_le_of_not_mem (u₁ := xA) (v₁ := yA)
    (u₂ := xC) (v₂ := yC) f hyA
    (fun p hp ↦ hAC.trans ((min_eq_left hyC.le) ▸ (linearFunctional_mem_segment_bounds f hp).1))
    (fun hxA_mem ↦ by
      rcases hxA_mem with ⟨a₂, b₂, _, hb₂0, hab₂, hp₂⟩
      have hf₂ := (linearFunctional_combo_eq xC yC f hab₂).1
      have hfeq := congrArg f hp₂
      have h2 : 0 < f yC - f xC := sub_pos.mpr hyC
      have hb₂ : b₂ = 0 :=
        (mul_eq_zero.mp (le_antisymm (by linarith) (mul_nonneg hb₂0 h2.le))).resolve_right h2.ne'
      exact hxAC (hp₂.symm.trans (by
        rw [show a₂ = 1 by linarith, hb₂, one_smul, zero_smul, add_zero])))
  rw [segment_symm ℝ xA yA, segment_symm ℝ xC yC] at h
  exact ⟨h.1, h.2.swap_left.swap_right⟩

end WeakLinearSeparation

/-! ### Section 2: Axis-Aligned Rectangle Interior and Full-Edge Adjacency -/

section RectInteriorAndAdjacency

/-- The open interior `(R.xMin, R.xMax) × (R.yMin, R.yMax)` of an axis-aligned rectangle. -/
def PlanarBox.interior (R : PlanarBox) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo R.xMin R.xMax ∧ p 1 ∈ Set.Ioo R.yMin R.yMax}

/-- Definitional unfolding of `EuclideanGeometry.PlanarBox.interior`. -/
theorem PlanarBox.interior_def (R : PlanarBox) :
    R.interior = {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Set.Ioo R.xMin R.xMax ∧ p 1 ∈ Set.Ioo R.yMin R.yMax} := rfl

/-- Membership characterization for `EuclideanGeometry.PlanarBox.interior`. -/
@[simp, grind =]
theorem PlanarBox.mem_interior_iff {R : PlanarBox} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ R.interior ↔ p 0 ∈ Set.Ioo R.xMin R.xMax ∧ p 1 ∈ Set.Ioo R.yMin R.yMax := Iff.rfl

/-- The open interior of `R` is contained in `R`. -/
theorem PlanarBox.interior_subset (R : PlanarBox) :
    R.interior ⊆ (R : Set (EuclideanSpace ℝ (Fin 2))) := fun _ hp ↦ by
  rw [SetLike.mem_coe, PlanarBox.mem_iff]; rw [PlanarBox.mem_interior_iff] at hp
  exact ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩

/-- The interior of every `PlanarBox` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem PlanarBox.isOpen_interior (R : PlanarBox) : IsOpen R.interior := by
  rw [show R.interior = ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Set.Ioo R.xMin R.xMax) ∩
    ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Set.Ioo R.yMin R.yMax) by ext p; simp]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- The interior of every `PlanarBox` is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem PlanarBox.measurableSet_interior (R : PlanarBox) : MeasurableSet R.interior :=
  R.isOpen_interior.measurableSet

/-- Every `PlanarBox` has a nonempty open interior. -/
theorem PlanarBox.interior_nonempty (R : PlanarBox) : R.interior.Nonempty := by
  refine ⟨WithLp.toLp 2 ![(R.xMin + R.xMax) / 2, (R.yMin + R.yMax) / 2], ?_⟩
  rw [PlanarBox.mem_interior_iff]; simp only [Set.mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [R.hx, R.hy]

/-- Predicate expressing that rectangle `A` borders rectangle `B` externally along the full
boundary edge `e` of `B`. -/
def PlanarBox.SharesFullEdge (A B : PlanarBox) (e : RectEdge) : Prop :=
  match e with
  | .left => A.xMax = B.xMin ∧ A.yMin = B.yMin ∧ A.yMax = B.yMax
  | .right => A.xMin = B.xMax ∧ A.yMin = B.yMin ∧ A.yMax = B.yMax
  | .bottom => A.yMax = B.yMin ∧ A.xMin = B.xMin ∧ A.xMax = B.xMax
  | .top => A.yMin = B.yMax ∧ A.xMin = B.xMin ∧ A.xMax = B.xMax

/-- Definitional unfolding of `EuclideanGeometry.PlanarBox.SharesFullEdge`. -/
theorem PlanarBox.sharesFullEdge_def (A B : PlanarBox) (e : RectEdge) :
    A.SharesFullEdge B e ↔ match e with
      | .left => A.xMax = B.xMin ∧ A.yMin = B.yMin ∧ A.yMax = B.yMax
      | .right => A.xMin = B.xMax ∧ A.yMin = B.yMin ∧ A.yMax = B.yMax
      | .bottom => A.yMax = B.yMin ∧ A.xMin = B.xMin ∧ A.xMax = B.xMax
      | .top => A.yMin = B.yMax ∧ A.xMin = B.xMin ∧ A.xMax = B.xMax := Iff.rfl

/-- Characterization of `EuclideanGeometry.PlanarBox.SharesFullEdge`. -/
@[simp, grind =]
theorem PlanarBox.sharesFullEdge_iff {A B : PlanarBox} {e : RectEdge} :
    A.SharesFullEdge B e ↔ match e with
      | .left => A.xMax = B.xMin ∧ A.yMin = B.yMin ∧ A.yMax = B.yMax
      | .right => A.xMin = B.xMax ∧ A.yMin = B.yMin ∧ A.yMax = B.yMax
      | .bottom => A.yMax = B.yMin ∧ A.xMin = B.xMin ∧ A.xMax = B.xMax
      | .top => A.yMin = B.yMax ∧ A.xMin = B.xMin ∧ A.xMax = B.xMax := Iff.rfl

/-- Every `PlanarBox` admits an adjacent rectangle bordering it externally along any
prescribed boundary edge `e`, with nonempty set difference `A \ B`. -/
theorem PlanarBox.exists_sharesFullEdge (B : PlanarBox) (e : RectEdge) :
    ∃ A : PlanarBox, A.SharesFullEdge B e ∧
      ((A : Set (EuclideanSpace ℝ (Fin 2))) \
        (B : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  have mkW : ∀ (xMin xMax yMin yMax : ℝ) (hx : xMin < xMax) (hy : yMin < yMax)
      (hsh : PlanarBox.SharesFullEdge ⟨xMin, xMax, yMin, yMax, hx, hy⟩ B e)
      (x y : ℝ), x ∈ Set.Icc xMin xMax → y ∈ Set.Icc yMin yMax →
      (x ∉ Set.Icc B.xMin B.xMax ∨ y ∉ Set.Icc B.yMin B.yMax) →
      ∃ A' : PlanarBox, A'.SharesFullEdge B e ∧
        ((A' : Set (EuclideanSpace ℝ (Fin 2))) \
          (B : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    fun xMin xMax yMin yMax hx hy hsh x y hxi hyi hnot ↦
      ⟨⟨xMin, xMax, yMin, yMax, hx, hy⟩, hsh, WithLp.toLp 2 ![x, y],
        by rw [SetLike.mem_coe, PlanarBox.mem_iff]; simpa using ⟨hxi, hyi⟩,
        fun h ↦ by
          rw [SetLike.mem_coe, PlanarBox.mem_iff] at h
          rcases hnot with h1 | h2
          · exact h1 (by simpa using h.1)
          · exact h2 (by simpa using h.2)⟩
  cases e
  · exact mkW (B.xMin - 1) B.xMin B.yMin B.yMax (by linarith) B.hy (by simp)
      (B.xMin - 1 / 2) B.yMin ⟨by linarith, by linarith⟩ ⟨le_rfl, B.hy.le⟩
      (Or.inl fun h ↦ by linarith [h.1])
  · exact mkW B.xMax (B.xMax + 1) B.yMin B.yMax (by linarith) B.hy (by simp)
      (B.xMax + 1 / 2) B.yMin ⟨by linarith, by linarith⟩ ⟨le_rfl, B.hy.le⟩
      (Or.inl fun h ↦ by linarith [h.2])
  · exact mkW B.xMin B.xMax (B.yMin - 1) B.yMin B.hx (by linarith) (by simp)
      B.xMin (B.yMin - 1 / 2) ⟨le_rfl, B.hx.le⟩ ⟨by linarith, by linarith⟩
      (Or.inr fun h ↦ by linarith [h.1])
  · exact mkW B.xMin B.xMax B.yMax (B.yMax + 1) B.hx (by linarith) (by simp)
      B.xMin (B.yMax + 1 / 2) ⟨le_rfl, B.hx.le⟩ ⟨by linarith, by linarith⟩
      (Or.inr fun h ↦ by linarith [h.2])

end RectInteriorAndAdjacency

/-! ### Section 3: Rectangular Path Extension -/

section RectangularPathExtension

private lemma mem_diff_sharesFullEdge {A B : PlanarBox} {e : RectEdge}
    (hA : A.SharesFullEdge B e) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2)))) :
    match e with
    | .left => y.ofLp 0 < B.xMin ∧ y.ofLp 1 ∈ Set.Icc B.yMin B.yMax
    | .right => B.xMax < y.ofLp 0 ∧ y.ofLp 1 ∈ Set.Icc B.yMin B.yMax
    | .bottom => y.ofLp 1 < B.yMin ∧ y.ofLp 0 ∈ Set.Icc B.xMin B.xMax
    | .top => B.yMax < y.ofLp 1 ∧ y.ofLp 0 ∈ Set.Icc B.xMin B.xMax := by
  rcases hy with ⟨hyA, hyB⟩
  rw [SetLike.mem_coe, PlanarBox.mem_iff] at hyA hyB
  rw [PlanarBox.sharesFullEdge_iff] at hA
  cases e <;> dsimp only at hA ⊢
  · exact ⟨lt_of_not_ge fun hle ↦ hyB ⟨⟨hle, (hyA.1.2.trans_eq hA.1).trans B.hx.le⟩,
      hA.2.1 ▸ hA.2.2 ▸ hyA.2⟩, hA.2.1 ▸ hA.2.2 ▸ hyA.2⟩
  · exact ⟨lt_of_not_ge fun hle ↦ hyB ⟨⟨B.hx.le.trans (hA.1 ▸ hyA.1.1), hle⟩,
      hA.2.1 ▸ hA.2.2 ▸ hyA.2⟩, hA.2.1 ▸ hA.2.2 ▸ hyA.2⟩
  · exact ⟨lt_of_not_ge fun hle ↦ hyB ⟨hA.2.1 ▸ hA.2.2 ▸ hyA.1,
      ⟨hle, (hyA.2.2.trans_eq hA.1).trans B.hy.le⟩⟩, hA.2.1 ▸ hA.2.2 ▸ hyA.1⟩
  · exact ⟨lt_of_not_ge fun hle ↦ hyB ⟨hA.2.1 ▸ hA.2.2 ▸ hyA.1,
      ⟨B.hy.le.trans (hA.1 ▸ hyA.2.1), hle⟩⟩, hA.2.1 ▸ hA.2.2 ▸ hyA.1⟩

private lemma segmentsNoncrossing_bridges_horiz_vert
    {yH yV xH xV : EuclideanSpace ℝ (Fin 2)} {x₀ y₀ sx sy : ℝ}
    (hxH0 : sx * (x₀ - xH.ofLp 0) > 0) (hxH1 : sy * (y₀ - xH.ofLp 1) > 0)
    (hxV0 : sx * (x₀ - xV.ofLp 0) > 0) (hxV1 : sy * (y₀ - xV.ofLp 1) > 0)
    (hyH0 : sx * (yH.ofLp 0 - x₀) ≤ 0) (hyH1 : sy * (yH.ofLp 1 - y₀) > 0)
    (hyV0 : sx * (yV.ofLp 0 - x₀) > 0) (hyV1 : sy * (yV.ofLp 1 - y₀) ≤ 0)
    (hd0 : sx * (x₀ - xV.ofLp 0) ≤ sx * (x₀ - xH.ofLp 0))
    (hd1 : sy * (y₀ - xH.ofLp 1) ≤ sy * (y₀ - xV.ofLp 1))
    (hxHV : xH ≠ xV) :
    segment ℝ yH xH ∩ segment ℝ yV xV = ∅ ∧ SegmentsNoncrossing yH xH yV xV := by
  let α : ℝ := sy * (y₀ - xV.ofLp 1); let β : ℝ := sx * (x₀ - xV.ofLp 0)
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (α * sx) • coordLinear 0 - (β * sy) • coordLinear 1
  let c : ℝ := α * sx * x₀ - β * sy * y₀
  have hφ : ∀ p : EuclideanSpace ℝ (Fin 2),
      f p - c = α * sx * (p.ofLp 0 - x₀) - β * sy * (p.ofLp 1 - y₀) := fun p ↦ by
    simp only [f, c, LinearMap.sub_apply, LinearMap.smul_apply, coordLinear_apply, smul_eq_mul]
    ring
  have hφ_xV : f xV - c = 0 := by rw [hφ]; dsimp only [α, β]; ring
  have hφ_yV : 0 < f yV - c := by
    rw [hφ]; have := mul_pos hxV1 hyV0; have := mul_nonpos_of_nonneg_of_nonpos hxV0.le hyV1
    linarith [show α * sx * (yV.ofLp 0 - x₀) = α * (sx * (yV.ofLp 0 - x₀)) by ring,
      show β * sy * (yV.ofLp 1 - y₀) = β * (sy * (yV.ofLp 1 - y₀)) by ring]
  have hφ_yH : f yH - c < 0 := by
    rw [hφ]; have := mul_nonpos_of_nonneg_of_nonpos hxV1.le hyH0; have := mul_pos hxV0 hyH1
    linarith [show α * sx * (yH.ofLp 0 - x₀) = α * (sx * (yH.ofLp 0 - x₀)) by ring,
      show β * sy * (yH.ofLp 1 - y₀) = β * (sy * (yH.ofLp 1 - y₀)) by ring]
  have hφ_xH : f xH - c < 0 := by
    rw [show f xH - c = α * (sx * (xH.ofLp 0 - xV.ofLp 0)) +
      β * (sy * (xV.ofLp 1 - xH.ofLp 1)) by rw [hφ]; dsimp only [α, β]; ring]
    have hle0 : sx * (xH.ofLp 0 - xV.ofLp 0) ≤ 0 := by linarith
    have hle1 : sy * (xV.ofLp 1 - xH.ofLp 1) ≤ 0 := by linarith
    have hne : xH.ofLp 0 ≠ xV.ofLp 0 ∨ xH.ofLp 1 ≠ xV.ofLp 1 := by
      by_contra h; push Not at h
      exact hxHV (PiLp.ext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hsx : sx ≠ 0 := fun h ↦ by rw [h, zero_mul] at hxH0; exact lt_irrefl 0 hxH0
    have hsy : sy ≠ 0 := fun h ↦ by rw [h, zero_mul] at hxH1; exact lt_irrefl 0 hxH1
    rcases hne with h0 | h1
    · linarith [mul_neg_of_pos_of_neg hxV1
          (lt_of_le_of_ne hle0 (mul_ne_zero hsx (sub_ne_zero.mpr h0))),
        mul_nonpos_of_nonneg_of_nonpos hxV0.le hle1]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hxV1.le hle0,
        mul_neg_of_pos_of_neg hxV0
          (lt_of_le_of_ne hle1 (mul_ne_zero hsy (sub_ne_zero.mpr h1.symm)))]
  exact segmentsNoncrossing_of_linearFunctional_lt f (by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)

/-- **Rectangular bridge-bridge separation**: two bridge segments exiting the interior of `B`
through closest interior points `xA ≠ xC` to distinct boundary edges `eA ≠ eC` into adjacent
rectangles `A` and `C` are disjoint and noncrossing. -/
theorem PlanarBox.segmentsNoncrossing_bridges
    (B : PlanarBox) {A C : PlanarBox} {eA eC : RectEdge} (he : eA ≠ eC)
    (hA : A.SharesFullEdge B eA) (hC : C.SharesFullEdge B eC)
    {yA yC xA xC : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hyC : yC ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hxA : xA ∈ B.interior) (hxC : xC ∈ B.interior) (hxAC : xA ≠ xC)
    (hdA : Metric.infDist xA (B.edgeSet eA) ≤ Metric.infDist xC (B.edgeSet eA))
    (hdC : Metric.infDist xC (B.edgeSet eC) ≤ Metric.infDist xA (B.edgeSet eC)) :
    segment ℝ yA xA ∩ segment ℝ yC xC = ∅ ∧ SegmentsNoncrossing yA xA yC xC := by
  rw [B.infDist_edgeSet (B.interior_subset hxA) eA,
    B.infDist_edgeSet (B.interior_subset hxC) eA] at hdA
  rw [B.infDist_edgeSet (B.interior_subset hxC) eC,
    B.infDist_edgeSet (B.interior_subset hxA) eC] at hdC
  rw [PlanarBox.mem_interior_iff] at hxA hxC
  have dyA := mem_diff_sharesFullEdge hA hyA; have dyC := mem_diff_sharesFullEdge hC hyC
  have flip : ∀ {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)},
      segment ℝ u₂ v₂ ∩ segment ℝ u₁ v₁ = ∅ ∧ SegmentsNoncrossing u₂ v₂ u₁ v₁ →
      segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ = ∅ ∧ SegmentsNoncrossing u₁ v₁ u₂ v₂ :=
    fun h ↦ ⟨Set.inter_comm _ _ ▸ h.1, h.2.symm⟩
  let hv := @segmentsNoncrossing_bridges_horiz_vert
  cases eA <;> cases eC <;> dsimp only at hdA hdC dyA dyC
  · exact absurd rfl he
  · exact segmentsNoncrossing_of_linearFunctional_lt_le_lt_ne (coordLinear 0)
      (dyA.1.trans hxA.1.1) (by simp only [coordLinear_apply]; linarith)
      (hxC.1.2.trans dyC.1) hxAC
  · exact flip (hv (x₀ := B.xMin) (y₀ := B.yMin) (sx := -1) (sy := -1)
      (by linarith [hxC.1.1]) (by linarith [hxC.2.1]) (by linarith [hxA.1.1])
      (by linarith [hxA.2.1]) (by linarith [dyC.2.1]) (by linarith [dyC.1])
      (by linarith [dyA.1]) (by linarith [dyA.2.1]) (by linarith) (by linarith) hxAC.symm)
  · exact flip (hv (x₀ := B.xMin) (y₀ := B.yMax) (sx := -1) (sy := 1)
      (by linarith [hxC.1.1]) (by linarith [hxC.2.2]) (by linarith [hxA.1.1])
      (by linarith [hxA.2.2]) (by linarith [dyC.2.1]) (by linarith [dyC.1])
      (by linarith [dyA.1]) (by linarith [dyA.2.2]) (by linarith) (by linarith) hxAC.symm)
  · exact flip (segmentsNoncrossing_of_linearFunctional_lt_le_lt_ne (coordLinear 0)
      (dyC.1.trans hxC.1.1) (by simp only [coordLinear_apply]; linarith)
      (hxA.1.2.trans dyA.1) hxAC.symm)
  · exact absurd rfl he
  · exact flip (hv (x₀ := B.xMax) (y₀ := B.yMin) (sx := 1) (sy := -1)
      (by linarith [hxC.1.2]) (by linarith [hxC.2.1]) (by linarith [hxA.1.2])
      (by linarith [hxA.2.1]) (by linarith [dyC.2.2]) (by linarith [dyC.1])
      (by linarith [dyA.1]) (by linarith [dyA.2.1]) (by linarith) (by linarith) hxAC.symm)
  · exact flip (hv (x₀ := B.xMax) (y₀ := B.yMax) (sx := 1) (sy := 1)
      (by linarith [hxC.1.2]) (by linarith [hxC.2.2]) (by linarith [hxA.1.2])
      (by linarith [hxA.2.2]) (by linarith [dyC.2.2]) (by linarith [dyC.1])
      (by linarith [dyA.1]) (by linarith [dyA.2.2]) (by linarith) (by linarith) hxAC.symm)
  · exact hv (x₀ := B.xMin) (y₀ := B.yMin) (sx := -1) (sy := -1)
      (by linarith [hxA.1.1]) (by linarith [hxA.2.1]) (by linarith [hxC.1.1])
      (by linarith [hxC.2.1]) (by linarith [dyA.2.1]) (by linarith [dyA.1])
      (by linarith [dyC.1]) (by linarith [dyC.2.1]) (by linarith) (by linarith) hxAC
  · exact hv (x₀ := B.xMax) (y₀ := B.yMin) (sx := 1) (sy := -1)
      (by linarith [hxA.1.2]) (by linarith [hxA.2.1]) (by linarith [hxC.1.2])
      (by linarith [hxC.2.1]) (by linarith [dyA.2.2]) (by linarith [dyA.1])
      (by linarith [dyC.1]) (by linarith [dyC.2.1]) (by linarith) (by linarith) hxAC
  · exact absurd rfl he
  · exact segmentsNoncrossing_of_linearFunctional_lt_le_lt_ne (coordLinear 1)
      (dyA.1.trans hxA.2.1) (by simp only [coordLinear_apply]; linarith)
      (hxC.2.2.trans dyC.1) hxAC
  · exact hv (x₀ := B.xMin) (y₀ := B.yMax) (sx := -1) (sy := 1)
      (by linarith [hxA.1.1]) (by linarith [hxA.2.2]) (by linarith [hxC.1.1])
      (by linarith [hxC.2.2]) (by linarith [dyA.2.1]) (by linarith [dyA.1])
      (by linarith [dyC.1]) (by linarith [dyC.2.2]) (by linarith) (by linarith) hxAC
  · exact hv (x₀ := B.xMax) (y₀ := B.yMax) (sx := 1) (sy := 1)
      (by linarith [hxA.1.2]) (by linarith [hxA.2.2]) (by linarith [hxC.1.2])
      (by linarith [hxC.2.2]) (by linarith [dyA.2.2]) (by linarith [dyA.1])
      (by linarith [dyC.1]) (by linarith [dyC.2.2]) (by linarith) (by linarith) hxAC
  · exact flip (segmentsNoncrossing_of_linearFunctional_lt_le_lt_ne (coordLinear 1)
      (dyC.1.trans hxC.2.1) (by simp only [coordLinear_apply]; linarith)
      (hxA.2.2.trans dyA.1) hxAC.symm)
  · exact absurd rfl he

/-- A bridge segment `[yA, xA]` from `yA ∈ A \ B` to an interior point `xA ∈ B.interior`
minimizing distance to `B.edgeSet eA` does not cross any interior segment `[u, v]` of `B`
whose endpoints lie at least as far from `B.edgeSet eA` (provided `xA ∉ [u, v]` whenever `xA`
is neither `u` nor `v`). -/
theorem PlanarBox.segmentsNoncrossing_bridge_interior_segment
    (B : PlanarBox) {A : PlanarBox} {eA : RectEdge}
    (hA : A.SharesFullEdge B eA)
    {yA xA u v : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hxA : xA ∈ B.interior) (hu : u ∈ B.interior) (hv : v ∈ B.interior)
    (hdu : Metric.infDist xA (B.edgeSet eA) ≤ Metric.infDist u (B.edgeSet eA))
    (hdv : Metric.infDist xA (B.edgeSet eA) ≤ Metric.infDist v (B.edgeSet eA))
    (hnot : xA ∉ segment ℝ u v ∨ xA = u ∨ xA = v) :
    SegmentsNoncrossing yA xA u v := by
  rw [B.infDist_edgeSet (B.interior_subset hxA) eA,
    B.infDist_edgeSet (B.interior_subset hu) eA] at hdu
  rw [B.infDist_edgeSet (B.interior_subset hxA) eA,
    B.infDist_edgeSet (B.interior_subset hv) eA] at hdv
  rw [PlanarBox.mem_interior_iff] at hxA
  have dyA := mem_diff_sharesFullEdge hA hyA
  cases eA <;> dsimp only at hdu hdv dyA
  · exact segmentsNoncrossing_of_linearFunctional_le_endpoint (coordLinear 0) (dyA.1.trans hxA.1.1)
      (by simp only [coordLinear_apply]; linarith) (by simp only [coordLinear_apply]; linarith) hnot
  · exact segmentsNoncrossing_of_linearFunctional_le_endpoint (-coordLinear 0)
      (neg_lt_neg (hxA.1.2.trans dyA.1))
      (by simp only [LinearMap.neg_apply, coordLinear_apply]; linarith)
      (by simp only [LinearMap.neg_apply, coordLinear_apply]; linarith) hnot
  · exact segmentsNoncrossing_of_linearFunctional_le_endpoint (coordLinear 1) (dyA.1.trans hxA.2.1)
      (by simp only [coordLinear_apply]; linarith) (by simp only [coordLinear_apply]; linarith) hnot
  · exact segmentsNoncrossing_of_linearFunctional_le_endpoint (-coordLinear 1)
      (neg_lt_neg (hxA.2.2.trans dyA.1))
      (by simp only [LinearMap.neg_apply, coordLinear_apply]; linarith)
      (by simp only [LinearMap.neg_apply, coordLinear_apply]; linarith) hnot

/-- Auxiliary permutation lifting `σ : Equiv.Perm (Fin (m + 2))` to `Equiv.Perm (Fin (m + 3))`
by fixing `Fin.last (m + 2)`. -/
def PlanarBox.snocPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) : Equiv.Perm (Fin (m + 3)) where
  toFun := Fin.lastCases (Fin.last (m + 2)) (fun j ↦ (σ j).castSucc)
  invFun := Fin.lastCases (Fin.last (m + 2)) (fun j ↦ (σ.symm j).castSucc)
  left_inv k := by refine Fin.lastCases ?_ ?_ k <;> simp
  right_inv k := by refine Fin.lastCases ?_ ?_ k <;> simp

@[simp]
theorem PlanarBox.snocPerm_last {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) :
    PlanarBox.snocPerm σ (Fin.last (m + 2)) = Fin.last (m + 2) := by
  simp [PlanarBox.snocPerm]

@[simp]
theorem PlanarBox.snocPerm_castSucc {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (j : Fin (m + 2)) : PlanarBox.snocPerm σ j.castSucc = (σ j).castSucc := by
  simp [PlanarBox.snocPerm]

/-- Extension of a permutation `σ : Equiv.Perm (Fin (m + 2))` to `Equiv.Perm (Fin (m + 4))`
fixing `0` and `Fin.last (m + 3)` and applying `σ` on the interior block `1, ..., m + 2`. -/
def PlanarBox.extendPathPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) :
    Equiv.Perm (Fin (m + 4)) where
  toFun := Fin.cases 0 (fun k ↦ (PlanarBox.snocPerm σ k).succ)
  invFun := Fin.cases 0 (fun k ↦ ((PlanarBox.snocPerm σ).symm k).succ)
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

/-- Pointwise evaluation formula for `EuclideanGeometry.PlanarBox.extendPathPerm`. -/
theorem PlanarBox.extendPathPerm_apply {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (i : Fin (m + 4)) : PlanarBox.extendPathPerm σ i =
      Fin.cases 0 (fun k ↦ (PlanarBox.snocPerm σ k).succ) i := rfl

@[simp]
theorem PlanarBox.extendPathPerm_zero {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) :
    PlanarBox.extendPathPerm σ 0 = 0 := rfl

@[simp]
theorem PlanarBox.extendPathPerm_last {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) :
    PlanarBox.extendPathPerm σ (Fin.last (m + 3)) = Fin.last (m + 3) := by
  rw [show Fin.last (m + 3) = (Fin.last (m + 2)).succ from rfl]
  change (PlanarBox.snocPerm σ (Fin.last (m + 2))).succ = Fin.last (m + 3)
  rw [PlanarBox.snocPerm_last]; rfl

@[simp]
theorem PlanarBox.extendPathPerm_castSucc_succ {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (j : Fin (m + 2)) : PlanarBox.extendPathPerm σ j.castSucc.succ = (σ j).castSucc.succ := by
  simp [PlanarBox.extendPathPerm]

private def midIdx {m : ℕ} (j : Fin (m + 2)) : Fin (m + 4) := j.castSucc.succ

/-- Exact open path length of the extended configuration `Fin.cons yA (Fin.snoc z yC)` under
`PlanarBox.extendPathPerm σ`. -/
theorem PlanarBox.pathLength_cons_snoc_extendPathPerm {m : ℕ}
    (yA yC : EuclideanSpace ℝ (Fin 2)) (z : Fin (m + 2) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (m + 2))) :
    pathLength (Fin.cons yA (Fin.snoc z yC)) (PlanarBox.extendPathPerm σ) =
      dist yA (z (σ 0)) + pathLength z σ + dist (z (σ (Fin.last (m + 1)))) yC := by
  let w : Fin (m + 4) → EuclideanSpace ℝ (Fin 2) := Fin.cons yA (Fin.snoc z yC)
  let τ := PlanarBox.extendPathPerm σ
  have hw0 : w (τ 0) = yA := by simp [w, τ]
  have hwLast : w (τ (Fin.last (m + 3))) = yC := by
    rw [PlanarBox.extendPathPerm_last,
      show Fin.last (m + 3) = (Fin.last (m + 2)).succ from rfl]
    simp only [w, Fin.cons_succ, Fin.snoc_last]
  have hwMid : ∀ j : Fin (m + 2), w (τ (midIdx j)) = z (σ j) := fun j ↦ by
    dsimp only [midIdx]; rw [PlanarBox.extendPathPerm_castSucc_succ]; simp [w]
  rw [pathLength_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  change dist (w (τ (0 : Fin (m + 3)).castSucc)) (w (τ (0 : Fin (m + 3)).succ)) +
    ((∑ j : Fin (m + 1), dist (w (τ (j.castSucc : Fin (m + 2)).succ.castSucc))
      (w (τ (j.castSucc : Fin (m + 2)).succ.succ))) +
      dist (w (τ (Fin.last (m + 2)).castSucc)) (w (τ (Fin.last (m + 2)).succ))) = _
  rw [show (0 : Fin (m + 3)).castSucc = (0 : Fin (m + 4)) from rfl,
    show (0 : Fin (m + 3)).succ = midIdx 0 from rfl,
    show (Fin.last (m + 2)).castSucc = midIdx (Fin.last (m + 1)) from rfl,
    show (Fin.last (m + 2)).succ = Fin.last (m + 3) from rfl,
    hw0, hwMid, hwMid, hwLast, pathLength_def,
    show ∑ j : Fin (m + 1), dist (w (τ (j.castSucc : Fin (m + 2)).succ.castSucc))
      (w (τ (j.castSucc : Fin (m + 2)).succ.succ)) =
        ∑ j : Fin (m + 1), dist (z (σ j.castSucc)) (z (σ j.succ)) from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show (j.castSucc : Fin (m + 2)).succ.castSucc = midIdx j.castSucc from rfl,
          show (j.castSucc : Fin (m + 2)).succ.succ = midIdx j.succ from rfl, hwMid, hwMid]]
  ring

private lemma isNoncrossingPath_extend_ordered {m : ℕ}
    (B : PlanarBox) {A C : PlanarBox} {eA eC : RectEdge}
    (he : eA ≠ eC) (hA : A.SharesFullEdge B eA) (hC : C.SharesFullEdge B eC)
    {yA yC : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hyC : yC ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (z : Fin (m + 2) → EuclideanSpace ℝ (Fin 2)) (hz : ∀ i, z i ∈ B.interior)
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : IsNoncrossingPath z σ)
    (hdA : ∀ j, Metric.infDist (z (σ 0)) (B.edgeSet eA) ≤ Metric.infDist (z j) (B.edgeSet eA))
    (hdC : ∀ j, Metric.infDist (z (σ (Fin.last (m + 1)))) (B.edgeSet eC) ≤
      Metric.infDist (z j) (B.edgeSet eC))
    {e₁ e₂ : Fin (m + 3)} (hlt : e₁ < e₂) :
    SegmentsNoncrossing
      ((Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) yA (Fin.snoc z yC))
        (PlanarBox.extendPathPerm σ e₁.castSucc))
      ((Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) yA (Fin.snoc z yC))
        (PlanarBox.extendPathPerm σ e₁.succ))
      ((Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) yA (Fin.snoc z yC))
        (PlanarBox.extendPathPerm σ e₂.castSucc))
      ((Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) yA (Fin.snoc z yC))
        (PlanarBox.extendPathPerm σ e₂.succ)) := by
  let w : Fin (m + 4) → EuclideanSpace ℝ (Fin 2) := Fin.cons yA (Fin.snoc z yC)
  let τ := PlanarBox.extendPathPerm σ
  change SegmentsNoncrossing (w (τ e₁.castSucc)) (w (τ e₁.succ))
    (w (τ e₂.castSucc)) (w (τ e₂.succ))
  have hw0 : w (τ 0) = yA := by simp [w, τ]
  have hwLast : w (τ (Fin.last (m + 3))) = yC := by
    rw [PlanarBox.extendPathPerm_last,
      show Fin.last (m + 3) = (Fin.last (m + 2)).succ from rfl]
    simp only [w, Fin.cons_succ, Fin.snoc_last]
  have hwMid : ∀ j : Fin (m + 2), w (τ (midIdx j)) = z (σ j) := fun j ↦ by
    dsimp only [midIdx]; rw [PlanarBox.extendPathPerm_castSucc_succ]; simp [w]
  have hend := fun j : Fin (m + 1) ↦ endpoint_not_mem_other_edge (by omega)
    (fun i : Fin (m + 2) ↦ z (σ i)) (hσ.1.comp σ.injective) hσ.2 j
  have hmc : ∀ j : Fin (m + 1),
      (j.castSucc : Fin (m + 2)).succ.castSucc = midIdx j.castSucc := fun _ ↦ rfl
  have hms : ∀ j : Fin (m + 1), (j.castSucc : Fin (m + 2)).succ.succ = midIdx j.succ := fun _ ↦ rfl
  revert hlt
  refine Fin.cases (motive := fun e : Fin (m + 3) ↦ e < e₂ →
      SegmentsNoncrossing (w (τ e.castSucc)) (w (τ e.succ))
        (w (τ e₂.castSucc)) (w (τ e₂.succ))) ?_ ?_ e₁
  · intro hlt0; obtain ⟨k₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt0)
    refine Fin.lastCases (motive := fun k : Fin (m + 2) ↦
        SegmentsNoncrossing (w (τ (0 : Fin (m + 3)).castSucc)) (w (τ (0 : Fin (m + 3)).succ))
          (w (τ k.succ.castSucc)) (w (τ k.succ.succ))) ?_ ?_ k₂
    · rw [show (0 : Fin (m + 3)).castSucc = (0 : Fin (m + 4)) from rfl,
        show (0 : Fin (m + 3)).succ = midIdx 0 from rfl,
        show (Fin.last (m + 1)).succ.castSucc = midIdx (Fin.last (m + 1)) from rfl,
        show (Fin.last (m + 1)).succ.succ = Fin.last (m + 3) from rfl, hw0, hwMid, hwMid, hwLast]
      exact (B.segmentsNoncrossing_bridges he hA hC hyA hyC (hz _) (hz _)
        (hσ.1.ne (σ.injective.ne (by simp [Fin.ext_iff]))) (hdA _) (hdC _)).2.swap_right
    · intro j₂; rw [show (0 : Fin (m + 3)).castSucc = (0 : Fin (m + 4)) from rfl,
        show (0 : Fin (m + 3)).succ = midIdx 0 from rfl, hmc j₂, hms j₂, hw0, hwMid, hwMid, hwMid]
      refine B.segmentsNoncrossing_bridge_interior_segment hA hyA
        (hz _) (hz _) (hz _) (hdA _) (hdA _) ?_
      rcases (hend j₂).1 with hnot | hj0
      · exact Or.inl hnot
      · rw [show j₂.castSucc = 0 from Fin.ext hj0]; exact Or.inr (Or.inl rfl)
  · intro k₁ hlt1
    obtain ⟨k₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_trans (Fin.succ_pos k₁) hlt1))
    have hk12 : k₁ < k₂ := Fin.succ_lt_succ_iff.mp hlt1
    obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_of_lt_of_le hk12 (Fin.le_last k₂)))
    revert hk12
    refine Fin.lastCases (motive := fun k : Fin (m + 2) ↦ j₁.castSucc < k →
        SegmentsNoncrossing (w (τ (j₁.castSucc : Fin (m + 2)).succ.castSucc))
          (w (τ (j₁.castSucc : Fin (m + 2)).succ.succ))
          (w (τ k.succ.castSucc)) (w (τ k.succ.succ))) ?_ ?_ k₂
    · intro _; rw [hmc j₁, hms j₁,
        show (Fin.last (m + 1)).succ.castSucc = midIdx (Fin.last (m + 1)) from rfl,
        show (Fin.last (m + 1)).succ.succ = Fin.last (m + 3) from rfl, hwMid, hwMid, hwMid, hwLast]
      refine (B.segmentsNoncrossing_bridge_interior_segment hC hyC
        (hz _) (hz _) (hz _) (hdC _) (hdC _) ?_).swap_left.symm
      rcases (hend j₁).2 with hnot | hje
      · exact Or.inl hnot
      · rw [show j₁.succ = Fin.last (m + 1) from Fin.ext hje]; exact Or.inr (Or.inr rfl)
    · intro j₂ hltj; rw [hmc j₁, hms j₁, hmc j₂, hms j₂, hwMid, hwMid, hwMid, hwMid]
      exact hσ.2 j₁ j₂ (ne_of_lt (Fin.castSucc_lt_castSucc_iff.mp hltj))

/-- **Rectangular path extension**: given an interior noncrossing path `σ` on `z` inside `B`
whose endpoints `z (σ 0)` and `z (σ (Fin.last (m + 1)))` are closest points in `z` to two
distinct boundary edges `eA ≠ eC`, prepending `yA ∈ A \ B` and appending `yC ∈ C \ B` yields a
noncrossing Hamiltonian path on `Fin.cons yA (Fin.snoc z yC)`. -/
theorem PlanarBox.isNoncrossingPath_extend
    (B : PlanarBox) {A C : PlanarBox} {eA eC : RectEdge}
    (he : eA ≠ eC) (hA : A.SharesFullEdge B eA) (hC : C.SharesFullEdge B eC)
    {yA yC : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hyC : yC ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hyAC : yA ≠ yC)
    {m : ℕ} (z : Fin (m + 2) → EuclideanSpace ℝ (Fin 2))
    (hz : ∀ i, z i ∈ B.interior)
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : IsNoncrossingPath z σ)
    (hdA : ∀ j, Metric.infDist (z (σ 0)) (B.edgeSet eA) ≤
      Metric.infDist (z j) (B.edgeSet eA))
    (hdC : ∀ j, Metric.infDist (z (σ (Fin.last (m + 1)))) (B.edgeSet eC) ≤
      Metric.infDist (z j) (B.edgeSet eC)) :
    ∃ τ : Equiv.Perm (Fin (m + 4)),
      τ 0 = 0 ∧
      τ (Fin.last (m + 3)) = Fin.last (m + 3) ∧
      IsNoncrossingPath (Fin.cons yA (Fin.snoc z yC)) τ := by
  let w : Fin (m + 4) → EuclideanSpace ℝ (Fin 2) := Fin.cons yA (Fin.snoc z yC)
  have hcases : ∀ i : Fin (m + 4), (i = 0 ∧ w i = yA) ∨ (i = Fin.last (m + 3) ∧ w i = yC) ∨
      ∃ j : Fin (m + 2), i = j.castSucc.succ ∧ w i = z j := fun i ↦
    Fin.cases (Or.inl ⟨rfl, rfl⟩) (Fin.lastCases
      (Or.inr (Or.inl ⟨rfl, by dsimp only [w]; rw [Fin.cons_succ, Fin.snoc_last]⟩))
      (fun j ↦ Or.inr (Or.inr
        ⟨j, rfl, by dsimp only [w]; rw [Fin.cons_succ, Fin.snoc_castSucc]⟩))) i
  refine ⟨PlanarBox.extendPathPerm σ, PlanarBox.extendPathPerm_zero σ,
    PlanarBox.extendPathPerm_last σ, fun i₁ i₂ heq ↦ ?_, fun e₁ e₂ hne ↦ ?_⟩
  · rcases hcases i₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨j₁, rfl, h1⟩ <;>
      rcases hcases i₂ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨j₂, rfl, h2⟩
    · rfl
    · exact absurd (h1.symm.trans (heq.trans h2)) hyAC
    · exact absurd ((h1.symm.trans (heq.trans h2)) ▸ B.interior_subset (hz j₂)) hyA.2
    · exact absurd (h2.symm.trans (heq.symm.trans h1)) hyAC
    · rfl
    · exact absurd ((h1.symm.trans (heq.trans h2)) ▸ B.interior_subset (hz j₂)) hyC.2
    · exact absurd ((h2.symm.trans (heq.symm.trans h1)) ▸ B.interior_subset (hz j₁)) hyA.2
    · exact absurd ((h2.symm.trans (heq.symm.trans h1)) ▸ B.interior_subset (hz j₁)) hyC.2
    · exact congrArg (fun j : Fin (m + 2) ↦ j.castSucc.succ) (hσ.1 (h1.symm.trans (heq.trans h2)))
  · rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · exact isNoncrossingPath_extend_ordered B he hA hC hyA hyC z hz σ hσ hdA hdC hlt
    · exact absurd rfl hne
    · exact (isNoncrossingPath_extend_ordered B he hA hC hyA hyC z hz σ hσ hdA hdC hgt).symm

end RectangularPathExtension

/-! ### Section 4: Block Concatenation and Ordered Vertical-Strip Paths -/

section BlockConcatenationAndStrips

private noncomputable def blockOffset {m : ℕ} (k : Fin m → ℕ) (i : ℕ) : ℕ :=
  by classical exact ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < i), k r

private lemma blockOffset_zero {m : ℕ} (k : Fin m → ℕ) : blockOffset k 0 = 0 := by
  classical rw [blockOffset, show Finset.univ.filter (fun r : Fin m ↦ r.val < 0) = ∅ by ext r; simp,
    Finset.sum_empty]

private lemma blockOffset_succ {m : ℕ} (k : Fin m → ℕ) (r : Fin m) :
    blockOffset k (r.val + 1) = blockOffset k r.val + k r := by
  classical
  have hset : Finset.univ.filter (fun s : Fin m ↦ s.val < r.val + 1) =
      insert r (Finset.univ.filter (fun s : Fin m ↦ s.val < r.val)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
  rw [blockOffset, hset, Finset.sum_insert (by simp), add_comm]; rfl

private lemma blockOffset_eq_sum {m : ℕ} (k : Fin m → ℕ) : blockOffset k m = ∑ r : Fin m, k r := by
  classical rw [blockOffset, show Finset.univ.filter (fun s : Fin m ↦ s.val < m) = Finset.univ by
    ext s; simp]

private lemma blockOffset_mono {m : ℕ} (k : Fin m → ℕ) : Monotone (blockOffset k) := by
  classical
  exact fun _ _ hij ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have := (Finset.mem_filter.mp hs).2; omega⟩) (fun _ _ _ ↦ Nat.zero_le _)

private noncomputable def blockLexFin {m : ℕ} (k : Fin m → ℕ)
    (p : Σ r : Fin m, Fin (k r)) : Fin (∑ r : Fin m, k r) :=
  ⟨blockOffset k p.1.val + p.2.val,
    (by rw [blockOffset_succ]; omega :
      blockOffset k p.1.val + p.2.val < blockOffset k (p.1.val + 1)).trans_le
      (blockOffset_eq_sum k ▸ blockOffset_mono k p.1.isLt)⟩

private lemma blockLexFin_injective {m : ℕ} (k : Fin m → ℕ) :
    Function.Injective (blockLexFin k) := by
  rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ h
  have hval : blockOffset k r₁.val + j₁.val = blockOffset k r₂.val + j₂.val := congrArg Fin.val h
  rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
  · have := blockOffset_succ k r₁
    have := blockOffset_mono k (by omega : r₁.val + 1 ≤ r₂.val); omega
  · have hr : r₁ = r₂ := Fin.ext heq; subst hr; exact congrArg (Sigma.mk r₁) (Fin.ext (by omega))
  · have := blockOffset_succ k r₂
    have := blockOffset_mono k (by omega : r₂.val + 1 ≤ r₁.val); omega

private noncomputable def blockLexEquiv {m : ℕ} (k : Fin m → ℕ) :
    (Σ r : Fin m, Fin (k r)) ≃ Fin (∑ r : Fin m, k r) :=
  Equiv.ofBijective (blockLexFin k)
    ((Fintype.bijective_iff_injective_and_card (blockLexFin k)).mpr
      ⟨blockLexFin_injective k, by simp⟩)

private def blockNext {m : ℕ} (hm : 1 ≤ m) {k : Fin m → ℕ} (hk : ∀ r, 1 ≤ k r)
    (p : Σ r : Fin m, Fin (k r)) : Σ r : Fin m, Fin (k r) :=
  if h : p.2.val + 1 < k p.1 then ⟨p.1, ⟨p.2.val + 1, h⟩⟩
  else
    let r' : Fin m := ⟨(p.1.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    ⟨r', ⟨0, by have := hk r'; omega⟩⟩

private lemma cyclicNext_blockLexFin {m : ℕ} (hm : 1 ≤ m) {k : Fin m → ℕ} (hk : ∀ r, 1 ≤ k r)
    (p : Σ r : Fin m, Fin (k r)) :
    (⟨((blockLexFin k p).val + 1) % (∑ r : Fin m, k r),
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (blockLexFin k p).isLt)⟩ :
        Fin (∑ r : Fin m, k r)) = blockLexFin k (blockNext hm hk p) := by
  ext; dsimp only [blockNext]; split_ifs with h
  · dsimp only [blockLexFin]
    have hlt : blockOffset k p.1.val + p.2.val + 1 < blockOffset k (p.1.val + 1) := by
      rw [blockOffset_succ]; omega
    rw [Nat.mod_eq_of_lt (hlt.trans_le (blockOffset_eq_sum k ▸ blockOffset_mono k p.1.isLt))]; omega
  · dsimp only [blockLexFin]
    rw [show blockOffset k p.1.val + p.2.val + 1 = blockOffset k (p.1.val + 1) by
      rw [blockOffset_succ]; omega]
    by_cases hr : p.1.val + 1 < m
    · rw [Nat.mod_eq_of_lt hr]
      have hkr' : 1 ≤ k ⟨p.1.val + 1, hr⟩ := hk ⟨p.1.val + 1, hr⟩
      have hlt : blockOffset k (p.1.val + 1) < blockOffset k ((p.1.val + 1) + 1) := by
        have hs := blockOffset_succ k ⟨p.1.val + 1, hr⟩; dsimp only at hs; omega
      rw [Nat.mod_eq_of_lt (hlt.trans_le (blockOffset_eq_sum k ▸ blockOffset_mono k hr)), add_zero]
    · rw [show p.1.val + 1 = m by omega,
        blockOffset_eq_sum, Nat.mod_self, Nat.mod_self, blockOffset_zero, add_zero]

private lemma exists_blockLexEquiv {n m : ℕ} (hm : 1 ≤ m) {k : Fin m → ℕ}
    (hk : ∀ r, 1 ≤ k r) (hsum : (∑ r : Fin m, k r) = n) :
    ∃ φ : (Σ r : Fin m, Fin (k r)) ≃ Fin n, ∀ p : Σ r : Fin m, Fin (k r),
      (φ p).val = blockOffset k p.1.val + p.2.val ∧
      (⟨((φ p).val + 1) % n,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (φ p).isLt)⟩ : Fin n) =
        φ (blockNext hm hk p) := by
  refine ⟨(blockLexEquiv k).trans (finCongr hsum), fun p ↦ ⟨rfl, ?_⟩⟩
  ext; have hc := congrArg Fin.val (cyclicNext_blockLexFin hm hk p)
  change ((blockLexFin k p).val + 1) % n = (blockLexFin k (blockNext hm hk p)).val
  rw [← hsum]; exact hc

/-- **Block-tour gluing**: given a partition `e : (Σ r : Fin m, Fin (k r)) ≃ Fin n` of `n ≥ 3`
planar points into `m ≥ 1` nonempty vertex-disjoint blocks such that all internal edges within
each block, all internal edges between distinct blocks, all bridge edges between consecutive blocks
`r` and `(r + 1) % m` against all internal edges, and all distinct bridge edges are pairwise
noncrossing, concatenating the blocks produces a noncrossing closed Hamiltonian tour whose cyclic
length equals the sum of internal block lengths plus bridge lengths. -/
theorem isNoncrossingTour_of_block_equiv {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (hx : Function.Injective x)
    (k : Fin m → ℕ) (hk : ∀ r, 1 ≤ k r)
    (e : (Σ r : Fin m, Fin (k r)) ≃ Fin n)
    (hintra : ∀ (r : Fin m) (j₁ j₂ : Fin (k r - 1)), j₁ ≠ j₂ →
      SegmentsNoncrossing
        (x (e ⟨r, ⟨j₁.val, by omega⟩⟩)) (x (e ⟨r, ⟨j₁.val + 1, by omega⟩⟩))
        (x (e ⟨r, ⟨j₂.val, by omega⟩⟩)) (x (e ⟨r, ⟨j₂.val + 1, by omega⟩⟩)))
    (hinter : ∀ (r₁ r₂ : Fin m), r₁ ≠ r₂ →
      ∀ (j₁ : Fin (k r₁ - 1)) (j₂ : Fin (k r₂ - 1)),
        SegmentsNoncrossing
          (x (e ⟨r₁, ⟨j₁.val, by omega⟩⟩)) (x (e ⟨r₁, ⟨j₁.val + 1, by omega⟩⟩))
          (x (e ⟨r₂, ⟨j₂.val, by omega⟩⟩)) (x (e ⟨r₂, ⟨j₂.val + 1, by omega⟩⟩)))
    (hbridge_intra : ∀ (r₁ r₂ : Fin m) (j₂ : Fin (k r₂ - 1)),
      SegmentsNoncrossing
        (x (e ⟨r₁, ⟨k r₁ - 1, by have := hk r₁; omega⟩⟩))
        (x (e ⟨⟨(r₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
          ⟨0, by have := hk ⟨(r₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩; omega⟩⟩))
        (x (e ⟨r₂, ⟨j₂.val, by omega⟩⟩)) (x (e ⟨r₂, ⟨j₂.val + 1, by omega⟩⟩)))
    (hbridge_bridge : ∀ (r₁ r₂ : Fin m), r₁ ≠ r₂ →
      SegmentsNoncrossing
        (x (e ⟨r₁, ⟨k r₁ - 1, by have := hk r₁; omega⟩⟩))
        (x (e ⟨⟨(r₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
          ⟨0, by have := hk ⟨(r₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩; omega⟩⟩))
        (x (e ⟨r₂, ⟨k r₂ - 1, by have := hk r₂; omega⟩⟩))
        (x (e ⟨⟨(r₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
          ⟨0, by have := hk ⟨(r₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩; omega⟩⟩))) :
    ∃ τ : Equiv.Perm (Fin n),
      IsNoncrossingTour x τ ∧
      ProbabilityTheory.cycleTourLength x τ =
        (∑ r : Fin m, ∑ j : Fin (k r - 1),
          dist (x (e ⟨r, ⟨j.val, by omega⟩⟩)) (x (e ⟨r, ⟨j.val + 1, by omega⟩⟩))) +
        ∑ r : Fin m,
          dist (x (e ⟨r, ⟨k r - 1, by have := hk r; omega⟩⟩))
            (x (e ⟨⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
              ⟨0, by have := hk ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩; omega⟩⟩)) := by
  have hn_pos : 0 < n := by omega
  have hN : (∑ r : Fin m, k r) = n := by simpa using Fintype.card_congr e
  obtain ⟨φ, hφ⟩ := exists_blockLexEquiv hm hk hN
  let τ : Equiv.Perm (Fin n) := φ.symm.trans e
  have hτ_apply : ∀ p : Σ r : Fin m, Fin (k r), τ (φ p) = e p := fun p ↦ by simp [τ]
  have hnext : ∀ p : Σ r : Fin m, Fin (k r),
      (⟨((φ p).val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = φ (blockNext hm hk p) :=
    fun p ↦ (hφ p).2
  refine ⟨τ, ⟨hx, fun i₁ i₂ hij ↦ ?_⟩, ?_⟩
  · obtain ⟨⟨r₁, ⟨j₁, hj₁⟩⟩, rfl⟩ := φ.surjective i₁
    obtain ⟨⟨r₂, ⟨j₂, hj₂⟩⟩, rfl⟩ := φ.surjective i₂
    have hp12 : (⟨r₁, ⟨j₁, hj₁⟩⟩ : Σ r : Fin m, Fin (k r)) ≠ ⟨r₂, ⟨j₂, hj₂⟩⟩ :=
      fun h ↦ hij (congrArg φ h)
    rw [hnext, hnext, hτ_apply, hτ_apply, hτ_apply, hτ_apply]; dsimp only [blockNext]
    split_ifs with h₁ h₂
    · by_cases hr : r₁ = r₂
      · subst hr; exact hintra r₁ ⟨j₁, by omega⟩ ⟨j₂, by omega⟩
          (fun h ↦ hp12 (by congr 1; exact Fin.ext (Fin.mk.inj h)))
      · exact hinter r₁ r₂ hr ⟨j₁, by omega⟩ ⟨j₂, by omega⟩
    · have hj2 : j₂ = k r₂ - 1 := by omega
      subst hj2
      exact (hbridge_intra r₂ r₁ ⟨j₁, by omega⟩).symm
    · have hj1 : j₁ = k r₁ - 1 := by omega
      subst hj1
      exact hbridge_intra r₁ r₂ ⟨j₂, by omega⟩
    · have hj1 : j₁ = k r₁ - 1 := by omega
      have hj2 : j₂ = k r₂ - 1 := by omega
      subst hj1 hj2
      exact hbridge_bridge r₁ r₂ (fun h ↦ by subst h; exact hp12 rfl)
  · rw [ProbabilityTheory.cycleTourLength_def,
      ← Fintype.sum_equiv φ (fun p ↦ dist (x (e p)) (x (e (blockNext hm hk p)))) _
        (fun p ↦ by rw [hnext p, hτ_apply, hτ_apply]),
      Fintype.sum_sigma, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hkr : k r = (k r - 1) + 1 := by have := hk r; omega
    rw [← Fintype.sum_equiv (finCongr hkr.symm)
      (fun j : Fin ((k r - 1) + 1) ↦ dist (x (e ⟨r, finCongr hkr.symm j⟩))
        (x (e (blockNext hm hk ⟨r, finCongr hkr.symm j⟩))))
      (fun j : Fin (k r) ↦ dist (x (e ⟨r, j⟩)) (x (e (blockNext hm hk ⟨r, j⟩))))
      (fun _ ↦ rfl), Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · rw [show finCongr hkr.symm j.castSucc = ⟨j.val, by omega⟩ by ext; simp]
      dsimp only [blockNext]; split_ifs with h
      · rfl
      · exfalso; omega
    · rw [show finCongr hkr.symm (Fin.last (k r - 1)) =
        ⟨k r - 1, by have := hk r; omega⟩ by ext; simp]
      dsimp only [blockNext]; split_ifs with h
      · exfalso; have := hk r; omega
      · rfl

/-- The finite set of vertex indices of `z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)` whose `0`-th
coordinate lies in the `i`-th open vertical strip `(a i.castSucc, a i.succ)`. -/
noncomputable def stripPoints {k M : ℕ}
    (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (a : Fin (k + 1) → ℝ) (i : Fin k) : Finset (Fin (M + 1)) :=
  by classical exact Finset.univ.filter (fun u ↦ z u 0 ∈ Set.Ioo (a i.castSucc) (a i.succ))

/-- Definitional unfolding of `EuclideanGeometry.stripPoints`. -/
theorem stripPoints_def {k M : ℕ}
    (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (a : Fin (k + 1) → ℝ) (i : Fin k) :
    stripPoints z a i = by classical
      exact Finset.univ.filter (fun u ↦ z u 0 ∈ Set.Ioo (a i.castSucc) (a i.succ)) := rfl

/-- Membership characterization for `EuclideanGeometry.stripPoints`. -/
@[simp, grind =]
theorem mem_stripPoints_iff {k M : ℕ} {z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)}
    {a : Fin (k + 1) → ℝ} {i : Fin k} {u : Fin (M + 1)} :
    u ∈ stripPoints z a i ↔ z u 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) := by
  classical simp [stripPoints]

/-- Maximum pairwise Euclidean distance between distinct points of `z` in the `i`-th open
vertical strip `(a i.castSucc, a i.succ) × ℝ` (or `0` when fewer than two points fall in strip
`i`). -/
noncomputable def stripPairDist {k M : ℕ}
    (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (a : Fin (k + 1) → ℝ) (i : Fin k) : ℝ :=
  if h : (stripPoints z a i).offDiag.Nonempty then
    (stripPoints z a i).offDiag.sup' h (fun p ↦ dist (z p.1) (z p.2))
  else 0

/-- Definitional unfolding of `EuclideanGeometry.stripPairDist`. -/
theorem stripPairDist_def {k M : ℕ}
    (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (a : Fin (k + 1) → ℝ) (i : Fin k) :
    stripPairDist z a i =
      if h : (stripPoints z a i).offDiag.Nonempty then
        (stripPoints z a i).offDiag.sup' h (fun p ↦ dist (z p.1) (z p.2))
      else 0 := rfl

/-- `EuclideanGeometry.stripPairDist` is always nonnegative. -/
theorem stripPairDist_nonneg {k M : ℕ}
    (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)) (a : Fin (k + 1) → ℝ) (i : Fin k) :
    0 ≤ stripPairDist z a i := by
  rw [stripPairDist_def]; split_ifs with h
  · obtain ⟨_, hp⟩ := h
    exact dist_nonneg.trans
      (Finset.le_sup' (fun q : Fin (M + 1) × Fin (M + 1) ↦ dist (z q.1) (z q.2)) hp)
  · exact le_rfl

/-- Every pair of points `u, v` in the `i`-th open vertical strip has Euclidean distance at most
`stripPairDist z a i`. -/
theorem dist_le_stripPairDist {k M : ℕ}
    {z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)} {a : Fin (k + 1) → ℝ} {i : Fin k}
    {u v : Fin (M + 1)} (hu : z u 0 ∈ Set.Ioo (a i.castSucc) (a i.succ))
    (hv : z v 0 ∈ Set.Ioo (a i.castSucc) (a i.succ)) :
    dist (z u) (z v) ≤ stripPairDist z a i := by
  by_cases huv : u = v
  · subst huv; rw [dist_self]; exact stripPairDist_nonneg z a i
  · have hmem : (u, v) ∈ (stripPoints z a i).offDiag :=
      Finset.mem_offDiag.mpr ⟨mem_stripPoints_iff.mpr hu, mem_stripPoints_iff.mpr hv, huv⟩
    rw [stripPairDist_def, dite_eq_iff.mpr (Or.inl ⟨⟨(u, v), hmem⟩, rfl⟩)]
    exact Finset.le_sup' (fun q : Fin (M + 1) × Fin (M + 1) ↦ dist (z q.1) (z q.2)) hmem

/-- When at least two points of `z` fall in the `i`-th open vertical strip, `stripPairDist z a i`
is attained by a pair of distinct points `u ≠ v` in strip `i`. -/
theorem exists_stripPairDist_eq {k M : ℕ}
    {z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)} {a : Fin (k + 1) → ℝ} {i : Fin k}
    (hcard : 2 ≤ (stripPoints z a i).card) :
    ∃ u v : Fin (M + 1), u ≠ v ∧ z u 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) ∧
      z v 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) ∧ stripPairDist z a i = dist (z u) (z v) := by
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (stripPoints z a i).card)
  have hne : (stripPoints z a i).offDiag.Nonempty :=
    ⟨(u₀, v₀), Finset.mem_offDiag.mpr ⟨hu₀, hv₀, huv₀⟩⟩
  obtain ⟨⟨u, v⟩, hp, hmax⟩ := Finset.exists_mem_eq_sup' hne
    (fun q : Fin (M + 1) × Fin (M + 1) ↦ dist (z q.1) (z q.2))
  rw [Finset.mem_offDiag, mem_stripPoints_iff, mem_stripPoints_iff] at hp
  exact ⟨u, v, hp.2.2, hp.1, hp.2.1,
    by rw [stripPairDist_def, dite_eq_iff]; exact Or.inl ⟨hne, hmax⟩⟩

/-- When at most one point of `z` falls in the `i`-th open vertical strip, `stripPairDist z a i`
equals `0`. -/
theorem stripPairDist_eq_zero_of_card_le_one {k M : ℕ}
    {z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)} {a : Fin (k + 1) → ℝ} {i : Fin k}
    (hcard : (stripPoints z a i).card ≤ 1) : stripPairDist z a i = 0 := by
  rw [stripPairDist_def]; split_ifs with h
  · exfalso; obtain ⟨⟨u, v⟩, hp⟩ := h; rw [Finset.mem_offDiag] at hp
    have := Finset.one_lt_card.mpr ⟨u, hp.1, v, hp.2.1, hp.2.2⟩; omega
  · rfl

/-- Total Euclidean length of the edges of path `σ` whose endpoints both lie in the `i`-th open
vertical strip `(a i.castSucc, a i.succ) × ℝ`. -/
noncomputable def stripPathLength {k M : ℕ} (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (M + 1))) (a : Fin (k + 1) → ℝ) (i : Fin k) : ℝ := by
  classical
  exact ∑ e ∈ Finset.univ.filter (fun e : Fin M ↦
    z (σ e.castSucc) 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) ∧
    z (σ e.succ) 0 ∈ Set.Ioo (a i.castSucc) (a i.succ)),
    dist (z (σ e.castSucc)) (z (σ e.succ))

/-- Definitional unfolding of `EuclideanGeometry.stripPathLength`. -/
theorem stripPathLength_def {k M : ℕ} (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (M + 1))) (a : Fin (k + 1) → ℝ) (i : Fin k) :
    stripPathLength z σ a i = by classical
      exact ∑ e ∈ Finset.univ.filter (fun e : Fin M ↦
        z (σ e.castSucc) 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) ∧
        z (σ e.succ) 0 ∈ Set.Ioo (a i.castSucc) (a i.succ)),
        dist (z (σ e.castSucc)) (z (σ e.succ)) := rfl

/-- `EuclideanGeometry.stripPathLength` is always nonnegative. -/
theorem stripPathLength_nonneg {k M : ℕ} (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (M + 1))) (a : Fin (k + 1) → ℝ) (i : Fin k) :
    0 ≤ stripPathLength z σ a i := by
  classical exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- For strictly increasing strip boundaries `a`, the sum of per-strip internal path edge lengths
never exceeds the total open path length `pathLength z σ`. -/
theorem sum_stripPathLength_le_pathLength {k M : ℕ}
    (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin (M + 1))) {a : Fin (k + 1) → ℝ} (ha_mono : StrictMono a) :
    ∑ i : Fin k, stripPathLength z σ a i ≤ pathLength z σ := by
  classical
  let E : Fin k → Finset (Fin M) := fun i ↦ Finset.univ.filter (fun e : Fin M ↦
    z (σ e.castSucc) 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) ∧
    z (σ e.succ) 0 ∈ Set.Ioo (a i.castSucc) (a i.succ))
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint E := by
    intro i₁ _ i₂ _ hij; change Disjoint (E i₁) (E i₂); rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h1 := (Finset.mem_filter.mp he₁).2.1; have h2 := (Finset.mem_filter.mp he₂).2.1
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · linarith [h1.2, h2.1, ha_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · exact absurd rfl hij
    · linarith [h2.2, h1.1, ha_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]
  rw [show ∑ i : Fin k, stripPathLength z σ a i =
    ∑ e ∈ Finset.univ.biUnion E, dist (z (σ e.castSucc)) (z (σ e.succ)) by
      rw [Finset.sum_biUnion hdisj]; rfl, pathLength_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ dist_nonneg

private lemma exists_unique_strip_idx {k : ℕ} {R : PlanarBox}
    {a : Fin (k + 1) → ℝ} (ha0 : a 0 = R.xMin) (hak : a (Fin.last k) = R.xMax)
    (ha_mono : StrictMono a) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ R.interior) (hp_strip : ∀ j, p 0 ≠ a j) :
    ∃! i : Fin k, p 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) := by
  classical
  rw [PlanarBox.mem_interior_iff] at hp
  let S := Finset.univ.filter (fun j : Fin (k + 1) ↦ a j < p 0)
  have h0S : (0 : Fin (k + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0 ▸ hp.1.1⟩
  let j₀ := S.max' ⟨0, h0S⟩
  have hj₀_lt : a j₀ < p 0 := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hj₀_ne : j₀ ≠ Fin.last k := fun h ↦ by rw [h, hak] at hj₀_lt; linarith [hp.1.2]
  let i₀ : Fin k :=
    ⟨j₀.val, by have := j₀.isLt; have hne : j₀.val ≠ k := fun h ↦ hj₀_ne (Fin.ext h); omega⟩
  have hi₀_hi : p 0 < a i₀.succ := lt_of_le_of_ne (by
    by_contra hlt; push Not at hlt
    have hval : j₀.val + 1 ≤ j₀.val := Fin.le_iff_val_le_val.mp
      (Finset.le_max' S i₀.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    omega) (hp_strip i₀.succ)
  refine ⟨i₀, ⟨hj₀_lt, hi₀_hi⟩, fun i hi ↦ ?_⟩
  rcases lt_trichotomy i i₀ with hlt | rfl | hgt
  · have hmono := ha_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    rw [show i₀.castSucc = j₀ from Fin.ext rfl] at hmono; linarith [hi.2]
  · rfl
  · linarith [hi.1, hi₀_hi, ha_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]

private lemma exists_min_max_coord_ne {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) :
    ∃ s t : Fin N, s ≠ t ∧ (∀ j, f s ≤ f j) ∧ (∀ j, f j ≤ f t) := by
  classical
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ f hne
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ f hne
  by_cases hst : s ≠ t
  · exact ⟨s, t, hst, fun j ↦ hs j (Finset.mem_univ _), fun j ↦ ht j (Finset.mem_univ _)⟩
  · push Not at hst; subst hst
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff],
      fun j ↦ (le_antisymm (ht ⟨0, by omega⟩ (Finset.mem_univ _))
        (hs ⟨0, by omega⟩ (Finset.mem_univ _))) ▸ hs j (Finset.mem_univ _),
      fun j ↦ (le_antisymm (ht ⟨1, by omega⟩ (Finset.mem_univ _))
        (hs ⟨1, by omega⟩ (Finset.mem_univ _))) ▸ ht j (Finset.mem_univ _)⟩

private lemma exists_strip_block_ordering {M c : ℕ} (hc : 1 ≤ c)
    (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)) (hz_inj : Function.Injective z)
    (hz_col : ∀ u v w : Fin (M + 1), u ≠ v → u ≠ w → v ≠ w →
      ¬ Collinear ℝ ({z u, z v, z w} : Set (EuclideanSpace ℝ (Fin 2))))
    (S : Finset (Fin (M + 1))) (hcard : S.card = c) :
    ∃ b : Fin c ≃ {u : Fin (M + 1) // u ∈ S},
      (∀ u ∈ S, z (b ⟨0, hc⟩).val 0 ≤ z u 0) ∧
      (∀ u ∈ S, z u 0 ≤ z (b ⟨c - 1, by omega⟩).val 0) ∧
      (∀ j₁ j₂ : Fin (c - 1), j₁ ≠ j₂ →
        SegmentsNoncrossing
          (z (b ⟨j₁.val, by omega⟩).val) (z (b ⟨j₁.val + 1, by omega⟩).val)
          (z (b ⟨j₂.val, by omega⟩).val) (z (b ⟨j₂.val + 1, by omega⟩).val)) := by
  let b₀ : Fin c ≃ {u : Fin (M + 1) // u ∈ S} := (S.orderIsoOfFin hcard).toEquiv
  by_cases hc1 : c = 1
  · refine ⟨b₀, fun u hu ↦ ?_, fun u hu ↦ ?_, fun j₁ ↦ by exfalso; have := j₁.isLt; omega⟩
    · rw [show (b₀ ⟨0, hc⟩).val = u by
        rw [← show b₀.symm ⟨u, hu⟩ = ⟨0, hc⟩ from Fin.ext (by omega)]
        exact congrArg Subtype.val (b₀.apply_symm_apply _)]
    · rw [show (b₀ ⟨c - 1, by omega⟩).val = u by
        rw [← show b₀.symm ⟨u, hu⟩ = ⟨c - 1, by omega⟩ from Fin.ext (by omega)]
        exact congrArg Subtype.val (b₀.apply_symm_apply _)]
  · let fc : Fin ((c - 2) + 2) ≃ Fin c := finCongr (by omega)
    let w : Fin ((c - 2) + 2) → EuclideanSpace ℝ (Fin 2) := fun j ↦ z (b₀ (fc j)).val
    have hw_inj : Function.Injective w := fun j₁ j₂ h ↦
      fc.injective (b₀.injective (Subtype.ext (hz_inj h)))
    have hw_col : ∀ j₁ j₂ j₃ : Fin ((c - 2) + 2), j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
        ¬ Collinear ℝ ({w j₁, w j₂, w j₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
      fun _ _ _ h12 h13 h23 ↦ hz_col _ _ _
        (fun h ↦ h12 (fc.injective (b₀.injective (Subtype.ext h))))
        (fun h ↦ h13 (fc.injective (b₀.injective (Subtype.ext h))))
        (fun h ↦ h23 (fc.injective (b₀.injective (Subtype.ext h))))
    obtain ⟨s, t, hst, hs_min, ht_max⟩ := exists_min_max_coord_ne (by omega) (fun j ↦ w j 0)
    obtain ⟨π, hπ0, hπlast, hπ_nc⟩ := exists_isNoncrossingPath hw_inj hw_col hst
    let b : Fin c ≃ {u : Fin (M + 1) // u ∈ S} := (fc.symm.trans π).trans (fc.trans b₀)
    have hb_apply : ∀ j : Fin c, (b j).val = (b₀ (fc (π (fc.symm j)))).val := fun _ ↦ rfl
    have hwu : ∀ u (hu : u ∈ S), w (fc.symm (b₀.symm ⟨u, hu⟩)) = z u := fun u hu ↦ by
      dsimp only [w]; rw [fc.apply_symm_apply]
      exact congrArg z (congrArg Subtype.val (b₀.apply_symm_apply ⟨u, hu⟩))
    refine ⟨b, fun u hu ↦ ?_, fun u hu ↦ ?_, fun j₁ j₂ hj12 ↦ ?_⟩
    · rw [hb_apply, show fc.symm ⟨0, hc⟩ = 0 by ext; simp [fc], hπ0, ← hwu u hu]; exact hs_min _
    · rw [hb_apply,
        show fc.symm ⟨c - 1, by omega⟩ = Fin.last ((c - 2) + 1) by ext; simp [fc]; omega,
        hπlast, ← hwu u hu]; exact ht_max _
    · let e₁ : Fin ((c - 2) + 1) := ⟨j₁.val, by omega⟩
      let e₂ : Fin ((c - 2) + 1) := ⟨j₂.val, by omega⟩
      rw [hb_apply, hb_apply, hb_apply, hb_apply,
        show fc.symm ⟨j₁.val, by omega⟩ = e₁.castSucc by ext; simp [fc, e₁],
        show fc.symm ⟨j₁.val + 1, by omega⟩ = e₁.succ by ext; simp [fc, e₁],
        show fc.symm ⟨j₂.val, by omega⟩ = e₂.castSucc by ext; simp [fc, e₂],
        show fc.symm ⟨j₂.val + 1, by omega⟩ = e₂.succ by ext; simp [fc, e₂]]
      exact hπ_nc.2 e₁ e₂ (fun h ↦ hj12 (Fin.ext (Fin.mk.inj h)))

private lemma exists_strip_partition {k M : ℕ}
    {R : PlanarBox} (a : Fin (k + 1) → ℝ)
    (ha0 : a 0 = R.xMin) (hak : a (Fin.last k) = R.xMax) (ha_mono : StrictMono a)
    (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2)) (hz_inj : Function.Injective z)
    (hz_col : ∀ u v w : Fin (M + 1), u ≠ v → u ≠ w → v ≠ w →
      ¬ Collinear ℝ ({z u, z v, z w} : Set (EuclideanSpace ℝ (Fin 2))))
    (hz_mem : ∀ u, z u ∈ R.interior) (hz_strip : ∀ u i, z u 0 ≠ a i) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (stripOf : Fin m → Fin k) (c : Fin m → ℕ)
      (hc : ∀ r, 1 ≤ c r) (e : (Σ r : Fin m, Fin (c r)) ≃ Fin (M + 1)),
      StrictMono stripOf ∧
      (∀ r j, z (e ⟨r, j⟩) 0 ∈ Set.Ioo (a (stripOf r).castSucc) (a (stripOf r).succ)) ∧
      (∀ r j, z (e ⟨r, ⟨0, hc r⟩⟩) 0 ≤ z (e ⟨r, j⟩) 0) ∧
      (∀ r j, z (e ⟨r, j⟩) 0 ≤ z (e ⟨r, ⟨c r - 1, by have := hc r; omega⟩⟩) 0) ∧
      (∀ r (j₁ j₂ : Fin (c r - 1)), j₁ ≠ j₂ →
        SegmentsNoncrossing
          (z (e ⟨r, ⟨j₁.val, by omega⟩⟩)) (z (e ⟨r, ⟨j₁.val + 1, by omega⟩⟩))
          (z (e ⟨r, ⟨j₂.val, by omega⟩⟩)) (z (e ⟨r, ⟨j₂.val + 1, by omega⟩⟩))) := by
  classical
  have hstrip_uniq := fun u : Fin (M + 1) ↦
    exists_unique_strip_idx ha0 hak ha_mono (hz_mem u) (hz_strip u)
  let nonemptyStrips := Finset.univ.filter (fun i : Fin k ↦ (stripPoints z a i).Nonempty)
  have hne_strips : nonemptyStrips.Nonempty := by
    obtain ⟨i₀, hi₀, _⟩ := hstrip_uniq 0
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, mem_stripPoints_iff.mpr hi₀⟩⟩⟩
  let m := nonemptyStrips.card
  let stripIso : Fin m ≃o nonemptyStrips := nonemptyStrips.orderIsoOfFin rfl
  let stripOf : Fin m → Fin k := fun r ↦ (stripIso r).val
  have hstripOf_mono : StrictMono stripOf := fun _ _ hlt ↦ stripIso.strictMono hlt
  let c : Fin m → ℕ := fun r ↦ (stripPoints z a (stripOf r)).card
  have hc : ∀ r : Fin m, 1 ≤ c r := fun r ↦
    Finset.card_pos.mpr (Finset.mem_filter.mp (stripIso r).property).2
  have hblock_ex := fun r : Fin m ↦
    exists_strip_block_ordering (hc r) z hz_inj hz_col (stripPoints z a (stripOf r)) rfl
  let b := fun r : Fin m ↦ Classical.choose (hblock_ex r)
  let eFun : (Σ r : Fin m, Fin (c r)) → Fin (M + 1) := fun p ↦ (b p.1 p.2).val
  refine ⟨m, Finset.card_pos.mpr hne_strips, stripOf, c, hc,
    Equiv.ofBijective eFun ⟨?_, ?_⟩, hstripOf_mono,
    fun r j ↦ mem_stripPoints_iff.mp (b r j).property,
    fun r j ↦ (Classical.choose_spec (hblock_ex r)).1 _ (b r j).property,
    fun r j ↦ (Classical.choose_spec (hblock_ex r)).2.1 _ (b r j).property,
    fun r ↦ (Classical.choose_spec (hblock_ex r)).2.2⟩
  · rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
    have h1 := mem_stripPoints_iff.mp (b r₁ j₁).property
    have h2 : (b r₁ j₁).val ∈ stripPoints z a (stripOf r₂) := by
      have heq' : (b r₁ j₁).val = (b r₂ j₂).val := heq; rw [heq']; exact (b r₂ j₂).property
    have hr := hstripOf_mono.injective ((hstrip_uniq _).unique h1 (mem_stripPoints_iff.mp h2))
    subst hr; exact congrArg (Sigma.mk r₁) ((b r₁).injective (Subtype.ext heq))
  · intro u; obtain ⟨i, hi, _⟩ := hstrip_uniq u
    have hi_ne : i ∈ nonemptyStrips :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, mem_stripPoints_iff.mpr hi⟩⟩
    let r : Fin m := stripIso.symm ⟨i, hi_ne⟩
    have hr_eq : stripOf r = i := congrArg Subtype.val (stripIso.apply_symm_apply ⟨i, hi_ne⟩)
    have hu_mem : u ∈ stripPoints z a (stripOf r) := by rw [hr_eq]; exact mem_stripPoints_iff.mpr hi
    exact ⟨⟨r, (b r).symm ⟨u, hu_mem⟩⟩, congrArg Subtype.val ((b r).apply_symm_apply ⟨u, hu_mem⟩)⟩

private lemma dist_le_sum_Ico {M : ℕ} (y : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    {p q : ℕ} (hpq : p ≤ q) (hq : q < M + 1) :
    dist (y ⟨p, by omega⟩) (y ⟨q, hq⟩) ≤
      ∑ e ∈ (by classical exact Finset.univ.filter (fun e : Fin M ↦ p ≤ e.val ∧ e.val < q)),
        dist (y (e : Fin M).castSucc) (y (e : Fin M).succ) := by
  classical
  induction q with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0; rw [dist_self]; exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  | succ q ih =>
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · rw [dist_self]; exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    · let e₀ : Fin M := ⟨q, by omega⟩
      have hset : Finset.univ.filter (fun e : Fin M ↦ p ≤ e.val ∧ e.val < q + 1) =
          insert e₀ (Finset.univ.filter (fun e : Fin M ↦ p ≤ e.val ∧ e.val < q)) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ if heq : e.val = q then Or.inl (Fin.ext heq) else Or.inr (by omega),
          fun h ↦ h.elim (fun h ↦ by subst h; dsimp [e₀]; omega) (fun h ↦ by omega)⟩
      change dist (y ⟨p, by omega⟩) (y e₀.succ) ≤
        ∑ e ∈ Finset.univ.filter (fun e : Fin M ↦ p ≤ e.val ∧ e.val < q + 1),
          dist (y e.castSucc) (y e.succ)
      rw [hset, Finset.sum_insert (by simp [e₀])]
      have hih : dist (y ⟨p, by omega⟩) (y e₀.castSucc) ≤
          ∑ e ∈ Finset.univ.filter (fun e : Fin M ↦ p ≤ e.val ∧ e.val < q),
            dist (y e.castSucc) (y e.succ) := ih (by omega) (by omega)
      linarith [dist_triangle (y ⟨p, by omega⟩) (y e₀.castSucc) (y e₀.succ)]

/-- **Ordered vertical-strip noncrossing path**: given an axis-aligned rectangle `R` partitioned
into `k` open vertical strips by strictly increasing `a : Fin (k + 1) → ℝ` (`a 0 = R.xMin`,
`a (Fin.last k) = R.xMax`, which automatically forces `k ≥ 1`) and `M + 1` points `z` in
`R.interior` in general position avoiding the strip boundaries, there exists a noncrossing
Hamiltonian path `σ` starting at a point of minimum `0`-th coordinate, ending at a point of
maximum `0`-th coordinate, visiting each strip contiguously so that
`dist (z u) (z v) ≤ stripPathLength z σ a i` for every pair `u, v` in strip `i`, and satisfying
`∑ i : Fin k, stripPairDist z a i ≤ pathLength z σ`. -/
theorem exists_ordered_strips_block_path {k M : ℕ}
    (R : PlanarBox) (a : Fin (k + 1) → ℝ)
    (ha0 : a 0 = R.xMin) (hak : a (Fin.last k) = R.xMax) (ha_mono : StrictMono a)
    (z : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (hz_inj : Function.Injective z)
    (hz_col : ∀ u v w : Fin (M + 1), u ≠ v → u ≠ w → v ≠ w →
      ¬ Collinear ℝ ({z u, z v, z w} : Set (EuclideanSpace ℝ (Fin 2))))
    (hz_mem : ∀ u, z u ∈ R.interior)
    (hz_strip : ∀ u i, z u 0 ≠ a i) :
    ∃ σ : Equiv.Perm (Fin (M + 1)),
      (∀ u, z (σ 0) 0 ≤ z u 0) ∧
      (∀ u, z u 0 ≤ z (σ (Fin.last M)) 0) ∧
      IsNoncrossingPath z σ ∧
      (∀ i : Fin k, ∀ u v : Fin (M + 1),
        z u 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) →
        z v 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) →
        dist (z u) (z v) ≤ stripPathLength z σ a i) ∧
      ∑ i : Fin k, stripPairDist z a i ≤ pathLength z σ := by
  classical
  have hstrip_uniq := fun u : Fin (M + 1) ↦
    exists_unique_strip_idx ha0 hak ha_mono (hz_mem u) (hz_strip u)
  obtain ⟨m, hm, stripOf, c, hc, e, hstripOf_mono, he_mem, hb_min, hb_max, hb_nc⟩ :=
    exists_strip_partition a ha0 hak ha_mono z hz_inj hz_col hz_mem hz_strip
  have hN : (∑ r : Fin m, c r) = M + 1 := by simpa using Fintype.card_congr e
  obtain ⟨φ, hφ⟩ := exists_blockLexEquiv hm hc hN
  let σ : Equiv.Perm (Fin (M + 1)) := φ.symm.trans e
  have hσ_apply : ∀ p : Σ r : Fin m, Fin (c r), σ (φ p) = e p := fun p ↦ by simp [σ]
  have hsep_strip : ∀ {r₁ r₂ : Fin m}, r₁ < r₂ →
      ∀ j₁ : Fin (c r₁), ∀ j₂ : Fin (c r₂), z (e ⟨r₁, j₁⟩) 0 < z (e ⟨r₂, j₂⟩) 0 :=
    fun {r₁ r₂} hlt j₁ j₂ ↦ by
      have h1 := (he_mem r₁ j₁).2; have h2 := (he_mem r₂ j₂).1
      linarith [ha_mono.monotone (Fin.succ_le_castSucc_iff.mpr (hstripOf_mono hlt))]
  have h0_eq : (0 : Fin (M + 1)) = φ ⟨⟨0, hm⟩, ⟨0, hc ⟨0, hm⟩⟩⟩ :=
    Fin.ext (by rw [Fin.val_zero, (hφ _).1, blockOffset_zero]; rfl)
  have hlast_eq : Fin.last M =
      φ ⟨⟨m - 1, by omega⟩, ⟨c ⟨m - 1, by omega⟩ - 1, by have := hc ⟨m - 1, by omega⟩; omega⟩⟩ := by
    ext; simp only [Fin.val_last]
    have hl := (hφ ⟨⟨m - 1, by omega⟩,
      ⟨c ⟨m - 1, by omega⟩ - 1, by have := hc ⟨m - 1, by omega⟩; omega⟩⟩).1
    have hsucc := blockOffset_succ c ⟨m - 1, by omega⟩; dsimp only at hl hsucc ⊢
    rw [show (m - 1) + 1 = m by omega, blockOffset_eq_sum, hN] at hsucc
    have hc_pos : 1 ≤ c ⟨m - 1, by omega⟩ := hc _; omega
  have hmin0 : ∀ u : Fin (M + 1), z (σ 0) 0 ≤ z u 0 := fun u ↦ by
    rw [h0_eq, hσ_apply]; obtain ⟨⟨r, j⟩, rfl⟩ := e.surjective u
    by_cases hr0 : r = ⟨0, hm⟩
    · subst hr0; exact hb_min ⟨0, hm⟩ j
    · exact (hsep_strip
        (lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le r.val)) (Ne.symm hr0)) _ _).le
  have hmaxLast : ∀ u : Fin (M + 1), z u 0 ≤ z (σ (Fin.last M)) 0 := fun u ↦ by
    rw [hlast_eq, hσ_apply]; obtain ⟨⟨r, j⟩, rfl⟩ := e.surjective u
    by_cases hrlast : r = ⟨m - 1, by omega⟩
    · subst hrlast; exact hb_max ⟨m - 1, by omega⟩ j
    · exact (hsep_strip (show r.val < m - 1 by
        have := r.isLt; have hne : r.val ≠ m - 1 := fun h ↦ hrlast (Fin.ext h); omega) _ _).le
  have hnc_path : IsNoncrossingPath z σ := by
    have hsucc_eq : ∀ idx : Fin M, idx.succ = φ (blockNext hm hc (φ.symm idx.castSucc)) := by
      intro idx; have hn_idx := (hφ (φ.symm idx.castSucc)).2; rw [φ.apply_symm_apply] at hn_idx
      ext; have hval := congrArg Fin.val hn_idx; dsimp only [Fin.val_castSucc] at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval; exact hval
    have hnot_last : ∀ p : Σ r : Fin m, Fin (c r),
        (φ p).val < M → p.2.val + 1 = c p.1 → p.1.val + 1 < m := by
      intro p hp_lt hj_end; by_contra hge
      have hrm : p.1.val = m - 1 := by omega
      have hsucc := blockOffset_succ c p.1
      rw [hrm, show (m - 1) + 1 = m by omega, blockOffset_eq_sum, hN] at hsucc
      have hp_val : (φ p).val = blockOffset c (m - 1) + p.2.val := by rw [(hφ p).1, hrm]
      omega
    have e_congr : ∀ {r r' : Fin m} (h : r = r') {j : ℕ} (hj : j < c r) (hj' : j < c r'),
        e ⟨r, ⟨j, hj⟩⟩ = e ⟨r', ⟨j, hj'⟩⟩ := fun {r _} h ↦ by subst h; intro j hj hj'; rfl
    have hend_block := fun (r : Fin m) (j : Fin (c r - 1)) ↦
      endpoint_not_mem_other_edge (by have := j.isLt; omega) (fun j' : Fin (c r) ↦ z (e ⟨r, j'⟩))
        (fun a b h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (e.injective (hz_inj h))).2) (hb_nc r) j
    have strip_strict_nc : ∀ {a₁ a₂ b₁ b₂ : Fin m}, a₁ < b₁ → a₁ < b₂ → a₂ < b₁ → a₂ < b₂ →
        ∀ ja₁ ja₂ jb₁ jb₂, SegmentsNoncrossing (z (e ⟨a₁, ja₁⟩)) (z (e ⟨a₂, ja₂⟩))
          (z (e ⟨b₁, jb₁⟩)) (z (e ⟨b₂, jb₂⟩)) := fun h1 h2 h3 h4 _ _ _ _ ↦
      (segmentsNoncrossing_of_linearFunctional_lt (coordLinear 0)
        (max_lt (lt_min (hsep_strip h1 _ _) (hsep_strip h2 _ _))
          (lt_min (hsep_strip h3 _ _) (hsep_strip h4 _ _)))).2
    let nextBlk : Fin m → Fin m := fun r ↦ ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hnextBlk : ∀ {r : Fin m} (hr : r.val + 1 < m), nextBlk r = ⟨r.val + 1, hr⟩ :=
      fun hr ↦ Fin.ext (Nat.mod_eq_of_lt hr)
    have hstep_lt : ∀ {r : Fin m} (hr : r.val + 1 < m),
        z (e ⟨r, ⟨c r - 1, by have := hc r; omega⟩⟩) 0 <
          z (e ⟨nextBlk r, ⟨0, by have := hc (nextBlk r); omega⟩⟩) 0 :=
      fun {r} hr ↦ hsep_strip (by rw [hnextBlk hr]; exact Nat.lt_succ_self r.val) _ _
    have hordered : ∀ {idx₁ idx₂ : Fin M}, idx₁ < idx₂ →
        SegmentsNoncrossing (z (σ idx₁.castSucc)) (z (σ idx₁.succ))
          (z (σ idx₂.castSucc)) (z (σ idx₂.succ)) := by
      intro idx₁ idx₂ hidx
      obtain ⟨⟨r₁, ⟨j₁, hj₁⟩⟩, hp₁⟩ := φ.surjective idx₁.castSucc
      obtain ⟨⟨r₂, ⟨j₂, hj₂⟩⟩, hp₂⟩ := φ.surjective idx₂.castSucc
      have hlex_lt : blockOffset c r₁.val + j₁ < blockOffset c r₂.val + j₂ := by
        have h1 := (hφ ⟨r₁, ⟨j₁, hj₁⟩⟩).1; have h2 := (hφ ⟨r₂, ⟨j₂, hj₂⟩⟩).1
        rw [hp₁] at h1; rw [hp₂] at h2; dsimp only [Fin.val_castSucc] at h1 h2
        have hidx_val : idx₁.val < idx₂.val := hidx; omega
      have hr_le : r₁ ≤ r₂ := by
        by_contra hgt; push Not at hgt
        have := blockOffset_mono c (by omega : r₂.val + 1 ≤ r₁.val)
        have := blockOffset_succ c r₂; omega
      have hnot1 := hnot_last ⟨r₁, ⟨j₁, hj₁⟩⟩ (by rw [hp₁]; exact idx₁.isLt)
      have hnot2 := hnot_last ⟨r₂, ⟨j₂, hj₂⟩⟩ (by rw [hp₂]; exact idx₂.isLt)
      dsimp only at hnot1 hnot2
      rw [← hp₁, ← hp₂,
        show idx₁.succ = φ (blockNext hm hc ⟨r₁, ⟨j₁, hj₁⟩⟩) by
          rw [hsucc_eq, ← hp₁, φ.symm_apply_apply],
        show idx₂.succ = φ (blockNext hm hc ⟨r₂, ⟨j₂, hj₂⟩⟩) by
          rw [hsucc_eq, ← hp₂, φ.symm_apply_apply],
        hσ_apply, hσ_apply, hσ_apply, hσ_apply]
      dsimp only [blockNext]
      split_ifs with h₁ h₂ h₂'
      · by_cases hr : r₁ = r₂
        · subst hr; exact hb_nc r₁ ⟨j₁, by omega⟩ ⟨j₂, by omega⟩
            (fun h ↦ by have hval : j₁ = j₂ := congrArg Fin.val h; exact absurd hval (by omega))
        · have hlt : r₁ < r₂ := lt_of_le_of_ne hr_le hr
          exact strip_strict_nc hlt hlt hlt hlt _ _ _ _
      · have hj2 : j₂ = c r₂ - 1 := by omega
        subst hj2
        have hr₂_lt : r₂.val + 1 < m := hnot2 (by omega)
        change SegmentsNoncrossing _ _ _ (z (e ⟨nextBlk r₂, ⟨0, _⟩⟩))
        by_cases hr : r₁ = r₂
        · subst hr
          refine (segmentsNoncrossing_of_linearFunctional_le_endpoint (-coordLinear 0)
            (neg_lt_neg (hstep_lt hr₂_lt)) (neg_le_neg (hb_max r₁ ⟨j₁, hj₁⟩))
            (neg_le_neg (hb_max r₁ ⟨j₁ + 1, h₁⟩)) ?_).swap_left.symm
          rcases (hend_block r₁ ⟨j₁, by omega⟩).2 with hnot | hje
          · exact Or.inl hnot
          · exact Or.inr (Or.inr (congrArg (fun j : Fin (c r₁) ↦ z (e ⟨r₁, j⟩))
              (Fin.ext (by simp only at hje ⊢; omega))))
        · have hlt : r₁ < r₂ := lt_of_le_of_ne hr_le hr
          have hlt' : r₁ < nextBlk r₂ :=
            lt_trans hlt (by rw [hnextBlk hr₂_lt]; exact Nat.lt_succ_self r₂.val)
          exact strip_strict_nc hlt hlt' hlt hlt' _ _ _ _
      · have hj1 : j₁ = c r₁ - 1 := by omega
        subst hj1
        have hr₁_lt : r₁.val + 1 < m := hnot1 (by omega)
        have hlt_r : r₁ < r₂ := lt_of_le_of_ne hr_le (fun h ↦ by subst h; omega)
        have hle_r' : nextBlk r₁ ≤ r₂ := by rw [hnextBlk hr₁_lt]; exact hlt_r
        change SegmentsNoncrossing _ (z (e ⟨nextBlk r₁, ⟨0, _⟩⟩)) _ _
        by_cases hr' : nextBlk r₁ = r₂
        · have hbridge_lt := hstep_lt hr₁_lt
          rw [e_congr hr' (by have := hc (nextBlk r₁); omega) (hc r₂)] at hbridge_lt ⊢
          refine segmentsNoncrossing_of_linearFunctional_le_endpoint (coordLinear 0)
            hbridge_lt (hb_min r₂ ⟨j₂, hj₂⟩) (hb_min r₂ ⟨j₂ + 1, h₂'⟩) ?_
          rcases (hend_block r₂ ⟨j₂, by omega⟩).1 with hnot | hj0
          · exact Or.inl hnot
          · exact Or.inr (Or.inl (congrArg (fun j : Fin (c r₂) ↦ z (e ⟨r₂, j⟩))
              (Fin.ext (by simp only at hj0 ⊢; omega))))
        · exact strip_strict_nc hlt_r hlt_r (lt_of_le_of_ne hle_r' hr')
            (lt_of_le_of_ne hle_r' hr') _ _ _ _
      · have hj1 : j₁ = c r₁ - 1 := by omega
        have hj2 : j₂ = c r₂ - 1 := by omega
        subst hj1 hj2
        have hr₁_lt : r₁.val + 1 < m := hnot1 (by omega)
        have hr₂_lt : r₂.val + 1 < m := hnot2 (by omega)
        have hlt : r₁ < r₂ := lt_of_le_of_ne hr_le (fun h ↦ by subst h; omega)
        change SegmentsNoncrossing _ (z (e ⟨nextBlk r₁, ⟨0, _⟩⟩)) _ (z (e ⟨nextBlk r₂, ⟨0, _⟩⟩))
        by_cases hconsec : r₁.val + 1 = r₂.val
        · have hr₁'_r₂ : nextBlk r₁ = r₂ := by rw [hnextBlk hr₁_lt]; exact Fin.ext hconsec
          have hf1 := hstep_lt hr₁_lt; have hf2 := hstep_lt hr₂_lt
          rw [e_congr hr₁'_r₂ (by have := hc (nextBlk r₁); omega) (hc r₂)] at hf1 ⊢
          by_cases hc_r₂ : c r₂ = 1
          · rw [show (⟨0, hc r₂⟩ : Fin (c r₂)) = ⟨c r₂ - 1, hj₂⟩ from Fin.ext (by omega)] at hf1 ⊢
            exact (segmentsNoncrossing_of_linearFunctional_lt_shared (coordLinear 0)
              hf1 hf2).2.swap_left
          · have hne_mid : z (e ⟨r₂, ⟨0, hc r₂⟩⟩) ≠ z (e ⟨r₂, ⟨c r₂ - 1, hj₂⟩⟩) := fun heq ↦ by
              have hval := congrArg Fin.val
                (eq_of_heq (Sigma.mk.inj_iff.mp (e.injective (hz_inj heq))).2)
              dsimp only at hval; omega
            exact (segmentsNoncrossing_of_linearFunctional_lt_le_lt_ne (coordLinear 0)
              hf1 (hb_max r₂ ⟨0, hc r₂⟩) hf2 hne_mid).2.swap_right
        · have hr₁'_lt_r₂ : nextBlk r₁ < r₂ := by
            rw [hnextBlk hr₁_lt]; exact Nat.lt_of_le_of_ne hlt hconsec
          have hr₂_lt' : r₂ < nextBlk r₂ := by rw [hnextBlk hr₂_lt]; exact Nat.lt_succ_self r₂.val
          exact strip_strict_nc hlt (lt_trans hlt hr₂_lt') hr₁'_lt_r₂
            (lt_trans hr₁'_lt_r₂ hr₂_lt') _ _ _ _
    refine ⟨hz_inj, fun idx₁ idx₂ hidx ↦ ?_⟩
    rcases lt_trichotomy idx₁ idx₂ with hlt | rfl | hgt
    · exact hordered hlt
    · exact absurd rfl hidx
    · exact (hordered hgt).symm
  have hstrip_bound : ∀ i : Fin k, ∀ u v : Fin (M + 1),
      z u 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) →
      z v 0 ∈ Set.Ioo (a i.castSucc) (a i.succ) →
      dist (z u) (z v) ≤ stripPathLength z σ a i := by
    intro i u v hu hv
    obtain ⟨⟨r₁, j₁⟩, rfl⟩ := e.surjective u; obtain ⟨⟨r₂, j₂⟩, rfl⟩ := e.surjective v
    have hr := hstripOf_mono.injective
      (((hstrip_uniq (e ⟨r₁, j₁⟩)).unique (he_mem r₁ j₁) hu).trans
        ((hstrip_uniq (e ⟨r₂, j₂⟩)).unique (he_mem r₂ j₂) hv).symm)
    subst hr
    have hr₁ := (hstrip_uniq (e ⟨r₁, j₁⟩)).unique (he_mem r₁ j₁) hu
    suffices hord : ∀ {a₁ a₂ : Fin (c r₁)}, a₁.val ≤ a₂.val →
        dist (z (e ⟨r₁, a₁⟩)) (z (e ⟨r₁, a₂⟩)) ≤ stripPathLength z σ a i by
      rcases le_total j₁.val j₂.val with h | h
      · exact hord h
      · rw [dist_comm]; exact hord h
    intro a₁ a₂ ha12
    have hp₁ := (hφ ⟨r₁, a₁⟩).1; have hp₂ := (hφ ⟨r₁, a₂⟩).1; dsimp only at hp₁ hp₂
    have htri := dist_le_sum_Ico (z ∘ σ) (p := (φ ⟨r₁, a₁⟩).val) (q := (φ ⟨r₁, a₂⟩).val)
      (by omega) (φ ⟨r₁, a₂⟩).isLt
    have hy : ∀ x : Fin (c r₁), (z ∘ σ) ⟨(φ ⟨r₁, x⟩).val, (φ ⟨r₁, x⟩).isLt⟩ = z (e ⟨r₁, x⟩) :=
      fun x ↦ by dsimp only [Function.comp_apply]; rw [Fin.eta, hσ_apply]
    rw [hy a₁, hy a₂] at htri
    refine htri.trans (by
      rw [stripPathLength_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun idx hidx ↦ ?_) (fun _ _ _ ↦ dist_nonneg)
      have hrng := (Finset.mem_filter.mp hidx).2
      let ja : Fin (c r₁) := ⟨idx.val - blockOffset c r₁.val, by omega⟩
      let jb : Fin (c r₁) := ⟨(idx.val - blockOffset c r₁.val) + 1, by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [show idx.castSucc = φ ⟨r₁, ja⟩ from Fin.ext (by
            have := (hφ ⟨r₁, ja⟩).1; dsimp only [Fin.val_castSucc, ja] at this ⊢; omega),
          hσ_apply, ← hr₁]; exact he_mem r₁ ja,
        by rw [show idx.succ = φ ⟨r₁, jb⟩ from Fin.ext (by
            have := (hφ ⟨r₁, jb⟩).1; dsimp only [Fin.val_succ, jb] at this ⊢; omega),
          hσ_apply, ← hr₁]; exact he_mem r₁ jb⟩)
  refine ⟨σ, hmin0, hmaxLast, hnc_path, hstrip_bound,
    (Finset.sum_le_sum fun i _ ↦ ?_).trans (sum_stripPathLength_le_pathLength z σ ha_mono)⟩
  by_cases hcard : 2 ≤ (stripPoints z a i).card
  · obtain ⟨u, v, _, hu, hv, hdist⟩ := exists_stripPairDist_eq hcard
    rw [hdist]; exact hstrip_bound i u v hu hv
  · push Not at hcard; rw [stripPairDist_eq_zero_of_card_le_one (by omega)]
    exact stripPathLength_nonneg z σ a i

end BlockConcatenationAndStrips

/-! ### Section 5: Non-Vacuity and Benchmark Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness: extending a 2-point interior segment in `PlanarBox.unitSquareBox`
into adjacent left and right unit-square cells produces a noncrossing 4-point path. -/
theorem exists_isNoncrossingPath_extend_unitSquare :
    ∃ (A C : PlanarBox) (yA yC : EuclideanSpace ℝ (Fin 2))
      (z : Fin 2 → EuclideanSpace ℝ (Fin 2)) (τ : Equiv.Perm (Fin 4)),
      A.SharesFullEdge PlanarBox.unitSquareBox .left ∧
      C.SharesFullEdge PlanarBox.unitSquareBox .right ∧
      yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \
        (PlanarBox.unitSquareBox : Set (EuclideanSpace ℝ (Fin 2))) ∧
      yC ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \
        (PlanarBox.unitSquareBox : Set (EuclideanSpace ℝ (Fin 2))) ∧
      τ 0 = 0 ∧
      τ (Fin.last 3) = Fin.last 3 ∧
      IsNoncrossingPath (Fin.cons yA (Fin.snoc z yC)) τ := by
  let B : PlanarBox := ⟨0, 1, 0, 1, zero_lt_one, zero_lt_one⟩
  have hB_eq : B = PlanarBox.unitSquareBox := SetLike.coe_injective (by
    rw [PlanarBox.unitSquareBox_coe_eq_unitCube]; ext p
    simp [B, PlanarBox.mem_iff, EuclideanSpace.mem_unitCube_iff, Fin.forall_fin_two])
  let A : PlanarBox := ⟨-1, 0, 0, 1, by norm_num, by norm_num⟩
  let C : PlanarBox := ⟨1, 2, 0, 1, by norm_num, by norm_num⟩
  let yA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 1 / 2]
  let yC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 1 / 2]
  let z : Fin 2 → EuclideanSpace ℝ (Fin 2)
    | ⟨0, _⟩ => WithLp.toLp 2 ![1 / 4, 1 / 2]
    | ⟨1, _⟩ => WithLp.toLp 2 ![3 / 4, 1 / 2]
  have hyA : yA ∈ (A : Set _) \ (B : Set _) :=
    ⟨by rw [SetLike.mem_coe, PlanarBox.mem_iff]; simp [yA, A]; norm_num, fun h ↦ by
      rw [SetLike.mem_coe, PlanarBox.mem_iff] at h; simp [yA, B] at h; norm_num at h⟩
  have hyC : yC ∈ (C : Set _) \ (B : Set _) :=
    ⟨by rw [SetLike.mem_coe, PlanarBox.mem_iff]; simp [yC, C]; norm_num, fun h ↦ by
      rw [SetLike.mem_coe, PlanarBox.mem_iff] at h; simp [yC, B] at h; norm_num at h⟩
  have hz : ∀ i : Fin 2, z i ∈ B.interior := fun i ↦ by
    rw [PlanarBox.mem_interior_iff]; fin_cases i <;> (simp [z, B]; norm_num)
  have hA : A.SharesFullEdge B .left := by simp [A, B]
  have hC : C.SharesFullEdge B .right := by simp [C, B]
  obtain ⟨τ, hτ0, hτlast, hτnc⟩ := B.isNoncrossingPath_extend (by decide) hA hC hyA hyC
    (fun h ↦ by have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
                simp [yA, yC] at h0; norm_num at h0)
    z hz 1 ⟨fun i j hij ↦ by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij
      fin_cases i <;> fin_cases j <;> simp [z] at h0 ⊢ <;> norm_num at h0,
      fun e₁ e₂ hne ↦ absurd (Fin.ext (by omega)) hne⟩
    (fun j ↦ by
      rw [B.infDist_edgeSet (B.interior_subset (hz _)) .left,
        B.infDist_edgeSet (B.interior_subset (hz j)) .left]
      fin_cases j <;> [simp [z, B]; (simp [z, B]; norm_num)])
    (fun j ↦ by
      rw [B.infDist_edgeSet (B.interior_subset (hz _)) .right,
        B.infDist_edgeSet (B.interior_subset (hz j)) .right]
      fin_cases j <;> [(simp [z, B]; norm_num); simp [z, B]])
  rw [hB_eq] at hA hC hyA hyC
  exact ⟨A, C, yA, yC, z, τ, hA, hC, hyA, hyC, hτ0, hτlast, hτnc⟩

end NonVacuityWitnesses

end EuclideanGeometry
