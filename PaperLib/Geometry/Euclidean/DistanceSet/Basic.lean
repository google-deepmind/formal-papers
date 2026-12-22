/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.TwoDistance.Basic

/-!
# Distance Sets and Squared Distance Sets in Metric and Euclidean Spaces

Foundational definitions and symmetry APIs for the distance set, squared distance set $D(X)$,
and finite $s$-distance sets (`Set.IsDistanceSet`) in general pseudometric, metric, and normed real
spaces, bridging cleanly to `Set.HasSquaredDistancesIn` and `Set.IsTwoDistanceSet` from
`PaperLib.Geometry.Euclidean.TwoDistance.Basic`.

## Main declarations

* `Set.distances`, `Set.sqDistances`: the sets of positive pairwise distances and squared distances
  between distinct points of `X`.
* `Set.ncard_distances_eq_ncard_sqDistances`: `X.distances.ncard = X.sqDistances.ncard`
  unconditionally, via injectivity of squaring on $[0, \infty)$.
* `Set.IsDistanceSet`: `X` is a finite $s$-distance set (`X.Finite ∧ X.sqDistances.ncard = s`).
* `Set.IsDistanceSet.of_areCongruent`, `Set.IsDistanceSet.of_areSimilar`,
  `Set.isDistanceSet_image_smul`, `Set.IsDistanceSet.exists_inj_sqDistances`: congruence and
  similarity invariance and explicit enumeration of the squared distances.
* `Set.hasSquaredDistancesIn_iff_sqDistances_subset`, `Set.IsTwoDistanceSet.isDistanceSet`:
  interoperability bridges with two-distance sets.

## References

* Hiroshi Nozaki, *Bounds for sets with few distances distinct modulo a prime ideal*,
  arXiv:2203.04492 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set

section PseudoMetric

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- The set of pairwise distances `dist x y` between distinct points `x ≠ y` in `X`. -/
def distances (X : Set E) : Set ℝ :=
  {r : ℝ | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dist x y = r}

theorem distances_def (X : Set E) :
    X.distances = {r : ℝ | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dist x y = r} := rfl

@[simp, grind =]
theorem mem_distances_iff {X : Set E} {r : ℝ} :
    r ∈ X.distances ↔ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dist x y = r := Iff.rfl

@[simp, grind =]
theorem distances_empty : (∅ : Set E).distances = ∅ := by
  ext r; simp

@[simp, grind =]
theorem distances_singleton (x : E) : ({x} : Set E).distances = ∅ := by
  ext r; simp

/-- The set $D(X)$ of pairwise squared distances `dist x y ^ 2` between distinct points of `X`. -/
def sqDistances (X : Set E) : Set ℝ :=
  {r : ℝ | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dist x y ^ 2 = r}

theorem sqDistances_def (X : Set E) :
    X.sqDistances = {r : ℝ | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dist x y ^ 2 = r} := rfl

@[simp, grind =]
theorem mem_sqDistances_iff {X : Set E} {r : ℝ} :
    r ∈ X.sqDistances ↔ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dist x y ^ 2 = r := Iff.rfl

@[simp, grind =]
theorem sqDistances_empty : (∅ : Set E).sqDistances = ∅ := by
  ext r; simp

@[simp, grind =]
theorem sqDistances_singleton (x : E) : ({x} : Set E).sqDistances = ∅ := by
  ext r; simp

/-- Taking a subset of points restricts the squared distance set monotonically. -/
theorem sqDistances_mono {X Y : Set E} (h : X ⊆ Y) : X.sqDistances ⊆ Y.sqDistances := by
  rintro r ⟨x, hx, y, hy, hxy, rfl⟩
  exact ⟨x, h hx, y, h hy, hxy, rfl⟩

/-- Taking a subset of points restricts the distance set monotonically. -/
theorem distances_mono {X Y : Set E} (h : X ⊆ Y) : X.distances ⊆ Y.distances := by
  rintro r ⟨x, hx, y, hy, hxy, rfl⟩
  exact ⟨x, h hx, y, h hy, hxy, rfl⟩

/-- Every subsingleton set has empty squared distance set. -/
theorem sqDistances_eq_empty_of_subsingleton {X : Set E} (h : X.Subsingleton) :
    X.sqDistances = ∅ := by
  ext r
  simp only [mem_sqDistances_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x hx y hy hxy
  exact absurd (h hx hy) hxy

/-- Every pairwise distance in `X.distances` is nonnegative. -/
theorem distances_nonneg {X : Set E} {r : ℝ} (hr : r ∈ X.distances) : 0 ≤ r := by
  rcases hr with ⟨x, _, y, _, _, rfl⟩
  exact dist_nonneg

/-- Every pairwise squared distance in `X.sqDistances` is nonnegative. -/
theorem sqDistances_nonneg {X : Set E} {r : ℝ} (hr : r ∈ X.sqDistances) : 0 ≤ r := by
  rcases hr with ⟨x, _, y, _, _, rfl⟩
  positivity

/-- The squared distance set `X.sqDistances` is the image of `X.distances` under `r ↦ r ^ 2`. -/
theorem sqDistances_eq_image_sq_distances (X : Set E) :
    X.sqDistances = (fun r : ℝ ↦ r ^ 2) '' X.distances := by
  ext r
  simp only [mem_sqDistances_iff, mem_image, mem_distances_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨dist x y, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
  · rintro ⟨d, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, hxy, rfl⟩

/-- Squaring injects `X.distances` onto `X.sqDistances`, so both sets have the same cardinality. -/
theorem ncard_distances_eq_ncard_sqDistances (X : Set E) :
    X.distances.ncard = X.sqDistances.ncard := by
  rw [sqDistances_eq_image_sq_distances]
  refine (Set.InjOn.ncard_image (f := fun r : ℝ ↦ r ^ 2) (s := X.distances) ?_).symm
  intro a ha b hb hab
  have ha0 : 0 ≤ a := distances_nonneg ha
  have hb0 : 0 ≤ b := distances_nonneg hb
  nlinarith

/-- If `X` is finite, then its distance set `X.distances` is finite. -/
theorem Finite.distances_finite {X : Set E} (hX : X.Finite) : X.distances.Finite := by
  refine ((hX.prod hX).image fun p : E × E ↦ dist p.1 p.2).subset ?_
  rintro r ⟨x, hx, y, hy, _, rfl⟩
  exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- If `X` is finite, then its squared distance set `X.sqDistances` is finite. -/
theorem Finite.sqDistances_finite {X : Set E} (hX : X.Finite) : X.sqDistances.Finite := by
  rw [sqDistances_eq_image_sq_distances]
  exact hX.distances_finite.image _

/-- Congruent sets have identical squared distance sets. -/
theorem sqDistances_of_areCongruent {X : Set E} {Y : Set F} (hc : X.AreCongruent Y) :
    X.sqDistances = Y.sqDistances := by
  obtain ⟨e, he⟩ := hc
  ext r
  simp only [mem_sqDistances_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨(e ⟨x, hx⟩ : F), (e ⟨x, hx⟩).property, (e ⟨y, hy⟩ : F), (e ⟨y, hy⟩).property, ?_, ?_⟩
    · intro h
      exact hxy (congrArg Subtype.val (e.injective (Subtype.ext h)))
    · have hd := he.dist_eq ⟨x, hx⟩ ⟨y, hy⟩
      rw [← hd]
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨(e.symm ⟨u, hu⟩ : E), (e.symm ⟨u, hu⟩).property,
      (e.symm ⟨v, hv⟩ : E), (e.symm ⟨v, hv⟩).property, ?_, ?_⟩
    · intro h
      exact huv (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
    · have hd := he.dist_eq (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩)
      rw [e.apply_symm_apply, e.apply_symm_apply] at hd
      rw [hd]

/-- An injective isometry preserves the squared distance set `sqDistances`. -/
theorem sqDistances_image_isometry_of_injective {X : Set E} {f : E → F}
    (hf : Isometry f) (hinj : Function.Injective f) :
    (f '' X).sqDistances = X.sqDistances :=
  (sqDistances_of_areCongruent (AreCongruent.of_isometry hf hinj)).symm

/-- A set `X` is a **finite $s$-distance set** if `X` is finite and `X.sqDistances` has
cardinality `s` (equivalently `X.distances.ncard = s`). -/
def IsDistanceSet (X : Set E) (s : ℕ) : Prop :=
  X.Finite ∧ X.sqDistances.ncard = s

theorem isDistanceSet_def (X : Set E) (s : ℕ) :
    X.IsDistanceSet s ↔ X.Finite ∧ X.sqDistances.ncard = s := Iff.rfl

@[simp, grind =]
theorem isDistanceSet_iff (X : Set E) (s : ℕ) :
    X.IsDistanceSet s ↔ X.Finite ∧ X.distances.ncard = s := by
  rw [isDistanceSet_def, ncard_distances_eq_ncard_sqDistances]

/-- An `s`-distance set is finite. -/
theorem IsDistanceSet.finite {X : Set E} {s : ℕ} (h : X.IsDistanceSet s) : X.Finite := h.1

/-- An `s`-distance set has finite squared distance set. -/
theorem IsDistanceSet.sqDistances_finite {X : Set E} {s : ℕ} (h : X.IsDistanceSet s) :
    X.sqDistances.Finite :=
  h.1.sqDistances_finite

/-- An `s`-distance set has exactly `s` squared distances (`X.sqDistances.ncard = s`). -/
theorem IsDistanceSet.ncard_sqDistances {X : Set E} {s : ℕ} (h : X.IsDistanceSet s) :
    X.sqDistances.ncard = s := h.2

/-- The empty set is a `0`-distance set. -/
theorem isDistanceSet_empty : (∅ : Set E).IsDistanceSet 0 :=
  ⟨finite_empty, by simp⟩

/-- Any singleton set is a `0`-distance set. -/
theorem isDistanceSet_singleton (x : E) : ({x} : Set E).IsDistanceSet 0 :=
  ⟨finite_singleton x, by simp⟩

/-- A finite set is a `0`-distance set if and only if it is a subsingleton (`|X| ≤ 1`). -/
theorem isDistanceSet_zero_iff_subsingleton {X : Set E} (hfin : X.Finite) :
    X.IsDistanceSet 0 ↔ X.Subsingleton := by
  rw [isDistanceSet_def, and_iff_right hfin, ncard_eq_zero hfin.sqDistances_finite]
  constructor
  · intro h0 x hx y hy
    by_contra hxy
    have hmem : dist x y ^ 2 ∈ X.sqDistances := ⟨x, hx, y, hy, hxy, rfl⟩
    rw [h0] at hmem
    exact hmem
  · exact sqDistances_eq_empty_of_subsingleton

/-- Being a finite `s`-distance set is invariant under congruence. -/
theorem IsDistanceSet.of_areCongruent {X : Set E} {Y : Set F} {s : ℕ}
    (hc : X.AreCongruent Y) (h : X.IsDistanceSet s) : Y.IsDistanceSet s := by
  obtain ⟨e, he⟩ := hc
  have : Finite ↑X := h.1
  exact ⟨Finite.of_equiv (↑X) e, by rw [← sqDistances_of_areCongruent ⟨e, he⟩, h.2]⟩

/-- An injective isometry preserves `IsDistanceSet s`. -/
theorem IsDistanceSet.image_isometry_of_injective {X : Set E} {s : ℕ} {f : E → F}
    (hf : Isometry f) (hinj : Function.Injective f) (h : X.IsDistanceSet s) :
    (f '' X).IsDistanceSet s :=
  h.of_areCongruent (AreCongruent.of_isometry hf hinj)

/-- Being a finite `s`-distance set is invariant under similarity. -/
theorem IsDistanceSet.of_areSimilar {X : Set E} {Y : Set F} {s : ℕ}
    (hs : X.AreSimilar Y) (h : X.IsDistanceSet s) : Y.IsDistanceSet s := by
  obtain ⟨e, r, hr, hdist⟩ := hs
  have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
  have hsq : Y.sqDistances = (fun t : ℝ ↦ (r : ℝ)⁻¹ ^ 2 * t) '' X.sqDistances := by
    ext u
    simp only [mem_sqDistances_iff, mem_image]
    constructor
    · rintro ⟨y₁, hy₁, y₂, hy₂, hy12, rfl⟩
      let x₁ := e.symm ⟨y₁, hy₁⟩
      let x₂ := e.symm ⟨y₂, hy₂⟩
      have hx12 : (x₁ : E) ≠ (x₂ : E) := fun heq ↦
        hy12 (congrArg Subtype.val (e.symm.injective (Subtype.ext heq)))
      have hd : dist (x₁ : E) (x₂ : E) = (r : ℝ) * dist y₁ y₂ := by
        have hed := congrArg ENNReal.toReal (hdist x₁ x₂)
        have he1 : (e x₁ : F) = y₁ := congrArg Subtype.val (e.apply_symm_apply ⟨y₁, hy₁⟩)
        have he2 : (e x₂ : F) = y₂ := congrArg Subtype.val (e.apply_symm_apply ⟨y₂, hy₂⟩)
        simpa [ENNReal.toReal_mul, edist_dist, he1, he2] using hed
      refine ⟨dist (x₁ : E) (x₂ : E) ^ 2, ⟨x₁.val, x₁.property, x₂.val, x₂.property, hx12, rfl⟩, ?_⟩
      rw [hd, mul_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hr0)]
    · rintro ⟨t, ⟨x₁, hx₁, x₂, hx₂, hx12, rfl⟩, rfl⟩
      let y₁ := e ⟨x₁, hx₁⟩
      let y₂ := e ⟨x₂, hx₂⟩
      have hy12 : (y₁ : F) ≠ (y₂ : F) := fun heq ↦
        hx12 (congrArg Subtype.val (e.injective (Subtype.ext heq)))
      have hd : dist (x₁ : E) (x₂ : E) = (r : ℝ) * dist (y₁ : F) (y₂ : F) := by
        have hed := congrArg ENNReal.toReal (hdist ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)
        simpa [ENNReal.toReal_mul, edist_dist] using hed
      refine ⟨y₁.val, y₁.property, y₂.val, y₂.property, hy12, ?_⟩
      rw [hd, mul_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hr0)]
  have : Finite ↑X := h.1
  refine ⟨Finite.of_equiv (↑X) e, ?_⟩
  rw [hsq, InjOn.ncard_image (fun a _ b _ hab ↦
    mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hr0)) hab), h.2]

/-- Enumerate the squared distances of an $s$-distance set injectively via `Fin s`. -/
theorem IsDistanceSet.exists_inj_sqDistances {X : Set E} {s : ℕ} (h : X.IsDistanceSet s) :
    ∃ α : Fin s → ℝ, Function.Injective α ∧ Set.range α = X.sqDistances := by
  classical
  have hfin := h.sqDistances_finite
  have hcard : hfin.toFinset.card = s := by
    rw [← h.2, ncard_eq_toFinset_card X.sqDistances hfin]
  let e : Fin s ≃ hfin.toFinset :=
    (finCongr hcard.symm).trans hfin.toFinset.equivFin.symm
  refine ⟨fun i ↦ (e i : ℝ), Subtype.val_injective.comp e.injective, ?_⟩
  ext r
  simp only [mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact (hfin.mem_toFinset).mp (e i).property
  · intro hr
    exact ⟨e.symm ⟨r, hfin.mem_toFinset.mpr hr⟩, by simp⟩

end PseudoMetric

section Metric

variable {E F : Type*} [MetricSpace E] [PseudoMetricSpace F]

/-- In a genuine metric space, every squared distance between distinct points is strictly
positive. -/
theorem sqDistances_pos {X : Set E} {r : ℝ} (hr : r ∈ X.sqDistances) : 0 < r := by
  rcases hr with ⟨x, _, y, _, hxy, rfl⟩
  exact pow_pos (dist_pos.mpr hxy) 2

/-- In a genuine metric space, every distance between distinct points is strictly positive. -/
theorem distances_pos {X : Set E} {r : ℝ} (hr : r ∈ X.distances) : 0 < r := by
  rcases hr with ⟨x, _, y, _, hxy, rfl⟩
  exact dist_pos.mpr hxy

/-- An isometry out of a metric space preserves `sqDistances`. -/
theorem sqDistances_image_isometry {X : Set E} {f : E → F} (hf : Isometry f) :
    (f '' X).sqDistances = X.sqDistances :=
  sqDistances_image_isometry_of_injective hf hf.injective

/-- An isometry out of a metric space preserves `IsDistanceSet s`. -/
theorem IsDistanceSet.image_isometry {X : Set E} {s : ℕ} {f : E → F} (hf : Isometry f)
    (h : X.IsDistanceSet s) : (f '' X).IsDistanceSet s :=
  h.image_isometry_of_injective hf hf.injective

end Metric

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- Norm-difference characterization of `X.sqDistances` in a normed additive commutative group. -/
theorem mem_sqDistances_iff_norm_sq {X : Set E} {r : ℝ} :
    r ∈ X.sqDistances ↔ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ‖x - y‖ ^ 2 = r := by
  simp only [mem_sqDistances_iff, dist_eq_norm]

/-- Translation invariance of `sqDistances` in a normed additive commutative group. -/
theorem sqDistances_image_vadd (X : Set E) (v : E) :
    ((v +ᵥ ·) '' X).sqDistances = X.sqDistances :=
  sqDistances_image_isometry (Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm])

/-- Scaling `X` by a nonzero scalar `c` scales `X.sqDistances` by `c ^ 2`. -/
theorem sqDistances_image_smul [NormedSpace ℝ E] (X : Set E) {c : ℝ} (hc : c ≠ 0) :
    ((c • ·) '' X).sqDistances = (fun t : ℝ ↦ c ^ 2 * t) '' X.sqDistances := by
  ext r
  simp only [mem_sqDistances_iff_norm_sq, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, rfl⟩
    refine ⟨‖x - y‖ ^ 2, ⟨x, hx, y, hy, fun h ↦ hne (congrArg (c • ·) h), rfl⟩, ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  · rintro ⟨t, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
    refine ⟨c • x, ⟨x, hx, rfl⟩, c • y, ⟨y, hy, rfl⟩, fun h ↦ hxy (smul_right_injective E hc h), ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Nonzero homothety preserves `IsDistanceSet s`. -/
theorem isDistanceSet_image_smul [NormedSpace ℝ E] {X : Set E} {s : ℕ} {c : ℝ} (hc : c ≠ 0)
    (h : X.IsDistanceSet s) : ((c • ·) '' X).IsDistanceSet s :=
  h.of_areSimilar (AreSimilar.of_smul X hc)

/-- `X.HasSquaredDistancesIn a b` holds if and only if `X.sqDistances ⊆ {a, b}`. -/
theorem hasSquaredDistancesIn_iff_sqDistances_subset {X : Set E} {a b : ℝ} :
    X.HasSquaredDistancesIn a b ↔ X.sqDistances ⊆ {a, b} := by
  simp only [hasSquaredDistancesIn_def, subset_def, mem_sqDistances_iff_norm_sq,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro h r ⟨x, hx, y, hy, hxy, rfl⟩
    exact h x hx y hy hxy
  · intro h x hx y hy hxy
    exact h _ ⟨x, hx, y, hy, hxy, rfl⟩

/-- A two-distance set in a finite-dimensional real inner product space is a `2`-distance set. -/
theorem IsTwoDistanceSet.isDistanceSet [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (h : X.IsTwoDistanceSet) : X.IsDistanceSet 2 := by
  rcases h with ⟨a, b, ha, hab, hdist, ⟨x₁, hx₁, y₁, hy₁, h₁⟩, ⟨x₂, hx₂, y₂, hy₂, h₂⟩⟩
  have hfin : X.Finite := hdist.finite ha (ha.trans hab)
  have ha_mem : a ∈ X.sqDistances := by
    refine mem_sqDistances_iff_norm_sq.mpr ⟨x₁, hx₁, y₁, hy₁, fun heq ↦ ?_, h₁⟩
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at h₁
    linarith
  have hb_mem : b ∈ X.sqDistances := by
    refine mem_sqDistances_iff_norm_sq.mpr ⟨x₂, hx₂, y₂, hy₂, fun heq ↦ ?_, h₂⟩
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at h₂
    linarith
  have hsub : X.sqDistances ⊆ {a, b} :=
    hasSquaredDistancesIn_iff_sqDistances_subset.mp hdist
  have heq : X.sqDistances = {a, b} := by
    refine le_antisymm hsub ?_
    intro r hr
    rcases mem_insert_iff.mp hr with rfl | hr'
    · exact ha_mem
    · rw [mem_singleton_iff.mp hr']; exact hb_mem
  refine ⟨hfin, ?_⟩
  rw [heq, ncard_pair hab.ne]

end Normed

section Witnesses

/-- Concrete positive and negative `IsDistanceSet` witnesses: the `3`-point arithmetic progression
`{0, 1, 2}` in `ℝ` is a `2`-distance set (`D(X) = {1, 4}`) and not a `1`-distance set. -/
theorem exists_isDistanceSet_two_and_not_one :
    ∃ X : Set ℝ, X = {(0 : ℝ), 1, 2} ∧
      X.IsDistanceSet 2 ∧ ¬ X.IsDistanceSet 1 ∧ X.sqDistances = {1, 4} := by
  let X : Set ℝ := {(0 : ℝ), 1, 2}
  have hfin : X.Finite := by simp [X]
  have hsq : X.sqDistances = {1, 4} := by
    ext r
    simp only [mem_sqDistances_iff, Real.dist_eq, X, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, y, rfl | rfl | rfl, hxy, rfl⟩
      all_goals
        first
        | exact absurd rfl hxy
        | (left; solve | norm_num)
        | (right; solve | norm_num)
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, 1, Or.inr (Or.inl rfl), by norm_num, by norm_num⟩
      · exact ⟨0, Or.inl rfl, 2, Or.inr (Or.inr rfl), by norm_num, by norm_num⟩
  have hncard : X.sqDistances.ncard = 2 := by
    rw [hsq, ncard_pair (by norm_num)]
  exact ⟨X, rfl, ⟨hfin, hncard⟩, fun ⟨_, h1⟩ ↦ by omega, hsq⟩

end Witnesses

end Set
