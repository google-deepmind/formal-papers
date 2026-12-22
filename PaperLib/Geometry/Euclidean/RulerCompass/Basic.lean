module

public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic

/-!
# Planar Ruler-and-Compass Constructions and Intersection Bounds

This module formalizes planar ruler-and-compass constructions on `EuclideanSpace ℝ (Fin 2)`,
including lines through two distinct points, circles defined by a center and a point on the
circumference, step-bounded construction states, optimal step counts, curve intersection
finiteness and cardinality bounds, and concrete construction witnesses.

## Main declarations

* `EuclideanGeometry.rulerLine`, `EuclideanGeometry.rulerLine_def`,
  `EuclideanGeometry.left_mem_rulerLine`, `EuclideanGeometry.right_mem_rulerLine`,
  `EuclideanGeometry.rulerLine_symm`, `EuclideanGeometry.mem_rulerLine_iff`,
  `EuclideanGeometry.mem_rulerLine_iff_det`, `EuclideanGeometry.rulerLine_eq_of_mem_of_mem_of_ne`:
  lines spanned by pairs of points in $\mathbb{R}^2$.
* `EuclideanGeometry.compassCircle`, `EuclideanGeometry.compassCircle_def`,
  `EuclideanGeometry.snd_mem_compassCircle`, `EuclideanGeometry.mem_compassCircle_iff`,
  `EuclideanGeometry.mem_compassCircle_iff_dist_sq`,
  `EuclideanGeometry.rulerLine_ne_compassCircle`: circles determined by center and boundary point,
  and non-coincidence of lines and circles.
* `EuclideanGeometry.IsConstructionCurve`, `EuclideanGeometry.isConstructionCurve_def`,
  `EuclideanGeometry.isConstructionCurve_iff`: admissible ruler lines and compass circles from a
  point set.
* `EuclideanGeometry.IsConstructibleState`, `EuclideanGeometry.IsConstructibleState.base_subset`,
  `EuclideanGeometry.IsConstructibleState.curves_isConstructionCurve`,
  `EuclideanGeometry.IsConstructibleState.finite_curves`,
  `EuclideanGeometry.IsConstructibleState.one_step_mem_or`,
  `EuclideanGeometry.IsConstructibleState.two_step_mem_or`: inductive $k$-step construction states.
* `EuclideanGeometry.ConstructibleWithinSteps`, `EuclideanGeometry.constructibleWithinSteps_def`,
  `EuclideanGeometry.constructibleWithinSteps_iff`,
  `EuclideanGeometry.ConstructibleWithinSteps.mono`,
  `EuclideanGeometry.constructibleWithinSteps_zero_iff`,
  `EuclideanGeometry.constructibleWithinSteps_one_iff`,
  `EuclideanGeometry.constructibleWithinSteps_two_iff`: constructibility within at most $k$ steps.
* `EuclideanGeometry.optimalConstructionSteps`, `EuclideanGeometry.optimalConstructionSteps_def`,
  `EuclideanGeometry.optimalConstructionSteps_eq_iff`,
  `EuclideanGeometry.optimalConstructionSteps_le_of_constructible`,
  `EuclideanGeometry.le_optimalConstructionSteps_of_not_constructible`: minimum number of steps.
* `EuclideanGeometry.finite_rulerLine_inter_rulerLine`,
  `EuclideanGeometry.ncard_rulerLine_inter_rulerLine_le_one`,
  `EuclideanGeometry.finite_rulerLine_inter_compassCircle`,
  `EuclideanGeometry.ncard_rulerLine_inter_compassCircle_le_two`,
  `EuclideanGeometry.finite_compassCircle_inter_compassCircle`,
  `EuclideanGeometry.ncard_compassCircle_inter_compassCircle_le_two`: intersection finiteness and
  cardinality bounds for distinct lines and circles.
* `EuclideanGeometry.equilateralTop_constructibleWithinSteps_two`,
  `EuclideanGeometry.not_constructibleWithinSteps_zero_empty`: positive and negative construction
  witnesses.

## Source correspondence

* Section:
  - Definition: `EuclideanGeometry.rulerLine`,
    `EuclideanGeometry.compassCircle`, `EuclideanGeometry.IsConstructionCurve`,
    `EuclideanGeometry.mem_rulerLine_iff`, `EuclideanGeometry.mem_rulerLine_iff_det`,
    `EuclideanGeometry.rulerLine_eq_of_mem_of_mem_of_ne`,
    `EuclideanGeometry.mem_compassCircle_iff`, `EuclideanGeometry.rulerLine_ne_compassCircle`.
  - Definition: `EuclideanGeometry.IsConstructibleState`,
    `EuclideanGeometry.IsConstructibleState.base_subset`,
    `EuclideanGeometry.IsConstructibleState.curves_isConstructionCurve`,
    `EuclideanGeometry.IsConstructibleState.finite_curves`,
    `EuclideanGeometry.IsConstructibleState.one_step_mem_or`,
    `EuclideanGeometry.IsConstructibleState.two_step_mem_or`,
    `EuclideanGeometry.ConstructibleWithinSteps`, `EuclideanGeometry.ConstructibleWithinSteps.mono`,
    `EuclideanGeometry.constructibleWithinSteps_zero_iff`,
    `EuclideanGeometry.constructibleWithinSteps_one_iff`,
    `EuclideanGeometry.constructibleWithinSteps_two_iff`,
    `EuclideanGeometry.optimalConstructionSteps`,
    `EuclideanGeometry.optimalConstructionSteps_eq_iff`,
    `EuclideanGeometry.optimalConstructionSteps_le_of_constructible`,
    `EuclideanGeometry.le_optimalConstructionSteps_of_not_constructible`.
  - Proposition:
    `EuclideanGeometry.finite_rulerLine_inter_rulerLine`,
    `EuclideanGeometry.ncard_rulerLine_inter_rulerLine_le_one`,
    `EuclideanGeometry.finite_rulerLine_inter_compassCircle`,
    `EuclideanGeometry.ncard_rulerLine_inter_compassCircle_le_two`,
    `EuclideanGeometry.finite_compassCircle_inter_compassCircle`,
    `EuclideanGeometry.ncard_compassCircle_inter_compassCircle_le_two`.
  - Proposition:
    `EuclideanGeometry.equilateralTop_constructibleWithinSteps_two`,
    `EuclideanGeometry.not_constructibleWithinSteps_zero_empty`.
-/

public section

namespace EuclideanGeometry

open Metric Set

/-! ### Ruler lines, compass circles, and construction curves -/

section ConstructionCurves

/-- The planar line determined by `p` and `q`, defined as the affine span of `{p, q}` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rulerLine (p q : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `EuclideanGeometry.rulerLine`. -/
lemma rulerLine_def (p q : EuclideanSpace ℝ (Fin 2)) :
    rulerLine p q = affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- The first defining point lies on `rulerLine p q`. -/
@[simp]
lemma left_mem_rulerLine (p q : EuclideanSpace ℝ (Fin 2)) : p ∈ rulerLine p q :=
  left_mem_affineSpan_pair ℝ p q

/-- The second defining point lies on `rulerLine p q`. -/
@[simp]
lemma right_mem_rulerLine (p q : EuclideanSpace ℝ (Fin 2)) : q ∈ rulerLine p q :=
  right_mem_affineSpan_pair ℝ p q

/-- Symmetry of `EuclideanGeometry.rulerLine` in its two defining points. -/
lemma rulerLine_symm (p q : EuclideanSpace ℝ (Fin 2)) : rulerLine p q = rulerLine q p := by
  rw [rulerLine_def, rulerLine_def, Set.pair_comm]

private lemma lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap p q t i = p i + t * (q i - p i) := by
  simp [AffineMap.lineMap_apply, add_comm]

/-- Determinant characterization of `EuclideanGeometry.rulerLine p q` for distinct points
`p ≠ q`. -/
lemma mem_rulerLine_iff_det {p q x : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    x ∈ rulerLine p q ↔ (x 0 - p 0) * (q 1 - p 1) = (x 1 - p 1) * (q 0 - p 0) := by
  have hmem : x ∈ rulerLine p q ↔ ∃ t : ℝ, x = AffineMap.lineMap p q t := by
    simpa [rulerLine_def, eq_comm] using
      (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ) (p := x) (p₁ := p) (p₂ := q))
  rw [hmem]
  constructor
  · rintro ⟨t, rfl⟩
    rw [lineMap_coord p q t 0, lineMap_coord p q t 1]
    ring
  · intro hdet
    by_cases h0 : q 0 - p 0 = 0
    · have h1 : q 1 - p 1 ≠ 0 := by
        intro h1
        apply hpq
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp h0).symm
        · exact (sub_eq_zero.mp h1).symm
      refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
      ext i
      fin_cases i <;> dsimp
      · rw [lineMap_coord, h0, mul_zero, add_zero]
        have hx0 : x 0 - p 0 = 0 := by
          have : (x 0 - p 0) * (q 1 - p 1) = 0 := by rw [hdet, h0, mul_zero]
          exact (mul_eq_zero.mp this).resolve_right h1
        linarith
      · rw [lineMap_coord]
        have hmul : (x 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) = x 1 - p 1 :=
          div_mul_cancel₀ _ h1
        linarith
    · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i
      fin_cases i <;> dsimp
      · rw [lineMap_coord]
        have hmul : (x 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) = x 0 - p 0 :=
          div_mul_cancel₀ _ h0
        linarith
      · rw [lineMap_coord]
        have hx1 : (x 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) = x 1 - p 1 := by
          rw [div_mul_eq_mul_div, hdet, mul_div_cancel_right₀ _ h0]
        linarith

/-- Parametric characterization of `EuclideanGeometry.rulerLine p q` for distinct points
`p ≠ q`. -/
lemma mem_rulerLine_iff {p q x : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    x ∈ rulerLine p q ↔ ∃ t : ℝ, x = AffineMap.lineMap p q t := by
  rw [mem_rulerLine_iff_det hpq]
  constructor
  · intro hdet
    have hmem : x ∈ rulerLine p q := (mem_rulerLine_iff_det hpq).mpr hdet
    simpa [rulerLine_def, eq_comm] using
      (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ) (p := x) (p₁ := p) (p₂ := q)).mp hmem
  · rintro ⟨t, rfl⟩
    rw [lineMap_coord p q t 0, lineMap_coord p q t 1]
    ring

/-- Any two distinct points on `rulerLine p q` (`p ≠ q`) span the same line `rulerLine p q`. -/
theorem rulerLine_eq_of_mem_of_mem_of_ne {p q a b : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (hab : a ≠ b) (ha : a ∈ rulerLine p q) (hb : b ∈ rulerLine p q) :
    rulerLine a b = rulerLine p q := by
  refine Subset.antisymm ?_ ?_
  · exact SetLike.coe_subset_coe.mpr (affineSpan_pair_le_of_mem_of_mem ha hb)
  · obtain ⟨t₁, rfl⟩ := (mem_rulerLine_iff hpq).mp ha
    obtain ⟨t₂, rfl⟩ := (mem_rulerLine_iff hpq).mp hb
    have ht : t₂ - t₁ ≠ 0 := by
      intro h
      apply hab
      have : t₁ = t₂ := by linarith
      subst this
      rfl
    have hp_mem : p ∈ rulerLine (AffineMap.lineMap p q t₁) (AffineMap.lineMap p q t₂) := by
      rw [mem_rulerLine_iff hab]
      refine ⟨-t₁ / (t₂ - t₁), ?_⟩
      ext i
      fin_cases i <;>
      · simp only [lineMap_coord]
        field_simp [ht]
        ring
    have hq_mem : q ∈ rulerLine (AffineMap.lineMap p q t₁) (AffineMap.lineMap p q t₂) := by
      rw [mem_rulerLine_iff hab]
      refine ⟨(1 - t₁) / (t₂ - t₁), ?_⟩
      ext i
      fin_cases i <;>
      · simp only [lineMap_coord]
        field_simp [ht]
        ring
    exact SetLike.coe_subset_coe.mpr (affineSpan_pair_le_of_mem_of_mem hp_mem hq_mem)

/-- The compass circle centered at `c` passing through `p` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def compassCircle (c p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere c (dist c p)

/-- Definitional unfolding of `EuclideanGeometry.compassCircle`. -/
lemma compassCircle_def (c p : EuclideanSpace ℝ (Fin 2)) :
    compassCircle c p = Metric.sphere c (dist c p) := by
  rfl

/-- The second defining point lies on `compassCircle c p`. -/
@[simp]
lemma snd_mem_compassCircle (c p : EuclideanSpace ℝ (Fin 2)) : p ∈ compassCircle c p := by
  rw [compassCircle_def, Metric.mem_sphere, dist_comm]

/-- Distance characterization of membership in `EuclideanGeometry.compassCircle`. -/
@[simp, grind =]
lemma mem_compassCircle_iff {c p x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ compassCircle c p ↔ dist x c = dist c p :=
  Metric.mem_sphere

/-- Squared-distance characterization of membership in `EuclideanGeometry.compassCircle`. -/
lemma mem_compassCircle_iff_dist_sq {c p x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ compassCircle c p ↔ dist x c ^ 2 = dist c p ^ 2 := by
  rw [mem_compassCircle_iff, sq_eq_sq₀ dist_nonneg dist_nonneg]

/-- A non-degenerate ruler line is never equal to a compass circle. -/
theorem rulerLine_ne_compassCircle {p q c r : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    rulerLine p q ≠ compassCircle c r := by
  intro heq
  have hdist_pos : 0 < dist p q := dist_pos.mpr hpq
  set t : ℝ := (dist p c + dist c r + 1) / dist p q
  have ht_nn : 0 ≤ t := div_nonneg (by positivity) hdist_pos.le
  set x : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap p q t
  have hx_line : x ∈ rulerLine p q := (mem_rulerLine_iff hpq).mpr ⟨t, rfl⟩
  have hx_circ : x ∈ compassCircle c r := heq ▸ hx_line
  rw [mem_compassCircle_iff] at hx_circ
  have hx_p : dist x p = t * dist p q := by
    have hv : x - p = t • (q - p) := by
      simp [x, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [dist_eq_norm, hv, norm_smul, Real.norm_of_nonneg ht_nn, dist_comm, dist_eq_norm]
  have hmul : t * dist p q = dist p c + dist c r + 1 := div_mul_cancel₀ _ hdist_pos.ne'
  have htri : dist x p ≤ dist x c + dist c p := dist_triangle x c p
  rw [dist_comm c p] at htri
  linarith

/-- Predicate stating that `C` is a valid ruler line or compass circle determined by points
in `S`. -/
def IsConstructionCurve (S C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ C = rulerLine p q) ∨
    (∃ c ∈ S, ∃ p ∈ S, c ≠ p ∧ C = compassCircle c p)

/-- Definitional unfolding of `EuclideanGeometry.IsConstructionCurve`. -/
lemma isConstructionCurve_def (S C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsConstructionCurve S C ↔
      (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ C = rulerLine p q) ∨
        (∃ c ∈ S, ∃ p ∈ S, c ≠ p ∧ C = compassCircle c p) :=
  Iff.rfl

/-- Characterization of `EuclideanGeometry.IsConstructionCurve`. -/
@[simp, grind =]
lemma isConstructionCurve_iff {S C : Set (EuclideanSpace ℝ (Fin 2))} :
    IsConstructionCurve S C ↔
      (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ C = rulerLine p q) ∨
        (∃ c ∈ S, ∃ p ∈ S, c ≠ p ∧ C = compassCircle c p) :=
  Iff.rfl

end ConstructionCurves

/-! ### Constructible states, step bounds, and optimal step count -/

section ConstructibleStates

/-- `IsConstructibleState G P₀ k P 𝒞` holds when `P` and `𝒞` are obtained from the initial
point set `P₀` (with pre-existing background curves `G`) in exactly `k` ruler-and-compass
steps, adding intersections of each newly drawn curve `C` with distinct curves `L ∈ G ∪ 𝒞`. -/
inductive IsConstructibleState (G : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (P₀ : Set (EuclideanSpace ℝ (Fin 2))) :
    ℕ → Set (EuclideanSpace ℝ (Fin 2)) → Set (Set (EuclideanSpace ℝ (Fin 2))) → Prop
  | base : IsConstructibleState G P₀ 0 P₀ ∅
  | step {k P 𝒞 C} (hstate : IsConstructibleState G P₀ k P 𝒞)
      (hC : IsConstructionCurve P C) :
      IsConstructibleState G P₀ (k + 1)
        (P ∪ {x | ∃ L ∈ G ∪ 𝒞, L ≠ C ∧ x ∈ C ∩ L}) (insert C 𝒞)

/-- The initial point set `P₀` is always contained in every constructible state's point set `P`. -/
theorem IsConstructibleState.base_subset {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h : IsConstructibleState G P₀ k P 𝒞) : P₀ ⊆ P := by
  induction h with
  | base => exact Subset.rfl
  | step _ _ ih => exact ih.trans subset_union_left

/-- Every curve recorded in `𝒞` during a constructible state is a ruler line or a compass circle
between distinct points. -/
theorem IsConstructibleState.curves_isConstructionCurve
    {G : Set (Set (EuclideanSpace ℝ (Fin 2)))} {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {k : ℕ} {P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h : IsConstructibleState G P₀ k P 𝒞) {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ 𝒞) :
    (∃ p q, p ≠ q ∧ C = rulerLine p q) ∨ (∃ c p, c ≠ p ∧ C = compassCircle c p) := by
  induction h with
  | base => simp at hC
  | @step m Pm 𝒞m Cnew _ hCnew ih =>
    rcases Set.mem_insert_iff.mp hC with rfl | hmem
    · rcases hCnew with ⟨p, _, q, _, hpq, rfl⟩ | ⟨c, _, p, _, hcp, rfl⟩
      · exact Or.inl ⟨p, q, hpq, rfl⟩
      · exact Or.inr ⟨c, p, hcp, rfl⟩
    · exact ih hmem

/-- After `k` construction steps, the set of drawn curves `𝒞` is finite of cardinality at most
`k`. -/
theorem IsConstructibleState.finite_curves {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h : IsConstructibleState G P₀ k P 𝒞) : 𝒞.Finite ∧ 𝒞.ncard ≤ k := by
  induction h with
  | base => exact ⟨Set.finite_empty, by simp⟩
  | @step m Pm 𝒞m C _ _ ih =>
    refine ⟨ih.1.insert C, ?_⟩
    exact (Set.ncard_insert_le C 𝒞m).trans (Nat.add_le_add_right ih.2 1)

private lemma isConstructibleState_zero_iff {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))} :
    IsConstructibleState G P₀ 0 P 𝒞 ↔ P = P₀ ∧ 𝒞 = ∅ := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact IsConstructibleState.base

private lemma isConstructibleState_one_iff {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))} :
    IsConstructibleState G P₀ 1 P 𝒞 ↔
      ∃ C, IsConstructionCurve P₀ C ∧
        P = P₀ ∪ {x | ∃ L ∈ G, L ≠ C ∧ x ∈ C ∩ L} ∧ 𝒞 = {C} := by
  constructor
  · intro h
    cases h with
    | step h0 hC =>
      obtain ⟨rfl, rfl⟩ := isConstructibleState_zero_iff.mp h0
      refine ⟨_, hC, ?_, by simp⟩
      ext x
      simp
  · rintro ⟨C, hC, rfl, rfl⟩
    simpa using IsConstructibleState.step (IsConstructibleState.base (G := G) (P₀ := P₀)) hC

private lemma isConstructibleState_two_iff {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))} :
    IsConstructibleState G P₀ 2 P 𝒞 ↔
      ∃ C₁ C₂, IsConstructionCurve P₀ C₁ ∧
        IsConstructionCurve (P₀ ∪ {y | ∃ L ∈ G, L ≠ C₁ ∧ y ∈ C₁ ∩ L}) C₂ ∧
        P = (P₀ ∪ {y | ∃ L ∈ G, L ≠ C₁ ∧ y ∈ C₁ ∩ L}) ∪
          {x | ∃ L ∈ G ∪ {C₁}, L ≠ C₂ ∧ x ∈ C₂ ∩ L} ∧
        𝒞 = {C₂, C₁} := by
  constructor
  · intro h
    cases h with
    | step h1 hC₂ =>
      obtain ⟨C₁, hC₁, rfl, rfl⟩ := isConstructibleState_one_iff.mp h1
      exact ⟨C₁, _, hC₁, hC₂, rfl, rfl⟩
  · rintro ⟨C₁, C₂, hC₁, hC₂, rfl, rfl⟩
    have h1 : IsConstructibleState G P₀ 1
        (P₀ ∪ {y | ∃ L ∈ G, L ≠ C₁ ∧ y ∈ C₁ ∩ L}) {C₁} :=
      isConstructibleState_one_iff.mpr ⟨C₁, hC₁, rfl, rfl⟩
    exact IsConstructibleState.step h1 hC₂

/-- Every point present after `1` construction step either lies in `P₀` or arises as an
intersection of a curve constructed from `P₀` with a distinct background curve in `G`. -/
theorem IsConstructibleState.one_step_mem_or {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h : IsConstructibleState G P₀ 1 P 𝒞) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P) :
    x ∈ P₀ ∨ ∃ C, IsConstructionCurve P₀ C ∧ ∃ L ∈ G, L ≠ C ∧ x ∈ C ∩ L := by
  obtain ⟨C, hC, rfl, _⟩ := isConstructibleState_one_iff.mp h
  rcases hx with hx₀ | hx₁
  · exact Or.inl hx₀
  · exact Or.inr ⟨C, hC, hx₁⟩

/-- Every point present after `2` construction steps lies in `P₀`, arises at step `1` on a curve
from `P₀`, or arises at step `2` on a curve from the step-`1` point set intersecting a distinct
curve in `G ∪ {C₁}`. -/
theorem IsConstructibleState.two_step_mem_or {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ P : Set (EuclideanSpace ℝ (Fin 2))} {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h : IsConstructibleState G P₀ 2 P 𝒞) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P) :
    x ∈ P₀ ∨
      (∃ C₁, IsConstructionCurve P₀ C₁ ∧ ∃ L ∈ G, L ≠ C₁ ∧ x ∈ C₁ ∩ L) ∨
      (∃ C₁ C₂, IsConstructionCurve P₀ C₁ ∧
        IsConstructionCurve (P₀ ∪ {y | ∃ L ∈ G, L ≠ C₁ ∧ y ∈ C₁ ∩ L}) C₂ ∧
        ∃ L ∈ G ∪ {C₁}, L ≠ C₂ ∧ x ∈ C₂ ∩ L) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, rfl, _⟩ := isConstructibleState_two_iff.mp h
  rcases hx with (hx₀ | hx₁) | hx₂
  · exact Or.inl hx₀
  · exact Or.inr (Or.inl ⟨C₁, hC₁, hx₁⟩)
  · exact Or.inr (Or.inr ⟨C₁, C₂, hC₁, hC₂, hx₂⟩)

/-- `ConstructibleWithinSteps G P₀ k S` holds when the target point set `S` is contained in a
point set `P` reachable from `(G, P₀)` in at most `k` ruler-and-compass steps. -/
def ConstructibleWithinSteps (G : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (P₀ : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ m ≤ k, ∃ P 𝒞, IsConstructibleState G P₀ m P 𝒞 ∧ S ⊆ P

/-- Definitional unfolding of `EuclideanGeometry.ConstructibleWithinSteps`. -/
lemma constructibleWithinSteps_def (G : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (P₀ : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    ConstructibleWithinSteps G P₀ k S ↔
      ∃ m ≤ k, ∃ P 𝒞, IsConstructibleState G P₀ m P 𝒞 ∧ S ⊆ P :=
  Iff.rfl

/-- Characterization of `EuclideanGeometry.ConstructibleWithinSteps`. -/
@[simp, grind =]
lemma constructibleWithinSteps_iff {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))} :
    ConstructibleWithinSteps G P₀ k S ↔
      ∃ m ≤ k, ∃ P 𝒞, IsConstructibleState G P₀ m P 𝒞 ∧ S ⊆ P :=
  Iff.rfl

/-- Monotonicity of `EuclideanGeometry.ConstructibleWithinSteps` in the step budget. -/
theorem ConstructibleWithinSteps.mono {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ S : Set (EuclideanSpace ℝ (Fin 2))} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : ConstructibleWithinSteps G P₀ k₁ S) :
    ConstructibleWithinSteps G P₀ k₂ S := by
  obtain ⟨m, hm, P, 𝒞, hstate, hsub⟩ := h
  exact ⟨m, hm.trans hk, P, 𝒞, hstate, hsub⟩

/-- A point set `S` is constructible in `0` steps if and only if `S ⊆ P₀`. -/
theorem constructibleWithinSteps_zero_iff {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ S : Set (EuclideanSpace ℝ (Fin 2))} :
    ConstructibleWithinSteps G P₀ 0 S ↔ S ⊆ P₀ := by
  constructor
  · rintro ⟨m, hm, P, 𝒞, hstate, hsub⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    obtain ⟨rfl, _⟩ := isConstructibleState_zero_iff.mp hstate
    exact hsub
  · intro hsub
    exact ⟨0, le_rfl, P₀, ∅, IsConstructibleState.base, hsub⟩

/-- Characterization of constructibility within `1` step. -/
theorem constructibleWithinSteps_one_iff {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ S : Set (EuclideanSpace ℝ (Fin 2))} :
    ConstructibleWithinSteps G P₀ 1 S ↔
      S ⊆ P₀ ∨
        ∃ C, IsConstructionCurve P₀ C ∧ S ⊆ P₀ ∪ {x | ∃ L ∈ G, L ≠ C ∧ x ∈ C ∩ L} := by
  constructor
  · rintro ⟨m, hm, P, 𝒞, hstate, hsub⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · obtain ⟨rfl, _⟩ := isConstructibleState_zero_iff.mp hstate
      exact Or.inl hsub
    · obtain ⟨C, hC, rfl, _⟩ := isConstructibleState_one_iff.mp hstate
      exact Or.inr ⟨C, hC, hsub⟩
  · rintro (hsub | ⟨C, hC, hsub⟩)
    · exact (constructibleWithinSteps_zero_iff.mpr hsub).mono (Nat.zero_le 1)
    · exact ⟨1, le_rfl, _, _, isConstructibleState_one_iff.mpr ⟨C, hC, rfl, rfl⟩, hsub⟩

/-- Characterization of constructibility within `2` steps. -/
theorem constructibleWithinSteps_two_iff {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ S : Set (EuclideanSpace ℝ (Fin 2))} :
    ConstructibleWithinSteps G P₀ 2 S ↔
      S ⊆ P₀ ∨
        (∃ C₁, IsConstructionCurve P₀ C₁ ∧ S ⊆ P₀ ∪ {x | ∃ L ∈ G, L ≠ C₁ ∧ x ∈ C₁ ∩ L}) ∨
        (∃ C₁ C₂, IsConstructionCurve P₀ C₁ ∧
          IsConstructionCurve (P₀ ∪ {y | ∃ L ∈ G, L ≠ C₁ ∧ y ∈ C₁ ∩ L}) C₂ ∧
          S ⊆ (P₀ ∪ {y | ∃ L ∈ G, L ≠ C₁ ∧ y ∈ C₁ ∩ L}) ∪
            {x | ∃ L ∈ G ∪ {C₁}, L ≠ C₂ ∧ x ∈ C₂ ∩ L}) := by
  constructor
  · rintro ⟨m, hm, P, 𝒞, hstate, hsub⟩
    have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm' with rfl | rfl | rfl
    · obtain ⟨rfl, _⟩ := isConstructibleState_zero_iff.mp hstate
      exact Or.inl hsub
    · obtain ⟨C₁, hC₁, rfl, _⟩ := isConstructibleState_one_iff.mp hstate
      exact Or.inr (Or.inl ⟨C₁, hC₁, hsub⟩)
    · obtain ⟨C₁, C₂, hC₁, hC₂, rfl, _⟩ := isConstructibleState_two_iff.mp hstate
      exact Or.inr (Or.inr ⟨C₁, C₂, hC₁, hC₂, hsub⟩)
  · rintro (hsub | ⟨C₁, hC₁, hsub⟩ | ⟨C₁, C₂, hC₁, hC₂, hsub⟩)
    · exact (constructibleWithinSteps_zero_iff.mpr hsub).mono (Nat.zero_le 2)
    · exact (constructibleWithinSteps_one_iff.mpr (Or.inr ⟨C₁, hC₁, hsub⟩)).mono (by norm_num)
    · exact ⟨2, le_rfl, _, _, isConstructibleState_two_iff.mpr ⟨C₁, C₂, hC₁, hC₂, rfl, rfl⟩,
        hsub⟩

/-- The minimum number of ruler-and-compass steps needed to construct `S` from `(G, P₀)` (returning
`0` by `Nat.sInf` totalization when `S` is not constructible in any finite number of steps). -/
noncomputable def optimalConstructionSteps (G : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (P₀ S : Set (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  sInf {k : ℕ | ConstructibleWithinSteps G P₀ k S}

/-- Definitional unfolding of `EuclideanGeometry.optimalConstructionSteps`. -/
lemma optimalConstructionSteps_def (G : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (P₀ S : Set (EuclideanSpace ℝ (Fin 2))) :
    optimalConstructionSteps G P₀ S = sInf {k : ℕ | ConstructibleWithinSteps G P₀ k S} := by
  rfl

/-- Characterization of `optimalConstructionSteps G P₀ S = m`, guarded by constructibility in
some finite number of steps. -/
theorem optimalConstructionSteps_eq_iff {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ S : Set (EuclideanSpace ℝ (Fin 2))} (hex : ∃ k, ConstructibleWithinSteps G P₀ k S)
    {m : ℕ} :
    optimalConstructionSteps G P₀ S = m ↔
      ConstructibleWithinSteps G P₀ m S ∧ ∀ n < m, ¬ ConstructibleWithinSteps G P₀ n S := by
  have hne : {k : ℕ | ConstructibleWithinSteps G P₀ k S}.Nonempty := hex
  constructor
  · intro heq
    refine ⟨?_, fun n hn ↦ ?_⟩
    · rw [← heq]
      exact Nat.sInf_mem hne
    · rw [← heq] at hn
      exact Nat.notMem_of_lt_sInf hn
  · rintro ⟨hm, hmin⟩
    apply le_antisymm
    · exact Nat.sInf_le hm
    · by_contra hlt
      push Not at hlt
      exact hmin _ hlt (Nat.sInf_mem hne)

/-- An upper bound on `optimalConstructionSteps G P₀ S` from any valid construction in `k`
steps. -/
theorem optimalConstructionSteps_le_of_constructible {G : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {P₀ S : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : ConstructibleWithinSteps G P₀ k S) :
    optimalConstructionSteps G P₀ S ≤ k :=
  Nat.sInf_le hk

/-- A lower bound `k + 1 ≤ optimalConstructionSteps G P₀ S` from impossibility within `k` steps,
guarded by finite-step constructibility of `S`. -/
theorem le_optimalConstructionSteps_of_not_constructible
    {G : Set (Set (EuclideanSpace ℝ (Fin 2)))} {P₀ S : Set (EuclideanSpace ℝ (Fin 2))}
    (hex : ∃ m, ConstructibleWithinSteps G P₀ m S) {k : ℕ}
    (hk : ¬ ConstructibleWithinSteps G P₀ k S) :
    k + 1 ≤ optimalConstructionSteps G P₀ S := by
  have hne : {m : ℕ | ConstructibleWithinSteps G P₀ m S}.Nonempty := hex
  by_contra hle
  push Not at hle
  have hle' : optimalConstructionSteps G P₀ S ≤ k := Nat.lt_succ_iff.mp hle
  exact hk ((Nat.sInf_mem hne).mono hle')

end ConstructibleStates

/-! ### Intersection finiteness and cardinality bounds -/

section IntersectionBounds

private lemma finite_and_ncard_le_two_of_at_most_two {α : Type*} {S : Set α}
    (h : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ x₃ ∈ S, x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃) :
    S.Finite ∧ S.ncard ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact ⟨Set.finite_empty, by simp⟩
  by_cases hsub : ∃ x₂ ∈ S, x₂ ≠ x₁
  · obtain ⟨x₂, hx₂, hne⟩ := hsub
    have hS_sub : S ⊆ ({x₁, x₂} : Set α) := by
      intro x hx
      rcases h x₁ hx₁ x₂ hx₂ x hx with h12 | rfl | rfl
      · exact False.elim (hne h12.symm)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hfin : ({x₁, x₂} : Set α).Finite := (Set.finite_singleton x₂).insert x₁
    refine ⟨hfin.subset hS_sub, ?_⟩
    calc S.ncard ≤ ({x₁, x₂} : Set α).ncard := Set.ncard_le_ncard hS_sub hfin
      _ ≤ ({x₂} : Set α).ncard + 1 := Set.ncard_insert_le x₁ {x₂}
      _ = 2 := by simp
  · push Not at hsub
    have hS_sub : S ⊆ ({x₁} : Set α) := fun x hx ↦ Set.mem_singleton_iff.mpr (hsub x hx)
    refine ⟨(Set.finite_singleton x₁).subset hS_sub, ?_⟩
    calc S.ncard ≤ ({x₁} : Set α).ncard := Set.ncard_le_ncard hS_sub (Set.finite_singleton x₁)
      _ = 1 := Set.ncard_singleton x₁
      _ ≤ 2 := by norm_num

private lemma quadratic_at_most_two_roots {a b d t₁ t₂ t₃ : ℝ} (ha : a ≠ 0)
    (h₁ : a * t₁ ^ 2 + b * t₁ + d = 0)
    (h₂ : a * t₂ ^ 2 + b * t₂ + d = 0)
    (h₃ : a * t₃ ^ 2 + b * t₃ + d = 0) :
    t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
  by_cases h₁₂ : t₁ = t₂
  · exact Or.inl h₁₂
  by_cases h₁₃ : t₁ = t₃
  · exact Or.inr (Or.inl h₁₃)
  have h12 : (t₁ - t₂) * (a * (t₁ + t₂) + b) = 0 := by linear_combination h₁ - h₂
  have h13 : (t₁ - t₃) * (a * (t₁ + t₃) + b) = 0 := by linear_combination h₁ - h₃
  have hs12 : a * (t₁ + t₂) + b = 0 := (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr h₁₂)
  have hs13 : a * (t₁ + t₃) + b = 0 := (mul_eq_zero.mp h13).resolve_left (sub_ne_zero.mpr h₁₃)
  have h23 : a * (t₂ - t₃) = 0 := by linear_combination hs12 - hs13
  exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp h23).resolve_left ha)))

private lemma subsingleton_rulerLine_inter_rulerLine {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) (hne : rulerLine p₁ q₁ ≠ rulerLine p₂ q₂) :
    (rulerLine p₁ q₁ ∩ rulerLine p₂ q₂).Subsingleton := by
  intro a ha b hb
  by_contra hab
  apply hne
  rw [← rulerLine_eq_of_mem_of_mem_of_ne h₁ hab ha.1 hb.1,
    rulerLine_eq_of_mem_of_mem_of_ne h₂ hab ha.2 hb.2]

/-- Two distinct non-degenerate ruler lines intersect in a finite set. -/
theorem finite_rulerLine_inter_rulerLine {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) (hne : rulerLine p₁ q₁ ≠ rulerLine p₂ q₂) :
    (rulerLine p₁ q₁ ∩ rulerLine p₂ q₂).Finite :=
  (subsingleton_rulerLine_inter_rulerLine h₁ h₂ hne).finite

/-- Two distinct non-degenerate ruler lines intersect in at most `1` point. -/
theorem ncard_rulerLine_inter_rulerLine_le_one {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) (hne : rulerLine p₁ q₁ ≠ rulerLine p₂ q₂) :
    (rulerLine p₁ q₁ ∩ rulerLine p₂ q₂).ncard ≤ 1 :=
  (Set.ncard_le_one (finite_rulerLine_inter_rulerLine h₁ h₂ hne)).mpr
    (subsingleton_rulerLine_inter_rulerLine h₁ h₂ hne)

private lemma rulerLine_inter_compassCircle_bounds {p q c r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) :
    (rulerLine p q ∩ compassCircle c r).Finite ∧
      (rulerLine p q ∩ compassCircle c r).ncard ≤ 2 := by
  refine finite_and_ncard_le_two_of_at_most_two ?_
  intro x₁ hx₁ x₂ hx₂ x₃ hx₃
  obtain ⟨t₁, rfl⟩ := (mem_rulerLine_iff hpq).mp hx₁.1
  obtain ⟨t₂, rfl⟩ := (mem_rulerLine_iff hpq).mp hx₂.1
  obtain ⟨t₃, rfl⟩ := (mem_rulerLine_iff hpq).mp hx₃.1
  set a : ℝ := (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2
  set b : ℝ := 2 * ((p 0 - c 0) * (q 0 - p 0) + (p 1 - c 1) * (q 1 - p 1))
  set d : ℝ := (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 - dist c r ^ 2
  have ha : a ≠ 0 := by
    have hpos : 0 < dist q p ^ 2 := sq_pos_of_pos (dist_pos.mpr hpq.symm)
    rw [dist_sq_eq] at hpos
    exact hpos.ne'
  have hq_eq : ∀ t : ℝ, AffineMap.lineMap p q t ∈ compassCircle c r →
      a * t ^ 2 + b * t + d = 0 := by
    intro t ht
    rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, lineMap_coord, lineMap_coord] at ht
    linear_combination ht
  rcases quadratic_at_most_two_roots ha (hq_eq t₁ hx₁.2) (hq_eq t₂ hx₂.2) (hq_eq t₃ hx₃.2) with
    rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- A non-degenerate ruler line and a compass circle intersect in a finite set. -/
theorem finite_rulerLine_inter_compassCircle {p q c r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) : (rulerLine p q ∩ compassCircle c r).Finite :=
  (rulerLine_inter_compassCircle_bounds hpq).1

/-- A non-degenerate ruler line and a compass circle intersect in at most `2` points. -/
theorem ncard_rulerLine_inter_compassCircle_le_two {p q c r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) : (rulerLine p q ∩ compassCircle c r).ncard ≤ 2 :=
  (rulerLine_inter_compassCircle_bounds hpq).2

private lemma compassCircle_inter_compassCircle_bounds
    {c₁ p₁ c₂ p₂ : EuclideanSpace ℝ (Fin 2)} (h₁ : c₁ ≠ p₁) (h₂ : c₂ ≠ p₂)
    (hne : compassCircle c₁ p₁ ≠ compassCircle c₂ p₂) :
    (compassCircle c₁ p₁ ∩ compassCircle c₂ p₂).Finite ∧
      (compassCircle c₁ p₁ ∩ compassCircle c₂ p₂).ncard ≤ 2 := by
  by_cases hc : c₁ = c₂
  · subst hc
    have hr : dist c₁ p₁ ≠ dist c₁ p₂ := by
      intro hr
      apply hne
      rw [compassCircle_def, compassCircle_def, hr]
    have hempty : compassCircle c₁ p₁ ∩ compassCircle c₁ p₂ = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_compassCircle_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx₁ hx₂
      exact hr (hx₁.symm.trans hx₂)
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  · have hpos₁ : 0 < dist c₁ p₁ := dist_pos.mpr h₁
    have hpos₂ : 0 < dist c₂ p₂ := dist_pos.mpr h₂
    by_cases hsub : (compassCircle c₁ p₁ ∩ compassCircle c₂ p₂).Subsingleton
    · refine ⟨hsub.finite, ?_⟩
      exact (Set.ncard_le_one hsub.finite).mpr hsub |>.trans (by norm_num)
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨a, ha, b, hb, hab⟩ := hsub
      set A : ℝ := 2 * (c₂ 0 - c₁ 0)
      set B : ℝ := 2 * (c₂ 1 - c₁ 1)
      set D : ℝ := (c₂ 0 ^ 2 - c₁ 0 ^ 2) + (c₂ 1 ^ 2 - c₁ 1 ^ 2) +
        (dist c₁ p₁ ^ 2 - dist c₂ p₂ ^ 2)
      have hrad : ∀ x ∈ compassCircle c₁ p₁ ∩ compassCircle c₂ p₂, A * x 0 + B * x 1 = D := by
        intro x hx
        have h1 := mem_compassCircle_iff_dist_sq.mp hx.1
        have h2 := mem_compassCircle_iff_dist_sq.mp hx.2
        rw [dist_sq_eq] at h1 h2
        linear_combination h1 - h2
      have hAB : A ≠ 0 ∨ B ≠ 0 := by
        by_contra hzero
        push Not at hzero
        apply hc
        ext i
        fin_cases i <;> dsimp
        · have : c₂ 0 - c₁ 0 = 0 := by linarith [hzero.1]
          linarith
        · have : c₂ 1 - c₁ 1 = 0 := by linarith [hzero.2]
          linarith
      have hS_sub : compassCircle c₁ p₁ ∩ compassCircle c₂ p₂ ⊆
          rulerLine a b ∩ compassCircle c₁ p₁ := by
        intro x hx
        refine ⟨?_, hx.1⟩
        rw [mem_rulerLine_iff_det hab]
        have ha_eq := hrad a ha
        have hb_eq := hrad b hb
        have hx_eq := hrad x hx
        rcases hAB with hA | hB
        · have hdetA : A * ((x 0 - a 0) * (b 1 - a 1) - (x 1 - a 1) * (b 0 - a 0)) = 0 := by
            linear_combination (b 1 - a 1) * (hx_eq - ha_eq) - (x 1 - a 1) * (hb_eq - ha_eq)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdetA).resolve_left hA)
        · have hdetB : B * ((x 0 - a 0) * (b 1 - a 1) - (x 1 - a 1) * (b 0 - a 0)) = 0 := by
            linear_combination -(b 0 - a 0) * (hx_eq - ha_eq) + (x 0 - a 0) * (hb_eq - ha_eq)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdetB).resolve_left hB)
      have hfin_line := finite_rulerLine_inter_compassCircle (c := c₁) (r := p₁) hab
      refine ⟨hfin_line.subset hS_sub, ?_⟩
      exact (Set.ncard_le_ncard hS_sub hfin_line).trans
        (ncard_rulerLine_inter_compassCircle_le_two hab)

/-- Two distinct non-degenerate compass circles intersect in a finite set. -/
theorem finite_compassCircle_inter_compassCircle {c₁ p₁ c₂ p₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : c₁ ≠ p₁) (h₂ : c₂ ≠ p₂) (hne : compassCircle c₁ p₁ ≠ compassCircle c₂ p₂) :
    (compassCircle c₁ p₁ ∩ compassCircle c₂ p₂).Finite :=
  (compassCircle_inter_compassCircle_bounds h₁ h₂ hne).1

/-- Two distinct non-degenerate compass circles intersect in at most `2` points. -/
theorem ncard_compassCircle_inter_compassCircle_le_two
    {c₁ p₁ c₂ p₂ : EuclideanSpace ℝ (Fin 2)} (h₁ : c₁ ≠ p₁) (h₂ : c₂ ≠ p₂)
    (hne : compassCircle c₁ p₁ ≠ compassCircle c₂ p₂) :
    (compassCircle c₁ p₁ ∩ compassCircle c₂ p₂).ncard ≤ 2 :=
  (compassCircle_inter_compassCircle_bounds h₁ h₂ hne).2

end IntersectionBounds

/-! ### Benchmark construction witnesses -/

section BenchmarkWitnesses

/-- The apex `(1/2, √3/2)` of the equilateral triangle on `(0, 0)` and `(1, 0)` is
constructible in `2` steps from `{planarPoint 0 0, planarPoint 1 0}` with no background curves. -/
theorem equilateralTop_constructibleWithinSteps_two :
    ConstructibleWithinSteps ∅ {planarPoint 0 0, planarPoint 1 0} 2
      {planarPoint (1 / 2) (Real.sqrt 3 / 2)} := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := planarPoint 0 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := planarPoint 1 0
  let q : EuclideanSpace ℝ (Fin 2) := planarPoint (1 / 2) (Real.sqrt 3 / 2)
  have hp : p₀ ≠ p₁ := by
    intro h
    have : (0 : ℝ) = 1 := (planarPoint_inj.mp h).1
    norm_num at this
  let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := compassCircle p₀ p₁
  let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := compassCircle p₁ p₀
  have hC₁ : IsConstructionCurve {p₀, p₁} C₁ :=
    Or.inr ⟨p₀, Set.mem_insert _ _, p₁, Set.mem_insert_of_mem _ (Set.mem_singleton _), hp, rfl⟩
  have hC₂ : IsConstructionCurve ({p₀, p₁} ∪ {y | ∃ L ∈ (∅ : Set _), L ≠ C₁ ∧ y ∈ C₁ ∩ L}) C₂ :=
    Or.inr ⟨p₁, Set.mem_union_left _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
      p₀, Set.mem_union_left _ (Set.mem_insert _ _), hp.symm, rfl⟩
  have hne : C₁ ≠ C₂ := by
    intro heq
    have hp₀_in_C₂ : p₀ ∈ C₂ := snd_mem_compassCircle p₁ p₀
    rw [← heq, mem_compassCircle_iff, dist_self] at hp₀_in_C₂
    exact hp (dist_eq_zero.mp hp₀_in_C₂.symm)
  have hq₁ : q ∈ C₁ := by
    rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
    simp only [q, p₀, p₁, planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hq₂ : q ∈ C₂ := by
    rw [mem_compassCircle_iff_dist_sq, dist_sq_eq, dist_sq_eq]
    simp only [q, p₀, p₁, planarPoint_apply_zero, planarPoint_apply_one, sub_zero]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [constructibleWithinSteps_two_iff]
  refine Or.inr (Or.inr ⟨C₁, C₂, hC₁, hC₂, Set.singleton_subset_iff.mpr ?_⟩)
  exact Set.mem_union_right _ ⟨C₁, Set.mem_union_right _ (Set.mem_singleton C₁), hne, ⟨hq₂, hq₁⟩⟩

/-- Starting from `∅` with no background curves, `(0, 0)` is not constructible in `0` steps. -/
theorem not_constructibleWithinSteps_zero_empty :
    ¬ ConstructibleWithinSteps ∅ ∅ 0 {planarPoint 0 0} := by
  rw [constructibleWithinSteps_zero_iff]
  intro h
  exact Set.notMem_empty _ (h (Set.mem_singleton _))

end BenchmarkWitnesses

end EuclideanGeometry
