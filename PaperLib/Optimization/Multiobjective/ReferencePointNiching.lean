module

public import PaperLib.Optimization.Multiobjective.NonDominatedSorting
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Reference-Point Niching and NSGA-III Environmental Selection

Euclidean reference-ray projection, perpendicular distance, adaptive reference-point
perturbation, nearest-ray niche association, and Deb–Jain (2014) NSGA-III reference-point
niching environmental selection over finite populations:

- `toObjEuclidean`: canonical embedding of `Fin m → ℝ` into `EuclideanSpace ℝ (Fin m)`.
- `refLineProj`, `perpRefDist`: orthogonal projection `(⟪y, r⟫_ℝ / ‖r‖ ^ 2) • r` onto the ray
  spanned by `r`, orthogonal residual `inner ℝ (y - refLineProj y r) r = 0`, Pythagorean
  decomposition `‖y‖ ^ 2 = ‖refLineProj y r‖ ^ 2 + perpRefDist y r ^ 2`, and nonzero scalar
  ray invariance `refLineProj y (c • r) = refLineProj y r` and
  `perpRefDist y (c • r) = perpRefDist y r`.
- `perturbRefPoint`, `adaptRefPoints`: additive reference-point perturbation `r + Δr` and
  adaptive reference set augmentation `Rset ∪ Rset.image fun r ↦ perturbRefPoint r (delta r)`.
- `associatedRefPoint`, `nicheCount`: nearest reference-point selection under `perpRefDist`
  and fiberwise niche occupancy count `ρ_r` satisfying
  `∑ r ∈ Rset, nicheCount Rset obj S r = S.card`.
- `nsga3Select`: environmental selection combining `Multiobjective.nonDominatedLayers` with
  minimum niche-count reference-point selection on the critical front (`nsga3Select_subset`,
  `card_nsga3Select`, `nsga3Select_empty`, `nsga3Select_of_card_le`,
  `frontZero_subset_nsga3Select`, `nsga3Select_subset_frontZero`,
  `frontZero_nsga3Select_eq_of_le`).
- `nsga3_niche_diversity_witness`: concrete non-degenerate `Fin 3` / `Fin 2` witness
  demonstrating perpendicular projection, ray scale invariance, elitism, and niche-preserving
  selection across distinct reference rays.

## Main declarations

`Multiobjective.toObjEuclidean`, `Multiobjective.toObjEuclidean_def`,
`Multiobjective.toObjEuclidean_apply`, `Multiobjective.refLineProj`,
`Multiobjective.refLineProj_def`, `Multiobjective.refLineProj_zero`,
`Multiobjective.inner_sub_refLineProj_self`, `Multiobjective.refLineProj_smul_right`,
`Multiobjective.perpRefDist`, `Multiobjective.perpRefDist_def`,
`Multiobjective.perpRefDist_nonneg`, `Multiobjective.perpRefDist_zero`,
`Multiobjective.norm_sq_eq_refLineProj_add_perpRefDist_sq`,
`Multiobjective.perpRefDist_smul_right`, `Multiobjective.perturbRefPoint`,
`Multiobjective.perturbRefPoint_def`, `Multiobjective.perturbRefPoint_apply`,
`Multiobjective.adaptRefPoints`, `Multiobjective.adaptRefPoints_def`,
`Multiobjective.mem_adaptRefPoints_iff`, `Multiobjective.subset_adaptRefPoints`,
`Multiobjective.adaptRefPoints_nonempty`, `Multiobjective.associatedRefPoint`,
`Multiobjective.associatedRefPoint_def`, `Multiobjective.associatedRefPoint_empty`,
`Multiobjective.associatedRefPoint_mem`, `Multiobjective.perpRefDist_associatedRefPoint_le`,
`Multiobjective.nicheCount`, `Multiobjective.nicheCount_def`,
`Multiobjective.nicheCount_empty`, `Multiobjective.nicheCount_singleton`,
`Multiobjective.sum_nicheCount_eq_card`,
`Multiobjective.nsga3Select`, `Multiobjective.nsga3Select_subset`,
`Multiobjective.card_nsga3Select`, `Multiobjective.nsga3Select_empty`,
`Multiobjective.nsga3Select_of_card_le`, `Multiobjective.frontZero_subset_nsga3Select`,
`Multiobjective.nsga3Select_subset_frontZero`, `Multiobjective.frontZero_nsga3Select_eq_of_le`,
`Multiobjective.nsga3_niche_diversity_witness`.

## References

* Matteo Garbelli, *Data-Driven Stochastic VRP: Integration of Forecast Duration into
  Optimization for Utility Workforce Management*, arXiv:2601.07514 (2026) (source licensed under
  CC BY 4.0).
-/

public section

namespace Multiobjective

/-! ### Euclidean objective embedding and reference-ray geometry -/

section ReferenceRayGeometry

/-- Canonical embedding of an objective vector `y : Fin m → ℝ` into `EuclideanSpace ℝ (Fin m)`. -/
@[expose]
noncomputable def toObjEuclidean {m : ℕ} (y : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm y

/-- Definitional equality for `Multiobjective.toObjEuclidean`. -/
theorem toObjEuclidean_def {m : ℕ} (y : Fin m → ℝ) :
    toObjEuclidean y = (EuclideanSpace.equiv (Fin m) ℝ).symm y :=
  rfl

/-- Coordinate evaluation of `Multiobjective.toObjEuclidean`. -/
@[simp]
theorem toObjEuclidean_apply {m : ℕ} (y : Fin m → ℝ) (i : Fin m) :
    toObjEuclidean y i = y i :=
  rfl

/-- Orthogonal projection `(⟪y, r⟫_ℝ / ‖r‖ ^ 2) • r` of `y` onto the reference ray spanned by `r`
(evaluating to `0` when `r = 0`). -/
@[expose]
noncomputable def refLineProj {m : ℕ} (y r : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (inner ℝ y r / ‖r‖ ^ 2) • r

/-- Definitional equality for `Multiobjective.refLineProj`. -/
theorem refLineProj_def {m : ℕ} (y r : EuclideanSpace ℝ (Fin m)) :
    refLineProj y r = (inner ℝ y r / ‖r‖ ^ 2) • r :=
  rfl

/-- Projection onto the zero reference vector vanishes. -/
@[simp]
theorem refLineProj_zero {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    refLineProj y 0 = 0 := by
  simp [refLineProj_def]

/-- The residual `y - refLineProj y r` is orthogonal to the reference direction `r`. -/
theorem inner_sub_refLineProj_self {m : ℕ} (y r : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (y - refLineProj y r) r = 0 := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hnr : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)
    rw [refLineProj_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnr, sub_self]

/-- Nonzero scalar invariance of reference-ray projection: `refLineProj y (c • r) = refLineProj y r`
whenever `c ≠ 0`. -/
theorem refLineProj_smul_right {m : ℕ} (y r : EuclideanSpace ℝ (Fin m)) {c : ℝ} (hc : c ≠ 0) :
    refLineProj y (c • r) = refLineProj y r := by
  rw [refLineProj_def, refLineProj_def, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, smul_smul]
  congr 1
  field_simp

/-- Perpendicular Euclidean distance `‖y - refLineProj y r‖` from `y` to the ray spanned by `r`. -/
@[expose]
noncomputable def perpRefDist {m : ℕ} (y r : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖y - refLineProj y r‖

/-- Definitional equality for `Multiobjective.perpRefDist`. -/
theorem perpRefDist_def {m : ℕ} (y r : EuclideanSpace ℝ (Fin m)) :
    perpRefDist y r = ‖y - refLineProj y r‖ :=
  rfl

/-- Nonnegativity of perpendicular distance to a reference ray. -/
theorem perpRefDist_nonneg {m : ℕ} (y r : EuclideanSpace ℝ (Fin m)) :
    0 ≤ perpRefDist y r :=
  norm_nonneg _

/-- Perpendicular distance to the zero reference vector equals `‖y‖`. -/
@[simp]
theorem perpRefDist_zero {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    perpRefDist y 0 = ‖y‖ := by
  simp [perpRefDist_def]

/-- Pythagorean decomposition of `‖y‖ ^ 2` along and perpendicular to the reference ray `r`. -/
theorem norm_sq_eq_refLineProj_add_perpRefDist_sq {m : ℕ} (y r : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ 2 = ‖refLineProj y r‖ ^ 2 + perpRefDist y r ^ 2 := by
  have horth : inner ℝ (refLineProj y r) (y - refLineProj y r) = 0 := by
    have h : inner ℝ (y - refLineProj y r) ((inner ℝ y r / ‖r‖ ^ 2) • r) = 0 := by
      rw [inner_smul_right, inner_sub_refLineProj_self, mul_zero]
    rw [real_inner_comm]
    exact h
  have hsum : refLineProj y r + (y - refLineProj y r) = y := add_sub_cancel _ _
  calc
    ‖y‖ ^ 2 = ‖refLineProj y r + (y - refLineProj y r)‖ ^ 2 := by rw [hsum]
    _ = ‖refLineProj y r‖ ^ 2 + 2 * inner ℝ (refLineProj y r) (y - refLineProj y r) +
          ‖y - refLineProj y r‖ ^ 2 :=
        norm_add_sq_real _ _
    _ = ‖refLineProj y r‖ ^ 2 + perpRefDist y r ^ 2 := by
        rw [horth, mul_zero, add_zero, perpRefDist_def]

/-- Nonzero scalar invariance of perpendicular distance to a reference ray. -/
theorem perpRefDist_smul_right {m : ℕ} (y r : EuclideanSpace ℝ (Fin m)) {c : ℝ} (hc : c ≠ 0) :
    perpRefDist y (c • r) = perpRefDist y r := by
  rw [perpRefDist_def, refLineProj_smul_right y r hc, ← perpRefDist_def]

end ReferenceRayGeometry

/-! ### Adaptive reference-point perturbation -/

section AdaptiveReferencePoints

/-- Adaptive reference-point update `r + Δr`. -/
@[expose]
noncomputable def perturbRefPoint {m : ℕ} (r deltaR : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  r + deltaR

/-- Definitional equality for `Multiobjective.perturbRefPoint`. -/
theorem perturbRefPoint_def {m : ℕ} (r deltaR : EuclideanSpace ℝ (Fin m)) :
    perturbRefPoint r deltaR = r + deltaR :=
  rfl

/-- Evaluation of `Multiobjective.perturbRefPoint`. -/
@[simp]
theorem perturbRefPoint_apply {m : ℕ} (r deltaR : EuclideanSpace ℝ (Fin m)) :
    perturbRefPoint r deltaR = r + deltaR :=
  rfl

/-- Adaptive reference-point set formed by adjoining perturbed points `r + delta r` to `Rset`. -/
@[expose]
noncomputable def adaptRefPoints {m : ℕ} (Rset : Finset (EuclideanSpace ℝ (Fin m)))
    (delta : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Finset (EuclideanSpace ℝ (Fin m)) := by
  classical exact Rset ∪ Rset.image fun r ↦ perturbRefPoint r (delta r)

/-- Definitional equality for `Multiobjective.adaptRefPoints`. -/
theorem adaptRefPoints_def {m : ℕ} (Rset : Finset (EuclideanSpace ℝ (Fin m)))
    (delta : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    adaptRefPoints Rset delta =
      (by classical exact Rset ∪ Rset.image fun r ↦ perturbRefPoint r (delta r)) :=
  rfl

/-- Membership characterization for `Multiobjective.adaptRefPoints`. -/
@[simp]
theorem mem_adaptRefPoints_iff {m : ℕ} {Rset : Finset (EuclideanSpace ℝ (Fin m))}
    {delta : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ adaptRefPoints Rset delta ↔ x ∈ Rset ∨ ∃ r ∈ Rset, perturbRefPoint r (delta r) = x := by
  classical simp [adaptRefPoints_def]

/-- Every original reference point remains in `adaptRefPoints Rset delta`. -/
theorem subset_adaptRefPoints {m : ℕ} (Rset : Finset (EuclideanSpace ℝ (Fin m)))
    (delta : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Rset ⊆ adaptRefPoints Rset delta :=
  fun _ hx ↦ mem_adaptRefPoints_iff.mpr (Or.inl hx)

/-- Nonemptiness preservation under `adaptRefPoints`. -/
theorem adaptRefPoints_nonempty {m : ℕ} {Rset : Finset (EuclideanSpace ℝ (Fin m))}
    (hR : Rset.Nonempty) (delta : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    (adaptRefPoints Rset delta).Nonempty :=
  hR.mono (subset_adaptRefPoints Rset delta)

end AdaptiveReferencePoints

/-! ### Reference-ray association and niche occupancy counts -/

section NicheAssociation

/-- Nearest reference point in `Rset` to `y` under `perpRefDist` (or `0` when `Rset = ∅`). -/
@[expose]
noncomputable def associatedRefPoint {m : ℕ} (Rset : Finset (EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if hR : Rset.Nonempty then (Rset.exists_min_image (perpRefDist y) hR).choose else 0

/-- Definitional equality for `Multiobjective.associatedRefPoint`. -/
theorem associatedRefPoint_def {m : ℕ} (Rset : Finset (EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) :
    associatedRefPoint Rset y =
      if hR : Rset.Nonempty then (Rset.exists_min_image (perpRefDist y) hR).choose else 0 :=
  rfl

/-- Association with the empty reference set defaults to `0`. -/
@[simp]
theorem associatedRefPoint_empty {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    associatedRefPoint (∅ : Finset (EuclideanSpace ℝ (Fin m))) y = 0 := by
  simp [associatedRefPoint_def]

/-- Membership of `associatedRefPoint Rset y` in a non-empty reference set `Rset`. -/
theorem associatedRefPoint_mem {m : ℕ} {Rset : Finset (EuclideanSpace ℝ (Fin m))}
    (hR : Rset.Nonempty) (y : EuclideanSpace ℝ (Fin m)) :
    associatedRefPoint Rset y ∈ Rset := by
  simp only [associatedRefPoint_def, hR, ↓reduceDIte]
  exact (Rset.exists_min_image (perpRefDist y) hR).choose_spec.1

/-- Optimality of `associatedRefPoint Rset y`: it minimizes perpendicular distance to `y` across
all reference points in `Rset`. -/
theorem perpRefDist_associatedRefPoint_le {m : ℕ} {Rset : Finset (EuclideanSpace ℝ (Fin m))}
    (hR : Rset.Nonempty) (y : EuclideanSpace ℝ (Fin m)) {r : EuclideanSpace ℝ (Fin m)}
    (hr : r ∈ Rset) :
    perpRefDist y (associatedRefPoint Rset y) ≤ perpRefDist y r := by
  simp only [associatedRefPoint_def, hR, ↓reduceDIte]
  exact (Rset.exists_min_image (perpRefDist y) hR).choose_spec.2 r hr

/-- NSGA-III niche occupancy count: number of individuals in `S` associated with reference
point `r` under `associatedRefPoint Rset`. -/
@[expose]
noncomputable def nicheCount {X : Type*} {m : ℕ}
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (objVec : X → EuclideanSpace ℝ (Fin m))
    (S : Finset X) (r : EuclideanSpace ℝ (Fin m)) : ℕ := by
  classical exact (S.filter fun x ↦ associatedRefPoint Rset (objVec x) = r).card

/-- Definitional equality for `Multiobjective.nicheCount`. -/
theorem nicheCount_def {X : Type*} {m : ℕ}
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (objVec : X → EuclideanSpace ℝ (Fin m))
    (S : Finset X) (r : EuclideanSpace ℝ (Fin m)) :
    nicheCount Rset objVec S r =
      (by classical exact (S.filter fun x ↦ associatedRefPoint Rset (objVec x) = r).card) :=
  rfl

/-- Niche occupancy count of the empty population is `0`. -/
@[simp]
theorem nicheCount_empty {X : Type*} {m : ℕ}
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (objVec : X → EuclideanSpace ℝ (Fin m))
    (r : EuclideanSpace ℝ (Fin m)) :
    nicheCount Rset objVec ∅ r = 0 := by
  classical simp [nicheCount_def]

/-- Niche occupancy count of a singleton population `{x}` is `1` if `x` associates with `r`
and `0` otherwise. -/
theorem nicheCount_singleton {X : Type*} {m : ℕ}
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (objVec : X → EuclideanSpace ℝ (Fin m))
    (x : X) (r : EuclideanSpace ℝ (Fin m)) :
    nicheCount Rset objVec {x} r = if associatedRefPoint Rset (objVec x) = r then 1 else 0 := by
  classical
  rw [nicheCount_def, Finset.filter_singleton]
  split_ifs <;> simp

/-- Partition identity: summing NSGA-III niche counts over non-empty `Rset` equals `S.card`. -/
theorem sum_nicheCount_eq_card {X : Type*} {m : ℕ}
    {Rset : Finset (EuclideanSpace ℝ (Fin m))} (hR : Rset.Nonempty)
    (objVec : X → EuclideanSpace ℝ (Fin m)) (S : Finset X) :
    ∑ r ∈ Rset, nicheCount Rset objVec S r = S.card := by
  classical
  simp only [nicheCount_def]
  exact (Finset.card_eq_sum_card_fiberwise (s := S) (t := Rset)
    (f := fun x ↦ associatedRefPoint Rset (objVec x))
    fun x _ ↦ associatedRefPoint_mem hR (objVec x)).symm

end NicheAssociation

/-! ### NSGA-III reference-point niching environmental selection -/

section NSGA3Selection

private lemma nsga3ActiveRefs_nonempty {X : Type*} {m : ℕ}
    {Rset : Finset (EuclideanSpace ℝ (Fin m))} (hR : Rset.Nonempty)
    (obj : X → EuclideanSpace ℝ (Fin m)) {rem : Finset X} (hrem : rem.Nonempty)
    [DecidablePred fun r ↦ ∃ x ∈ rem, associatedRefPoint Rset (obj x) = r] :
    (Rset.filter fun r ↦ ∃ x ∈ rem, associatedRefPoint Rset (obj x) = r).Nonempty := by
  rcases hrem with ⟨x₀, hx₀⟩
  exact ⟨associatedRefPoint Rset (obj x₀),
    Finset.mem_filter.mpr ⟨associatedRefPoint_mem hR (obj x₀), x₀, hx₀, rfl⟩⟩

private lemma nsga3Cands_nonempty {X : Type*} {m : ℕ}
    {Rset : Finset (EuclideanSpace ℝ (Fin m))} (obj : X → EuclideanSpace ℝ (Fin m))
    {rem : Finset X} {rStar : EuclideanSpace ℝ (Fin m)}
    (hr : rStar ∈ Rset.filter fun r ↦ ∃ x ∈ rem, associatedRefPoint Rset (obj x) = r)
    [DecidablePred fun x ↦ associatedRefPoint Rset (obj x) = rStar] :
    (rem.filter fun x ↦ associatedRefPoint Rset (obj x) = rStar).Nonempty := by
  rcases (Finset.mem_filter.mp hr).2 with ⟨x, hx, hrx⟩
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, hrx⟩⟩

private noncomputable def nsga3NichePick {X : Type*} {m : ℕ}
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (obj : X → EuclideanSpace ℝ (Fin m))
    (acc rem : Finset X) (hrem : rem.Nonempty) : {x : X // x ∈ rem} :=
  if hR : Rset.Nonempty then
    let activeRefs := Rset.filter fun r ↦ ∃ x ∈ rem, associatedRefPoint Rset (obj x) = r
    let hAct := nsga3ActiveRefs_nonempty hR obj hrem
    let rSpec := activeRefs.exists_min_image (fun r ↦ nicheCount Rset obj acc r) hAct
    let rStar := rSpec.choose
    let cands := rem.filter fun x ↦ associatedRefPoint Rset (obj x) = rStar
    let hcands := nsga3Cands_nonempty obj rSpec.choose_spec.1
    if nicheCount Rset obj acc rStar = 0 then
      let mSpec := cands.exists_min_image (fun x ↦ perpRefDist (obj x) rStar) hcands
      ⟨mSpec.choose, (Finset.mem_filter.mp mSpec.choose_spec.1).1⟩
    else ⟨hcands.choose, (Finset.mem_filter.mp hcands.choose_spec).1⟩
  else ⟨hrem.choose, hrem.choose_spec⟩

private lemma nsga3NichePick_spec {X : Type*} {m : ℕ}
    {Rset : Finset (EuclideanSpace ℝ (Fin m))} (hR : Rset.Nonempty)
    (obj : X → EuclideanSpace ℝ (Fin m)) (acc rem : Finset X) (hrem : rem.Nonempty) :
    let x := (nsga3NichePick Rset obj acc rem hrem).val
    let rStar := associatedRefPoint Rset (obj x)
    x ∈ rem ∧
      (∀ r ∈ Rset, (∃ y ∈ rem, associatedRefPoint Rset (obj y) = r) →
        nicheCount Rset obj acc rStar ≤ nicheCount Rset obj acc r) ∧
      (nicheCount Rset obj acc rStar = 0 →
        ∀ y ∈ rem, associatedRefPoint Rset (obj y) = rStar →
          perpRefDist (obj x) rStar ≤ perpRefDist (obj y) rStar) := by
  classical
  dsimp only [nsga3NichePick]
  simp only [hR, ↓reduceDIte]
  set activeRefs := Rset.filter fun r ↦ ∃ x ∈ rem, associatedRefPoint Rset (obj x) = r
  have hAct := nsga3ActiveRefs_nonempty hR obj hrem
  set rSpec := activeRefs.exists_min_image (fun r ↦ nicheCount Rset obj acc r) hAct
  set cands := rem.filter fun x ↦ associatedRefPoint Rset (obj x) = rSpec.choose
  have hcands := nsga3Cands_nonempty obj rSpec.choose_spec.1
  by_cases hcnt : nicheCount Rset obj acc rSpec.choose = 0
  · simp only [hcnt, ↓reduceIte]
    set mSpec := cands.exists_min_image (fun x ↦ perpRefDist (obj x) rSpec.choose) hcands
    have hm_mem := Finset.mem_filter.mp mSpec.choose_spec.1
    have hr_eq : associatedRefPoint Rset (obj mSpec.choose) = rSpec.choose := hm_mem.2
    refine ⟨hm_mem.1, fun r hr hact ↦ ?_, fun _ y hy hry ↦ ?_⟩
    · rw [hr_eq]
      exact rSpec.choose_spec.2 r (Finset.mem_filter.mpr ⟨hr, hact⟩)
    · rw [hr_eq] at hry ⊢
      exact mSpec.choose_spec.2 y (Finset.mem_filter.mpr ⟨hy, hry⟩)
  · simp only [hcnt, ↓reduceIte]
    have hc_mem := Finset.mem_filter.mp hcands.choose_spec
    have hr_eq : associatedRefPoint Rset (obj hcands.choose) = rSpec.choose := hc_mem.2
    refine ⟨hc_mem.1, fun r hr hact ↦ ?_, fun h0 ↦ absurd (hr_eq ▸ h0) hcnt⟩
    rw [hr_eq]
    exact rSpec.choose_spec.2 r (Finset.mem_filter.mpr ⟨hr, hact⟩)

private noncomputable def nsga3NicheStep {X : Type*} {m : ℕ} [DecidableEq X]
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (obj : X → EuclideanSpace ℝ (Fin m))
    (st : Finset X × Finset X) : Finset X × Finset X :=
  if hrem : st.2.Nonempty then
    let x := (nsga3NichePick Rset obj st.1 st.2 hrem).val
    (insert x st.1, st.2.erase x)
  else st

private lemma nsga3NicheStep_iter_spec {X : Type*} {m : ℕ} [DecidableEq X]
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (obj : X → EuclideanSpace ℝ (Fin m))
    (k : ℕ) (acc rem : Finset X) (hdisj : Disjoint acc rem) (hk : k ≤ rem.card) :
    ((nsga3NicheStep Rset obj)^[k] (acc, rem)).1 ⊆ acc ∪ rem ∧
      ((nsga3NicheStep Rset obj)^[k] (acc, rem)).1.card = acc.card + k := by
  induction k generalizing acc rem with
  | zero => simp
  | succ j ih =>
    have hrem_pos : 0 < rem.card := lt_of_lt_of_le (Nat.zero_lt_succ j) hk
    have hrem : rem.Nonempty := Finset.card_pos.mp hrem_pos
    let p := nsga3NichePick Rset obj acc rem hrem
    let x := p.val
    have hx_rem : x ∈ rem := p.property
    have hx_acc : x ∉ acc := Finset.disjoint_right.mp hdisj hx_rem
    have hstep : nsga3NicheStep Rset obj (acc, rem) = (insert x acc, rem.erase x) := by
      simp [nsga3NicheStep, hrem, x, p]
    have hdisj' : Disjoint (insert x acc) (rem.erase x) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase x rem, hdisj.mono_right (Finset.erase_subset x rem)⟩
    have hcard' : (rem.erase x).card = rem.card - 1 := Finset.card_erase_of_mem hx_rem
    have ih' := ih (insert x acc) (rem.erase x) hdisj' (by omega)
    rw [Function.iterate_succ_apply, hstep]
    refine ⟨ih'.1.trans ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_union.mp hy with hy' | hy'
      · rcases Finset.mem_insert.mp hy' with rfl | hy_acc
        · exact Finset.mem_union_right acc hx_rem
        · exact Finset.mem_union_left rem hy_acc
      · exact Finset.mem_union_right acc (Finset.erase_subset x rem hy')
    · rw [ih'.2, Finset.card_insert_of_notMem hx_acc]
      omega

private noncomputable def nsga3FillLayers {X : Type*} {m : ℕ} [DecidableEq X]
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (obj : X → EuclideanSpace ℝ (Fin m))
    (N : ℕ) : List (Finset X) → Finset X → Finset X
  | [], acc => acc
  | L :: rest, acc =>
      if acc.card + L.card ≤ N then
        nsga3FillLayers Rset obj N rest (acc ∪ L)
      else
        ((nsga3NicheStep Rset obj)^[N - acc.card] (acc, L)).1

private lemma card_nsga3FillLayers {X : Type*} {m : ℕ} [DecidableEq X]
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (obj : X → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (layers : List (Finset X)) (acc : Finset X)
    (hpw : layers.Pairwise Disjoint) (hdisj : ∀ L ∈ layers, Disjoint acc L)
    (hacc : acc.card ≤ N) :
    (nsga3FillLayers Rset obj N layers acc).card =
      min N (acc.card + (layers.map Finset.card).sum) := by
  induction layers generalizing acc with
  | nil => simp [nsga3FillLayers, hacc]
  | cons L rest ih =>
    rw [List.pairwise_cons] at hpw
    have haccL : Disjoint acc L := hdisj L List.mem_cons_self
    have hrest : ∀ K ∈ rest, Disjoint (acc ∪ L) K := fun K hK ↦
      Finset.disjoint_union_left.mpr ⟨hdisj K (List.mem_cons_of_mem L hK), hpw.1 K hK⟩
    simp only [nsga3FillLayers, List.map_cons, List.sum_cons]
    split_ifs with hle
    · have hle' : (acc ∪ L).card ≤ N := by
        rw [Finset.card_union_of_disjoint haccL]; exact hle
      rw [ih (acc ∪ L) hpw.2 hrest hle', Finset.card_union_of_disjoint haccL, add_assoc]
    · have hk : N - acc.card ≤ L.card := by omega
      rw [(nsga3NicheStep_iter_spec Rset obj (N - acc.card) acc L haccL hk).2]
      omega

private lemma sum_card_nonDominatedLayers {X : Type*} {m : ℕ}
    (R : Finset X) (F : X → Fin m → ℝ) :
    ((Multiobjective.nonDominatedLayers R F).map Finset.card).sum = R.card := by
  classical
  let foldUnion : List (Finset X) → Finset X := List.foldr (· ∪ ·) ∅
  have hsum_eq : ∀ (layers : List (Finset X)), layers.Pairwise Disjoint →
      (layers.map Finset.card).sum = (foldUnion layers).card := by
    intro layers hpw
    induction layers with
    | nil => simp [foldUnion]
    | cons L rest ih =>
      rw [List.pairwise_cons] at hpw
      have hdisj_foldr : Disjoint L (foldUnion rest) := by
        have hmem_sub : ∀ (ls : List (Finset X)),
            (∀ M ∈ ls, Disjoint L M) → Disjoint L (foldUnion ls) := by
          intro ls hls
          induction ls with
          | nil => simp [foldUnion]
          | cons K tl ih_tl =>
            exact Finset.disjoint_union_right.mpr
              ⟨hls K List.mem_cons_self,
                ih_tl fun M hM ↦ hls M (List.mem_cons_of_mem K hM)⟩
        exact hmem_sub rest hpw.1
      simp only [List.map_cons, List.sum_cons, foldUnion, List.foldr_cons] at ih ⊢
      rw [Finset.card_union_of_disjoint hdisj_foldr, ih hpw.2]
  have heq : foldUnion (Multiobjective.nonDominatedLayers R F) = R := by
    ext x
    have hfoldr : ∀ (ls : List (Finset X)), x ∈ foldUnion ls ↔ ∃ L ∈ ls, x ∈ L := by
      intro ls; induction ls with
      | nil => simp [foldUnion]
      | cons L rest ih => simp [foldUnion, ih]
    rw [hfoldr]
    exact (Multiobjective.mem_iff_exists_mem_nonDominatedLayers (P := R) (J := F)).symm
  rw [hsum_eq _ (Multiobjective.nonDominatedLayers_pairwise_disjoint R F), heq]

/-- NSGA-III reference-point niching environmental selection: sorts `R` into Pareto fronts via
`Multiobjective.nonDominatedLayers`, keeps complete leading fronts fitting within `N`, and fills
the critical front using minimum niche-count reference-point selection (`nicheCount`,
`associatedRefPoint`, `perpRefDist`). -/
noncomputable def nsga3Select {X : Type*} {m : ℕ} (R : Finset X) (F : X → Fin m → ℝ)
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (N : ℕ) : Finset X :=
  @nsga3FillLayers X m (Classical.decEq X) Rset (fun x ↦ toObjEuclidean (F x)) N
    (Multiobjective.nonDominatedLayers R F) ∅

private lemma nsga3Select_eq_fill {X : Type*} {m : ℕ} [inst : DecidableEq X] (R : Finset X)
    (F : X → Fin m → ℝ) (Rset : Finset (EuclideanSpace ℝ (Fin m))) (N : ℕ) :
    nsga3Select R F Rset N =
      nsga3FillLayers Rset (fun x ↦ toObjEuclidean (F x)) N
        (Multiobjective.nonDominatedLayers R F) ∅ := by
  obtain rfl := Subsingleton.elim (Classical.decEq X) inst
  rfl

/-- Subset inclusion: every survivor selected by `nsga3Select R F Rset N` belongs to `R`. -/
theorem nsga3Select_subset {X : Type*} {m : ℕ} (R : Finset X) (F : X → Fin m → ℝ)
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (N : ℕ) :
    nsga3Select R F Rset N ⊆ R := by
  classical
  have hmem : ∀ L ∈ Multiobjective.nonDominatedLayers R F, L ⊆ R := fun L hL x hx ↦
    (Multiobjective.mem_iff_exists_mem_nonDominatedLayers (P := R) (J := F)).mpr ⟨L, hL, hx⟩
  suffices ∀ (layers : List (Finset X)) (acc : Finset X),
      layers.Pairwise Disjoint → (∀ L ∈ layers, Disjoint acc L) → acc ⊆ R →
      (∀ L ∈ layers, L ⊆ R) → acc.card ≤ N →
      nsga3FillLayers Rset (fun x ↦ toObjEuclidean (F x)) N layers acc ⊆ R by
    exact this _ ∅ (Multiobjective.nonDominatedLayers_pairwise_disjoint R F)
      (fun _ _ ↦ Finset.disjoint_empty_left _) (Finset.empty_subset R) hmem (Nat.zero_le N)
  intro layers acc hpw hdisj hacc hlayers hN
  induction layers generalizing acc with
  | nil => exact hacc
  | cons L rest ih =>
    rw [List.pairwise_cons] at hpw
    have hL : L ⊆ R := hlayers L List.mem_cons_self
    have hrest_sub : ∀ K ∈ rest, K ⊆ R := fun K hK ↦ hlayers K (List.mem_cons_of_mem L hK)
    have hrest_disj : ∀ K ∈ rest, Disjoint (acc ∪ L) K := fun K hK ↦
      Finset.disjoint_union_left.mpr ⟨hdisj K (List.mem_cons_of_mem L hK), hpw.1 K hK⟩
    simp only [nsga3FillLayers]
    split_ifs with hle
    · have hle' : (acc ∪ L).card ≤ N := by
        rw [Finset.card_union_of_disjoint (hdisj L List.mem_cons_self)]; exact hle
      exact ih (acc ∪ L) hpw.2 hrest_disj (Finset.union_subset hacc hL) hrest_sub hle'
    · exact (nsga3NicheStep_iter_spec Rset _ (N - acc.card) acc L
        (hdisj L List.mem_cons_self) (by omega)).1.trans (Finset.union_subset hacc hL)

/-- Cardinality invariant: `nsga3Select R F Rset N` selects exactly `min N R.card` individuals. -/
theorem card_nsga3Select {X : Type*} {m : ℕ} (R : Finset X) (F : X → Fin m → ℝ)
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (N : ℕ) :
    (nsga3Select R F Rset N).card = min N R.card := by
  classical
  dsimp only [nsga3Select]
  rw [card_nsga3FillLayers Rset _ N _ ∅
    (Multiobjective.nonDominatedLayers_pairwise_disjoint R F)
    (fun _ _ ↦ Finset.disjoint_empty_left _) (Nat.zero_le N)]
  simp [sum_card_nonDominatedLayers R F]

/-- Selection from the empty population yields `∅`. -/
@[simp]
theorem nsga3Select_empty {X : Type*} {m : ℕ} (F : X → Fin m → ℝ)
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) (N : ℕ) :
    nsga3Select (∅ : Finset X) F Rset N = ∅ :=
  Finset.subset_empty.mp (nsga3Select_subset ∅ F Rset N)

/-- Complete-preservation property: when `R.card ≤ N`, `nsga3Select` retains all of `R`. -/
theorem nsga3Select_of_card_le {X : Type*} {m : ℕ} {R : Finset X} (F : X → Fin m → ℝ)
    (Rset : Finset (EuclideanSpace ℝ (Fin m))) {N : ℕ} (hN : R.card ≤ N) :
    nsga3Select R F Rset N = R := by
  refine Finset.eq_of_subset_of_card_le (nsga3Select_subset R F Rset N) ?_
  rw [card_nsga3Select, min_eq_right hN]

/-- Front-zero elitism: whenever `N` accommodates the first non-dominated front, every individual in
`Multiobjective.frontZero R F` is retained by `nsga3Select R F Rset N`. -/
theorem frontZero_subset_nsga3Select {X : Type*} {m : ℕ} {R : Finset X} {F : X → Fin m → ℝ}
    {Rset : Finset (EuclideanSpace ℝ (Fin m))} {N : ℕ}
    (hN : (Multiobjective.frontZero R F).card ≤ N) :
    Multiobjective.frontZero R F ⊆ nsga3Select R F Rset N := by
  classical
  by_cases hR : R.Nonempty
  · have hlayers := Multiobjective.nonDominatedLayers_of_nonempty hR F
    have hpw := Multiobjective.nonDominatedLayers_pairwise_disjoint R F
    rw [hlayers, List.pairwise_cons] at hpw
    dsimp only [nsga3Select]
    rw [hlayers]
    simp only [nsga3FillLayers, Finset.card_empty, zero_add, hN, ↓reduceIte, Finset.empty_union]
    suffices ∀ (layers : List (Finset X)) (acc : Finset X),
        layers.Pairwise Disjoint → (∀ L ∈ layers, Disjoint acc L) → acc.card ≤ N →
        Multiobjective.frontZero R F ⊆ acc →
        Multiobjective.frontZero R F ⊆
          nsga3FillLayers Rset (fun x ↦ toObjEuclidean (F x)) N layers acc from
      this _ (Multiobjective.frontZero R F) hpw.2 hpw.1 hN Finset.Subset.rfl
    intro layers acc hpwd hdisj hacc hsub
    induction layers generalizing acc with
    | nil => exact hsub
    | cons L rest ih =>
      rw [List.pairwise_cons] at hpwd
      simp only [nsga3FillLayers]
      split_ifs with hle
      · have hle' : (acc ∪ L).card ≤ N := by
          rw [Finset.card_union_of_disjoint (hdisj L List.mem_cons_self)]; exact hle
        refine ih (acc ∪ L) hpwd.2 (fun K hK ↦ Finset.disjoint_union_left.mpr
          ⟨hdisj K (List.mem_cons_of_mem L hK), hpwd.1 K hK⟩) hle'
          (hsub.trans Finset.subset_union_left)
      · have hinj : ∀ k, acc ⊆
            ((nsga3NicheStep Rset (fun x ↦ toObjEuclidean (F x)))^[k] (acc, L)).1 := fun k ↦ by
          clear ih hpw hdisj hpwd hlayers hN hle
          induction k with
          | zero => exact Finset.Subset.rfl
          | succ j ihj =>
            rw [Function.iterate_succ_apply']
            dsimp only [nsga3NicheStep]
            split_ifs
            · exact ihj.trans (Finset.subset_insert _ _)
            · exact ihj
        exact hsub.trans (hinj (N - acc.card))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR, Multiobjective.frontZero_empty]
    exact Finset.empty_subset _

/-- Critical-front restriction: whenever `N ≤ (Multiobjective.frontZero R F).card`, every
individual selected by `nsga3Select R F Rset N` belongs to `Multiobjective.frontZero R F`. -/
theorem nsga3Select_subset_frontZero {X : Type*} {m : ℕ} {R : Finset X} {F : X → Fin m → ℝ}
    {Rset : Finset (EuclideanSpace ℝ (Fin m))} {N : ℕ}
    (hN : N ≤ (Multiobjective.frontZero R F).card) :
    nsga3Select R F Rset N ⊆ Multiobjective.frontZero R F := by
  classical
  by_cases hR : R.Nonempty
  · by_cases hle : (Multiobjective.frontZero R F).card ≤ N
    · have hcard_eq : (Multiobjective.frontZero R F).card = N := le_antisymm hle hN
      have heq : nsga3Select R F Rset N = Multiobjective.frontZero R F := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · have hsub := frontZero_subset_nsga3Select (Rset := Rset) hle
          have hcard : (nsga3Select R F Rset N).card = (Multiobjective.frontZero R F).card := by
            rw [card_nsga3Select,
              min_eq_left (hN.trans (Finset.card_le_card (frontZero_subset R F))), hcard_eq]
          exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm.subset
        · rw [card_nsga3Select,
            min_eq_left (hN.trans (Finset.card_le_card (frontZero_subset R F))), hcard_eq]
      exact heq.subset
    · dsimp only [nsga3Select]
      rw [Multiobjective.nonDominatedLayers_of_nonempty hR F]
      simp only [nsga3FillLayers, Finset.card_empty, zero_add, hle, ↓reduceIte, Nat.sub_zero]
      exact (nsga3NicheStep_iter_spec Rset _ N ∅ (Multiobjective.frontZero R F)
        (Finset.disjoint_empty_left _) hN).1.trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR, nsga3Select_empty]
    exact Finset.empty_subset _

/-- Exact elitist preservation of the first non-dominated front whenever
`(Multiobjective.frontZero R F).card ≤ N`. -/
theorem frontZero_nsga3Select_eq_of_le {X : Type*} {m : ℕ} {R : Finset X} {F : X → Fin m → ℝ}
    {Rset : Finset (EuclideanSpace ℝ (Fin m))} {N : ℕ}
    (hN : (Multiobjective.frontZero R F).card ≤ N) :
    Multiobjective.frontZero (nsga3Select R F Rset N) F = Multiobjective.frontZero R F := by
  ext u
  refine ⟨fun hu ↦ ?_, fun hu ↦ mem_frontZero_iff.mpr
    ⟨frontZero_subset_nsga3Select hN hu, fun v hv hlt ↦
      (mem_frontZero_iff.mp hu).2 v (nsga3Select_subset R F Rset N hv) hlt⟩⟩
  have huR := nsga3Select_subset R F Rset N (frontZero_subset _ F hu)
  by_contra huF
  obtain ⟨v, hvF, hlt⟩ := exists_dom_in_frontZero huR huF
  exact (mem_frontZero_iff.mp hu).2 v (frontZero_subset_nsga3Select hN hvF) hlt

end NSGA3Selection

/-! ### Concrete `Fin 3` / `Fin 2` niche-diversity witness -/

section Witnesses

private lemma inner_toObjEuclidean_two (a b : Fin 2 → ℝ) :
    inner ℝ (toObjEuclidean a) (toObjEuclidean b) = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_toObjEuclidean_two (a : Fin 2 → ℝ) :
    ‖toObjEuclidean a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toObjEuclidean_two]
  ring

private lemma norm_toObjEuclidean_two (a : Fin 2 → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hsq : a 0 ^ 2 + a 1 ^ 2 = d ^ 2) :
    ‖toObjEuclidean a‖ = d := by
  have h1 : ‖toObjEuclidean a‖ ^ 2 = d ^ 2 := by rw [norm_sq_toObjEuclidean_two, hsq]
  nlinarith [norm_nonneg (toObjEuclidean a)]

private lemma ext_toObjEuclidean_two {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> assumption

/-- Concrete non-degenerate `Fin 3` / `Fin 2` witness demonstrating orthogonal ray projection,
ray scale invariance, elitist preservation on a dominated population, and deterministic
niche-preserving selection across reference rays when `N < (frontZero R G).card`. -/
theorem nsga3_niche_diversity_witness :
    let r₀ : EuclideanSpace ℝ (Fin 2) := toObjEuclidean ![1, 0]
    let r₁ : EuclideanSpace ℝ (Fin 2) := toObjEuclidean ![0, 1]
    let Rset : Finset (EuclideanSpace ℝ (Fin 2)) := {r₀, r₁}
    let G : Fin 3 → Fin 2 → ℝ := fun
      | 0 => ![2, 0]
      | 1 => ![1, 1 / 2]
      | 2 => ![0, 2]
    let F : Fin 3 → Fin 2 → ℝ := fun
      | 0 => ![1, 0]
      | 1 => ![0, 1]
      | 2 => ![2, 2]
    refLineProj (toObjEuclidean (G 0)) r₀ = (2 : ℝ) • r₀ ∧
      perpRefDist (toObjEuclidean (G 0)) r₀ = 0 ∧
      inner ℝ (toObjEuclidean (G 1) - refLineProj (toObjEuclidean (G 1)) r₀) r₀ = 0 ∧
      perpRefDist (toObjEuclidean (G 1)) r₀ = 1 / 2 ∧
      refLineProj (toObjEuclidean (G 1)) ((3 : ℝ) • r₀) =
        refLineProj (toObjEuclidean (G 1)) r₀ ∧
      perpRefDist (toObjEuclidean (G 1)) ((3 : ℝ) • r₀) =
        perpRefDist (toObjEuclidean (G 1)) r₀ ∧
      (nsga3Select Finset.univ G Rset 2).card = 2 ∧
      nsga3Select Finset.univ G Rset 2 = ({0, 2} : Finset (Fin 3)) ∧
      frontZero (nsga3Select Finset.univ F Rset 2) F = frontZero Finset.univ F := by
  classical
  intro r₀ r₁ Rset G F
  have hr₀_sq : ‖r₀‖ ^ 2 = 1 := by
    simp only [r₀, norm_sq_toObjEuclidean_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hr₁_sq : ‖r₁‖ ^ 2 = 1 := by
    simp only [r₁, norm_sq_toObjEuclidean_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hproj00 : refLineProj (toObjEuclidean (G 0)) r₀ = (2 : ℝ) • r₀ := by
    apply ext_toObjEuclidean_two
    · simp [refLineProj_def, r₀, G, inner_toObjEuclidean_two, hr₀_sq]
    · simp [refLineProj_def, r₀, G, inner_toObjEuclidean_two, hr₀_sq]
  have hdist00 : perpRefDist (toObjEuclidean (G 0)) r₀ = 0 := by
    rw [perpRefDist_def, hproj00]
    have hdiff : toObjEuclidean (G 0) - (2 : ℝ) • r₀ = toObjEuclidean ![0, 0] := by
      apply ext_toObjEuclidean_two <;> simp [r₀, G]
    rw [hdiff]
    exact norm_toObjEuclidean_two _ le_rfl (by norm_num)
  have hdist01 : perpRefDist (toObjEuclidean (G 0)) r₁ = 2 := by
    have hproj : refLineProj (toObjEuclidean (G 0)) r₁ = 0 := by
      apply ext_toObjEuclidean_two <;>
        simp [refLineProj_def, r₁, G, inner_toObjEuclidean_two, hr₁_sq]
    rw [perpRefDist_def, hproj, sub_zero]
    exact norm_toObjEuclidean_two _ (by norm_num) (by simp [G])
  have hproj10 : refLineProj (toObjEuclidean (G 1)) r₀ = r₀ := by
    apply ext_toObjEuclidean_two
    · simp [refLineProj_def, r₀, G, inner_toObjEuclidean_two, hr₀_sq]
    · simp [refLineProj_def, r₀, G, inner_toObjEuclidean_two, hr₀_sq]
  have hdist10 : perpRefDist (toObjEuclidean (G 1)) r₀ = 1 / 2 := by
    rw [perpRefDist_def, hproj10]
    have hdiff : toObjEuclidean (G 1) - r₀ = toObjEuclidean ![0, 1 / 2] := by
      apply ext_toObjEuclidean_two <;> simp [r₀, G]
    rw [hdiff]
    exact norm_toObjEuclidean_two _ (by norm_num) (by norm_num)
  have hdist11 : perpRefDist (toObjEuclidean (G 1)) r₁ = 1 := by
    have hproj : refLineProj (toObjEuclidean (G 1)) r₁ = (1 / 2 : ℝ) • r₁ := by
      apply ext_toObjEuclidean_two <;>
        simp [refLineProj_def, r₁, G, inner_toObjEuclidean_two, hr₁_sq]
    rw [perpRefDist_def, hproj]
    have hdiff : toObjEuclidean (G 1) - (1 / 2 : ℝ) • r₁ = toObjEuclidean ![1, 0] := by
      apply ext_toObjEuclidean_two <;> simp [r₁, G]
    rw [hdiff]
    exact norm_toObjEuclidean_two _ (by norm_num) (by norm_num)
  have hdist21 : perpRefDist (toObjEuclidean (G 2)) r₁ = 0 := by
    have hproj : refLineProj (toObjEuclidean (G 2)) r₁ = (2 : ℝ) • r₁ := by
      apply ext_toObjEuclidean_two <;>
        simp [refLineProj_def, r₁, G, inner_toObjEuclidean_two, hr₁_sq]
    rw [perpRefDist_def, hproj]
    have hdiff : toObjEuclidean (G 2) - (2 : ℝ) • r₁ = toObjEuclidean ![0, 0] := by
      apply ext_toObjEuclidean_two <;> simp [r₁, G]
    rw [hdiff]
    exact norm_toObjEuclidean_two _ le_rfl (by norm_num)
  have hdist20 : perpRefDist (toObjEuclidean (G 2)) r₀ = 2 := by
    have hproj : refLineProj (toObjEuclidean (G 2)) r₀ = 0 := by
      apply ext_toObjEuclidean_two <;>
        simp [refLineProj_def, r₀, G, inner_toObjEuclidean_two, hr₀_sq]
    rw [perpRefDist_def, hproj, sub_zero]
    exact norm_toObjEuclidean_two _ (by norm_num) (by simp [G])
  have hR_ne : Rset.Nonempty := ⟨r₀, Finset.mem_insert_self _ _⟩
  have hassoc0 : associatedRefPoint Rset (toObjEuclidean (G 0)) = r₀ := by
    have hm := associatedRefPoint_mem hR_ne (toObjEuclidean (G 0))
    simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · have hle := perpRefDist_associatedRefPoint_le hR_ne (toObjEuclidean (G 0))
        (Finset.mem_insert_self r₀ {r₁})
      rw [h, hdist01, hdist00] at hle
      linarith
  have hassoc1 : associatedRefPoint Rset (toObjEuclidean (G 1)) = r₀ := by
    have hm := associatedRefPoint_mem hR_ne (toObjEuclidean (G 1))
    simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · have hle := perpRefDist_associatedRefPoint_le hR_ne (toObjEuclidean (G 1))
        (Finset.mem_insert_self r₀ {r₁})
      rw [h, hdist11, hdist10] at hle
      linarith
  have hassoc2 : associatedRefPoint Rset (toObjEuclidean (G 2)) = r₁ := by
    have hm := associatedRefPoint_mem hR_ne (toObjEuclidean (G 2))
    simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · have hle := perpRefDist_associatedRefPoint_le hR_ne (toObjEuclidean (G 2))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self r₁))
      rw [h, hdist20, hdist21] at hle
      linarith
    · exact h
  have hr₀_ne_r₁ : r₀ ≠ r₁ := by
    intro heq
    have h0 : r₀ 0 = r₁ 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    simp [r₀, r₁] at h0
  have hfrontG : frontZero (Finset.univ : Finset (Fin 3)) G = Finset.univ := by
    rw [frontZero_eq_self_iff]
    intro u _ v _ hlt
    fin_cases u <;> fin_cases v <;> dsimp at hlt
    all_goals first
      | exact lt_irrefl _ hlt
      | (have h0 := (Pi.lt_def.mp hlt).1 0; have h1 := (Pi.lt_def.mp hlt).1 1
         simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1; linarith)
  have hselG : nsga3Select (Finset.univ : Finset (Fin 3)) G Rset 2 = ({0, 2} : Finset (Fin 3)) := by
    let obj : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun x ↦ toObjEuclidean (G x)
    have hlayersG : nonDominatedLayers (Finset.univ : Finset (Fin 3)) G = [Finset.univ] := by
      rw [nonDominatedLayers_of_nonempty Finset.univ_nonempty, hfrontG,
        Finset.sdiff_self, nonDominatedLayers_empty]
    have hnotle : ¬((0 : ℕ) + (Finset.univ : Finset (Fin 3)).card ≤ 2) := by
      simp
    have hunfold : nsga3Select (Finset.univ : Finset (Fin 3)) G Rset 2 =
        (nsga3NicheStep Rset obj (nsga3NicheStep Rset obj (∅, Finset.univ))).1 := by
      rw [nsga3Select_eq_fill, hlayersG]
      simp only [nsga3FillLayers, Finset.card_empty, hnotle, ↓reduceIte, Nat.sub_zero,
        Function.iterate_succ_apply, Function.iterate_zero_apply]
      rfl
    rw [hunfold]
    have h1 : nsga3NicheStep Rset obj (∅, Finset.univ) =
        (insert (nsga3NichePick Rset obj ∅ Finset.univ Finset.univ_nonempty).val ∅,
          Finset.univ.erase (nsga3NichePick Rset obj ∅ Finset.univ Finset.univ_nonempty).val) := by
      simp [nsga3NicheStep, Finset.univ_nonempty]
    set p₁ := nsga3NichePick Rset obj ∅ Finset.univ Finset.univ_nonempty
    have hspec1 := nsga3NichePick_spec hR_ne obj ∅ Finset.univ Finset.univ_nonempty
    change p₁.val ∈ Finset.univ ∧
      (∀ r ∈ Rset, (∃ y ∈ Finset.univ, associatedRefPoint Rset (obj y) = r) →
        nicheCount Rset obj ∅ (associatedRefPoint Rset (obj p₁.val)) ≤ nicheCount Rset obj ∅ r) ∧
      (nicheCount Rset obj ∅ (associatedRefPoint Rset (obj p₁.val)) = 0 →
        ∀ y ∈ Finset.univ, associatedRefPoint Rset (obj y) = associatedRefPoint Rset (obj p₁.val) →
          perpRefDist (obj p₁.val) (associatedRefPoint Rset (obj p₁.val)) ≤
            perpRefDist (obj y) (associatedRefPoint Rset (obj p₁.val))) at hspec1
    have hp₁_cases : p₁.val = 0 ∨ p₁.val = 2 := by
      have hr_mem : associatedRefPoint Rset (obj p₁.val) ∈ Rset :=
        associatedRefPoint_mem hR_ne (obj p₁.val)
      simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hr_mem
      have hcnt0 : nicheCount Rset obj ∅ (associatedRefPoint Rset (obj p₁.val)) = 0 :=
        nicheCount_empty _ _ _
      rcases hr_mem with hr | hr
      · left
        have hdist_le : perpRefDist (toObjEuclidean (G p₁.val)) r₀ ≤ 0 := by
          have h0_eq : associatedRefPoint Rset (obj 0) = associatedRefPoint Rset (obj p₁.val) := by
            dsimp only [obj]; rw [hassoc0, hr]
          have hle := hspec1.2.2 hcnt0 0 (Finset.mem_univ 0) h0_eq
          dsimp only [obj] at hle
          rw [hr, hdist00] at hle
          exact hle
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, p₁.val = k := ⟨p₁.val, rfl⟩
        fin_cases k
        · exact hk
        · rw [hk, hdist10] at hdist_le; linarith
        · rw [hk, hdist20] at hdist_le; linarith
      · right
        have hdist_le : perpRefDist (toObjEuclidean (G p₁.val)) r₁ ≤ 0 := by
          have h2_eq : associatedRefPoint Rset (obj 2) = associatedRefPoint Rset (obj p₁.val) := by
            dsimp only [obj]; rw [hassoc2, hr]
          have hle := hspec1.2.2 hcnt0 2 (Finset.mem_univ 2) h2_eq
          dsimp only [obj] at hle
          rw [hr, hdist21] at hle
          exact hle
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, p₁.val = k := ⟨p₁.val, rfl⟩
        fin_cases k
        · rw [hk, hdist01] at hdist_le; linarith
        · rw [hk, hdist11] at hdist_le; linarith
        · exact hk
    rcases hp₁_cases with hp₁0 | hp₁2
    · rw [h1, hp₁0]
      have herase0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
      rw [herase0]
      have hrem12 : ({1, 2} : Finset (Fin 3)).Nonempty := by decide
      have h2 : nsga3NicheStep Rset obj (insert 0 ∅, {1, 2}) =
          (insert (nsga3NichePick Rset obj (insert 0 ∅) {1, 2} hrem12).val (insert 0 ∅),
            ({1, 2} : Finset (Fin 3)).erase
              (nsga3NichePick Rset obj (insert 0 ∅) {1, 2} hrem12).val) := by
        simp [nsga3NicheStep, hrem12]
      rw [h2]
      set p₂ := nsga3NichePick Rset obj (insert 0 ∅) {1, 2} hrem12
      have hspec2 := nsga3NichePick_spec hR_ne obj (insert 0 ∅) {1, 2} hrem12
      change p₂.val ∈ ({1, 2} : Finset (Fin 3)) ∧
        (∀ r ∈ Rset, (∃ y ∈ ({1, 2} : Finset (Fin 3)), associatedRefPoint Rset (obj y) = r) →
          nicheCount Rset obj (insert 0 ∅) (associatedRefPoint Rset (obj p₂.val)) ≤
            nicheCount Rset obj (insert 0 ∅) r) ∧
        (nicheCount Rset obj (insert 0 ∅) (associatedRefPoint Rset (obj p₂.val)) = 0 →
          ∀ y ∈ ({1, 2} : Finset (Fin 3)),
            associatedRefPoint Rset (obj y) = associatedRefPoint Rset (obj p₂.val) →
              perpRefDist (obj p₂.val) (associatedRefPoint Rset (obj p₂.val)) ≤
                perpRefDist (obj y) (associatedRefPoint Rset (obj p₂.val))) at hspec2
      have hp₂_eq : p₂.val = 2 := by
        have hcnt_r₁ : nicheCount Rset obj (insert 0 ∅) r₁ = 0 := by
          change nicheCount Rset obj {0} r₁ = 0
          rw [nicheCount_singleton]
          dsimp only [obj]
          rw [hassoc0, ite_eq_right fun h ↦ absurd h hr₀_ne_r₁]
        have hcnt_r₀ : nicheCount Rset obj (insert 0 ∅) r₀ = 1 := by
          change nicheCount Rset obj {0} r₀ = 1
          rw [nicheCount_singleton]
          dsimp only [obj]
          rw [hassoc0]
          simp only [↓reduceIte]
        have hmin_cnt := hspec2.2.1 r₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self r₁))
          ⟨2, by decide, hassoc2⟩
        rw [hcnt_r₁] at hmin_cnt
        have hr_mem : associatedRefPoint Rset (obj p₂.val) ∈ Rset :=
          associatedRefPoint_mem hR_ne (obj p₂.val)
        simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hr_mem
        have hr_eq : associatedRefPoint Rset (obj p₂.val) = r₁ := by
          rcases hr_mem with hr | hr
          · rw [hr, hcnt_r₀] at hmin_cnt; omega
          · exact hr
        have hmem2 := hspec2.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
        rcases hmem2 with h1' | h2'
        · exfalso
          dsimp only [obj] at hr_eq
          rw [h1', hassoc1] at hr_eq
          exact hr₀_ne_r₁ hr_eq
        · exact h2'
      rw [hp₂_eq]
      decide
    · rw [h1, hp₁2]
      have herase2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      rw [herase2]
      have hrem01 : ({0, 1} : Finset (Fin 3)).Nonempty := by decide
      have h2 : nsga3NicheStep Rset obj (insert 2 ∅, {0, 1}) =
          (insert (nsga3NichePick Rset obj (insert 2 ∅) {0, 1} hrem01).val (insert 2 ∅),
            ({0, 1} : Finset (Fin 3)).erase
              (nsga3NichePick Rset obj (insert 2 ∅) {0, 1} hrem01).val) := by
        simp [nsga3NicheStep, hrem01]
      rw [h2]
      set p₂ := nsga3NichePick Rset obj (insert 2 ∅) {0, 1} hrem01
      have hspec2 := nsga3NichePick_spec hR_ne obj (insert 2 ∅) {0, 1} hrem01
      change p₂.val ∈ ({0, 1} : Finset (Fin 3)) ∧
        (∀ r ∈ Rset, (∃ y ∈ ({0, 1} : Finset (Fin 3)), associatedRefPoint Rset (obj y) = r) →
          nicheCount Rset obj (insert 2 ∅) (associatedRefPoint Rset (obj p₂.val)) ≤
            nicheCount Rset obj (insert 2 ∅) r) ∧
        (nicheCount Rset obj (insert 2 ∅) (associatedRefPoint Rset (obj p₂.val)) = 0 →
          ∀ y ∈ ({0, 1} : Finset (Fin 3)),
            associatedRefPoint Rset (obj y) = associatedRefPoint Rset (obj p₂.val) →
              perpRefDist (obj p₂.val) (associatedRefPoint Rset (obj p₂.val)) ≤
                perpRefDist (obj y) (associatedRefPoint Rset (obj p₂.val))) at hspec2
      have hp₂_eq : p₂.val = 0 := by
        have hmem2 := hspec2.1
        have hr_eq : associatedRefPoint Rset (obj p₂.val) = r₀ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          dsimp only [obj]
          rcases hmem2 with h0' | h1'
          · rw [h0', hassoc0]
          · rw [h1', hassoc1]
        have hcnt_r₀ : nicheCount Rset obj (insert 2 ∅) (associatedRefPoint Rset (obj p₂.val)) =
            0 := by
          rw [hr_eq]
          change nicheCount Rset obj {2} r₀ = 0
          rw [nicheCount_singleton]
          dsimp only [obj]
          rw [hassoc2, ite_eq_right fun h ↦ absurd h hr₀_ne_r₁.symm]
        have hdist_le : perpRefDist (toObjEuclidean (G p₂.val)) r₀ ≤ 0 := by
          have h0_eq : associatedRefPoint Rset (obj 0) = associatedRefPoint Rset (obj p₂.val) := by
            dsimp only [obj]; rw [hassoc0, hr_eq]
          have hle := hspec2.2.2 hcnt_r₀ 0 (by decide) h0_eq
          dsimp only [obj] at hle
          rw [hr_eq, hdist00] at hle
          exact hle
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
        rcases hmem2 with h0' | h1'
        · exact h0'
        · rw [h1', hdist10] at hdist_le; linarith
      rw [hp₂_eq]
      decide
  have hfrontF : frontZero (Finset.univ : Finset (Fin 3)) F = ({0, 1} : Finset (Fin 3)) := by
    ext u
    fin_cases u <;> simp only [mem_frontZero_iff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.isValue]
    · refine iff_of_true (fun v _ hlt ↦ ?_) (by decide)
      fin_cases v
      · exact lt_irrefl _ hlt
      · have h1 : F 1 1 ≤ F 0 1 := (Pi.lt_def.mp hlt).1 1; dsimp only [F] at h1; norm_num at h1
      · have h0 : F 2 0 ≤ F 0 0 := (Pi.lt_def.mp hlt).1 0; dsimp only [F] at h0; norm_num at h0
    · refine iff_of_true (fun v _ hlt ↦ ?_) (by decide)
      fin_cases v
      · have h0 : F 0 0 ≤ F 1 0 := (Pi.lt_def.mp hlt).1 0; dsimp only [F] at h0; norm_num at h0
      · exact lt_irrefl _ hlt
      · have h1 : F 2 1 ≤ F 1 1 := (Pi.lt_def.mp hlt).1 1; dsimp only [F] at h1; norm_num at h1
    · refine iff_of_false (fun h ↦ h 0 trivial (Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, ?_⟩)) (by decide)
      · fin_cases i <;> dsimp only [F] <;> norm_num
      · dsimp only [F]; norm_num
  refine ⟨hproj00, hdist00, inner_sub_refLineProj_self _ _, hdist10,
    refLineProj_smul_right _ _ (by norm_num), perpRefDist_smul_right _ _ (by norm_num),
    by rw [hselG]; decide, hselG, ?_⟩
  exact frontZero_nsga3Select_eq_of_le (by rw [hfrontF]; decide)

end Witnesses

end Multiobjective
