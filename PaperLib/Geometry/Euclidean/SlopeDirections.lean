module

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Slope Directions, Normal Equations, and Parallel Covers in the Plane

Basic geometry of finite point configurations in `ℝ × ℝ`: the affine slope directions
determined by pairs of distinct points, normal-equation representations of affine lines,
minimal parallel line covers, horizontal shear invariance, and critical slope sets.

## Main declarations

- `EuclideanGeometry.determinedSlopeDirections`: the set of affine directions determined by
  pairs of distinct points in a finite planar configuration `Q : Finset (ℝ × ℝ)`.
- `EuclideanGeometry.determinedSlopeDirections_finite`: finiteness of determined slope
  directions for a finite configuration.
- `EuclideanGeometry.parallelCoverCardinalities`: the set of cardinalities of minimal parallel
  line covers of `Q`.
- `EuclideanGeometry.mem_parallelCoverCardinalities_iff_exists_normal`: characterization of
  parallel cover cardinalities via linear projections along nonzero normal vectors.
- `EuclideanGeometry.shearEquiv`, `EuclideanGeometry.exists_shear_injOn_fst`,
  `EuclideanGeometry.shear_preserves_not_collinear`,
  `EuclideanGeometry.shear_preserves_ncard_directions`: horizontal shear invariance reducing
  general configurations to ones with distinct first coordinates.
- `EuclideanGeometry.ptSlope`, `EuclideanGeometry.slopeFinset`,
  `EuclideanGeometry.ncard_directions_eq_card_slopeFinset`,
  `EuclideanGeometry.two_le_card_slopeFinset`: algebraic slope coordinates when `Prod.fst` is
  injective on `Q`.

## References

* Mateusz Kula, *Intersections of vertical lines with non-vertical lines*, arXiv:2207.06230
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open Configuration

/-! ### Slope directions and parallel line covers -/

/-- The set of affine directions of lines determined by pairs of distinct points in `Q`. -/
def determinedSlopeDirections (Q : Finset (ℝ × ℝ)) :
    Set (Direction (ℝ × ℝ) (AffinePlaneLine ℝ)) :=
  {d | ∃ l : AffinePlaneLine ℝ, directionOf (ℝ × ℝ) l = d ∧
    ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ p ∈ l ∧ q ∈ l}

/-- Definitional unfolding of `EuclideanGeometry.determinedSlopeDirections`. -/
theorem determinedSlopeDirections_def (Q : Finset (ℝ × ℝ)) :
    determinedSlopeDirections Q =
      {d | ∃ l : AffinePlaneLine ℝ, directionOf (ℝ × ℝ) l = d ∧
        ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ p ∈ l ∧ q ∈ l} := by rfl

/-- Membership characterization for `EuclideanGeometry.determinedSlopeDirections`. -/
@[simp]
theorem mem_determinedSlopeDirections_iff {Q : Finset (ℝ × ℝ)}
    {d : Direction (ℝ × ℝ) (AffinePlaneLine ℝ)} :
    d ∈ determinedSlopeDirections Q ↔
      ∃ l : AffinePlaneLine ℝ, directionOf (ℝ × ℝ) l = d ∧
        ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ p ∈ l ∧ q ∈ l := Iff.rfl

/-- The unique affine line in `ℝ × ℝ` passing through two distinct points `p` and `q`. -/
noncomputable def lineOfNe {p q : ℝ × ℝ} (hpq : p ≠ q) : AffinePlaneLine ℝ :=
  (AffinePlane.existsUnique_line (P := ℝ × ℝ) (L := AffinePlaneLine ℝ) hpq).choose

/-- Both `p` and `q` lie on `lineOfNe hpq`. -/
theorem lineOfNe_spec {p q : ℝ × ℝ} (hpq : p ≠ q) :
    p ∈ lineOfNe hpq ∧ q ∈ lineOfNe hpq :=
  (AffinePlane.existsUnique_line (P := ℝ × ℝ) (L := AffinePlaneLine ℝ) hpq).choose_spec.1

/-- Any affine line containing distinct points `p` and `q` equals `lineOfNe hpq`. -/
theorem lineOfNe_unique {p q : ℝ × ℝ} (hpq : p ≠ q) {l : AffinePlaneLine ℝ}
    (hpl : p ∈ l) (hql : q ∈ l) : l = lineOfNe hpq :=
  (AffinePlane.existsUnique_line (P := ℝ × ℝ) (L := AffinePlaneLine ℝ) hpq).unique
    ⟨hpl, hql⟩ (lineOfNe_spec hpq)

/-- A finite planar configuration determines only finitely many slope directions. -/
theorem determinedSlopeDirections_finite (Q : Finset (ℝ × ℝ)) :
    (determinedSlopeDirections Q).Finite := by
  classical
  refine (Q.offDiag.finite_toSet.dependent_image (fun pq hpq ↦
    directionOf (ℝ × ℝ) (lineOfNe (Finset.mem_offDiag.mp hpq).2.2))).subset ?_
  rintro d ⟨l, rfl, p, hp, q, hq, hpq, hpl, hql⟩
  exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩,
    congrArg _ (lineOfNe_unique hpq hpl hql).symm⟩

/-- The set of cardinalities of minimal parallel line covers of `Q`. -/
def parallelCoverCardinalities (Q : Finset (ℝ × ℝ)) : Set ℕ :=
  {k : ℕ | ∃ G : Finset (AffinePlaneLine ℝ),
    (∀ l₁ ∈ G, ∀ l₂ ∈ G, Parallel (ℝ × ℝ) l₁ l₂) ∧
    (∀ q ∈ Q, ∃ l ∈ G, q ∈ l) ∧
    (∀ l ∈ G, ((l : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ))).Nonempty) ∧
    G.card = k}

/-- Definitional unfolding of `EuclideanGeometry.parallelCoverCardinalities`. -/
theorem parallelCoverCardinalities_def (Q : Finset (ℝ × ℝ)) :
    parallelCoverCardinalities Q =
      {k : ℕ | ∃ G : Finset (AffinePlaneLine ℝ),
        (∀ l₁ ∈ G, ∀ l₂ ∈ G, Parallel (ℝ × ℝ) l₁ l₂) ∧
        (∀ q ∈ Q, ∃ l ∈ G, q ∈ l) ∧
        (∀ l ∈ G, ((l : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ))).Nonempty) ∧
        G.card = k} := by rfl

/-- Membership characterization for `EuclideanGeometry.parallelCoverCardinalities`. -/
@[simp]
theorem mem_parallelCoverCardinalities_iff {Q : Finset (ℝ × ℝ)} {k : ℕ} :
    k ∈ parallelCoverCardinalities Q ↔
      ∃ G : Finset (AffinePlaneLine ℝ),
        (∀ l₁ ∈ G, ∀ l₂ ∈ G, Parallel (ℝ × ℝ) l₁ l₂) ∧
        (∀ q ∈ Q, ∃ l ∈ G, q ∈ l) ∧
        (∀ l ∈ G, ((l : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ))).Nonempty) ∧
        G.card = k := Iff.rfl

/-! ### Normal equations of lines and collinearity -/

private def lineSubspaceOfNormal (u : ℝ × ℝ) (c : ℝ) : AffineSubspace ℝ (ℝ × ℝ) where
  carrier := {p : ℝ × ℝ | u.1 * p.1 + u.2 * p.2 = c}
  smul_vsub_vadd_mem' r p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, smul_eq_mul, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hp₁ hp₂ hp₃ ⊢
    linear_combination r * hp₁ - r * hp₂ + hp₃

private lemma exists_point_on_lineSubspace (u : ℝ × ℝ) (hu : u ≠ 0) (c : ℝ) :
    ∃ p₀ : ℝ × ℝ, p₀ ∈ lineSubspaceOfNormal u c := by
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun h2 ↦ hu (Prod.ext h1 h2)
    exact ⟨(0, c / u.2), show u.1 * 0 + u.2 * (c / u.2) = c by
      rw [h1, zero_mul, zero_add, mul_div_cancel₀ _ h2]⟩
  · exact ⟨(c / u.1, 0), show u.1 * (c / u.1) + u.2 * 0 = c by
      rw [mul_zero, add_zero, mul_div_cancel₀ _ h1]⟩

private lemma direction_lineSubspaceOfNormal (u : ℝ × ℝ) (hu : u ≠ 0) (c : ℝ) :
    (lineSubspaceOfNormal u c).direction = Submodule.span ℝ {((-u.2, u.1) : ℝ × ℝ)} := by
  obtain ⟨p₀, hp₀⟩ := exists_point_on_lineSubspace u hu c
  have hp₀' : u.1 * p₀.1 + u.2 * p₀.2 = c := hp₀
  ext v; rw [AffineSubspace.mem_direction_iff_eq_vsub_right hp₀, Submodule.mem_span_singleton]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ ⟨r • (-u.2, u.1) + p₀,
    show u.1 * (r * -u.2 + p₀.1) + u.2 * (r * u.1 + p₀.2) = c by linear_combination hp₀',
    by simp [hr]⟩⟩
  rintro ⟨p, hp, rfl⟩
  have hp' : u.1 * p.1 + u.2 * p.2 = c := hp
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun h2 ↦ hu (Prod.ext h1 h2)
    have hp2 : p.2 - p₀.2 = 0 := (mul_eq_zero.mp (by
      linear_combination hp' - hp₀' - h1 * (p.1 - p₀.1))).resolve_left h2
    exact ⟨-(p.1 - p₀.1) / u.2, Prod.ext (by simp [vsub_eq_sub, div_mul_cancel₀ _ h2])
      (by simp [vsub_eq_sub, h1, hp2])⟩
  · refine ⟨(p.2 - p₀.2) / u.1, Prod.ext ?_ (by simp [vsub_eq_sub, div_mul_cancel₀ _ h1])⟩
    simp only [vsub_eq_sub, Prod.fst_sub, smul_eq_mul, Prod.smul_fst]
    have hdiff : u.1 * (p.1 - p₀.1) = -u.2 * (p.2 - p₀.2) := by linear_combination hp' - hp₀'
    field_simp [h1]; linear_combination -hdiff

/-- The affine line `{p : ℝ × ℝ | u.1 * p.1 + u.2 * p.2 = c}` for a nonzero normal `u`. -/
def lineOfNormal (u : ℝ × ℝ) (hu : u ≠ 0) (c : ℝ) : AffinePlaneLine ℝ :=
  ⟨lineSubspaceOfNormal u c, by
    rw [direction_lineSubspaceOfNormal u hu c]
    refine finrank_span_singleton fun h0 ↦ hu ?_
    rcases Prod.mk.injEq _ _ _ _ ▸ h0 with ⟨h1, h2⟩
    exact Prod.ext h2 (neg_eq_zero.mp h1)⟩

/-- Membership criterion for `EuclideanGeometry.lineOfNormal`. -/
theorem mem_lineOfNormal {u : ℝ × ℝ} {hu : u ≠ 0} {c : ℝ} {p : ℝ × ℝ} :
    p ∈ lineOfNormal u hu c ↔ u.1 * p.1 + u.2 * p.2 = c := Iff.rfl

/-- Every affine line in `ℝ × ℝ` admits a normal equation `u.1 * p.1 + u.2 * p.2 = c`. -/
theorem exists_normal_of_line (l : AffinePlaneLine ℝ) :
    ∃ (u : ℝ × ℝ) (hu : u ≠ 0) (c : ℝ), l = lineOfNormal u hu c := by
  have hs_ne_bot : l.val ≠ ⊥ := fun hbot ↦ by
    have hd := l.property; rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hd
    exact zero_ne_one hd
  obtain ⟨p₀, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot l.val).mpr hs_ne_bot
  obtain ⟨⟨v, hv_mem⟩, hv0, hv_span⟩ := finrank_eq_one_iff'.mp l.property
  let u : ℝ × ℝ := (v.2, -v.1)
  have hu : u ≠ 0 := fun h0 ↦ hv0 (Subtype.ext (Prod.ext
    (neg_eq_zero.mp (congrArg Prod.snd h0)) (congrArg Prod.fst h0)))
  refine ⟨u, hu, u.1 * p₀.1 + u.2 * p₀.2, Subtype.ext ?_⟩
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨p₀, hp₀, rfl⟩
  change l.val.direction = (lineSubspaceOfNormal u (u.1 * p₀.1 + u.2 * p₀.2)).direction
  rw [direction_lineSubspaceOfNormal u hu, show (-u.2, u.1) = v from Prod.ext (neg_neg v.1) rfl]
  ext x; rw [Submodule.mem_span_singleton]
  exact ⟨fun hx ↦ let ⟨r, hr⟩ := hv_span ⟨x, hx⟩; ⟨r, congrArg Subtype.val hr⟩,
    fun ⟨r, hr⟩ ↦ hr ▸ l.val.direction.smul_mem r hv_mem⟩

/-- Two normal-form lines are parallel if and only if their normal vectors are nonzero scalar
multiples of each other. -/
theorem parallel_lineOfNormal_iff {u₁ u₂ : ℝ × ℝ} {hu₁ : u₁ ≠ 0} {hu₂ : u₂ ≠ 0}
    {c₁ c₂ : ℝ} :
    Parallel (ℝ × ℝ) (lineOfNormal u₁ hu₁ c₁) (lineOfNormal u₂ hu₂ c₂) ↔
      ∃ r : ℝ, r ≠ 0 ∧ u₂ = r • u₁ := by
  rw [parallel_def]
  constructor
  · intro hpar
    have hdet : u₁.1 * u₂.2 - u₁.2 * u₂.1 = 0 := by
      by_contra hdet
      let sol : ℝ → ℝ × ℝ := fun d ↦
        ((c₁ * u₂.2 - d * u₁.2) / (u₁.1 * u₂.2 - u₁.2 * u₂.1),
         (u₁.1 * d - u₂.1 * c₁) / (u₁.1 * u₂.2 - u₁.2 * u₂.1))
      have hs1 : ∀ d, sol d ∈ lineOfNormal u₁ hu₁ c₁ := fun d ↦ by
        rw [mem_lineOfNormal]; dsimp [sol]
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]; ring
      have hs2 : ∀ d, u₂.1 * (sol d).1 + u₂.2 * (sol d).2 = d := fun d ↦ by
        dsimp [sol]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]; ring
      have heq := Parallel.eq_of_mem hpar (hs1 c₂) (mem_lineOfNormal.mpr (hs2 c₂))
      have hq : sol (c₂ + 1) ∈ lineOfNormal u₂ hu₂ c₂ := heq ▸ hs1 (c₂ + 1)
      linarith [mem_lineOfNormal.mp hq, hs2 (c₂ + 1)]
    by_cases h1 : u₁.1 = 0
    · have h12 : u₁.2 ≠ 0 := fun h ↦ hu₁ (Prod.ext h1 h)
      have h21 : u₂.1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -hdet + h1 * u₂.2)).resolve_left h12
      exact ⟨u₂.2 / u₁.2, div_ne_zero (fun h ↦ hu₂ (Prod.ext h21 h)) h12,
        Prod.ext (by simp [h1, h21]) (by simp [div_mul_cancel₀ _ h12])⟩
    · have h21 : u₂.1 ≠ 0 := fun h ↦ hu₂ (Prod.ext h
        ((mul_eq_zero.mp (by linear_combination hdet + u₁.2 * h)).resolve_left h1))
      refine ⟨u₂.1 / u₁.1, div_ne_zero h21 h1, Prod.ext (by simp [div_mul_cancel₀ _ h1]) ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul]; field_simp [h1]; linear_combination hdet
  · rintro ⟨r, hr, rfl⟩
    by_cases hc : c₂ = r * c₁
    · left; refine Subtype.ext (AffineSubspace.ext fun p ↦ ?_)
      change u₁.1 * p.1 + u₁.2 * p.2 = c₁ ↔ (r • u₁).1 * p.1 + (r • u₁).2 * p.2 = c₂
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hc]
      exact ⟨fun h ↦ by linear_combination r * h,
        fun h ↦ mul_left_cancel₀ hr (by linear_combination h)⟩
    · right; rintro p ⟨hp₁, hp₂⟩
      change u₁.1 * p.1 + u₁.2 * p.2 = c₁ at hp₁
      change (r • u₁).1 * p.1 + (r • u₁).2 * p.2 = c₂ at hp₂
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp₂
      exact hc (by rw [← hp₂, ← hp₁]; ring)

/-- Characterization of `parallelCoverCardinalities Q` via linear projections along nonzero
normal vectors. -/
theorem mem_parallelCoverCardinalities_iff_exists_normal {Q : Finset (ℝ × ℝ)} {k : ℕ} :
    k ∈ parallelCoverCardinalities Q ↔
      ∃ u : ℝ × ℝ, u ≠ 0 ∧ (Q.image (fun p ↦ u.1 * p.1 + u.2 * p.2)).card = k := by
  classical
  rw [mem_parallelCoverCardinalities_iff]
  constructor
  · rintro ⟨G, hpar, hcov, hne, rfl⟩
    rcases G.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
    · have hQ : Q = ∅ := Finset.eq_empty_of_forall_notMem fun q hq ↦ by
        obtain ⟨l, hl, _⟩ := hcov q hq; simp at hl
      subst hQ; exact ⟨(1, 0), by simp, by simp⟩
    · obtain ⟨u, hu, c₀, rfl⟩ := exists_normal_of_line l₀
      refine ⟨u, hu, ?_⟩
      let f : ℝ × ℝ → ℝ := fun p ↦ u.1 * p.1 + u.2 * p.2
      have hmem_iff : ∀ l ∈ G, ∀ q ∈ (l : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ)),
          ∀ p : ℝ × ℝ, p ∈ l ↔ f p = f q := by
        intro l hl q ⟨hql, _⟩ p
        obtain ⟨u', hu', c', rfl⟩ := exists_normal_of_line l
        obtain ⟨r, hr, hu'eq⟩ := parallel_lineOfNormal_iff.mp (hpar _ hl₀ _ hl)
        change u'.1 * q.1 + u'.2 * q.2 = c' at hql
        change u'.1 * p.1 + u'.2 * p.2 = c' ↔ f p = f q
        rw [hu'eq] at hql ⊢
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hql ⊢
        have hql' : r * f q = c' := by dsimp [f]; linear_combination hql
        have hp' : r * u.1 * p.1 + r * u.2 * p.2 = r * f p := by dsimp [f]; ring
        rw [hp', ← hql']; exact mul_right_inj' hr
      choose q_of hq_of using hne
      refine Eq.symm (Finset.card_bij (s := G) (t := Q.image f) (fun l hl ↦ f (q_of l hl))
        (fun l hl ↦ Finset.mem_image.mpr ⟨q_of l hl, (hq_of l hl).2, rfl⟩)
        (fun l₁ hl₁ l₂ hl₂ heq ↦ Subtype.ext (AffineSubspace.ext fun p ↦ by
          change p ∈ l₁ ↔ p ∈ l₂
          rw [hmem_iff l₁ hl₁ _ (hq_of l₁ hl₁) p, heq,
            ← hmem_iff l₂ hl₂ _ (hq_of l₂ hl₂) p]))
        (fun c hc ↦ by
          obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨l, hlG, hql⟩ := hcov q hqQ
          exact ⟨l, hlG, ((hmem_iff l hlG _ (hq_of l hlG) q).mp hql).symm⟩))
  · rintro ⟨u, hu, rfl⟩
    let f : ℝ × ℝ → ℝ := fun p ↦ u.1 * p.1 + u.2 * p.2
    refine ⟨(Q.image f).image (fun c ↦ lineOfNormal u hu c),
      fun l₁ hl₁ l₂ hl₂ ↦ by
        obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hl₁
        obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hl₂
        exact parallel_lineOfNormal_iff.mpr ⟨1, one_ne_zero, by simp⟩,
      fun q hq ↦ ⟨lineOfNormal u hu (f q),
        Finset.mem_image.mpr ⟨f q, Finset.mem_image_of_mem f hq, rfl⟩, rfl⟩,
      fun l hl ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨q, hqQ, hfq⟩ := Finset.mem_image.mp hc
        exact ⟨q, hfq, hqQ⟩,
      Finset.card_image_of_injOn fun c₁ _ c₂ _ heq ↦ by
        obtain ⟨p, hp⟩ := exists_point_on_lineSubspace u hu c₁
        have hp₂ : p ∈ lineOfNormal u hu c₂ := heq ▸ (hp : p ∈ lineOfNormal u hu c₁)
        change u.1 * p.1 + u.2 * p.2 = c₁ at hp
        change u.1 * p.1 + u.2 * p.2 = c₂ at hp₂
        exact hp.symm.trans hp₂⟩

/-- A subset of `ℝ × ℝ` is collinear if and only if it lies on a line given by a nonzero
normal equation `u.1 * p.1 + u.2 * p.2 = c`. -/
theorem collinear_iff_exists_normal (s : Set (ℝ × ℝ)) :
    Collinear ℝ s ↔ ∃ u : ℝ × ℝ, u ≠ 0 ∧ ∃ c : ℝ, ∀ p ∈ s, u.1 * p.1 + u.2 * p.2 = c := by
  constructor
  · intro hcol
    rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨(1, 0), by simp, 0, fun _ h ↦ False.elim h⟩
    · obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp₀).mp hcol
      by_cases hv0 : v = 0
      · subst hv0; refine ⟨(1, 0), by simp, p₀.1, fun p hp ↦ ?_⟩
        obtain ⟨r, rfl⟩ := hv p hp; simp
      · let u : ℝ × ℝ := (-v.2, v.1)
        have hu : u ≠ 0 := fun h0 ↦ hv0 (Prod.ext
          (congrArg Prod.snd h0) (neg_eq_zero.mp (congrArg Prod.fst h0)))
        refine ⟨u, hu, u.1 * p₀.1 + u.2 * p₀.2, fun p hp ↦ ?_⟩
        obtain ⟨r, rfl⟩ := hv p hp; dsimp [u, vadd_eq_add, smul_eq_mul]; ring
  · rintro ⟨u, hu, c, hmem⟩
    obtain ⟨p₀, hp₀⟩ := exists_point_on_lineSubspace u hu c
    have hcolL : Collinear ℝ (lineSubspaceOfNormal u c : Set (ℝ × ℝ)) := by
      rw [collinear_iff_of_mem hp₀]
      refine ⟨(-u.2, u.1), fun p hp ↦ ?_⟩
      have hv : p -ᵥ p₀ ∈ (lineSubspaceOfNormal u c).direction :=
        AffineSubspace.vsub_mem_direction hp hp₀
      rw [direction_lineSubspaceOfNormal u hu c, Submodule.mem_span_singleton] at hv
      obtain ⟨r, hr⟩ := hv; exact ⟨r, by rw [hr]; simp⟩
    exact hcolL.subset (fun p hp ↦ hmem p hp)

/-- Any finite non-collinear subset of `ℝ × ℝ` has at least `3` points. -/
theorem three_le_card_of_not_collinear {Q : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) : 3 ≤ Q.card := by
  classical
  by_contra hlt
  rcases Nat.le_succ_iff.mp (by omega : Q.card ≤ 2) with h1 | h2
  · obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp h1
    have hsub : (Q : Set (ℝ × ℝ)) ⊆ {a} := fun x hx ↦
      Set.mem_singleton_iff.mpr (Finset.mem_singleton.mp (ha hx))
    exact hnc ((collinear_singleton ℝ a).subset hsub)
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h2
    exact hnc (by simp [collinear_pair])

/-! ### Shear invariance and critical slopes -/

/-- Horizontal shear `(x, y) ↦ (x + t * y, y)` as an `ℝ`-linear equivalence of `ℝ × ℝ`. -/
def shearEquiv (t : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + t * p.2, p.2)
  invFun p := (p.1 - t * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := Prod.ext (by dsimp; ring) rfl
  map_smul' r p := Prod.ext (by dsimp; ring) rfl

/-- Evaluation formula for `EuclideanGeometry.shearEquiv`. -/
@[simp]
theorem shearEquiv_apply (t : ℝ) (p : ℝ × ℝ) :
    shearEquiv t p = (p.1 + t * p.2, p.2) := by rfl

/-- Inverse evaluation formula for `EuclideanGeometry.shearEquiv`. -/
@[simp]
theorem shearEquiv_symm_apply (t : ℝ) (p : ℝ × ℝ) :
    (shearEquiv t).symm p = (p.1 - t * p.2, p.2) := by rfl

/-- Every finite configuration `Q : Finset (ℝ × ℝ)` admits a horizontal shear whose image has
pairwise distinct first coordinates. -/
theorem exists_shear_injOn_fst (Q : Finset (ℝ × ℝ)) :
    ∃ t : ℝ, Set.InjOn Prod.fst ((Q.image (shearEquiv t)) : Set (ℝ × ℝ)) := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (Q.offDiag.image (fun pq ↦ (pq.2.1 - pq.1.1) / (pq.1.2 - pq.2.2)))
  refine ⟨t, fun p' hp' q' hq' hfst ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp')
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq')
  by_cases hpq : p = q
  · subst hpq; rfl
  · exfalso; have hfst' : p.1 + t * p.2 = q.1 + t * q.2 := hfst
    by_cases h2 : p.2 = q.2
    · exact hpq (Prod.ext (by linear_combination hfst' - t * h2) h2)
    · have h2' : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr h2
      have ht_eq : t = (q.1 - p.1) / (p.2 - q.2) := by
        field_simp [h2']; linear_combination hfst'
      exact ht (Finset.mem_image.mpr
        ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, ht_eq.symm⟩)

/-- Horizontal shears preserve non-collinearity of finite planar configurations. -/
theorem shear_preserves_not_collinear {Q : Finset (ℝ × ℝ)} (t : ℝ) :
    ¬ Collinear ℝ ((Q.image (shearEquiv t)) : Set (ℝ × ℝ)) ↔
      ¬ Collinear ℝ (Q : Set (ℝ × ℝ)) := by
  classical
  refine not_congr ?_
  rw [collinear_iff_exists_normal, collinear_iff_exists_normal]
  constructor
  · rintro ⟨u, hu, c, hmem⟩
    refine ⟨(u.1, u.2 + t * u.1), fun h0 ↦ hu ?_, c, fun p hp ↦ ?_⟩
    · have h1 : u.1 = 0 := congrArg Prod.fst h0
      have h2 : u.2 + t * u.1 = 0 := congrArg Prod.snd h0
      rw [h1, mul_zero, add_zero] at h2; exact Prod.ext h1 h2
    · have hp' := hmem (shearEquiv t p) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))
      rw [shearEquiv_apply] at hp'; dsimp at hp'; linear_combination hp'
  · rintro ⟨u, hu, c, hmem⟩
    refine ⟨(u.1, u.2 - t * u.1), fun h0 ↦ hu ?_, c, fun p' hp' ↦ ?_⟩
    · have h1 : u.1 = 0 := congrArg Prod.fst h0
      have h2 : u.2 - t * u.1 = 0 := congrArg Prod.snd h0
      rw [h1, mul_zero, sub_zero] at h2; exact Prod.ext h1 h2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp')
      rw [shearEquiv_apply]; dsimp; linear_combination hmem p hp

private noncomputable def mapLineShear (t : ℝ) (l : AffinePlaneLine ℝ) : AffinePlaneLine ℝ :=
  ⟨l.val.map (shearEquiv t).toAffineEquiv, by
    rw [AffineSubspace.map_direction]
    exact (LinearEquiv.finrank_map_eq (shearEquiv t) l.val.direction).trans l.property⟩

private lemma mem_mapLineShear_iff (t : ℝ) (l : AffinePlaneLine ℝ) (p : ℝ × ℝ) :
    p ∈ mapLineShear t l ↔ (shearEquiv t).symm p ∈ l := by
  change p ∈ l.val.map (shearEquiv t).toAffineEquiv ↔ (shearEquiv t).symm p ∈ l.val
  rw [AffineSubspace.mem_map]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ by subst hqp; simpa using hq,
    fun hq ↦ ⟨(shearEquiv t).symm p, hq, (shearEquiv t).apply_symm_apply p⟩⟩

private lemma parallel_mapLineShear_iff (t : ℝ) (l₁ l₂ : AffinePlaneLine ℝ) :
    Parallel (ℝ × ℝ) (mapLineShear t l₁) (mapLineShear t l₂) ↔ Parallel (ℝ × ℝ) l₁ l₂ := by
  have hmem : ∀ (l : AffinePlaneLine ℝ) (p : ℝ × ℝ),
      p ∈ l ↔ shearEquiv t p ∈ mapLineShear t l :=
    fun l p ↦ by rw [mem_mapLineShear_iff, (shearEquiv t).symm_apply_apply]
  rw [parallel_def, parallel_def]
  refine or_congr ⟨fun h ↦ Subtype.ext (AffineSubspace.ext fun p ↦ ?_), fun h ↦ h ▸ rfl⟩
    ⟨fun h p ⟨hp₁, hp₂⟩ ↦ h (shearEquiv t p) ⟨(hmem l₁ p).mp hp₁, (hmem l₂ p).mp hp₂⟩,
      fun h p ⟨hp₁, hp₂⟩ ↦ h ((shearEquiv t).symm p)
        ⟨(mem_mapLineShear_iff t l₁ p).mp hp₁, (mem_mapLineShear_iff t l₂ p).mp hp₂⟩⟩
  change p ∈ l₁ ↔ p ∈ l₂
  rw [hmem l₁ p, hmem l₂ p, h]

/-- Horizontal shears preserve the number of determined slope directions of a finite
planar configuration. -/
theorem shear_preserves_ncard_directions (Q : Finset (ℝ × ℝ)) (t : ℝ) :
    (determinedSlopeDirections (Q.image (shearEquiv t))).ncard =
      (determinedSlopeDirections Q).ncard := by
  classical
  let dirMap : Direction (ℝ × ℝ) (AffinePlaneLine ℝ) →
      Direction (ℝ × ℝ) (AffinePlaneLine ℝ) :=
    Quotient.lift (fun l ↦ directionOf (ℝ × ℝ) (mapLineShear t l))
      (fun l₁ l₂ hpar ↦ directionOf_eq_iff.mpr ((parallel_mapLineShear_iff t l₁ l₂).mpr hpar))
  refine (Set.ncard_congr (fun d _ ↦ dirMap d) ?_ ?_ ?_).symm
  · rintro d ⟨l, rfl, p, hp, q, hq, hpq, hpl, hql⟩
    exact ⟨mapLineShear t l, rfl, shearEquiv t p, Finset.mem_image_of_mem _ hp,
      shearEquiv t q, Finset.mem_image_of_mem _ hq, (shearEquiv t).injective.ne hpq,
      (mem_mapLineShear_iff t l _).mpr (by simpa using hpl),
      (mem_mapLineShear_iff t l _).mpr (by simpa using hql)⟩
  · intro d₁ d₂ _ _ heq
    induction d₁ using Quotient.inductionOn with | h l₁ =>
    induction d₂ using Quotient.inductionOn with | h l₂ =>
    exact directionOf_eq_iff.mpr ((parallel_mapLineShear_iff t l₁ l₂).mp
      (directionOf_eq_iff.mp heq))
  · rintro d ⟨l, rfl, p', hp', q', hq', hpq', hpl, hql⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    have hinv : ∀ z : ℝ × ℝ, (shearEquiv (-t)).symm z = shearEquiv t z := fun z ↦ by
      ext <;> simp [shearEquiv]
    refine ⟨directionOf (ℝ × ℝ) (mapLineShear (-t) l),
      ⟨mapLineShear (-t) l, rfl, p, hp, q, hq, fun h ↦ hpq' (congrArg (shearEquiv t) h),
        (mem_mapLineShear_iff (-t) l p).mpr (by rwa [hinv]),
        (mem_mapLineShear_iff (-t) l q).mpr (by rwa [hinv])⟩, ?_⟩
    dsimp [dirMap]; apply directionOf_eq_iff.mpr; left
    refine Subtype.ext (AffineSubspace.ext fun x ↦ ?_)
    change x ∈ mapLineShear t (mapLineShear (-t) l) ↔ x ∈ l
    rw [mem_mapLineShear_iff, mem_mapLineShear_iff,
      show (shearEquiv (-t)).symm ((shearEquiv t).symm x) = x by ext <;> simp [shearEquiv]]

/-- The negated slope `-(p.2 - q.2) / (p.1 - q.1)` associated with a pair of points `p, q`
so that the normal vector `(ptSlope p q, 1)` is orthogonal to `p - q`. -/
noncomputable def ptSlope (p q : ℝ × ℝ) : ℝ := -(p.2 - q.2) / (p.1 - q.1)

/-- Definitional unfolding of `EuclideanGeometry.ptSlope`. -/
theorem ptSlope_def : ptSlope = fun p q : ℝ × ℝ ↦ -(p.2 - q.2) / (p.1 - q.1) := by rfl

/-- Evaluation formula for `EuclideanGeometry.ptSlope`. -/
@[simp]
theorem ptSlope_apply (p q : ℝ × ℝ) : ptSlope p q = -(p.2 - q.2) / (p.1 - q.1) := by rfl

/-- The finite set of negated slopes determined by pairs of distinct points in `Q`. -/
noncomputable def slopeFinset (Q : Finset (ℝ × ℝ)) : Finset ℝ :=
  by classical exact Q.offDiag.image (fun pq ↦ ptSlope pq.1 pq.2)

/-- Every pair of distinct points `p, q ∈ Q` contributes `ptSlope p q` to `slopeFinset Q`. -/
theorem mem_slopeFinset_of_ne {Q : Finset (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) : ptSlope p q ∈ slopeFinset Q := by
  classical exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩

/-- Inclusion criterion for `EuclideanGeometry.slopeFinset`. -/
theorem slopeFinset_subset_of_forall {Q : Finset (ℝ × ℝ)} {T : Finset ℝ}
    (h : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ptSlope p q ∈ T) : slopeFinset Q ⊆ T := by
  classical
  intro s hs
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hp, hq, hpq'⟩ := Finset.mem_offDiag.mp hpq
  exact h p hp q hq hpq'

/-- When `Prod.fst` is injective on `Q`, the number of determined affine slope directions equals
the cardinality of `slopeFinset Q`. -/
theorem ncard_directions_eq_card_slopeFinset {Q : Finset (ℝ × ℝ)}
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) :
    (determinedSlopeDirections Q).ncard = (slopeFinset Q).card := by
  classical
  rw [← Set.ncard_coe_finset (slopeFinset Q)]
  refine (Set.ncard_congr (fun s _ ↦ directionOf (ℝ × ℝ) (lineOfNormal (s, 1) (by simp) 0))
    ?_ ?_ ?_).symm
  · intro s hs
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    have hp1q1 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (hx hp hq h)
    refine ⟨lineOfNormal (ptSlope p q, 1) (by simp) (ptSlope p q * p.1 + p.2),
      directionOf_eq_iff.mpr (parallel_lineOfNormal_iff.mpr ⟨1, one_ne_zero, by simp⟩),
      p, hp, q, hq, hne, by rw [mem_lineOfNormal]; ring,
      by rw [mem_lineOfNormal]; dsimp [ptSlope]; field_simp [hp1q1]; ring⟩
  · intro s₁ s₂ _ _ heq
    obtain ⟨r, _, hvec⟩ := parallel_lineOfNormal_iff.mp (directionOf_eq_iff.mp heq)
    have h2 : (1 : ℝ) = r * 1 := congrArg Prod.snd hvec
    have h1 : s₂ = r * s₁ := congrArg Prod.fst hvec
    rw [mul_one] at h2; rw [← h2, one_mul] at h1; exact h1.symm
  · rintro d ⟨l, rfl, p, hp, q, hq, hne, hpl, hql⟩
    obtain ⟨u, hu, c, rfl⟩ := exists_normal_of_line l
    rw [mem_lineOfNormal] at hpl hql
    have hdiff : u.1 * (p.1 - q.1) = -u.2 * (p.2 - q.2) := by linear_combination hpl - hql
    have hu2 : u.2 ≠ 0 := fun h0 ↦ by
      have hu1 : u.1 ≠ 0 := fun h1 ↦ hu (Prod.ext h1 h0)
      rw [h0, neg_zero, zero_mul] at hdiff
      exact hne (hx hp hq (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hu1)))
    have hp1q1 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (hx hp hq h)
    refine ⟨u.1 / u.2, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q),
      Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩,
      by dsimp [ptSlope]; field_simp [hu2, hp1q1]; linear_combination -hdiff⟩),
      directionOf_eq_iff.mpr (parallel_lineOfNormal_iff.mpr ⟨u.2⁻¹, inv_ne_zero hu2, Prod.ext
        (by simp only [Prod.smul_fst, smul_eq_mul, inv_mul_eq_div])
        (by simp only [Prod.smul_snd, smul_eq_mul, inv_mul_cancel₀ hu2])⟩).symm⟩

/-- A finite non-collinear configuration with pairwise distinct first coordinates determines
at least two distinct critical slopes. -/
theorem two_le_card_slopeFinset {Q : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ)))
    (hx : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) : 2 ≤ (slopeFinset Q).card := by
  classical
  have hQ3 := three_le_card_of_not_collinear hnc
  by_contra hlt
  have hle : (slopeFinset Q).card ≤ 1 := by omega
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp₀]; omega : 0 < (Q.erase p₀).card)
  let s₀ := ptSlope q₀ p₀
  have hs₀ : s₀ ∈ slopeFinset Q :=
    mem_slopeFinset_of_ne (Finset.mem_of_mem_erase hq₀) hp₀ (Finset.ne_of_mem_erase hq₀)
  have hsub : slopeFinset Q ⊆ {s₀} := by
    intro s hs
    have hcard : ({s₀, s} : Finset ℝ).card ≤ 1 := (Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨hs₀, Finset.singleton_subset_iff.mpr hs⟩)).trans hle
    by_contra hss
    have h2 : ({s₀, s} : Finset ℝ).card = 2 :=
      Finset.card_pair (fun h ↦ hss (h ▸ Finset.mem_singleton_self s₀))
    omega
  apply hnc; rw [collinear_iff_exists_normal]
  refine ⟨(s₀, 1), by simp, s₀ * p₀.1 + p₀.2, fun p hp ↦ ?_⟩
  by_cases hp0 : p = p₀
  · subst hp0; ring
  · have hs : ptSlope p p₀ = s₀ :=
      Finset.mem_singleton.mp (hsub (mem_slopeFinset_of_ne hp hp₀ hp0))
    have hp1 : p.1 - p₀.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hp0 (hx hp hp₀ h)
    dsimp [ptSlope] at hs; field_simp [hp1] at hs; linear_combination -hs

end EuclideanGeometry

end
