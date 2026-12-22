module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Finite-Field Planar Circles, Distance Counts, and Two-Circle Intersections

This module develops foundational planar quadratic-form geometry and finite-field circle
combinatorics on `F × F`, providing reusable primitives for finite-field distance problems,
Fourier-analytic distance counts, and incidence geometry.

## Main declarations

- **Planar dot product and quadratic norm** (`CommSemiring` / `CommRing`):
  - `PlanarDistance.planarDot`, `PlanarDistance.planarNormSq`: the standard symmetric bilinear form
    `x.1 * y.1 + x.2 * y.2` and quadratic norm `x.1 ^ 2 + x.2 ^ 2` on `F × F`, with full
    bilinearity, polarization (`planarNormSq_add`, `planarNormSq_sub`), Lagrange's two-square
    identity (`planarDot_sq_add_cross_sq`), and radical-axis identity
    (`two_mul_planarDot_eq_of_planarNormSq_sub_eq`).
- **Circles, circle indicators, and distance-pair counts**:
  - `PlanarDistance.planarCircle`, `PlanarDistance.planarCircleAt`,
    `PlanarDistance.planarCircleIndicator`, `PlanarDistance.planarDistPairs`,
    `PlanarDistance.planarDistCount`: origin-centered and shifted circles, complex-valued circle
    indicators, and bipartite distance-pair sets/counts with membership, translation, symmetry,
    monotonicity, and total-sum identities (`sum_planarDistCount_eq_mul`,
    `sum_planarCircleIndicator_sub_eq_planarDistCount`).
- **Exact circle cardinality over finite fields of odd characteristic**:
  - `PlanarDistance.card_planarCircle_eq`, `PlanarDistance.card_planarCircle_eq_sub_quadraticChar`,
    `PlanarDistance.card_planarCircle_eq_of_ne_zero`,
    `PlanarDistance.sub_one_le_card_planarCircle_of_ne_zero`,
    `PlanarDistance.card_planarCircle_le_card_add_one`,
    `PlanarDistance.card_planarCircle_pos_of_ne_zero`,
    `PlanarDistance.planarCircle_zero_eq_singleton_of_not_isSquare_neg_one`,
    `PlanarDistance.card_planarCircle_zero_of_not_isSquare_neg_one`,
    `PlanarDistance.card_planarCircle_zero_of_isSquare_neg_one`: exact counts of solutions to
    `x.1 ^ 2 + x.2 ^ 2 = t` for nonzero and zero radii via `quadraticChar F (-1)`.
- **Two-circle intersection bounds and rhombus intersections**:
  - `PlanarDistance.planarNormSq_sub_ne_zero_of_common_circle`,
    `PlanarDistance.eq_or_eq_or_eq_of_mem_planarCircleAt`,
    `PlanarDistance.planarCircleAt_inter_eq_empty_of_planarNormSq_sub_eq_zero`,
    `PlanarDistance.card_inter_planarCircleAt_le_two`,
    `PlanarDistance.planarCircleAt_inter_eq_pair_of_rhombus`,
    `PlanarDistance.card_inter_planarCircleAt_eq_two_of_rhombus`: any two distinct circles of the
    same nonzero radius over a field of characteristic `≠ 2` intersect in at most two points (and
    are disjoint when their centers differ by an isotropic vector), with exact two-point
    characterization for rhombi.
- **Concrete witnesses on `ZMod 3` and `ZMod 5`**:
  - `PlanarDistance.card_planarCircle_one_zmod_five`,
    `PlanarDistance.card_planarCircle_zero_zmod_five`,
    `PlanarDistance.card_planarCircle_one_zmod_three`,
    `PlanarDistance.card_planarCircle_zero_zmod_three`,
    `PlanarDistance.card_inter_planarCircleAt_zmod_five`,
    `PlanarDistance.inter_planarCircleAt_isotropic_zmod_five`,
    `PlanarDistance.card_inter_planarCircleAt_zero_radius_zmod_five`: concrete circle counts,
    two-point and empty intersections, and a zero-radius sharpness witness.

## References

* Thang Pham, Steven Senger, Dung The Tran, *The Erdos-Falconer distance problem in the tree
  setting*, arXiv:2203.10423 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PlanarDistance

/-! ### Planar dot product and quadratic norm -/

section CommSemiring

variable {F : Type*} [CommSemiring F]

/-- The standard planar dot product `x.1 * y.1 + x.2 * y.2` on `F × F`. -/
def planarDot (x y : F × F) : F :=
  x.1 * y.1 + x.2 * y.2

/-- The standard planar quadratic norm `x.1 ^ 2 + x.2 ^ 2` on `F × F`. -/
def planarNormSq (x : F × F) : F :=
  x.1 ^ 2 + x.2 ^ 2

theorem planarDot_def (x y : F × F) : planarDot x y = x.1 * y.1 + x.2 * y.2 := rfl

@[simp, grind =]
theorem planarDot_apply (a b c d : F) : planarDot (a, b) (c, d) = a * c + b * d := rfl

theorem planarNormSq_def (x : F × F) : planarNormSq x = x.1 ^ 2 + x.2 ^ 2 := rfl

@[simp, grind =]
theorem planarNormSq_apply (a b : F) : planarNormSq (a, b) = a ^ 2 + b ^ 2 := rfl

/-- Symmetry of the planar dot product. -/
theorem planarDot_comm (x y : F × F) : planarDot x y = planarDot y x := by
  simp only [planarDot_def]
  ring

@[simp]
theorem planarDot_zero_left (y : F × F) : planarDot 0 y = 0 := by
  simp [planarDot_def]

@[simp]
theorem planarDot_zero_right (x : F × F) : planarDot x 0 = 0 := by
  simp [planarDot_def]

/-- Left additivity of the planar dot product. -/
theorem planarDot_add_left (x₁ x₂ y : F × F) :
    planarDot (x₁ + x₂) y = planarDot x₁ y + planarDot x₂ y := by
  simp only [planarDot_def, Prod.fst_add, Prod.snd_add]
  ring

/-- Right additivity of the planar dot product. -/
theorem planarDot_add_right (x y₁ y₂ : F × F) :
    planarDot x (y₁ + y₂) = planarDot x y₁ + planarDot x y₂ := by
  simp only [planarDot_def, Prod.fst_add, Prod.snd_add]
  ring

@[simp]
theorem planarDot_smul_left (c : F) (x y : F × F) :
    planarDot (c • x) y = c * planarDot x y := by
  simp only [planarDot_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

@[simp]
theorem planarDot_smul_right (c : F) (x y : F × F) :
    planarDot x (c • y) = c * planarDot x y := by
  simp only [planarDot_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

@[simp]
theorem planarNormSq_zero : planarNormSq (0 : F × F) = 0 := by
  simp [planarNormSq_def]

/-- The quadratic norm equals the planar dot product of a vector with itself. -/
theorem planarNormSq_eq_planarDot_self (x : F × F) : planarNormSq x = planarDot x x := by
  simp only [planarNormSq_def, planarDot_def]
  ring

/-- Expansion of `planarNormSq (x + y)` via `planarDot`. -/
theorem planarNormSq_add (x y : F × F) :
    planarNormSq (x + y) = planarNormSq x + 2 * planarDot x y + planarNormSq y := by
  simp only [planarNormSq_def, planarDot_def, Prod.fst_add, Prod.snd_add]
  ring

/-- Swapping coordinates preserves `planarNormSq`. -/
theorem planarNormSq_swap (x : F × F) : planarNormSq (x.2, x.1) = planarNormSq x := by
  simp only [planarNormSq_def]
  ring

@[simp]
theorem planarNormSq_smul (c : F) (x : F × F) :
    planarNormSq (c • x) = c ^ 2 * planarNormSq x := by
  simp only [planarNormSq_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

end CommSemiring

section CommRing

variable {F : Type*} [CommRing F]

@[simp]
theorem planarDot_neg_left (x y : F × F) : planarDot (-x) y = -planarDot x y := by
  simp only [planarDot_def, Prod.fst_neg, Prod.snd_neg]
  ring

@[simp]
theorem planarDot_neg_right (x y : F × F) : planarDot x (-y) = -planarDot x y := by
  simp only [planarDot_def, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Left subtraction linearity of the planar dot product. -/
theorem planarDot_sub_left (x₁ x₂ y : F × F) :
    planarDot (x₁ - x₂) y = planarDot x₁ y - planarDot x₂ y := by
  simp only [planarDot_def, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Right subtraction linearity of the planar dot product. -/
theorem planarDot_sub_right (x y₁ y₂ : F × F) :
    planarDot x (y₁ - y₂) = planarDot x y₁ - planarDot x y₂ := by
  simp only [planarDot_def, Prod.fst_sub, Prod.snd_sub]
  ring

@[simp]
theorem planarNormSq_neg (x : F × F) : planarNormSq (-x) = planarNormSq x := by
  simp only [planarNormSq_def, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Expansion of `planarNormSq (x - y)` via `planarDot`. -/
theorem planarNormSq_sub (x y : F × F) :
    planarNormSq (x - y) = planarNormSq x - 2 * planarDot x y + planarNormSq y := by
  simp only [planarNormSq_def, planarDot_def, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Symmetry of the quadratic distance `planarNormSq (x - y)`. -/
theorem planarNormSq_sub_comm (x y : F × F) : planarNormSq (x - y) = planarNormSq (y - x) := by
  rw [← planarNormSq_neg (x - y), neg_sub]

/-- The parallelogram identity for `planarNormSq`. -/
theorem planarNormSq_add_add_planarNormSq_sub (x y : F × F) :
    planarNormSq (x + y) + planarNormSq (x - y) = 2 * (planarNormSq x + planarNormSq y) := by
  simp only [planarNormSq_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Lagrange's two-square identity relating the planar dot product, 2D cross product, and
quadratic norms. -/
theorem planarDot_sq_add_cross_sq (x y : F × F) :
    planarDot x y ^ 2 + (x.2 * y.1 - x.1 * y.2) ^ 2 = planarNormSq x * planarNormSq y := by
  simp only [planarDot_def, planarNormSq_def]
  ring

/-- Radical-axis identity: any point equidistant from `c₁` and `c₂` with respect to
`planarNormSq` satisfies `2 * planarDot (x - c₁) (c₂ - c₁) = planarNormSq (c₂ - c₁)`. -/
theorem two_mul_planarDot_eq_of_planarNormSq_sub_eq {x c₁ c₂ : F × F} {t : F}
    (h₁ : planarNormSq (x - c₁) = t) (h₂ : planarNormSq (x - c₂) = t) :
    2 * planarDot (x - c₁) (c₂ - c₁) = planarNormSq (c₂ - c₁) := by
  have hsub : x - c₂ = (x - c₁) - (c₂ - c₁) := by abel
  rw [hsub, planarNormSq_sub, h₁] at h₂
  linear_combination -h₂

end CommRing

/-! ### Planar circles, circle indicators, and distance counts -/

section CirclesSemiring

variable {F : Type*} [CommSemiring F]

/-- The origin-centered circle of quadratic radius `t` in `F × F`. -/
def planarCircle [Fintype F] [DecidableEq F] (t : F) : Finset (F × F) :=
  Finset.univ.filter (fun x ↦ planarNormSq x = t)

/-- The complex-valued indicator function of the origin-centered circle of quadratic radius `t`. -/
def planarCircleIndicator [DecidableEq F] (t : F) (x : F × F) : ℂ :=
  if planarNormSq x = t then 1 else 0

theorem planarCircle_def [Fintype F] [DecidableEq F] (t : F) :
    planarCircle t = Finset.univ.filter (fun x ↦ planarNormSq x = t) := rfl

@[simp, grind =]
theorem mem_planarCircle_iff [Fintype F] [DecidableEq F] {t : F} {x : F × F} :
    x ∈ planarCircle t ↔ planarNormSq x = t := by
  simp [planarCircle_def]

/-- Swapping coordinates preserves membership in `planarCircle t`. -/
theorem swap_mem_planarCircle_iff [Fintype F] [DecidableEq F] {t : F} {x : F × F} :
    (x.2, x.1) ∈ planarCircle t ↔ x ∈ planarCircle t := by
  rw [mem_planarCircle_iff, mem_planarCircle_iff, planarNormSq_swap]

/-- The cardinalities of all origin-centered circles sum to `|F| ^ 2`. -/
theorem sum_card_planarCircle_eq_sq [Fintype F] [DecidableEq F] :
    ∑ t : F, (planarCircle t).card = Fintype.card F ^ 2 := by
  have h := Finset.card_eq_sum_card_fiberwise (f := planarNormSq (F := F))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_prod, ← sq] at h
  exact h.symm

@[simp, grind =]
theorem planarCircleIndicator_eq_ite [DecidableEq F] (t : F) (x : F × F) :
    planarCircleIndicator t x = if planarNormSq x = t then 1 else 0 := rfl

/-- The circle indicator equals `1` if and only if `planarNormSq x = t`. -/
theorem planarCircleIndicator_eq_one_iff [DecidableEq F] {t : F} {x : F × F} :
    planarCircleIndicator t x = 1 ↔ planarNormSq x = t := by
  simp [planarCircleIndicator_eq_ite]

/-- The circle indicator equals `0` if and only if `planarNormSq x ≠ t`. -/
theorem planarCircleIndicator_eq_zero_iff [DecidableEq F] {t : F} {x : F × F} :
    planarCircleIndicator t x = 0 ↔ planarNormSq x ≠ t := by
  simp [planarCircleIndicator_eq_ite]

/-- Summing the circle indicator over `F × F` yields the cardinality of `planarCircle t`. -/
theorem sum_planarCircleIndicator_eq_card [Fintype F] [DecidableEq F] (t : F) :
    ∑ x : F × F, planarCircleIndicator t x = ((planarCircle t).card : ℂ) := by
  simp [planarCircleIndicator_eq_ite, planarCircle_def]

end CirclesSemiring

section CirclesRing

variable {F : Type*} [CommRing F]

/-- The circle of quadratic radius `t` centered at `c` in `F × F`. -/
def planarCircleAt [Fintype F] [DecidableEq F] (c : F × F) (t : F) : Finset (F × F) :=
  Finset.univ.filter (fun x ↦ planarNormSq (x - c) = t)

/-- The finite set of ordered pairs `(u, v) ∈ U × V` at quadratic distance `t`. -/
def planarDistPairs [DecidableEq F] (t : F) (U V : Finset (F × F)) :
    Finset ((F × F) × (F × F)) :=
  (U ×ˢ V).filter (fun p ↦ planarNormSq (p.1 - p.2) = t)

/-- The number of ordered pairs `(u, v) ∈ U × V` at quadratic distance `t`. -/
def planarDistCount [DecidableEq F] (t : F) (U V : Finset (F × F)) : ℕ :=
  (planarDistPairs t U V).card

theorem planarCircleAt_def [Fintype F] [DecidableEq F] (c : F × F) (t : F) :
    planarCircleAt c t = Finset.univ.filter (fun x ↦ planarNormSq (x - c) = t) := rfl

@[simp, grind =]
theorem mem_planarCircleAt_iff [Fintype F] [DecidableEq F] {c : F × F} {t : F} {x : F × F} :
    x ∈ planarCircleAt c t ↔ planarNormSq (x - c) = t := by
  simp [planarCircleAt_def]

@[simp]
theorem planarCircleAt_zero [Fintype F] [DecidableEq F] (t : F) :
    planarCircleAt (0 : F × F) t = planarCircle t := by
  ext x
  simp

/-- Negation preserves membership in `planarCircle t`. -/
theorem neg_mem_planarCircle_iff [Fintype F] [DecidableEq F] {t : F} {x : F × F} :
    -x ∈ planarCircle t ↔ x ∈ planarCircle t := by
  simp

/-- The circle indicator is even. -/
theorem planarCircleIndicator_neg [DecidableEq F] (t : F) (x : F × F) :
    planarCircleIndicator t (-x) = planarCircleIndicator t x := by
  simp

/-- Every shifted circle `planarCircleAt c t` is the translate of `planarCircle t` by `c`. -/
theorem planarCircleAt_eq_image_add [Fintype F] [DecidableEq F] (c : F × F) (t : F) :
    planarCircleAt c t = (planarCircle t).image (· + c) := by
  ext x
  simp only [mem_planarCircleAt_iff, Finset.mem_image, mem_planarCircle_iff]
  constructor
  · intro hx
    exact ⟨x - c, hx, sub_add_cancel x c⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [add_sub_cancel_right] using hy

@[simp]
theorem card_planarCircleAt_eq_card_planarCircle [Fintype F] [DecidableEq F] (c : F × F) (t : F) :
    (planarCircleAt c t).card = (planarCircle t).card := by
  rw [planarCircleAt_eq_image_add, Finset.card_image_of_injective _ (add_left_injective c)]

theorem planarDistPairs_def [DecidableEq F] (t : F) (U V : Finset (F × F)) :
    planarDistPairs t U V = (U ×ˢ V).filter (fun p ↦ planarNormSq (p.1 - p.2) = t) := rfl

theorem planarDistCount_def [DecidableEq F] (t : F) (U V : Finset (F × F)) :
    planarDistCount t U V = (planarDistPairs t U V).card := rfl

@[simp, grind =]
theorem mem_planarDistPairs_iff [DecidableEq F] {t : F} {U V : Finset (F × F)}
    {p : (F × F) × (F × F)} :
    p ∈ planarDistPairs t U V ↔ p.1 ∈ U ∧ p.2 ∈ V ∧ planarNormSq (p.1 - p.2) = t := by
  simp [planarDistPairs_def, and_assoc]

/-- Symmetry of the bipartite quadratic-distance count `planarDistCount`. -/
theorem planarDistCount_comm [DecidableEq F] (t : F) (U V : Finset (F × F)) :
    planarDistCount t U V = planarDistCount t V U := by
  refine Finset.card_equiv (Equiv.prodComm (F × F) (F × F)) fun p ↦ ?_
  simp only [mem_planarDistPairs_iff, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    planarNormSq_sub_comm p.2 p.1]
  tauto

/-- Monotonicity of `planarDistCount` in both finite point sets. -/
theorem planarDistCount_mono [DecidableEq F] (t : F) {U₁ U₂ V₁ V₂ : Finset (F × F)}
    (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) :
    planarDistCount t U₁ V₁ ≤ planarDistCount t U₂ V₂ := by
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_planarDistPairs_iff] at hp ⊢
  exact ⟨hU hp.1, hV hp.2.1, hp.2.2⟩

@[simp]
theorem planarDistCount_empty_left [DecidableEq F] (t : F) (V : Finset (F × F)) :
    planarDistCount t ∅ V = 0 := by
  simp [planarDistCount_def, planarDistPairs_def]

@[simp]
theorem planarDistCount_empty_right [DecidableEq F] (t : F) (U : Finset (F × F)) :
    planarDistCount t U ∅ = 0 := by
  simp [planarDistCount_def, planarDistPairs_def]

/-- Fiberwise expansion of `planarDistCount` over the first set `U`. -/
theorem planarDistCount_eq_sum_card_filter [DecidableEq F] (t : F) (U V : Finset (F × F)) :
    planarDistCount t U V = ∑ x ∈ U, (V.filter (fun y ↦ planarNormSq (x - y) = t)).card := by
  rw [planarDistCount_def, planarDistPairs_def, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.card_filter]

/-- Expressing `planarDistCount` as a sum of intersections with circles centered in `U`. -/
theorem planarDistCount_eq_sum_card_inter_planarCircleAt [Fintype F] [DecidableEq F] (t : F)
    (U V : Finset (F × F)) :
    planarDistCount t U V = ∑ x ∈ U, (V ∩ planarCircleAt x t).card := by
  rw [planarDistCount_eq_sum_card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
  ext y
  simp [planarNormSq_sub_comm]

/-- Summing `planarDistCount t U V` over all quadratic distances `t : F` counts all pairs in
`U × V`. -/
theorem sum_planarDistCount_eq_mul [Fintype F] [DecidableEq F] (U V : Finset (F × F)) :
    ∑ t : F, planarDistCount t U V = U.card * V.card := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun p : (F × F) × (F × F) ↦ planarNormSq (p.1 - p.2))
    (s := U ×ˢ V) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_product] at h
  exact h.symm

/-- Trivial upper bound `planarDistCount t U V ≤ U.card * V.card`. -/
theorem planarDistCount_le_mul [DecidableEq F] (t : F) (U V : Finset (F × F)) :
    planarDistCount t U V ≤ U.card * V.card := by
  rw [planarDistCount_def, ← Finset.card_product]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Double sum of `planarCircleIndicator t (x - y)` equals `planarDistCount t U V`. -/
theorem sum_planarCircleIndicator_sub_eq_planarDistCount [DecidableEq F] (t : F)
    (U V : Finset (F × F)) :
    ∑ x ∈ U, ∑ y ∈ V, planarCircleIndicator t (x - y) = (planarDistCount t U V : ℂ) := by
  rw [planarDistCount_eq_sum_card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [planarCircleIndicator_eq_ite]

end CirclesRing

/-! ### Exact circle cardinality over finite fields of odd characteristic -/

section CircleCardinality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Exact cardinality of `planarCircle t` over a finite field of odd characteristic:
`|C(t)| = q + χ(-1) * (q - 1)` for `t = 0`, and `|C(t)| = q - χ(-1)` for `t ≠ 0`. -/
theorem card_planarCircle_eq (hF : ringChar F ≠ 2) (t : F) :
    ((planarCircle t).card : ℤ) =
      (Fintype.card F : ℤ) +
        quadraticChar F (-1) * if t = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have hcard : (planarCircle t).card =
      (Finset.univ.filter (fun x : Fin 2 → F ↦ ∑ i : Fin 2, (1 : F) * x i ^ 2 = t)).card := by
    refine Finset.card_equiv (finTwoArrowEquiv F).symm fun p ↦ ?_
    simp [planarNormSq_def, Fin.sum_univ_two]
  have hq := TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_two hF (ι := Fin 2) (m := 0)
    (by simp) (w := fun _ ↦ (1 : F)) (fun _ ↦ one_ne_zero) t
  rw [hcard, hq]
  simp

/-- Over a finite field of odd characteristic, every circle of nonzero quadratic radius `t` has
exact cardinality `|F| - quadraticChar F (-1)`. -/
theorem card_planarCircle_eq_sub_quadraticChar (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) :
    ((planarCircle t).card : ℤ) = (Fintype.card F : ℤ) - quadraticChar F (-1) := by
  rw [card_planarCircle_eq hF t]
  simp only [ht, ↓reduceIte]
  ring

/-- Over a finite field of odd characteristic, all circles of nonzero quadratic radius have the same
cardinality. -/
theorem card_planarCircle_eq_of_ne_zero (hF : ringChar F ≠ 2) {t₁ t₂ : F}
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    (planarCircle t₁).card = (planarCircle t₂).card := by
  have h1 := card_planarCircle_eq_sub_quadraticChar hF ht₁
  have h2 := card_planarCircle_eq_sub_quadraticChar hF ht₂
  omega

/-- Lower bound `|F| - 1 ≤ |planarCircle t|` for nonzero radius `t` in odd characteristic. -/
theorem sub_one_le_card_planarCircle_of_ne_zero (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) :
    Fintype.card F - 1 ≤ (planarCircle t).card := by
  have hcard := card_planarCircle_eq_sub_quadraticChar hF ht
  rcases quadraticChar_dichotomy (F := F) (neg_ne_zero.mpr one_ne_zero) with hχ | hχ <;> omega

/-- Upper bound `|planarCircle t| ≤ |F| + 1` for nonzero radius `t` in odd characteristic. -/
theorem card_planarCircle_le_card_add_one (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) :
    (planarCircle t).card ≤ Fintype.card F + 1 := by
  have hcard := card_planarCircle_eq_sub_quadraticChar hF ht
  rcases quadraticChar_dichotomy (F := F) (neg_ne_zero.mpr one_ne_zero) with hχ | hχ <;> omega

/-- Every circle of nonzero quadratic radius is nonempty over a finite field of odd
characteristic. -/
theorem card_planarCircle_pos_of_ne_zero (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) :
    0 < (planarCircle t).card := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hle := sub_one_le_card_planarCircle_of_ne_zero hF ht
  omega

/-- When `-1` is not a square in `F`, the zero-radius circle consists solely of the origin. -/
theorem planarCircle_zero_eq_singleton_of_not_isSquare_neg_one (hsq : ¬ IsSquare (-1 : F)) :
    planarCircle (0 : F) = {(0, 0)} := by
  ext ⟨a, b⟩
  simp only [mem_planarCircle_iff, planarNormSq_apply, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro hab
    by_cases hb : b = 0
    · subst hb
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        sq_eq_zero_iff] at hab
      exact ⟨hab, rfl⟩
    · exfalso
      apply hsq
      refine ⟨a / b, ?_⟩
      field_simp [hb]
      linear_combination -hab
  · rintro ⟨rfl, rfl⟩
    simp

/-- When `-1` is not a square in `F`, the zero-radius circle has cardinality `1`. -/
theorem card_planarCircle_zero_of_not_isSquare_neg_one (hsq : ¬ IsSquare (-1 : F)) :
    (planarCircle (0 : F)).card = 1 := by
  rw [planarCircle_zero_eq_singleton_of_not_isSquare_neg_one hsq, Finset.card_singleton]

/-- When `-1` is a square in a finite field of odd characteristic, the zero-radius circle is the
union of two isotropic lines through the origin and has cardinality `2 * |F| - 1`. -/
theorem card_planarCircle_zero_of_isSquare_neg_one (hF : ringChar F ≠ 2)
    (hsq : IsSquare (-1 : F)) :
    (planarCircle (0 : F)).card = 2 * Fintype.card F - 1 := by
  have hcard := card_planarCircle_eq hF 0
  have hχ : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  simp only [↓reduceIte, hχ, one_mul] at hcard
  omega

end CircleCardinality

/-! ### Two-circle intersection bounds and rhombus intersections -/

section TwoCircleIntersection

variable {F : Type*} [Field F]

/-- If two distinct circles of the same nonzero quadratic radius `t` over a field of characteristic
`≠ 2` share a point `x`, then the difference of their centers cannot be isotropic. -/
theorem planarNormSq_sub_ne_zero_of_common_circle (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    {c₁ c₂ x : F × F} (hc : c₁ ≠ c₂)
    (hx₁ : planarNormSq (x - c₁) = t) (hx₂ : planarNormSq (x - c₂) = t) :
    planarNormSq (c₂ - c₁) ≠ 0 := by
  intro hd0
  set u : F × F := x - c₁
  set d : F × F := c₂ - c₁
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hdot2 : 2 * planarDot u d = 0 := by
    rw [two_mul_planarDot_eq_of_planarNormSq_sub_eq hx₁ hx₂, hd0]
  have hdot : planarDot u d = 0 := (mul_eq_zero.mp hdot2).resolve_left h2
  have hlag := planarDot_sq_add_cross_sq u d
  rw [hdot, hx₁, hd0, zero_pow two_ne_zero, zero_add, mul_zero, sq_eq_zero_iff] at hlag
  have hd1 : t * d.1 = 0 := by
    rw [← hx₁, planarNormSq_def]
    have hdot' : u.1 * d.1 + u.2 * d.2 = 0 := hdot
    linear_combination u.1 * hdot' + u.2 * hlag
  have hd2 : t * d.2 = 0 := by
    rw [← hx₁, planarNormSq_def]
    have hdot' : u.1 * d.1 + u.2 * d.2 = 0 := hdot
    linear_combination u.2 * hdot' - u.1 * hlag
  have h1 : d.1 = 0 := (mul_eq_zero.mp hd1).resolve_left ht
  have h2' : d.2 = 0 := (mul_eq_zero.mp hd2).resolve_left ht
  have hd_eq : d = 0 := Prod.ext h1 h2'
  exact hc (sub_eq_zero.mp hd_eq).symm

/-- Over any field of characteristic `≠ 2`, any three points lying on two distinct circles of the
same nonzero quadratic radius `t` cannot all be distinct. -/
theorem eq_or_eq_or_eq_of_mem_planarCircleAt (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    {c₁ c₂ x y z : F × F} (hc : c₁ ≠ c₂)
    (hx₁ : planarNormSq (x - c₁) = t) (hx₂ : planarNormSq (x - c₂) = t)
    (hy₁ : planarNormSq (y - c₁) = t) (hy₂ : planarNormSq (y - c₂) = t)
    (hz₁ : planarNormSq (z - c₁) = t) (hz₂ : planarNormSq (z - c₂) = t) :
    x = y ∨ x = z ∨ y = z := by
  set d : F × F := c₂ - c₁
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hd : planarNormSq d ≠ 0 :=
    planarNormSq_sub_ne_zero_of_common_circle hF ht hc hx₁ hx₂
  have hdot : ∀ p : F × F, planarNormSq (p - c₁) = t → planarNormSq (p - c₂) = t →
      planarDot (p - c₁) d = (2 : F)⁻¹ * planarNormSq d := by
    intro p hp₁ hp₂
    have h := two_mul_planarDot_eq_of_planarNormSq_sub_eq hp₁ hp₂
    calc planarDot (p - c₁) d = (2 : F)⁻¹ * (2 * planarDot (p - c₁) d) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      _ = (2 : F)⁻¹ * planarNormSq d := by rw [h]
  have hcross_sq : ∀ p : F × F, planarNormSq (p - c₁) = t → planarNormSq (p - c₂) = t →
      ((p - c₁).2 * d.1 - (p - c₁).1 * d.2) ^ 2 =
        t * planarNormSq d - ((2 : F)⁻¹ * planarNormSq d) ^ 2 := by
    intro p hp₁ hp₂
    have hlag := planarDot_sq_add_cross_sq (p - c₁) d
    rw [hdot p hp₁ hp₂, hp₁] at hlag
    linear_combination hlag
  have heq_of_cross : ∀ p q : F × F,
      planarNormSq (p - c₁) = t → planarNormSq (p - c₂) = t →
      planarNormSq (q - c₁) = t → planarNormSq (q - c₂) = t →
      (p - c₁).2 * d.1 - (p - c₁).1 * d.2 = (q - c₁).2 * d.1 - (q - c₁).1 * d.2 →
      p = q := by
    intro p q hp₁ hp₂ hq₁ hq₂ hcr
    have hdot_eq : planarDot (p - c₁) d = planarDot (q - c₁) d := by
      rw [hdot p hp₁ hp₂, hdot q hq₁ hq₂]
    have hdot' : (p - c₁).1 * d.1 + (p - c₁).2 * d.2 =
        (q - c₁).1 * d.1 + (q - c₁).2 * d.2 := hdot_eq
    have h1 : planarNormSq d * ((p - c₁).1 - (q - c₁).1) = 0 := by
      rw [planarNormSq_def]
      linear_combination d.1 * hdot' - d.2 * hcr
    have h2' : planarNormSq d * ((p - c₁).2 - (q - c₁).2) = 0 := by
      rw [planarNormSq_def]
      linear_combination d.2 * hdot' + d.1 * hcr
    have hfst : (p - c₁).1 = (q - c₁).1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hd)
    have hsnd : (p - c₁).2 = (q - c₁).2 := sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hd)
    have hsub : p - c₁ = q - c₁ := Prod.ext hfst hsnd
    exact sub_left_inj.mp hsub
  have hy_sq : ((y - c₁).2 * d.1 - (y - c₁).1 * d.2) ^ 2 =
      ((x - c₁).2 * d.1 - (x - c₁).1 * d.2) ^ 2 := by
    rw [hcross_sq y hy₁ hy₂, hcross_sq x hx₁ hx₂]
  have hz_sq : ((z - c₁).2 * d.1 - (z - c₁).1 * d.2) ^ 2 =
      ((x - c₁).2 * d.1 - (x - c₁).1 * d.2) ^ 2 := by
    rw [hcross_sq z hz₁ hz₂, hcross_sq x hx₁ hx₂]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hyx | hyx <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq with hzx | hzx
  · exact Or.inl (heq_of_cross x y hx₁ hx₂ hy₁ hy₂ hyx.symm)
  · exact Or.inl (heq_of_cross x y hx₁ hx₂ hy₁ hy₂ hyx.symm)
  · exact Or.inr (Or.inl (heq_of_cross x z hx₁ hx₂ hz₁ hz₂ hzx.symm))
  · exact Or.inr (Or.inr (heq_of_cross y z hy₁ hy₂ hz₁ hz₂ (hyx.trans hzx.symm)))

/-- Over a finite field of odd characteristic, two distinct circles of the same nonzero quadratic
radius whose centers differ by an isotropic vector are disjoint. -/
theorem planarCircleAt_inter_eq_empty_of_planarNormSq_sub_eq_zero [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) {c₁ c₂ : F × F} (hc : c₁ ≠ c₂)
    (hd : planarNormSq (c₂ - c₁) = 0) :
    planarCircleAt c₁ t ∩ planarCircleAt c₂ t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Finset.mem_inter, mem_planarCircleAt_iff, mem_planarCircleAt_iff] at hx
  exact planarNormSq_sub_ne_zero_of_common_circle hF ht hc hx.1 hx.2 hd

/-- Over a finite field of odd characteristic, two distinct circles of the same nonzero quadratic
radius intersect in at most `2` points. -/
theorem card_inter_planarCircleAt_le_two [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) {c₁ c₂ : F × F} (hc : c₁ ≠ c₂) :
    (planarCircleAt c₁ t ∩ planarCircleAt c₂ t).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h
  rw [Finset.mem_inter, mem_planarCircleAt_iff, mem_planarCircleAt_iff] at hx hy hz
  rcases eq_or_eq_or_eq_of_mem_planarCircleAt hF ht hc hx.1 hx.2 hy.1 hy.2 hz.1 hz.2 with
    rfl | rfl | rfl
  · exact hxy rfl
  · exact hxz rfl
  · exact hyz rfl

/-- Rhombus intersection characterization: if `a` and `b` lie on the circle of nonzero radius `t`
with `a ≠ b` and `a + b ≠ 0`, then the circles of radius `t` centered at `v₀ + a` and `v₀ + b`
intersect in the exact two-element set `{v₀, v₀ + a + b}`. -/
theorem planarCircleAt_inter_eq_pair_of_rhombus [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) {a b : F × F}
    (ha : planarNormSq a = t) (hb : planarNormSq b = t)
    (hab : a ≠ b) (hsum : a + b ≠ 0) (v₀ : F × F) :
    planarCircleAt (v₀ + a) t ∩ planarCircleAt (v₀ + b) t = {v₀, v₀ + a + b} := by
  have hc : v₀ + a ≠ v₀ + b := fun h ↦ hab (add_left_cancel h)
  have hv₁ : planarNormSq (v₀ - (v₀ + a)) = t := by
    rw [sub_add_cancel_left, planarNormSq_neg, ha]
  have hv₂ : planarNormSq (v₀ - (v₀ + b)) = t := by
    rw [sub_add_cancel_left, planarNormSq_neg, hb]
  have hw₁ : planarNormSq (v₀ + a + b - (v₀ + a)) = t := by
    rw [add_sub_cancel_left, hb]
  have hw₂ : planarNormSq (v₀ + a + b - (v₀ + b)) = t := by
    have hsub : v₀ + a + b - (v₀ + b) = a := by abel
    rw [hsub, ha]
  have hne : v₀ ≠ v₀ + a + b := by
    intro h
    apply hsum
    have h' : v₀ + 0 = v₀ + (a + b) := by
      rw [add_zero, ← add_assoc]
      exact h
    exact (add_left_cancel h').symm
  ext x
  simp only [Finset.mem_inter, mem_planarCircleAt_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    rcases eq_or_eq_or_eq_of_mem_planarCircleAt hF ht hc hv₁ hv₂ hw₁ hw₂ hx₁ hx₂ with
      h | h | h
    · exact absurd h hne
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (rfl | rfl)
    · exact ⟨hv₁, hv₂⟩
    · exact ⟨hw₁, hw₂⟩

/-- Cardinality of the rhombus two-circle intersection is exactly `2`. -/
theorem card_inter_planarCircleAt_eq_two_of_rhombus [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) {a b : F × F}
    (ha : planarNormSq a = t) (hb : planarNormSq b = t)
    (hab : a ≠ b) (hsum : a + b ≠ 0) (v₀ : F × F) :
    (planarCircleAt (v₀ + a) t ∩ planarCircleAt (v₀ + b) t).card = 2 := by
  rw [planarCircleAt_inter_eq_pair_of_rhombus hF ht ha hb hab hsum v₀]
  refine Finset.card_pair fun h ↦ hsum ?_
  have h' : v₀ + 0 = v₀ + (a + b) := by
    rw [add_zero, ← add_assoc]
    exact h
  exact (add_left_cancel h').symm

end TwoCircleIntersection

/-! ### Concrete witnesses on `ZMod 3` and `ZMod 5` -/

section Witnesses

/-- Over `ZMod 5` (where `-1` is a square), the unit circle has `5 - 1 = 4` points. -/
theorem card_planarCircle_one_zmod_five : (planarCircle (1 : ZMod 5)).card = 4 := by
  decide

/-- Over `ZMod 5` (where `-1` is a square), the zero-radius circle has `2 * 5 - 1 = 9` points. -/
theorem card_planarCircle_zero_zmod_five : (planarCircle (0 : ZMod 5)).card = 9 := by
  decide

/-- Over `ZMod 3` (where `-1` is not a square), the unit circle has `3 - (-1) = 4` points. -/
theorem card_planarCircle_one_zmod_three : (planarCircle (1 : ZMod 3)).card = 4 := by
  decide

/-- Over `ZMod 3` (where `-1` is not a square), the zero-radius circle has `1` point. -/
theorem card_planarCircle_zero_zmod_three : (planarCircle (0 : ZMod 3)).card = 1 := by
  decide

/-- Witness of a two-point intersection of distinct unit circles over `ZMod 5`. -/
theorem card_inter_planarCircleAt_zmod_five :
    (planarCircleAt ((0 : ZMod 5), 0) 1 ∩ planarCircleAt (1, 1) 1).card = 2 := by
  decide

/-- Witness of an empty intersection of distinct unit circles separated by an isotropic vector
over `ZMod 5`. -/
theorem inter_planarCircleAt_isotropic_zmod_five :
    planarCircleAt ((0 : ZMod 5), 0) 1 ∩ planarCircleAt (1, 2) 1 = ∅ := by
  decide

/-- Sharpness witness showing the `t ≠ 0` hypothesis in `card_inter_planarCircleAt_le_two` cannot
be omitted: over `ZMod 5`, two distinct zero-radius circles separated by the isotropic vector
`(1, 2)` intersect in `5 > 2` points. -/
theorem card_inter_planarCircleAt_zero_radius_zmod_five :
    (planarCircleAt ((0 : ZMod 5), 0) 0 ∩ planarCircleAt (1, 2) 0).card = 5 := by
  decide

end Witnesses

end PlanarDistance
