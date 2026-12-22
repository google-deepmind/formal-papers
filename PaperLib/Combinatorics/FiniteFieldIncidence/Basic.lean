module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Finite Field Affine Plane Incidence Geometry, Vinh's Theorem, and Directional Energy

This module develops foundational planar incidence geometry over finite fields `F` (and arbitrary
fields where finiteness is not needed): planar dot products and non-isotropy, projective
directions and orthogonality, affine lines and perpendicular line families, Vinh's point–line
incidence theorem and rich-line bound, Cauchy–Schwarz / Kővári–Sós–Turán codegree bounds,
directional pair counts and directional energy, and prime-field witnesses on `ZMod 3` and `ZMod 5`.

## Main declarations

- `FiniteFieldIncidence.dotProd2`, `FiniteFieldIncidence.dotProd2_self_eq_zero_iff`.
- `FiniteFieldIncidence.Direction`, `FiniteFieldIncidence.card_direction`,
  `FiniteFieldIncidence.Direction.perp`, `FiniteFieldIncidence.Direction.perp_perp`,
  `FiniteFieldIncidence.Direction.perp_ne_self`, `FiniteFieldIncidence.dirOfDiff`,
  `FiniteFieldIncidence.dirOfDiff_symm`, `FiniteFieldIncidence.dirOfDiff_eq_iff`.
- `FiniteFieldIncidence.AffineLine`, `FiniteFieldIncidence.card_affineLine`,
  `FiniteFieldIncidence.AffineLine.direction`, `FiniteFieldIncidence.AffineLine.mem`,
  `FiniteFieldIncidence.lineFinset`, `FiniteFieldIncidence.card_lineFinset`,
  `FiniteFieldIncidence.lineThrough`, `FiniteFieldIncidence.eq_lineThrough_of_mem`,
  `FiniteFieldIncidence.card_inter_lineFinset_le_one`,
  `FiniteFieldIncidence.exists_unique_inter_of_direction_ne`,
  `FiniteFieldIncidence.perpLineAt`, `FiniteFieldIncidence.mem_perpLineAt_iff`,
  `FiniteFieldIncidence.direction_perpLineAt`,
  `FiniteFieldIncidence.perpLineAt_injOn_of_not_isSquare_neg_one`,
  `FiniteFieldIncidence.perpLineFamily`, `FiniteFieldIncidence.card_lines_through`,
  `FiniteFieldIncidence.card_lines_with_direction`.
- `FiniteFieldIncidence.pointLineIncidences`, `FiniteFieldIncidence.sum_card_inter_lineFinset`,
  `FiniteFieldIncidence.sum_card_inter_lineFinset_sq`,
  `FiniteFieldIncidence.sum_lineDiscrepancy_sq_le`,
  `FiniteFieldIncidence.pointLineIncidences_le_vinh`,
  `FiniteFieldIncidence.pointLineIncidences_zmod_le_vinh`,
  `FiniteFieldIncidence.card_richLines_le_vinh`,
  `FiniteFieldIncidence.pointLineIncidences_le_cs_left`,
  `FiniteFieldIncidence.pointLineIncidences_le_cs_right`.
- `FiniteFieldIncidence.dirPairCount`, `FiniteFieldIncidence.restrictedDirPairCount`,
  `FiniteFieldIncidence.restrictedDirPairCount_univ`,
  `FiniteFieldIncidence.restrictedDirPairCount_add_compl`,
  `FiniteFieldIncidence.sum_dirPairCount_eq`,
  `FiniteFieldIncidence.restrictedDirPairCount_le_mul_card`,
  `FiniteFieldIncidence.dirEnergy`, `FiniteFieldIncidence.restrictedDirEnergy`,
  `FiniteFieldIncidence.dirEnergy_le_card_pow_four`,
  `FiniteFieldIncidence.restrictedDirEnergy_le_of_card_inter_le`.

## References

* Thang Pham, Steven Senger, Dung The Tran, *The Erdos-Falconer distance problem in the tree
  setting*, arXiv:2203.10423 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteFieldIncidence

/-! ### 1. Planar dot product and projective directions -/

section DotProd

variable {F : Type*}

/-- Standard planar dot product on `F × F`. -/
def dotProd2 [Mul F] [Add F] (x y : F × F) : F :=
  x.1 * y.1 + x.2 * y.2

theorem dotProd2_def [Mul F] [Add F] (x y : F × F) :
    dotProd2 x y = x.1 * y.1 + x.2 * y.2 := rfl

@[simp]
theorem dotProd2_apply [Mul F] [Add F] (a b c d : F) :
    dotProd2 (a, b) (c, d) = a * c + b * d := rfl

theorem dotProd2_comm [CommSemiring F] (x y : F × F) : dotProd2 x y = dotProd2 y x := by
  simp only [dotProd2_def, mul_comm]

@[simp]
theorem dotProd2_zero_left [Semiring F] (y : F × F) : dotProd2 (0 : F × F) y = 0 := by
  simp [dotProd2_def]

@[simp]
theorem dotProd2_zero_right [Semiring F] (x : F × F) : dotProd2 x (0 : F × F) = 0 := by
  simp [dotProd2_def]

@[simp]
theorem dotProd2_add_left [Semiring F] (x y z : F × F) :
    dotProd2 (x + y) z = dotProd2 x z + dotProd2 y z := by
  simp only [dotProd2_def, Prod.fst_add, Prod.snd_add, add_mul]; ac_rfl

@[simp]
theorem dotProd2_add_right [Semiring F] (x y z : F × F) :
    dotProd2 x (y + z) = dotProd2 x y + dotProd2 x z := by
  simp only [dotProd2_def, Prod.fst_add, Prod.snd_add, mul_add]; ac_rfl

@[simp]
theorem dotProd2_neg_left [Ring F] (x y : F × F) : dotProd2 (-x) y = -dotProd2 x y := by
  simp only [dotProd2_def, Prod.fst_neg, Prod.snd_neg, neg_mul, neg_add]

@[simp]
theorem dotProd2_neg_right [Ring F] (x y : F × F) : dotProd2 x (-y) = -dotProd2 x y := by
  simp only [dotProd2_def, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_add]

@[simp]
theorem dotProd2_sub_left [Ring F] (x y z : F × F) :
    dotProd2 (x - y) z = dotProd2 x z - dotProd2 y z := by
  rw [sub_eq_add_neg, dotProd2_add_left, dotProd2_neg_left, ← sub_eq_add_neg]

@[simp]
theorem dotProd2_sub_right [Ring F] (x y z : F × F) :
    dotProd2 x (y - z) = dotProd2 x y - dotProd2 x z := by
  rw [sub_eq_add_neg, dotProd2_add_right, dotProd2_neg_right, ← sub_eq_add_neg]

@[simp]
theorem dotProd2_smul_left [Semiring F] (a : F) (x y : F × F) :
    dotProd2 (a • x) y = a * dotProd2 x y := by
  simp only [dotProd2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add, mul_assoc]

@[simp]
theorem dotProd2_smul_right [CommSemiring F] (a : F) (x y : F × F) :
    dotProd2 x (a • y) = a * dotProd2 x y := by
  rw [dotProd2_comm, dotProd2_smul_left, dotProd2_comm]

/-- Over a field in which `-1` is not a square, the planar dot product has no nonzero isotropic
vectors. -/
theorem dotProd2_self_eq_zero_iff [Field F] (hns : ¬ IsSquare (-1 : F)) {x : F × F} :
    dotProd2 x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx2 : x.2 = 0
    · exact Prod.ext (mul_self_eq_zero.mp (by simpa [dotProd2_def, hx2] using h)) hx2
    · exfalso
      apply hns
      refine ⟨x.1 / x.2, ?_⟩
      have h' : x.1 * x.1 = -(x.2 * x.2) := eq_neg_of_add_eq_zero_left h
      field_simp [hx2]
      linear_combination -h'
  · rintro rfl
    exact dotProd2_zero_left 0

end DotProd

section Direction

/-- Projective directions in `F × F`, consisting of the vertical direction and finite slopes. -/
inductive Direction (F : Type*)
  /-- The vertical direction (infinite slope). -/
  | vertical
  /-- The non-vertical direction of slope `m`. -/
  | slope (m : F)
  deriving DecidableEq

/-- Explicit bijection between `Direction F` and `Option F`. -/
def directionEquivOption (F : Type*) : Direction F ≃ Option F where
  toFun
    | .vertical => none
    | .slope m => some m
  invFun
    | none => .vertical
    | some m => .slope m
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

@[simp]
theorem directionEquivOption_vertical (F : Type*) :
    directionEquivOption F .vertical = none := rfl

@[simp]
theorem directionEquivOption_slope {F : Type*} (m : F) :
    directionEquivOption F (.slope m) = some m := rfl

@[simp]
theorem directionEquivOption_symm_none (F : Type*) :
    (directionEquivOption F).symm none = .vertical := rfl

@[simp]
theorem directionEquivOption_symm_some {F : Type*} (m : F) :
    (directionEquivOption F).symm (some m) = .slope m := rfl

/-- `Fintype` instance on `Direction F` transported from `Option F`. -/
instance instFintypeDirection {F : Type*} [Fintype F] : Fintype (Direction F) :=
  Fintype.ofEquiv (Option F) (directionEquivOption F).symm

/-- There are `|F| + 1` projective directions over a finite type `F`. -/
theorem card_direction (F : Type*) [Fintype F] :
    Fintype.card (Direction F) = Fintype.card F + 1 := by
  rw [Fintype.card_congr (directionEquivOption F), Fintype.card_option]

section FieldDirection

variable {F : Type*} [Field F] [DecidableEq F]

/-- Orthogonal direction map sending `vertical ↦ slope 0`, `slope 0 ↦ vertical`, and
`slope m ↦ slope (-m⁻¹)` for `m ≠ 0`. -/
def Direction.perp : Direction F → Direction F
  | .vertical => .slope 0
  | .slope m => if m = 0 then .vertical else .slope (-m⁻¹)

@[simp]
theorem Direction.perp_vertical : (Direction.vertical : Direction F).perp = .slope 0 := rfl

@[simp]
theorem Direction.perp_slope_zero : (Direction.slope (0 : F)).perp = .vertical := by
  simp [Direction.perp]

theorem Direction.perp_slope_of_ne_zero {m : F} (hm : m ≠ 0) :
    (Direction.slope m).perp = .slope (-m⁻¹) := by
  simp [Direction.perp, hm]

/-- Taking the orthogonal direction twice recovers the original direction. -/
@[simp]
theorem Direction.perp_perp (θ : Direction F) : θ.perp.perp = θ := by
  cases θ with
  | vertical => simp
  | slope m =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [perp_slope_of_ne_zero hm, perp_slope_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hm))]
      simp

/-- The orthogonal direction map is injective. -/
theorem Direction.perp_injective : Function.Injective (Direction.perp (F := F)) :=
  Function.LeftInverse.injective Direction.perp_perp

/-- Over a field where `-1` is not a square, no direction is self-orthogonal. -/
theorem Direction.perp_ne_self (hns : ¬ IsSquare (-1 : F)) (θ : Direction F) : θ.perp ≠ θ := by
  cases θ with
  | vertical => simp
  | slope m =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [perp_slope_of_ne_zero hm]
      intro h
      apply hns
      refine ⟨m, ?_⟩
      have hmul := congrArg (· * m) (Direction.slope.inj h)
      simpa [neg_mul, inv_mul_cancel₀ hm] using hmul

/-- Direction of the displacement `y - x` between two planar points. -/
def dirOfDiff (x y : F × F) : Direction F :=
  if y.1 = x.1 then .vertical else .slope ((y.2 - x.2) / (y.1 - x.1))

theorem dirOfDiff_def (x y : F × F) :
    dirOfDiff x y = if y.1 = x.1 then .vertical else .slope ((y.2 - x.2) / (y.1 - x.1)) := rfl

theorem dirOfDiff_of_fst_eq {x y : F × F} (h : y.1 = x.1) : dirOfDiff x y = .vertical := by
  simp [dirOfDiff_def, h]

theorem dirOfDiff_of_fst_ne {x y : F × F} (h : y.1 ≠ x.1) :
    dirOfDiff x y = .slope ((y.2 - x.2) / (y.1 - x.1)) := by
  simp [dirOfDiff_def, h]

/-- The direction between two points is symmetric in the endpoints. -/
theorem dirOfDiff_symm (x y : F × F) : dirOfDiff x y = dirOfDiff y x := by
  by_cases h : y.1 = x.1
  · rw [dirOfDiff_of_fst_eq h, dirOfDiff_of_fst_eq h.symm]
  · rw [dirOfDiff_of_fst_ne h, dirOfDiff_of_fst_ne (Ne.symm h)]
    congr 1
    have h1 : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr h
    have h2 : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1, h2]; ring

/-- Two nonzero displacements have the same direction if and only if they are nonzero scalar
multiples of each other. -/
theorem dirOfDiff_eq_iff {x y z w : F × F} (hxy : x ≠ y) (hzw : z ≠ w) :
    dirOfDiff x y = dirOfDiff z w ↔ ∃ a : F, a ≠ 0 ∧ y - x = a • (w - z) := by
  constructor
  · intro hdir
    by_cases h1 : y.1 = x.1
    · rw [dirOfDiff_of_fst_eq h1] at hdir
      have h2 : w.1 = z.1 := by
        by_contra hne; rw [dirOfDiff_of_fst_ne hne] at hdir; cases hdir
      have hy2 : y.2 - x.2 ≠ 0 := fun h ↦ hxy (Prod.ext h1.symm (sub_eq_zero.mp h).symm)
      have hw2 : w.2 - z.2 ≠ 0 := fun h ↦ hzw (Prod.ext h2.symm (sub_eq_zero.mp h).symm)
      refine ⟨(y.2 - x.2) / (w.2 - z.2), div_ne_zero hy2 hw2, Prod.ext ?_ ?_⟩
      · simp [h1, h2]
      · simp [div_mul_cancel₀ _ hw2]
    · rw [dirOfDiff_of_fst_ne h1] at hdir
      have h2 : w.1 ≠ z.1 := fun heq ↦ by rw [dirOfDiff_of_fst_eq heq] at hdir; cases hdir
      rw [dirOfDiff_of_fst_ne h2] at hdir
      have hslope := Direction.slope.inj hdir
      have hy1 : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr h1
      have hw1 : w.1 - z.1 ≠ 0 := sub_ne_zero.mpr h2
      refine ⟨(y.1 - x.1) / (w.1 - z.1), div_ne_zero hy1 hw1, Prod.ext ?_ ?_⟩
      · simp [div_mul_cancel₀ _ hw1]
      · change y.2 - x.2 = (y.1 - x.1) / (w.1 - z.1) * (w.2 - z.2)
        field_simp [hy1, hw1] at hslope
        field_simp [hw1]
        linear_combination hslope
  · rintro ⟨a, ha, hsmul⟩
    have hf : y.1 - x.1 = a * (w.1 - z.1) := congrArg Prod.fst hsmul
    have hs : y.2 - x.2 = a * (w.2 - z.2) := congrArg Prod.snd hsmul
    by_cases h2 : w.1 = z.1
    · have h1 : y.1 = x.1 := sub_eq_zero.mp (by rw [hf, sub_eq_zero.mpr h2, mul_zero])
      rw [dirOfDiff_of_fst_eq h1, dirOfDiff_of_fst_eq h2]
    · have hy1 : y.1 - x.1 ≠ 0 := by rw [hf]; exact mul_ne_zero ha (sub_ne_zero.mpr h2)
      rw [dirOfDiff_of_fst_ne (sub_ne_zero.mp hy1), dirOfDiff_of_fst_ne h2, hf, hs,
        mul_div_mul_left _ _ ha]

end FieldDirection

end Direction

/-! ### 2. Affine lines and perpendicular line families -/

section AffineLine

/-- Explicit parameterization of affine lines in `F × F`: vertical lines `x = x₀` and
non-vertical lines `y = m * x + b`. -/
inductive AffineLine (F : Type*)
  /-- The vertical line `{ (x, y) | x = x₀ }`. -/
  | vertical (x₀ : F)
  /-- The non-vertical line `{ (x, y) | y = m * x + b }`. -/
  | nonVertical (m b : F)
  deriving DecidableEq

/-- Explicit bijection between `AffineLine F` and `F ⊕ (F × F)`. -/
def affineLineEquivSum (F : Type*) : AffineLine F ≃ F ⊕ (F × F) where
  toFun
    | .vertical x₀ => Sum.inl x₀
    | .nonVertical m b => Sum.inr (m, b)
  invFun
    | Sum.inl x₀ => .vertical x₀
    | Sum.inr (m, b) => .nonVertical m b
  left_inv := by rintro (_ | ⟨_, _⟩) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

@[simp]
theorem affineLineEquivSum_vertical {F : Type*} (x₀ : F) :
    affineLineEquivSum F (.vertical x₀) = Sum.inl x₀ := rfl

@[simp]
theorem affineLineEquivSum_nonVertical {F : Type*} (m b : F) :
    affineLineEquivSum F (.nonVertical m b) = Sum.inr (m, b) := rfl

@[simp]
theorem affineLineEquivSum_symm_inl {F : Type*} (x₀ : F) :
    (affineLineEquivSum F).symm (Sum.inl x₀) = .vertical x₀ := rfl

@[simp]
theorem affineLineEquivSum_symm_inr {F : Type*} (mb : F × F) :
    (affineLineEquivSum F).symm (Sum.inr mb) = .nonVertical mb.1 mb.2 := rfl

/-- `Fintype` instance on `AffineLine F` transported from `F ⊕ (F × F)`. -/
instance instFintypeAffineLine {F : Type*} [Fintype F] : Fintype (AffineLine F) :=
  Fintype.ofEquiv (F ⊕ (F × F)) (affineLineEquivSum F).symm

/-- There are `|F| ^ 2 + |F|` affine lines over a finite type `F`. -/
theorem card_affineLine (F : Type*) [Fintype F] :
    Fintype.card (AffineLine F) = Fintype.card F ^ 2 + Fintype.card F := by
  rw [Fintype.card_congr (affineLineEquivSum F), Fintype.card_sum, Fintype.card_prod]; ring

/-- The projective direction of an affine line. -/
def AffineLine.direction {F : Type*} : AffineLine F → Direction F
  | .vertical _ => .vertical
  | .nonVertical m _ => .slope m

@[simp]
theorem AffineLine.direction_vertical {F : Type*} (x₀ : F) :
    (AffineLine.vertical x₀).direction = .vertical := rfl

@[simp]
theorem AffineLine.direction_nonVertical {F : Type*} (m b : F) :
    (AffineLine.nonVertical m b).direction = .slope m := rfl

/-- Point–line incidence relation in `F × F`. -/
def AffineLine.mem {F : Type*} [Mul F] [Add F] (p : F × F) : AffineLine F → Prop
  | .vertical x₀ => p.1 = x₀
  | .nonVertical m b => p.2 = m * p.1 + b

@[simp]
theorem AffineLine.mem_vertical {F : Type*} [Mul F] [Add F] (p : F × F) (x₀ : F) :
    AffineLine.mem p (.vertical x₀) ↔ p.1 = x₀ := Iff.rfl

@[simp]
theorem AffineLine.mem_nonVertical {F : Type*} [Mul F] [Add F] (p : F × F) (m b : F) :
    AffineLine.mem p (.nonVertical m b) ↔ p.2 = m * p.1 + b := Iff.rfl

/-- Decidability of point–line incidence. -/
instance AffineLine.instDecidableMem {F : Type*} [Mul F] [Add F] [DecidableEq F]
    (p : F × F) (ℓ : AffineLine F) : Decidable (AffineLine.mem p ℓ) := by
  cases ℓ with
  | vertical x₀ => exact inferInstanceAs (Decidable (p.1 = x₀))
  | nonVertical m b => exact inferInstanceAs (Decidable (p.2 = m * p.1 + b))

section LineFinset

variable {F : Type*} [Mul F] [Add F] [Fintype F] [DecidableEq F]

/-- The finite set of points in `F × F` lying on an affine line `ℓ`. -/
def lineFinset (ℓ : AffineLine F) : Finset (F × F) :=
  Finset.univ.filter (fun p ↦ AffineLine.mem p ℓ)

theorem lineFinset_def (ℓ : AffineLine F) :
    lineFinset ℓ = Finset.univ.filter (fun p ↦ AffineLine.mem p ℓ) := rfl

@[simp]
theorem mem_lineFinset_iff {p : F × F} {ℓ : AffineLine F} :
    p ∈ lineFinset ℓ ↔ AffineLine.mem p ℓ := by
  simp [lineFinset_def]

/-- Every affine line in `F × F` contains exactly `|F|` points. -/
theorem card_lineFinset (ℓ : AffineLine F) : (lineFinset ℓ).card = Fintype.card F := by
  cases ℓ with
  | vertical x₀ =>
    have hset : lineFinset (.vertical x₀) = Finset.univ.image (fun y : F ↦ (x₀, y)) := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_univ]
  | nonVertical m b =>
    have hset :
        lineFinset (.nonVertical m b) = Finset.univ.image (fun x : F ↦ (x, m * x + b)) := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]

end LineFinset

section LineThrough

variable {F : Type*} [Field F] [DecidableEq F]

/-- The affine line passing through two points `x` and `y` (unique when `x ≠ y`). -/
def lineThrough (x y : F × F) : AffineLine F :=
  if y.1 = x.1 then .vertical x.1
  else
    let m := (y.2 - x.2) / (y.1 - x.1)
    .nonVertical m (x.2 - m * x.1)

theorem lineThrough_def (x y : F × F) :
    lineThrough x y =
      if y.1 = x.1 then .vertical x.1
      else .nonVertical ((y.2 - x.2) / (y.1 - x.1))
        (x.2 - ((y.2 - x.2) / (y.1 - x.1)) * x.1) := rfl

/-- The first endpoint always lies on `lineThrough x y`. -/
theorem left_mem_lineThrough (x y : F × F) : AffineLine.mem x (lineThrough x y) := by
  unfold lineThrough; split_ifs <;> simp

/-- The second endpoint always lies on `lineThrough x y`. -/
theorem right_mem_lineThrough (x y : F × F) : AffineLine.mem y (lineThrough x y) := by
  unfold lineThrough
  split_ifs with h
  · exact h
  · have hne : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr h
    simp only [AffineLine.mem_nonVertical]; field_simp [hne]; ring

/-- Any affine line containing two distinct points `x` and `y` equals `lineThrough x y`. -/
theorem eq_lineThrough_of_mem {x y : F × F} {ℓ : AffineLine F} (hxy : x ≠ y)
    (hx : AffineLine.mem x ℓ) (hy : AffineLine.mem y ℓ) : ℓ = lineThrough x y := by
  cases ℓ with
  | vertical x₀ =>
    simp only [AffineLine.mem_vertical] at hx hy
    simp [lineThrough_def, hy.trans hx.symm, hx]
  | nonVertical m b =>
    simp only [AffineLine.mem_nonVertical] at hx hy
    have h1 : y.1 ≠ x.1 := fun heq ↦ hxy (Prod.ext heq.symm (by rw [hx, hy, heq]))
    have hne : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr h1
    have hm : (y.2 - x.2) / (y.1 - x.1) = m := by rw [hx, hy]; field_simp [hne]; ring
    have hb : x.2 - m * x.1 = b := by rw [hx]; ring
    simp [lineThrough_def, h1, hm, hb]

/-- `lineThrough` is symmetric in its two point arguments. -/
theorem lineThrough_comm (x y : F × F) : lineThrough x y = lineThrough y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · exact eq_lineThrough_of_mem (Ne.symm hxy)
      (right_mem_lineThrough x y) (left_mem_lineThrough x y)

/-- The direction of `lineThrough x y` equals `dirOfDiff x y`. -/
@[simp]
theorem direction_lineThrough (x y : F × F) : (lineThrough x y).direction = dirOfDiff x y := by
  unfold lineThrough dirOfDiff; split_ifs <;> rfl

end LineThrough

/-- Two affine lines sharing two distinct points coincide. -/
theorem eq_of_mem_of_mem_of_ne {F : Type*} [Field F] {x y : F × F} {ℓ₁ ℓ₂ : AffineLine F}
    (hxy : x ≠ y) (hx₁ : AffineLine.mem x ℓ₁) (hy₁ : AffineLine.mem y ℓ₁)
    (hx₂ : AffineLine.mem x ℓ₂) (hy₂ : AffineLine.mem y ℓ₂) : ℓ₁ = ℓ₂ := by
  classical
  exact (eq_lineThrough_of_mem hxy hx₁ hy₁).trans (eq_lineThrough_of_mem hxy hx₂ hy₂).symm

/-- Two distinct affine lines intersect in at most one point. -/
theorem card_inter_lineFinset_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ℓ₁ ℓ₂ : AffineLine F} (hne : ℓ₁ ≠ ℓ₂) :
    (lineFinset ℓ₁ ∩ lineFinset ℓ₂).card ≤ 1 := by
  refine Finset.card_le_one.2 (fun x hx y hy ↦ ?_)
  by_contra hxy
  rw [Finset.mem_inter, mem_lineFinset_iff, mem_lineFinset_iff] at hx hy
  exact hne (eq_of_mem_of_mem_of_ne hxy hx.1 hy.1 hx.2 hy.2)

/-- Two affine lines with distinct directions intersect in a unique point. -/
theorem exists_unique_inter_of_direction_ne {F : Type*} [Field F] {ℓ₁ ℓ₂ : AffineLine F}
    (hdir : ℓ₁.direction ≠ ℓ₂.direction) :
    ∃! p : F × F, AffineLine.mem p ℓ₁ ∧ AffineLine.mem p ℓ₂ := by
  cases ℓ₁ with
  | vertical x₁ =>
    cases ℓ₂ with
    | vertical x₂ => exact False.elim (hdir rfl)
    | nonVertical m₂ b₂ =>
      refine ⟨(x₁, m₂ * x₁ + b₂), ⟨rfl, rfl⟩, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
      simp only [AffineLine.mem_vertical, AffineLine.mem_nonVertical] at hx hy
      exact Prod.ext hx (hy.trans (by rw [hx]))
  | nonVertical m₁ b₁ =>
    cases ℓ₂ with
    | vertical x₂ =>
      refine ⟨(x₂, m₁ * x₂ + b₁), ⟨rfl, rfl⟩, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
      simp only [AffineLine.mem_vertical, AffineLine.mem_nonVertical] at hx hy
      exact Prod.ext hy (hx.trans (by rw [hy]))
    | nonVertical m₂ b₂ =>
      have hm : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hdir (congrArg Direction.slope heq))
      let x := (b₂ - b₁) / (m₁ - m₂)
      refine ⟨(x, m₁ * x + b₁), ⟨rfl, ?_⟩, fun ⟨px, py⟩ ⟨h1, h2⟩ ↦ ?_⟩
      · simp only [AffineLine.mem_nonVertical, x]; field_simp [hm]; ring
      · simp only [AffineLine.mem_nonVertical] at h1 h2
        have hpx : px = x := (eq_div_iff hm).mpr (by linear_combination h2 - h1)
        exact Prod.ext hpx (h1.trans (by rw [hpx]))

section ParallelPartition

variable {F : Type*}

/-- The unique affine line through `p` with prescribed direction `θ`. -/
def lineAtDir [Ring F] (p : F × F) : Direction F → AffineLine F
  | .vertical => .vertical p.1
  | .slope m => .nonVertical m (p.2 - m * p.1)

@[simp]
theorem direction_lineAtDir [Ring F] (p : F × F) (θ : Direction F) :
    (lineAtDir p θ).direction = θ := by
  cases θ <;> rfl

theorem mem_lineAtDir [Ring F] (p : F × F) (θ : Direction F) :
    AffineLine.mem p (lineAtDir p θ) := by
  cases θ with
  | vertical => rfl
  | slope m => simp [lineAtDir]

theorem eq_lineAtDir_of_mem [Ring F] {p : F × F} {ℓ : AffineLine F}
    (hp : AffineLine.mem p ℓ) : ℓ = lineAtDir p ℓ.direction := by
  cases ℓ with
  | vertical x₀ => simp only [AffineLine.mem_vertical] at hp; simp [lineAtDir, hp]
  | nonVertical m b => simp only [AffineLine.mem_nonVertical] at hp; simp [lineAtDir, hp]

/-- Exactly `|F| + 1` affine lines pass through any fixed point `p ∈ F × F`. -/
theorem card_lines_through [Ring F] [Fintype F] [DecidableEq F] (p : F × F) :
    (Finset.univ.filter (fun ℓ : AffineLine F ↦ AffineLine.mem p ℓ)).card =
      Fintype.card F + 1 := by
  have hset :
      Finset.univ.filter (fun ℓ : AffineLine F ↦ AffineLine.mem p ℓ) =
        Finset.univ.image (lineAtDir p) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hp ↦ ⟨ℓ.direction, (eq_lineAtDir_of_mem hp).symm⟩,
      fun ⟨θ, h⟩ ↦ h ▸ mem_lineAtDir p θ⟩
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    simpa [direction_lineAtDir] using congrArg AffineLine.direction h),
    Finset.card_univ, card_direction]

/-- Exactly `|F|` affine lines have a fixed projective direction `θ`. -/
theorem card_lines_with_direction [Fintype F] [DecidableEq F] (θ : Direction F) :
    (Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = θ)).card = Fintype.card F := by
  cases θ with
  | vertical =>
    have hset : Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = .vertical) =
        Finset.univ.image AffineLine.vertical := by ext ℓ; cases ℓ <;> simp
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ AffineLine.vertical.inj h),
      Finset.card_univ]
  | slope m =>
    have hset : Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = .slope m) =
        Finset.univ.image (AffineLine.nonVertical m) := by ext ℓ; cases ℓ <;> simp [eq_comm]
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (AffineLine.nonVertical.inj h).2),
      Finset.card_univ]

/-- Two distinct parallel affine lines are disjoint. -/
theorem disjoint_lineFinset_of_direction_eq [Ring F] [Fintype F] [DecidableEq F]
    {ℓ₁ ℓ₂ : AffineLine F} (hdir : ℓ₁.direction = ℓ₂.direction) (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (lineFinset ℓ₁) (lineFinset ℓ₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_lineFinset_iff] at hp₁ hp₂
  exact hne (by rw [eq_lineAtDir_of_mem hp₁, eq_lineAtDir_of_mem hp₂, hdir])

/-- Distinct lines in a fixed parallel class are pairwise disjoint. -/
theorem pairwiseDisjoint_lineFinset_direction [Ring F] [Fintype F] [DecidableEq F]
    (θ : Direction F) :
    ((Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = θ) : Finset (AffineLine F)) :
      Set (AffineLine F)).PairwiseDisjoint lineFinset := by
  intro ℓ₁ h₁ ℓ₂ h₂ hne
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  exact disjoint_lineFinset_of_direction_eq (h₁.trans h₂.symm) hne

/-- The affine lines of any fixed direction `θ` partition `F × F`. -/
theorem biUnion_lineFinset_direction [Ring F] [Fintype F] [DecidableEq F] (θ : Direction F) :
    (Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = θ)).biUnion lineFinset =
      Finset.univ := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_lineFinset_iff, iff_true]
  exact ⟨lineAtDir p θ, direction_lineAtDir p θ, mem_lineAtDir p θ⟩

/-- Summing `|A ∩ ℓ|` over all lines in a fixed parallel class recovers `|A|`. -/
theorem sum_card_inter_lineFinset_direction [Ring F] [Fintype F] [DecidableEq F]
    (A : Finset (F × F)) (θ : Direction F) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = θ),
      (A ∩ lineFinset ℓ).card = A.card := by
  have hdisj :
      ((Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = θ) : Finset (AffineLine F)) :
        Set (AffineLine F)).PairwiseDisjoint (fun ℓ ↦ A ∩ lineFinset ℓ) :=
    fun _ h₁ _ h₂ hne ↦ (pairwiseDisjoint_lineFinset_direction θ h₁ h₂ hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj]
  congr 1
  rw [← Finset.inter_biUnion, biUnion_lineFinset_direction, Finset.inter_univ]

end ParallelPartition

section PerpLine

variable {F : Type*} [Field F] [DecidableEq F]

/-- The affine line through `x₁` orthogonal to `x₁ - x₀`. -/
def perpLineAt (x₀ x₁ : F × F) : AffineLine F :=
  if x₁.2 = x₀.2 then .vertical x₁.1
  else
    .nonVertical (-(x₁.1 - x₀.1) / (x₁.2 - x₀.2))
      (x₁.2 + ((x₁.1 - x₀.1) / (x₁.2 - x₀.2)) * x₁.1)

theorem perpLineAt_def (x₀ x₁ : F × F) :
    perpLineAt x₀ x₁ =
      if x₁.2 = x₀.2 then .vertical x₁.1
      else .nonVertical (-(x₁.1 - x₀.1) / (x₁.2 - x₀.2))
        (x₁.2 + ((x₁.1 - x₀.1) / (x₁.2 - x₀.2)) * x₁.1) := rfl

/-- The base point `x₁` lies on `perpLineAt x₀ x₁`. -/
theorem self_mem_perpLineAt_mem (x₀ x₁ : F × F) : AffineLine.mem x₁ (perpLineAt x₀ x₁) := by
  unfold perpLineAt
  split_ifs
  · rfl
  · simp only [AffineLine.mem_nonVertical, neg_div]; ring

/-- The base point `x₁` belongs to `lineFinset (perpLineAt x₀ x₁)`. -/
theorem self_mem_perpLineAt [Fintype F] (x₀ x₁ : F × F) : x₁ ∈ lineFinset (perpLineAt x₀ x₁) :=
  mem_lineFinset_iff.mpr (self_mem_perpLineAt_mem x₀ x₁)

/-- For `x₀ ≠ x₁`, `x₂` lies on `perpLineAt x₀ x₁` iff `dotProd2 (x₀ - x₁) (x₂ - x₁) = 0`. -/
theorem mem_perpLineAt_mem_iff {x₀ x₁ x₂ : F × F} (h : x₀ ≠ x₁) :
    AffineLine.mem x₂ (perpLineAt x₀ x₁) ↔ dotProd2 (x₀ - x₁) (x₂ - x₁) = 0 := by
  unfold perpLineAt
  split_ifs with hy
  · have hx : x₀.1 - x₁.1 ≠ 0 := fun hsub ↦ h (Prod.ext (sub_eq_zero.mp hsub) hy.symm)
    simp only [AffineLine.mem_vertical, dotProd2_def, Prod.fst_sub, Prod.snd_sub,
      sub_eq_zero.mpr hy.symm, zero_mul, add_zero, mul_eq_zero, hx, false_or, sub_eq_zero]
  · have hyne : x₁.2 - x₀.2 ≠ 0 := sub_ne_zero.mpr hy
    simp only [AffineLine.mem_nonVertical, dotProd2_def, Prod.fst_sub, Prod.snd_sub]
    constructor
    · intro hmem
      have hmul := congrArg ((x₁.2 - x₀.2) * ·) hmem
      field_simp [hyne] at hmul
      linear_combination -hmul
    · intro hdot
      field_simp [hyne]
      linear_combination -hdot

/-- Finite-set version of `mem_perpLineAt_mem_iff`. -/
theorem mem_perpLineAt_iff [Fintype F] {x₀ x₁ x₂ : F × F} (h : x₀ ≠ x₁) :
    x₂ ∈ lineFinset (perpLineAt x₀ x₁) ↔ dotProd2 (x₀ - x₁) (x₂ - x₁) = 0 :=
  mem_lineFinset_iff.trans (mem_perpLineAt_mem_iff h)

/-- The direction of `perpLineAt x₀ x₁` is orthogonal to `dirOfDiff x₀ x₁`. -/
theorem direction_perpLineAt {x₀ x₁ : F × F} (h : x₀ ≠ x₁) :
    (perpLineAt x₀ x₁).direction = (dirOfDiff x₀ x₁).perp := by
  by_cases hx : x₁.1 = x₀.1
  · have hy : x₁.2 ≠ x₀.2 := fun heq ↦ h (Prod.ext hx.symm heq.symm)
    rw [dirOfDiff_of_fst_eq hx, Direction.perp_vertical]
    simp [perpLineAt_def, hy, hx]
  · rw [dirOfDiff_of_fst_ne hx]
    by_cases hy : x₁.2 = x₀.2
    · rw [show (x₁.2 - x₀.2) / (x₁.1 - x₀.1) = 0 by simp [hy], Direction.perp_slope_zero]
      simp [perpLineAt_def, hy]
    · rw [Direction.perp_slope_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hy) (sub_ne_zero.mpr hx))]
      simp only [perpLineAt_def, hy, ↓reduceIte, AffineLine.direction_nonVertical, inv_div, neg_div]

/-- When `-1` is not a square in `F`, `perpLineAt x₀` is injective on `{x₁ | x₁ ≠ x₀}`. -/
theorem perpLineAt_injOn_of_not_isSquare_neg_one (hns : ¬ IsSquare (-1 : F)) (x₀ : F × F) :
    Set.InjOn (perpLineAt x₀) {x₁ | x₁ ≠ x₀} := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hx₁' : x₀ ≠ x₁ := Ne.symm hx₁
  have hx₂' : x₀ ≠ x₂ := Ne.symm hx₂
  have hdot : dotProd2 (x₀ - x₂) (x₁ - x₂) = 0 :=
    (mem_perpLineAt_mem_iff hx₂').mp (heq ▸ self_mem_perpLineAt_mem x₀ x₁)
  have hdir : dirOfDiff x₀ x₁ = dirOfDiff x₀ x₂ :=
    Direction.perp_injective (by rw [← direction_perpLineAt hx₁', ← direction_perpLineAt hx₂', heq])
  rcases (dirOfDiff_eq_iff hx₁' hx₂').mp hdir with ⟨a, _, ha⟩
  have hdiff : x₁ - x₂ = (a - 1) • (x₂ - x₀) := by
    calc x₁ - x₂ = (x₁ - x₀) - (x₂ - x₀) := by abel
      _ = a • (x₂ - x₀) - (1 : F) • (x₂ - x₀) := by rw [ha, one_smul]
      _ = (a - 1) • (x₂ - x₀) := (sub_smul a 1 (x₂ - x₀)).symm
  rw [show x₀ - x₂ = -(x₂ - x₀) by abel, hdiff, dotProd2_neg_left, dotProd2_smul_right] at hdot
  have hnorm : dotProd2 (x₂ - x₀) (x₂ - x₀) ≠ 0 :=
    fun h0 ↦ hx₂ (sub_eq_zero.mp ((dotProd2_self_eq_zero_iff hns).mp h0))
  have ha_eq : a = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp hdot)).resolve_right hnorm)
  have hsub : x₁ - x₀ = x₂ - x₀ := by simpa [ha_eq] using ha
  exact sub_left_inj.mp hsub

/-- The family of perpendicular lines `perpLineAt x₀ x₁` for `x₁ ∈ A \ {x₀}`. -/
def perpLineFamily (A : Finset (F × F)) (x₀ : F × F) : Finset (AffineLine F) :=
  (A.erase x₀).image (perpLineAt x₀)

theorem perpLineFamily_def (A : Finset (F × F)) (x₀ : F × F) :
    perpLineFamily A x₀ = (A.erase x₀).image (perpLineAt x₀) := rfl

@[simp]
theorem mem_perpLineFamily_iff {A : Finset (F × F)} {x₀ : F × F} {ℓ : AffineLine F} :
    ℓ ∈ perpLineFamily A x₀ ↔ ∃ x₁ ∈ A, x₁ ≠ x₀ ∧ perpLineAt x₀ x₁ = ℓ := by
  simp [perpLineFamily_def, and_assoc, and_left_comm]

/-- When `-1` is not a square in `F`, `perpLineFamily A x₀` has cardinality `|A.erase x₀|`. -/
theorem card_perpLineFamily_of_not_isSquare_neg_one (hns : ¬ IsSquare (-1 : F))
    (A : Finset (F × F)) (x₀ : F × F) :
    (perpLineFamily A x₀).card = (A.erase x₀).card := by
  rw [perpLineFamily_def]
  exact Finset.card_image_of_injOn (fun x₁ hx₁ x₂ hx₂ heq ↦
    perpLineAt_injOn_of_not_isSquare_neg_one hns x₀
      (Finset.mem_erase.mp hx₁).1 (Finset.mem_erase.mp hx₂).1 heq)

end PerpLine

end AffineLine

/-! ### 3. Point–line incidences, Vinh's theorem, and Cauchy–Schwarz bounds -/

section Incidences

section BasicIncidences

variable {F : Type*} [Mul F] [Add F] [Fintype F] [DecidableEq F]

/-- Number of point–line incidences between a point set `A ⊆ F × F` and a line set `L`. -/
def pointLineIncidences (A : Finset (F × F)) (L : Finset (AffineLine F)) : ℕ :=
  ∑ ℓ ∈ L, (A ∩ lineFinset ℓ).card

theorem pointLineIncidences_def (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    pointLineIncidences A L = ∑ ℓ ∈ L, (A ∩ lineFinset ℓ).card := rfl

@[simp]
theorem pointLineIncidences_empty_left (L : Finset (AffineLine F)) :
    pointLineIncidences ∅ L = 0 := by
  simp [pointLineIncidences_def]

@[simp]
theorem pointLineIncidences_empty_right (A : Finset (F × F)) :
    pointLineIncidences A ∅ = 0 := by
  simp [pointLineIncidences_def]

/-- Equivalent filtered-product expression for `pointLineIncidences`. -/
theorem pointLineIncidences_eq_card_filter (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    pointLineIncidences A L = ((A ×ˢ L).filter (fun p ↦ AffineLine.mem p.1 p.2)).card := by
  rw [pointLineIncidences_def, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun ℓ _ ↦ ?_)
  rw [← Finset.card_filter]
  congr 1; ext x; simp

/-- Fiber-sum expression for `pointLineIncidences` summing over points in `A`. -/
theorem pointLineIncidences_eq_sum_points (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    pointLineIncidences A L = ∑ x ∈ A, (L.filter (fun ℓ ↦ AffineLine.mem x ℓ)).card := by
  rw [pointLineIncidences_eq_card_filter, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl (fun _ _ ↦ (Finset.card_filter ..).symm)

/-- Monotonicity of point–line incidences in both arguments. -/
theorem pointLineIncidences_mono {A₁ A₂ : Finset (F × F)} {L₁ L₂ : Finset (AffineLine F)}
    (hA : A₁ ⊆ A₂) (hL : L₁ ⊆ L₂) :
    pointLineIncidences A₁ L₁ ≤ pointLineIncidences A₂ L₂ := by
  rw [pointLineIncidences_def, pointLineIncidences_def]
  exact (Finset.sum_le_sum (fun ℓ _ ↦ Finset.card_le_card
    (Finset.inter_subset_inter_right hA))).trans (Finset.sum_le_sum_of_subset hL)

/-- Subadditivity of point–line incidences in the point set. -/
theorem pointLineIncidences_union_left_le (A₁ A₂ : Finset (F × F)) (L : Finset (AffineLine F)) :
    pointLineIncidences (A₁ ∪ A₂) L ≤
      pointLineIncidences A₁ L + pointLineIncidences A₂ L := by
  simp only [pointLineIncidences_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun ℓ _ ↦ ?_)
  rw [Finset.union_inter_distrib_right]
  exact Finset.card_union_le _ _

/-- Subadditivity of point–line incidences in the line set. -/
theorem pointLineIncidences_union_right_le (A : Finset (F × F)) (L₁ L₂ : Finset (AffineLine F)) :
    pointLineIncidences A (L₁ ∪ L₂) ≤
      pointLineIncidences A L₁ + pointLineIncidences A L₂ := by
  simp only [pointLineIncidences_def]
  have h := Finset.sum_union_inter (s₁ := L₁) (s₂ := L₂) (f := fun ℓ ↦ (A ∩ lineFinset ℓ).card)
  omega

/-- Trivial upper bound `I(A, L) ≤ |A| * |L|`. -/
theorem pointLineIncidences_le_card_mul_card (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    pointLineIncidences A L ≤ A.card * L.card := by
  rw [pointLineIncidences_eq_card_filter, ← Finset.card_product]
  exact Finset.card_filter_le _ _

end BasicIncidences

section VinhAndCS

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- First-moment identity: summing `|A ∩ ℓ|` over all affine lines equals `(|F| + 1) * |A|`. -/
theorem sum_card_inter_lineFinset (A : Finset (F × F)) :
    ∑ ℓ : AffineLine F, (A ∩ lineFinset ℓ).card = (Fintype.card F + 1) * A.card := by
  change pointLineIncidences A Finset.univ = (Fintype.card F + 1) * A.card
  rw [pointLineIncidences_eq_sum_points]
  simp [card_lines_through, mul_comm]

/-- Second-moment identity: summing `|A ∩ ℓ| ^ 2` over all affine lines equals
`|A| ^ 2 + |F| * |A|`. -/
theorem sum_card_inter_lineFinset_sq (A : Finset (F × F)) :
    ∑ ℓ : AffineLine F, (A ∩ lineFinset ℓ).card ^ 2 =
      A.card ^ 2 + Fintype.card F * A.card := by
  have h1 :
      ∑ ℓ : AffineLine F, (A ∩ lineFinset ℓ).card ^ 2 =
        ∑ p ∈ A ×ˢ A,
          (Finset.univ.filter (fun ℓ : AffineLine F ↦
            AffineLine.mem p.1 ℓ ∧ AffineLine.mem p.2 ℓ)).card := by
    calc ∑ ℓ : AffineLine F, (A ∩ lineFinset ℓ).card ^ 2
        = ∑ ℓ : AffineLine F,
            ∑ p ∈ A ×ˢ A, if AffineLine.mem p.1 ℓ ∧ AffineLine.mem p.2 ℓ then 1 else 0 := by
          refine Finset.sum_congr rfl (fun ℓ _ ↦ ?_)
          rw [sq, ← Finset.card_product, ← Finset.card_filter]
          congr 1; ext ⟨x, y⟩; simp [and_left_comm, and_assoc]
      _ = ∑ p ∈ A ×ˢ A,
            ∑ ℓ : AffineLine F, if AffineLine.mem p.1 ℓ ∧ AffineLine.mem p.2 ℓ then 1 else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ ↦ (Finset.card_filter ..).symm)
  rw [h1, ← Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun p ↦ p.1 = p.2)]
  have hdiag :
      ∑ p ∈ (A ×ˢ A).filter (fun p ↦ p.1 = p.2),
        (Finset.univ.filter (fun ℓ : AffineLine F ↦
          AffineLine.mem p.1 ℓ ∧ AffineLine.mem p.2 ℓ)).card =
        (Fintype.card F + 1) * A.card := by
    have hcard : ((A ×ˢ A).filter (fun p ↦ p.1 = p.2)).card = A.card := by
      have hset : (A ×ˢ A).filter (fun p ↦ p.1 = p.2) = A.image (fun x ↦ (x, x)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hx, _⟩, h⟩ ↦ ⟨x, hx, rfl, h⟩, fun ⟨_, ha, h1, h2⟩ ↦
          ⟨⟨h1 ▸ ha, h2 ▸ ha⟩, h1.symm.trans h2⟩⟩
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    calc _ = ∑ _p ∈ (A ×ˢ A).filter (fun p ↦ p.1 = p.2), (Fintype.card F + 1) := by
          refine Finset.sum_congr rfl (fun p hp ↦ ?_)
          simp [(Finset.mem_filter.mp hp).2, card_lines_through]
      _ = (Fintype.card F + 1) * A.card := by
          rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
  have hoff :
      ∑ p ∈ (A ×ˢ A).filter (fun p ↦ ¬ p.1 = p.2),
        (Finset.univ.filter (fun ℓ : AffineLine F ↦
          AffineLine.mem p.1 ℓ ∧ AffineLine.mem p.2 ℓ)).card =
        A.card * A.card - A.card := by
    have hcard : ((A ×ˢ A).filter (fun p ↦ ¬ p.1 = p.2)).card = A.card * A.card - A.card := by
      rw [show (A ×ˢ A).filter (fun p ↦ ¬ p.1 = p.2) = A.offDiag by
        ext ⟨x, y⟩; simp [Finset.mem_offDiag, and_assoc], Finset.offDiag_card]
    calc _ = ∑ _p ∈ (A ×ˢ A).filter (fun p ↦ ¬ p.1 = p.2), 1 := by
          refine Finset.sum_congr rfl (fun p hp ↦ ?_)
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          rw [show Finset.univ.filter (fun ℓ : AffineLine F ↦
                AffineLine.mem p.1 ℓ ∧ AffineLine.mem p.2 ℓ) = {lineThrough p.1 p.2} by
            ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ ↦ eq_lineThrough_of_mem hne h1 h2,
              fun h ↦ h ▸ ⟨left_mem_lineThrough p.1 p.2, right_mem_lineThrough p.1 p.2⟩⟩,
            Finset.card_singleton]
      _ = A.card * A.card - A.card := by rw [Finset.sum_const, hcard, smul_eq_mul, mul_one]
  rw [hdiag, hoff, sq, add_mul, one_mul]
  have hle : A.card ≤ A.card * A.card := Nat.le_mul_self A.card
  omega

/-- Exact line-discrepancy variance identity over all affine lines in `F × F`. -/
theorem sum_lineDiscrepancy_sq_eq (A : Finset (F × F)) :
    ∑ ℓ : AffineLine F,
        (((A ∩ lineFinset ℓ).card : ℝ) - (A.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 =
      (Fintype.card F : ℝ) * (A.card : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum1 : ∑ ℓ : AffineLine F, ((A ∩ lineFinset ℓ).card : ℝ) =
      ((Fintype.card F : ℝ) + 1) * (A.card : ℝ) := by
    exact_mod_cast sum_card_inter_lineFinset A
  have hsum2 : ∑ ℓ : AffineLine F, ((A ∩ lineFinset ℓ).card : ℝ) ^ 2 =
      (A.card : ℝ) ^ 2 + (Fintype.card F : ℝ) * (A.card : ℝ) := by
    exact_mod_cast sum_card_inter_lineFinset_sq A
  have hcardL : (Fintype.card (AffineLine F) : ℝ) =
      (Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) := by
    exact_mod_cast card_affineLine F
  calc _ = ∑ ℓ : AffineLine F, (((A ∩ lineFinset ℓ).card : ℝ) ^ 2 -
          2 * ((A.card : ℝ) / (Fintype.card F : ℝ)) * ((A ∩ lineFinset ℓ).card : ℝ) +
          ((A.card : ℝ) / (Fintype.card F : ℝ)) ^ 2) :=
        Finset.sum_congr rfl (fun _ _ ↦ by ring)
    _ = (∑ ℓ : AffineLine F, ((A ∩ lineFinset ℓ).card : ℝ) ^ 2) -
          2 * ((A.card : ℝ) / (Fintype.card F : ℝ)) *
            (∑ ℓ : AffineLine F, ((A ∩ lineFinset ℓ).card : ℝ)) +
          (Fintype.card (AffineLine F) : ℝ) * ((A.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by rw [hsum1, hsum2, hcardL]; field_simp [hq]; ring

/-- Upper bound on the total line-discrepancy variance over all affine lines in `F × F`. -/
theorem sum_lineDiscrepancy_sq_le (A : Finset (F × F)) :
    ∑ ℓ : AffineLine F,
        (((A ∩ lineFinset ℓ).card : ℝ) - (A.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 ≤
      (Fintype.card F : ℝ) * (A.card : ℝ) := by
  rw [sum_lineDiscrepancy_sq_eq]
  have hnonneg : (0 : ℝ) ≤ (A.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := by positivity
  linarith

/-- Two-sided discrepancy form of Vinh's point–line incidence theorem in `F × F`. -/
theorem abs_pointLineIncidences_sub_le_vinh (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    |(pointLineIncidences A L : ℝ) -
        (A.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ)| ≤
      ((Fintype.card F : ℝ) * (A.card : ℝ) * (L.card : ℝ)) ^ (1 / 2 : ℝ) := by
  have hdiff :
      (pointLineIncidences A L : ℝ) - (A.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ) =
        ∑ ℓ ∈ L, (((A ∩ lineFinset ℓ).card : ℝ) - (A.card : ℝ) / (Fintype.card F : ℝ)) := by
    rw [pointLineIncidences_def, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]; ring
  have hcs :
      (∑ ℓ ∈ L, (((A ∩ lineFinset ℓ).card : ℝ) - (A.card : ℝ) / (Fintype.card F : ℝ))) ^ 2 ≤
        (L.card : ℝ) * ∑ ℓ ∈ L,
          (((A ∩ lineFinset ℓ).card : ℝ) - (A.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq L (fun _ ↦ (1 : ℝ))
        (fun ℓ ↦ ((A ∩ lineFinset ℓ).card : ℝ) - (A.card : ℝ) / (Fintype.card F : ℝ))
  have hsq :
      ((pointLineIncidences A L : ℝ) -
          (A.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 ≤
        (Fintype.card F : ℝ) * (A.card : ℝ) * (L.card : ℝ) := by
    rw [hdiff]
    calc _ ≤ (L.card : ℝ) * ((Fintype.card F : ℝ) * (A.card : ℝ)) :=
          hcs.trans (mul_le_mul_of_nonneg_left
            ((Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)).trans
              (sum_lineDiscrepancy_sq_le A))
            (Nat.cast_nonneg _))
      _ = _ := by ring
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Vinh's point–line incidence theorem over any finite field `F`:
`I(A, L) ≤ |A| * |L| / |F| + (|F| * |A| * |L|) ^ (1 / 2)`. -/
theorem pointLineIncidences_le_vinh (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    (pointLineIncidences A L : ℝ) ≤
      (A.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ) +
        ((Fintype.card F : ℝ) * (A.card : ℝ) * (L.card : ℝ)) ^ (1 / 2 : ℝ) := by
  linarith [(abs_le.mp (abs_pointLineIncidences_sub_le_vinh A L)).2]

/-- Vinh's rich-line bound: if every line in `L` contains at least `k ≥ 2 |A| / |F|` points of `A`
with `k > 0`, then `|L| ≤ 4 |F| |A| / k ^ 2`. -/
theorem card_richLines_le_vinh (A : Finset (F × F)) (L : Finset (AffineLine F)) {k : ℝ}
    (hk : 0 < k) (havg : 2 * (A.card : ℝ) / (Fintype.card F : ℝ) ≤ k)
    (hrich : ∀ ℓ ∈ L, k ≤ ((A ∩ lineFinset ℓ).card : ℝ)) :
    (L.card : ℝ) ≤ 4 * (Fintype.card F : ℝ) * (A.card : ℝ) / k ^ 2 := by
  have hinc_low : k * (L.card : ℝ) ≤ (pointLineIncidences A L : ℝ) := by
    rw [pointLineIncidences_def, Nat.cast_sum]
    calc k * (L.card : ℝ) = ∑ _ℓ ∈ L, k := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ℓ ∈ L, ((A ∩ lineFinset ℓ).card : ℝ) := Finset.sum_le_sum hrich
  have hvinh := pointLineIncidences_le_vinh A L
  have hhalf : (A.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ) ≤ k / 2 * (L.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right havg (Nat.cast_nonneg L.card)
    have hrew : 2 * (A.card : ℝ) / (Fintype.card F : ℝ) * (L.card : ℝ) =
        2 * ((A.card : ℝ) * (L.card : ℝ) / (Fintype.card F : ℝ)) := by ring
    linarith
  have hle_sqrt :
      k / 2 * (L.card : ℝ) ≤ Real.sqrt ((Fintype.card F : ℝ) * (A.card : ℝ) * (L.card : ℝ)) := by
    rw [Real.sqrt_eq_rpow]; linarith
  have hsq :
      (k / 2 * (L.card : ℝ)) ^ 2 ≤ (Fintype.card F : ℝ) * (A.card : ℝ) * (L.card : ℝ) := by
    calc (k / 2 * (L.card : ℝ)) ^ 2
        ≤ Real.sqrt ((Fintype.card F : ℝ) * (A.card : ℝ) * (L.card : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle_sqrt 2
      _ = (Fintype.card F : ℝ) * (A.card : ℝ) * (L.card : ℝ) := Real.sq_sqrt (by positivity)
  by_cases hL : L.card = 0
  · simp only [hL, Nat.cast_zero]; positivity
  · have hL_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hcancel : k ^ 2 / 4 * (L.card : ℝ) ≤ (Fintype.card F : ℝ) * (A.card : ℝ) :=
      le_of_mul_le_mul_right (by linarith :
        (k ^ 2 / 4 * (L.card : ℝ)) * (L.card : ℝ) ≤
          ((Fintype.card F : ℝ) * (A.card : ℝ)) * (L.card : ℝ)) hL_pos
    rw [le_div_iff₀ (sq_pos_of_pos hk)]; linarith

private lemma cs_bipartite_bound {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R]
    (hcodeg : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
      (A.filter (fun a ↦ R a b₁ ∧ R a b₂)).card ≤ 1) :
    (((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card : ℝ) ≤
      (B.card : ℝ) * Real.sqrt (A.card : ℝ) + (A.card : ℝ) := by
  classical
  let d : α → ℕ := fun a ↦ (B.filter (fun b ↦ R a b)).card
  have hI_nat : ((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card = ∑ a ∈ A, d a := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl (fun _ _ ↦ (Finset.card_filter ..).symm)
  have hcs :
      (((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card : ℝ) ^ 2 ≤
        (A.card : ℝ) * ∑ a ∈ A, (d a : ℝ) ^ 2 := by
    rw [hI_nat, Nat.cast_sum]
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ)) (fun a ↦ (d a : ℝ))
  have hoff_nat : ∑ a ∈ A, (d a * d a - d a) ≤ B.card * B.card := by
    calc ∑ a ∈ A, (d a * d a - d a)
        = ∑ a ∈ A, ∑ q ∈ B.offDiag, if R a q.1 ∧ R a q.2 then 1 else 0 := by
          refine Finset.sum_congr rfl (fun a _ ↦ ?_)
          rw [← Finset.offDiag_card, ← Finset.card_filter]
          congr 1; ext ⟨b₁, b₂⟩; simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
      _ = ∑ q ∈ B.offDiag, (A.filter (fun a ↦ R a q.1 ∧ R a q.2)).card := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ ↦ (Finset.card_filter ..).symm)
      _ ≤ ∑ _q ∈ B.offDiag, 1 := Finset.sum_le_sum (fun q hq ↦ by
          rcases Finset.mem_offDiag.mp hq with ⟨h1, h2, hne⟩; exact hcodeg q.1 h1 q.2 h2 hne)
      _ = B.offDiag.card := by simp
      _ ≤ B.card * B.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
  have hsum_sq_nat :
      ∑ a ∈ A, d a ^ 2 ≤ ((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card + B.card ^ 2 := by
    calc ∑ a ∈ A, d a ^ 2
        = (∑ a ∈ A, d a) + ∑ a ∈ A, (d a * d a - d a) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun a _ ↦ by
            rw [sq, Nat.add_sub_of_le (Nat.le_mul_self (d a))])
      _ ≤ ((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card + B.card ^ 2 := by
          rw [hI_nat, sq]; exact Nat.add_le_add_left hoff_nat _
  have hsum_sq :
      ∑ a ∈ A, (d a : ℝ) ^ 2 ≤
        (((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card : ℝ) + (B.card : ℝ) ^ 2 := by
    exact_mod_cast hsum_sq_nat
  have hquad :
      (((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card : ℝ) ^ 2 ≤
        (A.card : ℝ) * (((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card : ℝ) +
          (A.card : ℝ) * (B.card : ℝ) ^ 2 := by
    calc _ ≤ (A.card : ℝ) * ((((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card : ℝ) + (B.card : ℝ) ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
      _ = _ := by ring
  set I : ℝ := (((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card : ℝ)
  by_cases hIA : I ≤ (A.card : ℝ)
  · have hnonneg : 0 ≤ (B.card : ℝ) * Real.sqrt (A.card : ℝ) := by positivity
    linarith
  · push Not at hIA
    have hsq : (I - (A.card : ℝ)) ^ 2 ≤ (A.card : ℝ) * (B.card : ℝ) ^ 2 := by nlinarith
    have hsqrt : I - (A.card : ℝ) ≤ (B.card : ℝ) * Real.sqrt (A.card : ℝ) := by
      calc I - (A.card : ℝ) = Real.sqrt ((I - (A.card : ℝ)) ^ 2) :=
            (Real.sqrt_sq (sub_nonneg.mpr (le_of_lt hIA))).symm
        _ ≤ Real.sqrt ((A.card : ℝ) * (B.card : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (B.card : ℝ) * Real.sqrt (A.card : ℝ) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), mul_comm]
    linarith

/-- Cauchy–Schwarz / Kővári–Sós–Turán point–line incidence bound (point-side):
`I(A, L) ≤ |L| * √|A| + |A|`. -/
theorem pointLineIncidences_le_cs_left (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    (pointLineIncidences A L : ℝ) ≤ (L.card : ℝ) * Real.sqrt (A.card : ℝ) + (A.card : ℝ) := by
  rw [pointLineIncidences_eq_card_filter]
  refine cs_bipartite_bound A L AffineLine.mem (fun ℓ₁ _ ℓ₂ _ hne ↦ ?_)
  refine Finset.card_le_one.2 (fun x hx y hy ↦ ?_)
  by_contra hxy
  rw [Finset.mem_filter] at hx hy
  exact hne (eq_of_mem_of_mem_of_ne hxy hx.2.1 hy.2.1 hx.2.2 hy.2.2)

/-- Cauchy–Schwarz / Kővári–Sós–Turán point–line incidence bound (line-side):
`I(A, L) ≤ |A| * √|L| + |L|`. -/
theorem pointLineIncidences_le_cs_right (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    (pointLineIncidences A L : ℝ) ≤ (A.card : ℝ) * Real.sqrt (L.card : ℝ) + (L.card : ℝ) := by
  have hswap :
      pointLineIncidences A L =
        ((L ×ˢ A).filter (fun p ↦ AffineLine.mem p.2 p.1)).card := by
    rw [pointLineIncidences_eq_card_filter, Finset.card_filter, Finset.sum_product,
      Finset.sum_comm, Finset.card_filter, Finset.sum_product]
  rw [hswap]
  refine cs_bipartite_bound L A (fun ℓ x ↦ AffineLine.mem x ℓ) (fun x _ y _ hxy ↦ ?_)
  refine Finset.card_le_one.2 (fun ℓ₁ h₁ ℓ₂ h₂ ↦ ?_)
  rw [Finset.mem_filter] at h₁ h₂
  exact eq_of_mem_of_mem_of_ne hxy h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2

end VinhAndCS

/-- Vinh's point–line incidence theorem specialized to a prime field `ZMod p`. -/
theorem pointLineIncidences_zmod_le_vinh {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p × ZMod p)) (L : Finset (AffineLine (ZMod p))) :
    (pointLineIncidences A L : ℝ) ≤
      (A.card : ℝ) * (L.card : ℝ) / (p : ℝ) +
        ((p : ℝ) * (A.card : ℝ) * (L.card : ℝ)) ^ (1 / 2 : ℝ) := by
  simpa [ZMod.card] using pointLineIncidences_le_vinh A L

end Incidences

/-! ### 4. Directional pair counts and directional energy -/

section DirectionalEnergy

/-- Number of ordered pairs `(x, y)` of distinct points in `A` whose displacement has
direction `θ`. -/
def dirPairCount {F : Type*} [Field F] [DecidableEq F]
    (A : Finset (F × F)) (θ : Direction F) : ℕ :=
  ((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2 ∧ dirOfDiff p.1 p.2 = θ).card

theorem dirPairCount_def {F : Type*} [Field F] [DecidableEq F]
    (A : Finset (F × F)) (θ : Direction F) :
    dirPairCount A θ =
      ((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2 ∧ dirOfDiff p.1 p.2 = θ).card := rfl

section FiniteDirectionalEnergy

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Number of ordered pairs `(x, y)` of distinct points in `A` lying on some line `ℓ ∈ L`
of direction `θ`. -/
def restrictedDirPairCount (A : Finset (F × F)) (L : Finset (AffineLine F))
    (θ : Direction F) : ℕ :=
  ∑ ℓ ∈ L.filter (fun ℓ ↦ ℓ.direction = θ),
    (A ∩ lineFinset ℓ).card * ((A ∩ lineFinset ℓ).card - 1)

theorem restrictedDirPairCount_def (A : Finset (F × F)) (L : Finset (AffineLine F))
    (θ : Direction F) :
    restrictedDirPairCount A L θ =
      ∑ ℓ ∈ L.filter (fun ℓ ↦ ℓ.direction = θ),
        (A ∩ lineFinset ℓ).card * ((A ∩ lineFinset ℓ).card - 1) := rfl

@[simp]
theorem restrictedDirPairCount_empty (A : Finset (F × F)) (θ : Direction F) :
    restrictedDirPairCount A ∅ θ = 0 := by
  simp [restrictedDirPairCount_def]

/-- Monotonicity of `restrictedDirPairCount` in the line family `L`. -/
theorem restrictedDirPairCount_mono (A : Finset (F × F)) {L₁ L₂ : Finset (AffineLine F)}
    (hL : L₁ ⊆ L₂) (θ : Direction F) :
    restrictedDirPairCount A L₁ θ ≤ restrictedDirPairCount A L₂ θ := by
  rw [restrictedDirPairCount_def, restrictedDirPairCount_def]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hL)

/-- Restricting to all affine lines recovers `dirPairCount A θ`. -/
theorem restrictedDirPairCount_univ (A : Finset (F × F)) (θ : Direction F) :
    restrictedDirPairCount A Finset.univ θ = dirPairCount A θ := by
  rw [restrictedDirPairCount_def, dirPairCount_def]
  let S := (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2 ∧ dirOfDiff p.1 p.2 = θ)
  have hfiber :
      S.card = ∑ ℓ ∈ Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = θ),
        (S.filter (fun p ↦ lineThrough p.1 p.2 = ℓ)).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun p hp ↦ ?_)
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp'⟩)
  rw [hfiber]
  refine Finset.sum_congr rfl (fun ℓ hℓ ↦ ?_)
  have hdir : ℓ.direction = θ := (Finset.mem_filter.mp hℓ).2
  have hset : (A ∩ lineFinset ℓ).offDiag = S.filter (fun p ↦ lineThrough p.1 p.2 = ℓ) := by
    ext ⟨x, y⟩
    simp only [S, Finset.mem_offDiag, Finset.mem_inter, mem_lineFinset_iff, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨hxA, hxℓ⟩, ⟨hyA, hyℓ⟩, hne⟩
      have hline : lineThrough x y = ℓ := (eq_lineThrough_of_mem hne hxℓ hyℓ).symm
      exact ⟨⟨⟨hxA, hyA⟩, hne, by rw [← direction_lineThrough, hline, hdir]⟩, hline⟩
    · rintro ⟨⟨⟨hxA, hyA⟩, hne, _⟩, rfl⟩
      exact ⟨⟨hxA, left_mem_lineThrough x y⟩, ⟨hyA, right_mem_lineThrough x y⟩, hne⟩
  rw [← hset, Finset.offDiag_card, Nat.mul_sub_one]

/-- Complementary line families partition the directional pair count. -/
theorem restrictedDirPairCount_add_compl (A : Finset (F × F)) (L : Finset (AffineLine F))
    (θ : Direction F) :
    restrictedDirPairCount A L θ + restrictedDirPairCount A (Finset.univ \ L) θ =
      dirPairCount A θ := by
  rw [← restrictedDirPairCount_univ A θ, restrictedDirPairCount_def, restrictedDirPairCount_def,
    restrictedDirPairCount_def,
    ← Finset.sum_union (Finset.disjoint_filter_filter Finset.disjoint_sdiff),
    ← Finset.filter_union, Finset.union_sdiff_of_subset (Finset.subset_univ L)]

/-- Summing `dirPairCount A θ` over all directions counts all ordered distinct pairs in `A`. -/
theorem sum_dirPairCount_eq (A : Finset (F × F)) :
    ∑ θ : Direction F, dirPairCount A θ = A.card * (A.card - 1) := by
  have hfiber : A.offDiag.card =
      ∑ θ : Direction F, (A.offDiag.filter (fun p ↦ dirOfDiff p.1 p.2 = θ)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [Nat.mul_sub_one, ← Finset.offDiag_card, hfiber]
  refine Finset.sum_congr rfl (fun θ _ ↦ ?_)
  rw [dirPairCount_def]
  congr 1; ext ⟨x, y⟩; simp [Finset.mem_offDiag, and_assoc]

/-- The sum of `dirPairCount A θ` over all directions is at most `|A| ^ 2`. -/
theorem sum_dirPairCount_le_sq (A : Finset (F × F)) :
    ∑ θ : Direction F, dirPairCount A θ ≤ A.card ^ 2 := by
  rw [sum_dirPairCount_eq, sq]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- Low-richness bound for `restrictedDirPairCount`: if every line `ℓ ∈ L` of direction `θ`
meets `A` in at most `τ` points, then `restrictedDirPairCount A L θ ≤ τ * |A|`. -/
theorem restrictedDirPairCount_le_mul_card (A : Finset (F × F)) (L : Finset (AffineLine F))
    (θ : Direction F) {τ : ℕ}
    (hτ : ∀ ℓ ∈ L, ℓ.direction = θ → (A ∩ lineFinset ℓ).card ≤ τ) :
    restrictedDirPairCount A L θ ≤ τ * A.card := by
  rw [restrictedDirPairCount_def]
  calc _ ≤ ∑ ℓ ∈ L.filter (fun ℓ ↦ ℓ.direction = θ), τ * (A ∩ lineFinset ℓ).card :=
        Finset.sum_le_sum (fun ℓ hℓ ↦ by
          have hℓ' := Finset.mem_filter.mp hℓ
          rw [mul_comm]
          exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (hτ ℓ hℓ'.1 hℓ'.2)))
    _ = τ * ∑ ℓ ∈ L.filter (fun ℓ ↦ ℓ.direction = θ), (A ∩ lineFinset ℓ).card :=
        (Finset.mul_sum ..).symm
    _ ≤ τ * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = θ),
          (A ∩ lineFinset ℓ).card :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset
          (Finset.filter_subset_filter _ (Finset.subset_univ L)))
    _ = τ * A.card := by rw [sum_card_inter_lineFinset_direction]

/-- Real-valued low-richness bound for `restrictedDirPairCount`. -/
theorem restrictedDirPairCount_le_mul_card_real (A : Finset (F × F)) (L : Finset (AffineLine F))
    (θ : Direction F) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ ℓ ∈ L, ℓ.direction = θ → ((A ∩ lineFinset ℓ).card : ℝ) ≤ τ) :
    (restrictedDirPairCount A L θ : ℝ) ≤ τ * (A.card : ℝ) := by
  rw [restrictedDirPairCount_def, Nat.cast_sum]
  calc _ ≤ ∑ ℓ ∈ L.filter (fun ℓ ↦ ℓ.direction = θ), τ * ((A ∩ lineFinset ℓ).card : ℝ) :=
        Finset.sum_le_sum (fun ℓ hℓ ↦ by
          have hℓ' := Finset.mem_filter.mp hℓ
          rw [Nat.cast_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hτ ℓ hℓ'.1 hℓ'.2)) (Nat.cast_nonneg _))
    _ = τ * ∑ ℓ ∈ L.filter (fun ℓ ↦ ℓ.direction = θ), ((A ∩ lineFinset ℓ).card : ℝ) :=
        (Finset.mul_sum ..).symm
    _ ≤ τ * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : AffineLine F ↦ ℓ.direction = θ),
          ((A ∩ lineFinset ℓ).card : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.subset_univ L)) (fun _ _ _ ↦ Nat.cast_nonneg _))
          hτ0
    _ = τ * (A.card : ℝ) := by rw [← Nat.cast_sum, sum_card_inter_lineFinset_direction]

/-- Directional energy of a point set `A ⊆ F × F`: sum of squares of `dirPairCount A θ`. -/
def dirEnergy (A : Finset (F × F)) : ℕ :=
  ∑ θ : Direction F, dirPairCount A θ ^ 2

theorem dirEnergy_def (A : Finset (F × F)) :
    dirEnergy A = ∑ θ : Direction F, dirPairCount A θ ^ 2 := rfl

/-- Directional energy of `A` restricted to pairs lying on lines of `L`. -/
def restrictedDirEnergy (A : Finset (F × F)) (L : Finset (AffineLine F)) : ℕ :=
  ∑ θ : Direction F, restrictedDirPairCount A L θ ^ 2

theorem restrictedDirEnergy_def (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    restrictedDirEnergy A L = ∑ θ : Direction F, restrictedDirPairCount A L θ ^ 2 := rfl

@[simp]
theorem restrictedDirEnergy_empty (A : Finset (F × F)) : restrictedDirEnergy A ∅ = 0 := by
  simp [restrictedDirEnergy_def]

/-- Restricting directional energy to all affine lines recovers `dirEnergy A`. -/
theorem restrictedDirEnergy_univ (A : Finset (F × F)) :
    restrictedDirEnergy A Finset.univ = dirEnergy A := by
  simp [restrictedDirEnergy_def, dirEnergy_def, restrictedDirPairCount_univ]

/-- Monotonicity of `restrictedDirEnergy` in the line family `L`. -/
theorem restrictedDirEnergy_mono (A : Finset (F × F)) {L₁ L₂ : Finset (AffineLine F)}
    (hL : L₁ ⊆ L₂) : restrictedDirEnergy A L₁ ≤ restrictedDirEnergy A L₂ := by
  rw [restrictedDirEnergy_def, restrictedDirEnergy_def]
  exact Finset.sum_le_sum (fun θ _ ↦ Nat.pow_le_pow_left (restrictedDirPairCount_mono A hL θ) 2)

/-- Trivial fourth-power bound `dirEnergy A ≤ |A| ^ 4`. -/
theorem dirEnergy_le_card_pow_four (A : Finset (F × F)) : dirEnergy A ≤ A.card ^ 4 := by
  rw [dirEnergy_def]
  calc _ ≤ (∑ θ : Direction F, dirPairCount A θ) ^ 2 := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_le_sum (fun θ hθ ↦ by
          rw [sq]
          exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := dirPairCount A)
            (fun _ _ ↦ Nat.zero_le _) hθ))
    _ ≤ (A.card ^ 2) ^ 2 := Nat.pow_le_pow_left (sum_dirPairCount_le_sq A) 2
    _ = A.card ^ 4 := by ring

/-- Low-richness directional energy bound: if every line `ℓ ∈ L` meets `A` in at most `τ` points
(`0 ≤ τ`), then `restrictedDirEnergy A L ≤ τ * |A| ^ 3`. -/
theorem restrictedDirEnergy_le_of_card_inter_le (A : Finset (F × F)) (L : Finset (AffineLine F))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ ℓ ∈ L, ((A ∩ lineFinset ℓ).card : ℝ) ≤ τ) :
    (restrictedDirEnergy A L : ℝ) ≤ τ * (A.card : ℝ) ^ 3 := by
  rw [restrictedDirEnergy_def, Nat.cast_sum]
  calc _ ≤ ∑ θ : Direction F, (τ * (A.card : ℝ)) * (dirPairCount A θ : ℝ) := by
        refine Finset.sum_le_sum (fun θ _ ↦ ?_)
        have h1 := restrictedDirPairCount_le_mul_card_real A L θ hτ0 (fun ℓ hℓ _ ↦ hτ ℓ hℓ)
        have h2 : (restrictedDirPairCount A L θ : ℝ) ≤ (dirPairCount A θ : ℝ) := by
          exact_mod_cast (restrictedDirPairCount_mono A (Finset.subset_univ L) θ).trans_eq
            (restrictedDirPairCount_univ A θ)
        rw [Nat.cast_pow, sq]
        exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    _ = (τ * (A.card : ℝ)) * ∑ θ : Direction F, (dirPairCount A θ : ℝ) :=
        (Finset.mul_sum ..).symm
    _ ≤ (τ * (A.card : ℝ)) * (A.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast sum_dirPairCount_le_sq A) (by positivity)
    _ = τ * (A.card : ℝ) ^ 3 := by ring

end FiniteDirectionalEnergy

end DirectionalEnergy

/-! ### 5. Nontrivial prime-field witnesses on `ZMod 3` and `ZMod 5` -/

section Witnesses

/-- Primality fact instance for `5`, equipping `ZMod 5` with its canonical `Field` structure. -/
instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- In `ZMod 3`, `-1` is not a square. -/
theorem not_isSquare_neg_one_zmod3 : ¬ IsSquare (-1 : ZMod 3) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide

/-- In `ZMod 5`, `-1 = 2 * 2` is a square. -/
theorem isSquare_neg_one_zmod5 : IsSquare (-1 : ZMod 5) :=
  ⟨2, by decide⟩

/-- Witness on `ZMod 3`: every nonzero vector has nonzero self-dot-product and no direction is
self-orthogonal. -/
theorem witness_zmod3_nonisotropic :
    (∀ x : ZMod 3 × ZMod 3, dotProd2 x x = 0 ↔ x = 0) ∧
      (∀ θ : Direction (ZMod 3), θ.perp ≠ θ) :=
  ⟨fun _ ↦ dotProd2_self_eq_zero_iff not_isSquare_neg_one_zmod3,
    Direction.perp_ne_self not_isSquare_neg_one_zmod3⟩

/-- Witness on `ZMod 5`: `(1, 2)` is a nonzero isotropic vector and `.slope 2` is a
self-orthogonal direction. -/
theorem witness_zmod5_isotropic :
    ((1 : ZMod 5), (2 : ZMod 5)) ≠ 0 ∧
      dotProd2 ((1 : ZMod 5), (2 : ZMod 5)) ((1 : ZMod 5), (2 : ZMod 5)) = 0 ∧
      (Direction.slope (2 : ZMod 5)).perp = .slope 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [Direction.perp_slope_of_ne_zero (by decide)]
  congr 1
  have hinv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  rw [hinv]; decide

/-- Witness on `ZMod 3`: distinct nonzero points produce distinct perpendicular lines through the
origin. -/
theorem witness_zmod3_perpLineFamily :
    (perpLineFamily ({((0 : ZMod 3), 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 3 × ZMod 3))
      (0, 0)).card = 3 := by
  rw [card_perpLineFamily_of_not_isSquare_neg_one not_isSquare_neg_one_zmod3]
  decide

/-- Counterexample witness on `ZMod 5`: without `¬ IsSquare (-1 : F)`, distinct nonzero points
can produce the same perpendicular line. -/
theorem witness_zmod5_perpLineAt_not_injOn :
    ((1 : ZMod 5), (2 : ZMod 5)) ≠ (0, 0) ∧
      ((2 : ZMod 5), (4 : ZMod 5)) ≠ (0, 0) ∧
      ((1 : ZMod 5), (2 : ZMod 5)) ≠ ((2 : ZMod 5), (4 : ZMod 5)) ∧
      perpLineAt ((0 : ZMod 5), 0) (1, 2) = perpLineAt ((0 : ZMod 5), 0) (2, 4) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h12 : (1 : ZMod 5) / 2 = 3 := (div_eq_iff (by decide)).mpr (by decide)
  have h24 : (2 : ZMod 5) / 4 = 3 := (div_eq_iff (by decide)).mpr (by decide)
  have hn12 : -(1 : ZMod 5) / 2 = 2 := (div_eq_iff (by decide)).mpr (by decide)
  have hn24 : -(2 : ZMod 5) / 4 = 2 := (div_eq_iff (by decide)).mpr (by decide)
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h4 : (4 : ZMod 5) ≠ 0 := by decide
  simp only [perpLineAt_def, sub_zero, h2, h4, ↓reduceIte, h12, h24, hn12, hn24]
  decide

/-- Witness on `ZMod 3`: explicit configurations with positive and zero point–line incidences. -/
theorem witness_zmod3_pointLineIncidences :
    pointLineIncidences ({((0 : ZMod 3), 0), (1, 0)} : Finset (ZMod 3 × ZMod 3))
        {AffineLine.nonVertical 0 0} = 2 ∧
      pointLineIncidences ({((0 : ZMod 3), 1), (1, 1)} : Finset (ZMod 3 × ZMod 3))
        {AffineLine.nonVertical 0 0} = 0 := by
  constructor <;> decide

/-- Witness on `ZMod 5`: explicit configuration with positive point–line incidences and positive
directional energy. -/
theorem witness_zmod5_incidences_and_energy :
    pointLineIncidences ({((0 : ZMod 5), 0), (1, 2), (2, 4)} : Finset (ZMod 5 × ZMod 5))
        {AffineLine.nonVertical 2 0} = 3 ∧
      0 < dirEnergy ({((0 : ZMod 5), 0), (1, 2), (2, 4)} : Finset (ZMod 5 × ZMod 5)) := by
  constructor
  · decide
  · let A : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 2), (2, 4)}
    have hmem : (((0 : ZMod 5), (0 : ZMod 5)), ((1 : ZMod 5), (2 : ZMod 5))) ∈
        (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2 ∧ dirOfDiff p.1 p.2 = Direction.slope 2) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp [A], by simp [A]⟩,
        by decide, ?_⟩
      rw [dirOfDiff_of_fst_ne (by decide)]
      simp
    have hpos : 0 < dirPairCount A (Direction.slope 2) ^ 2 :=
      pow_pos (Finset.card_pos.mpr ⟨_, hmem⟩) 2
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (f := fun θ : Direction (ZMod 5) ↦ dirPairCount A θ ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Direction.slope 2)))

end Witnesses

end FiniteFieldIncidence
