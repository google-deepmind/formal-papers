module

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic
public import PaperLib.Combinatorics.PlanarDistance.Circle

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-!
# Planar Finite-Field Isosceles Triples, Perpendicular Bisectors, and Isotropic Blowup

This module develops planar squared Euclidean distances, zero-distance circle bounds, perpendicular
bisectors, Vinh's incidence bound for nonzero-distance isosceles triples, and an unconditional
isotropic-line blowup counterexample for unrestricted isosceles triples over prime fields under
standard Lean axioms:

1. **Planar squared distance and isosceles triple sets (`F × F`)**:
   `planarDistSq x y := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2` agrees with `dotProd2 (x - y) (x - y)`
   and `PlanarDistance.planarNormSq (x - y)`. For a finite point set `Z ⊆ F × F`,
   `isoscelesTriples Z` counts ordered triples `(a, b, c) ∈ Z ×ˢ Z ×ˢ Z` with
   `planarDistSq a b = planarDistSq a c`, while `nonzeroIsoscelesTriples Z` additionally requires
   `planarDistSq a b ≠ 0`. When `-1` is not a square in a field `F`, zero-distance pairs collapse
   to the diagonal `a = b = c`, so
   `(isoscelesTriples Z).card = (nonzeroIsoscelesTriples Z).card + Z.card`.
2. **Zero-distance circle cardinality bound (arbitrary finite fields, including characteristic 2)**:
   for every `x : F × F` over any finite field `F`, the canonical zero-radius planar circle
   `PlanarDistance.planarCircleAt x 0` has cardinality at most `2 * Fintype.card F`
   (`card_planarCircleAt_zero_le`, `card_filter_planarDistSq_eq_zero_le`).
3. **Vinh perpendicular-bisector bound for nonzero isosceles triples (`ringChar F ≠ 2`)**:
   for `b ≠ c` in a field `F` with `ringChar F ≠ 2`, `perpBisector b c : AffineLine F` satisfies
   `AffineLine.mem a (perpBisector b c) ↔ planarDistSq a b = planarDistSq a c` and is injective in
   `c` when `planarDistSq b c ≠ 0`. Combining reflection uniqueness with Cauchy–Schwarz and the
   line-discrepancy variance bound `sum_lineDiscrepancy_sq_le` yields
   `((nonzeroIsoscelesTriples Z).card : ℝ) ≤ |Z| ^ 2 + |Z| ^ 3 / |F| + |F| ^ (1 / 2) * |Z| ^ 2`
   (`card_nonzeroIsoscelesTriples_le_vinh`).
4. **Isotropic-line sharpness counterexample (`p ≡ 1 (mod 4)`)**:
   infinitely many primes `p` satisfy `IsSquare (-1 : ZMod p)`
   (`exists_prime_gt_and_isSquare_neg_one`). Over any finite commutative ring with `i * i = -1`,
   a union `isotropicLineUnion i B` of `|B|` parallel isotropic lines has size `|B| * |F|` and at
   least `|B| * |F| ^ 3` ordered isosceles triples (`card_isoscelesTriples_isotropicLineUnion_ge`),
   refuting any universal constant bound of the form
   `C * (|Z| ^ 3 / p + p ^ (2 / 3) * |Z| ^ (5 / 3) + p ^ (1 / 4) * |Z| ^ 2)` on unrestricted
   `isoscelesTriples Z` (`not_exists_const_isoscelesTriples_bound`).

## Main declarations

- `FiniteFieldIncidence.planarDistSq`, `FiniteFieldIncidence.planarDistSq_eq_dotProd2_sub`,
  `FiniteFieldIncidence.planarDistSq_eq_planarNormSq_sub`,
  `FiniteFieldIncidence.planarDistSq_eq_zero_iff_of_not_isSquare_neg_one`.
- `FiniteFieldIncidence.isoscelesTriples`, `FiniteFieldIncidence.nonzeroIsoscelesTriples`,
  `FiniteFieldIncidence.isoscelesTriples_eq_insert_diag_of_not_isSquare_neg_one`,
  `FiniteFieldIncidence.card_isoscelesTriples_of_not_isSquare_neg_one`.
- `FiniteFieldIncidence.card_planarCircleAt_zero_le`,
  `FiniteFieldIncidence.card_filter_planarDistSq_eq_zero_le`.
- `FiniteFieldIncidence.perpBisector`, `FiniteFieldIncidence.mem_perpBisector_iff`,
  `FiniteFieldIncidence.perpBisector_inj_right`,
  `FiniteFieldIncidence.card_nonzeroIsoscelesTriples_le_vinh`.
- `FiniteFieldIncidence.exists_prime_gt_and_isSquare_neg_one`,
  `FiniteFieldIncidence.isotropicLineUnion`,
  `FiniteFieldIncidence.card_isoscelesTriples_isotropicLineUnion_ge`,
  `FiniteFieldIncidence.not_exists_const_isoscelesTriples_bound`.
- `FiniteFieldIncidence.witness_zmod3_nonzeroIsoscelesTriples`,
  `FiniteFieldIncidence.witness_zmod5_isotropicLineUnion`.

## References

* Clément Francois, Hossein Nassajian Mojarrad, Duc Hiep Pham, Chun-Yen Shen, *On the
  two-parameter Erdős-Falconer distance problem over finite fields*, arXiv:2101.10959 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace FiniteFieldIncidence

/-! ### 1. Planar squared distance and isosceles triple sets -/

section PlanarDist

/-- Planar squared Euclidean distance `(x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2` on `F × F`. -/
def planarDistSq {F : Type*} [Ring F] (x y : F × F) : F :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

theorem planarDistSq_def {F : Type*} [Ring F] (x y : F × F) :
    planarDistSq x y = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by rfl

@[simp, grind =]
theorem planarDistSq_apply {F : Type*} [Ring F] (x₁ x₂ y₁ y₂ : F) :
    planarDistSq (x₁, x₂) (y₁, y₂) = (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by rfl

@[simp, grind =]
theorem planarDistSq_self {F : Type*} [Ring F] (x : F × F) :
    planarDistSq x x = 0 := by
  simp [planarDistSq_def]

/-- Symmetry of planar squared distance over any ring. -/
theorem planarDistSq_comm {F : Type*} [Ring F] (x y : F × F) :
    planarDistSq x y = planarDistSq y x := by
  simp only [planarDistSq_def, ← neg_sub y.1 x.1, ← neg_sub y.2 x.2, neg_sq]

/-- Planar squared distance equals the self-dot-product of the displacement `x - y`. -/
theorem planarDistSq_eq_dotProd2_sub {F : Type*} [Ring F] (x y : F × F) :
    planarDistSq x y = dotProd2 (x - y) (x - y) := by
  simp only [planarDistSq_def, dotProd2_def, Prod.fst_sub, Prod.snd_sub, sq]

/-- Planar squared distance agrees with `PlanarDistance.planarNormSq (x - y)`. -/
theorem planarDistSq_eq_planarNormSq_sub {F : Type*} [CommRing F] (x y : F × F) :
    planarDistSq x y = PlanarDistance.planarNormSq (x - y) := by
  simp only [planarDistSq_def, PlanarDistance.planarNormSq_def, Prod.fst_sub, Prod.snd_sub]

/-- Over a field where `-1` is not a square, `planarDistSq x y = 0` holds iff `x = y`. -/
theorem planarDistSq_eq_zero_iff_of_not_isSquare_neg_one {F : Type*} [Field F]
    (hns : ¬ IsSquare (-1 : F)) {x y : F × F} :
    planarDistSq x y = 0 ↔ x = y := by
  rw [planarDistSq_eq_dotProd2_sub, dotProd2_self_eq_zero_iff hns, sub_eq_zero]

/-- Ordered triples `(a, b, c) ∈ Z ×ˢ Z ×ˢ Z` satisfying `planarDistSq a b = planarDistSq a c`. -/
noncomputable def isoscelesTriples {F : Type*} [Ring F]
    (Z : Finset (F × F)) : Finset ((F × F) × (F × F) × (F × F)) :=
  let _ := Classical.decEq F
  (Z ×ˢ Z ×ˢ Z).filter fun t ↦ planarDistSq t.1 t.2.1 = planarDistSq t.1 t.2.2

theorem isoscelesTriples_def {F : Type*} [Ring F] (Z : Finset (F × F)) :
    isoscelesTriples Z =
      let _ := Classical.decEq F
      (Z ×ˢ Z ×ˢ Z).filter fun t ↦ planarDistSq t.1 t.2.1 = planarDistSq t.1 t.2.2 := by rfl

@[simp, grind =]
theorem mem_isoscelesTriples_iff {F : Type*} [Ring F] {Z : Finset (F × F)}
    {t : (F × F) × (F × F) × (F × F)} :
    t ∈ isoscelesTriples Z ↔
      t.1 ∈ Z ∧ t.2.1 ∈ Z ∧ t.2.2 ∈ Z ∧ planarDistSq t.1 t.2.1 = planarDistSq t.1 t.2.2 := by
  simp only [isoscelesTriples_def, Finset.mem_filter, Finset.mem_product, and_assoc]

@[simp]
theorem isoscelesTriples_empty {F : Type*} [Ring F] :
    isoscelesTriples (∅ : Finset (F × F)) = ∅ := by
  ext t
  simp

/-- Monotonicity of `isoscelesTriples` with respect to point-set inclusion. -/
theorem isoscelesTriples_mono {F : Type*} [Ring F] {Z₁ Z₂ : Finset (F × F)} (h : Z₁ ⊆ Z₂) :
    isoscelesTriples Z₁ ⊆ isoscelesTriples Z₂ := by
  intro t ht
  rw [mem_isoscelesTriples_iff] at ht ⊢
  exact ⟨h ht.1, h ht.2.1, h ht.2.2.1, ht.2.2.2⟩

/-- Ordered triples `(a, b, c) ∈ Z ×ˢ Z ×ˢ Z` with `planarDistSq a b = planarDistSq a c ≠ 0`. -/
noncomputable def nonzeroIsoscelesTriples {F : Type*} [Ring F]
    (Z : Finset (F × F)) : Finset ((F × F) × (F × F) × (F × F)) :=
  let _ := Classical.decEq F
  (Z ×ˢ Z ×ˢ Z).filter fun t ↦
    planarDistSq t.1 t.2.1 = planarDistSq t.1 t.2.2 ∧ planarDistSq t.1 t.2.1 ≠ 0

theorem nonzeroIsoscelesTriples_def {F : Type*} [Ring F] (Z : Finset (F × F)) :
    nonzeroIsoscelesTriples Z =
      let _ := Classical.decEq F
      (Z ×ˢ Z ×ˢ Z).filter fun t ↦
        planarDistSq t.1 t.2.1 = planarDistSq t.1 t.2.2 ∧ planarDistSq t.1 t.2.1 ≠ 0 := by rfl

@[simp, grind =]
theorem mem_nonzeroIsoscelesTriples_iff {F : Type*} [Ring F] {Z : Finset (F × F)}
    {t : (F × F) × (F × F) × (F × F)} :
    t ∈ nonzeroIsoscelesTriples Z ↔
      t.1 ∈ Z ∧ t.2.1 ∈ Z ∧ t.2.2 ∈ Z ∧
        planarDistSq t.1 t.2.1 = planarDistSq t.1 t.2.2 ∧ planarDistSq t.1 t.2.1 ≠ 0 := by
  simp only [nonzeroIsoscelesTriples_def, Finset.mem_filter, Finset.mem_product, and_assoc]

@[simp]
theorem nonzeroIsoscelesTriples_empty {F : Type*} [Ring F] :
    nonzeroIsoscelesTriples (∅ : Finset (F × F)) = ∅ := by
  ext t
  simp

/-- Every nonzero-distance isosceles triple is an isosceles triple. -/
theorem nonzeroIsoscelesTriples_subset_isoscelesTriples {F : Type*} [Ring F]
    (Z : Finset (F × F)) :
    nonzeroIsoscelesTriples Z ⊆ isoscelesTriples Z := by
  intro t ht
  rw [mem_nonzeroIsoscelesTriples_iff] at ht
  exact mem_isoscelesTriples_iff.mpr ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩

/-- Monotonicity of `nonzeroIsoscelesTriples` with respect to point-set inclusion. -/
theorem nonzeroIsoscelesTriples_mono {F : Type*} [Ring F] {Z₁ Z₂ : Finset (F × F)}
    (h : Z₁ ⊆ Z₂) :
    nonzeroIsoscelesTriples Z₁ ⊆ nonzeroIsoscelesTriples Z₂ := by
  intro t ht
  rw [mem_nonzeroIsoscelesTriples_iff] at ht ⊢
  exact ⟨h ht.1, h ht.2.1, h ht.2.2.1, ht.2.2.2⟩

/-- Over a field where `-1` is not a square, `isoscelesTriples Z` decomposes into
`nonzeroIsoscelesTriples Z` together with the diagonal triples `(a, a, a)` for `a ∈ Z`. -/
theorem isoscelesTriples_eq_insert_diag_of_not_isSquare_neg_one {F : Type*} [Field F]
    (hns : ¬ IsSquare (-1 : F)) (Z : Finset (F × F)) :
    isoscelesTriples Z =
      let _ := Classical.decEq F
      nonzeroIsoscelesTriples Z ∪ Z.image (fun a ↦ (a, a, a)) := by
  classical
  ext ⟨a, b, c⟩
  simp only [Finset.mem_union, mem_isoscelesTriples_iff, mem_nonzeroIsoscelesTriples_iff,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, hc, heq⟩
    by_cases h0 : planarDistSq a b = 0
    · have hab : a = b := (planarDistSq_eq_zero_iff_of_not_isSquare_neg_one hns).mp h0
      have hac : a = c :=
        (planarDistSq_eq_zero_iff_of_not_isSquare_neg_one hns).mp (heq.symm.trans h0)
      exact Or.inr ⟨a, ha, rfl, hab, hac⟩
    · exact Or.inl ⟨ha, hb, hc, heq, h0⟩
  · rintro (⟨ha, hb, hc, heq, _⟩ | ⟨x, hx, rfl, rfl, rfl⟩)
    · exact ⟨ha, hb, hc, heq⟩
    · exact ⟨hx, hx, hx, rfl⟩

/-- Over a field where `-1` is not a square, `(isoscelesTriples Z).card` equals
`(nonzeroIsoscelesTriples Z).card + Z.card`. -/
theorem card_isoscelesTriples_of_not_isSquare_neg_one {F : Type*} [Field F]
    (hns : ¬ IsSquare (-1 : F)) (Z : Finset (F × F)) :
    (isoscelesTriples Z).card = (nonzeroIsoscelesTriples Z).card + Z.card := by
  rw [isoscelesTriples_eq_insert_diag_of_not_isSquare_neg_one hns]
  let _ := Classical.decEq F
  have hdisj : Disjoint (nonzeroIsoscelesTriples Z) (Z.image (fun a ↦ (a, a, a))) := by
    rw [Finset.disjoint_left]
    intro t ht hdiag
    rcases Finset.mem_image.mp hdiag with ⟨a, _, rfl⟩
    exact (mem_nonzeroIsoscelesTriples_iff.mp ht).2.2.2.2 (planarDistSq_self a)
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]

end PlanarDist

/-! ### 2. Zero-distance sphere cardinality bound over arbitrary finite fields -/

section ZeroDistSphere

private lemma card_fiber_planarDistSq_eq_zero_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (x : F × F) (y₁ : F) :
    (Finset.univ.filter fun y₂ : F ↦ planarDistSq x (y₁, y₂) = 0).card ≤ 2 := by
  set S := Finset.univ.filter fun y₂ : F ↦ planarDistSq x (y₁, y₂) = 0
  by_cases hne : S.Nonempty
  · rcases hne with ⟨a, ha⟩
    have ha0 : (x.1 - y₁) ^ 2 + (x.2 - a) ^ 2 = 0 := (Finset.mem_filter.mp ha).2
    have hsub : S ⊆ {a, 2 * x.2 - a} := by
      intro b hb
      have hb0 : (x.1 - y₁) ^ 2 + (x.2 - b) ^ 2 = 0 := (Finset.mem_filter.mp hb).2
      have hprod : (b - a) * (b - (2 * x.2 - a)) = 0 := by
        linear_combination hb0 - ha0
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 2

/-- Over any finite field `F` (including characteristic `2`), the zero-radius planar circle
`PlanarDistance.planarCircleAt x 0` centered at `x` contains at most `2 * |F|` points. -/
theorem card_planarCircleAt_zero_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (x : F × F) :
    (PlanarDistance.planarCircleAt x 0).card ≤ 2 * Fintype.card F := by
  have hpart :
      (PlanarDistance.planarCircleAt x 0).card =
        ∑ y₁ : F, ((PlanarDistance.planarCircleAt x 0).filter fun y ↦ y.1 = y₁).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  calc ∑ y₁ : F, ((PlanarDistance.planarCircleAt x 0).filter fun y ↦ y.1 = y₁).card
      ≤ ∑ _y₁ : F, 2 := by
        refine Finset.sum_le_sum (fun y₁ _ ↦ ?_)
        have himg :
            ((PlanarDistance.planarCircleAt x 0).filter fun y ↦ y.1 = y₁) =
              (Finset.univ.filter fun y₂ : F ↦ planarDistSq x (y₁, y₂) = 0).image
                (fun y₂ ↦ (y₁, y₂)) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, PlanarDistance.mem_planarCircleAt_iff, Finset.mem_univ,
            true_and, Finset.mem_image, Prod.mk.injEq]
          rw [← planarDistSq_eq_planarNormSq_sub, planarDistSq_comm]
          exact ⟨fun ⟨h0, hu⟩ ↦ ⟨v, by simpa [hu] using h0, hu.symm, rfl⟩,
            fun ⟨w, h0, hy₁, hw⟩ ↦ ⟨by simpa [hy₁, hw] using h0, hy₁.symm⟩⟩
        rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
        exact card_fiber_planarDistSq_eq_zero_le x y₁
    _ = 2 * Fintype.card F := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Over any finite field `F` (including characteristic `2`), at most `2 * |F|` points of any
point set `Y ⊆ F × F` lie at zero planar squared distance from `x`. -/
theorem card_filter_planarDistSq_eq_zero_le {F : Type*} [Field F] [Fintype F]
    (x : F × F) (Y : Finset (F × F)) :
    let _ := Classical.decEq F
    (Y.filter fun y ↦ planarDistSq x y = 0).card ≤ 2 * Fintype.card F := by
  classical
  have hsub : (Y.filter fun y ↦ planarDistSq x y = 0) ⊆ PlanarDistance.planarCircleAt x 0 := by
    intro y hy
    rw [PlanarDistance.mem_planarCircleAt_iff, ← planarDistSq_eq_planarNormSq_sub,
      planarDistSq_comm]
    exact (Finset.mem_filter.mp hy).2
  convert (Finset.card_le_card hsub).trans (card_planarCircleAt_zero_le x)

end ZeroDistSphere

/-! ### 3. Perpendicular bisectors and Vinh's bound for nonzero isosceles triples -/

section VinhNonzeroIsosceles

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := ringChar.dvd (by norm_cast)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hp.ne_one h1
    · exact hchar h2'
  · rw [h0] at hdvd
    exact absurd (zero_dvd_iff.mp hdvd) (by norm_num)

/-- Perpendicular bisector of `(b, c)` in `F × F`, represented as an `AffineLine F`. -/
noncomputable def perpBisector {F : Type*} [Field F] (b c : F × F) : AffineLine F :=
  let _ := Classical.decEq F
  if c.2 = b.2 then .vertical ((b.1 + c.1) / 2)
  else .nonVertical (-(c.1 - b.1) / (c.2 - b.2))
    ((c.1 ^ 2 + c.2 ^ 2 - (b.1 ^ 2 + b.2 ^ 2)) / (2 * (c.2 - b.2)))

theorem perpBisector_def {F : Type*} [Field F] (b c : F × F) :
    perpBisector b c =
      let _ := Classical.decEq F
      if c.2 = b.2 then .vertical ((b.1 + c.1) / 2)
      else .nonVertical (-(c.1 - b.1) / (c.2 - b.2))
        ((c.1 ^ 2 + c.2 ^ 2 - (b.1 ^ 2 + b.2 ^ 2)) / (2 * (c.2 - b.2))) := by rfl

/-- Symmetry of the perpendicular bisector in its two endpoints. -/
theorem perpBisector_comm {F : Type*} [Field F] (b c : F × F) :
    perpBisector b c = perpBisector c b := by
  rw [perpBisector_def, perpBisector_def]
  let _ := Classical.decEq F
  split_ifs with h₁ h₂ h₂
  · rw [add_comm]
  · exact False.elim (h₂ h₁.symm)
  · exact False.elim (h₁ h₂.symm)
  · simp only [AffineLine.nonVertical.injEq]
    have hsub1 : c.2 - b.2 ≠ 0 := sub_ne_zero.mpr h₁
    have hsub2 : b.2 - c.2 ≠ 0 := sub_ne_zero.mpr h₂
    constructor
    · field_simp [hsub1, hsub2]; ring
    · by_cases h2 : (2 : F) = 0
      · simp [h2]
      · field_simp [hsub1, hsub2, h2]; ring

/-- Over a field of characteristic not `2`, a point `a` lies on `perpBisector b c` (`b ≠ c`)
if and only if `planarDistSq a b = planarDistSq a c`. -/
theorem mem_perpBisector_iff {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {a b c : F × F} (hbc : b ≠ c) :
    AffineLine.mem a (perpBisector b c) ↔ planarDistSq a b = planarDistSq a c := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  rw [perpBisector_def]
  let _ := Classical.decEq F
  split_ifs with hy
  · have hx : c.1 - b.1 ≠ 0 :=
      sub_ne_zero.mpr (fun hx ↦ hbc (Prod.ext hx.symm hy.symm))
    simp only [AffineLine.mem_vertical, planarDistSq_def, hy]
    constructor
    · intro ha
      rw [ha]
      field_simp [h2]
      ring
    · intro hd
      have hmul : (c.1 - b.1) * (2 * a.1 - (b.1 + c.1)) = 0 := by
        linear_combination hd
      have hlin : 2 * a.1 - (b.1 + c.1) = 0 := (mul_eq_zero.mp hmul).resolve_left hx
      field_simp [h2]
      linear_combination hlin
  · have hy' : c.2 - b.2 ≠ 0 := sub_ne_zero.mpr hy
    have h2y : 2 * (c.2 - b.2) ≠ 0 := mul_ne_zero h2 hy'
    simp only [AffineLine.mem_nonVertical, planarDistSq_def]
    constructor
    · intro ha
      have hmul := congrArg ((2 * (c.2 - b.2)) * ·) ha
      field_simp [hy', h2y] at hmul
      linear_combination hmul
    · intro hd
      field_simp [hy', h2y]
      linear_combination hd

private lemma planarDistSq_ne_zero_of_nonzero_isosceles {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {a b c : F × F} (hbc : b ≠ c)
    (hiso : planarDistSq a b = planarDistSq a c) (hanz : planarDistSq a b ≠ 0) :
    planarDistSq b c ≠ 0 := by
  intro hbc0
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  simp only [planarDistSq_def] at hiso hanz hbc0
  have h2dot : 2 * ((a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2)) = 0 := by
    linear_combination hiso + hbc0
  have hdot : (a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2) = 0 :=
    (mul_eq_zero.mp h2dot).resolve_left h2
  have hdet_sq : ((a.1 - b.1) * (c.2 - b.2) - (a.2 - b.2) * (c.1 - b.1)) ^ 2 = 0 := by
    linear_combination
      ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * hbc0 -
        ((a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2)) * hdot
  have hdet : (a.1 - b.1) * (c.2 - b.2) - (a.2 - b.2) * (c.1 - b.1) = 0 :=
    eq_zero_of_pow_eq_zero hdet_sq
  by_cases hx : c.1 = b.1
  · have hy : c.2 - b.2 ≠ 0 :=
      sub_ne_zero.mpr (fun hy ↦ hbc (Prod.ext hx.symm hy.symm))
    have hmul : ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * (c.2 - b.2) ^ 2 = 0 := by
      linear_combination
        (a.2 - b.2) ^ 2 * hbc0 +
          ((a.1 - b.1) * (c.2 - b.2) + (a.2 - b.2) * (c.1 - b.1)) * hdet
    exact hanz ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hy))
  · have hx' : c.1 - b.1 ≠ 0 := sub_ne_zero.mpr hx
    have hmul : ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * (c.1 - b.1) ^ 2 = 0 := by
      linear_combination
        (a.1 - b.1) ^ 2 * hbc0 -
          ((a.1 - b.1) * (c.2 - b.2) + (a.2 - b.2) * (c.1 - b.1)) * hdet
    exact hanz ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hx'))

/-- Reflection uniqueness: for a fixed point `b` over a field with `ringChar F ≠ 2`, at most one
point `c ≠ b` with `planarDistSq b c ≠ 0` can realize a given perpendicular bisector. -/
theorem perpBisector_inj_right {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {b c₁ c₂ : F × F} (hb₁ : b ≠ c₁) (hb₂ : b ≠ c₂)
    (hdist : planarDistSq b c₁ ≠ 0) (heq : perpBisector b c₁ = perpBisector b c₂) :
    c₁ = c₂ := by
  have _ := hb₁
  have _ := hb₂
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  rw [perpBisector_def, perpBisector_def] at heq
  dsimp only at heq
  let _ := Classical.decEq F
  by_cases hy₁ : c₁.2 = b.2 <;> by_cases hy₂ : c₂.2 = b.2 <;>
    simp only [hy₁, hy₂, ↓reduceIte] at heq
  · have hmid := AffineLine.vertical.inj heq
    have hx : c₁.1 = c₂.1 := by
      field_simp [h2] at hmid; linear_combination hmid
    exact Prod.ext hx (hy₁.trans hy₂.symm)
  · nomatch heq
  · nomatch heq
  · rcases AffineLine.nonVertical.inj heq with ⟨hslope, hint⟩
    have hv₁ : c₁.2 - b.2 ≠ 0 := sub_ne_zero.mpr hy₁
    have hv₂ : c₂.2 - b.2 ≠ 0 := sub_ne_zero.mpr hy₂
    have h2v₁ : 2 * (c₁.2 - b.2) ≠ 0 := mul_ne_zero h2 hv₁
    have h2v₂ : 2 * (c₂.2 - b.2) ≠ 0 := mul_ne_zero h2 hv₂
    let μ : F := (c₂.2 - b.2) / (c₁.2 - b.2)
    have hμ_ne : μ ≠ 0 := div_ne_zero hv₂ hv₁
    have hc₂_snd : c₂.2 = b.2 + μ * (c₁.2 - b.2) := by
      simp only [μ]; field_simp [hv₁]; ring
    have hslope' : (c₂.1 - b.1) * (c₁.2 - b.2) = (c₁.1 - b.1) * (c₂.2 - b.2) := by
      field_simp [hv₁, hv₂] at hslope; linear_combination hslope
    have hc₂_fst : c₂.1 = b.1 + μ * (c₁.1 - b.1) := by
      simp only [μ]; field_simp [hv₁]; linear_combination hslope'
    have hint' :
        (c₁.1 ^ 2 + c₁.2 ^ 2 - (b.1 ^ 2 + b.2 ^ 2)) * (c₂.2 - b.2) =
          (c₂.1 ^ 2 + c₂.2 ^ 2 - (b.1 ^ 2 + b.2 ^ 2)) * (c₁.2 - b.2) := by
      field_simp [h2v₁, h2v₂] at hint
      linear_combination hint
    rw [hc₂_fst, hc₂_snd] at hint'
    have hfac :
        μ * (1 - μ) * (c₁.2 - b.2) * ((b.1 - c₁.1) ^ 2 + (b.2 - c₁.2) ^ 2) = 0 := by
      linear_combination hint'
    rw [← planarDistSq_def] at hfac
    have h1μ : 1 - μ = 0 := by
      rcases mul_eq_zero.mp hfac with hL | hd
      · rcases mul_eq_zero.mp hL with hLL | hv
        · exact (mul_eq_zero.mp hLL).resolve_left hμ_ne
        · exact False.elim (hv₁ hv)
      · exact False.elim (hdist hd)
    have hμ1 : μ = 1 := (sub_eq_zero.mp h1μ).symm
    rw [hμ1, one_mul] at hc₂_fst hc₂_snd
    exact Prod.ext (by linear_combination -hc₂_fst) (by linear_combination -hc₂_snd)

/-- Vinh perpendicular-bisector upper bound on `nonzeroIsoscelesTriples Z` over any finite field
`F` with `ringChar F ≠ 2`. -/
theorem card_nonzeroIsoscelesTriples_le_vinh {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (Z : Finset (F × F)) :
    ((nonzeroIsoscelesTriples Z).card : ℝ) ≤
      (Z.card : ℝ) ^ 2 + (Z.card : ℝ) ^ 3 / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (Z.card : ℝ) ^ 2 := by
  classical
  let T := nonzeroIsoscelesTriples Z
  let T_diag := T.filter fun t ↦ t.2.1 = t.2.2
  let T_off := T.filter fun t ↦ ¬ t.2.1 = t.2.2
  have hsplit : T.card = T_diag.card + T_off.card :=
    (Finset.card_filter_add_card_filter_not (s := T) (fun t ↦ t.2.1 = t.2.2)).symm
  have hdiag_le : T_diag.card ≤ Z.card ^ 2 := by
    have himg : (T_diag.image fun t ↦ (t.1, t.2.1)) ⊆ Z ×ˢ Z := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
      have ht' := mem_nonzeroIsoscelesTriples_iff.mp (Finset.mem_filter.mp ht).1
      exact Finset.mem_product.mpr ⟨ht'.1, ht'.2.1⟩
    have hinj : Set.InjOn (fun t : (F × F) × (F × F) × (F × F) ↦ (t.1, t.2.1)) T_diag := by
      intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
      have hc₁ : b₁ = c₁ := (Finset.mem_filter.mp h₁).2
      have hc₂ : b₂ = c₂ := (Finset.mem_filter.mp h₂).2
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact Prod.ext rfl (Prod.ext rfl (hc₁.symm.trans hc₂))
    calc T_diag.card = (T_diag.image fun t ↦ (t.1, t.2.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Z ×ˢ Z).card := Finset.card_le_card himg
      _ = Z.card ^ 2 := by rw [Finset.card_product, sq]
  let P := (Z ×ˢ Z).filter fun p ↦ p.1 ≠ p.2 ∧ planarDistSq p.1 p.2 ≠ 0
  let m : AffineLine F → ℕ := fun ℓ ↦ (P.filter fun p ↦ perpBisector p.1 p.2 = ℓ).card
  have hoff_le_sum : T_off.card ≤ ∑ ℓ : AffineLine F, m ℓ * (Z ∩ lineFinset ℓ).card := by
    have hsub :
        T_off ⊆ P.biUnion fun p ↦
          (Z ∩ lineFinset (perpBisector p.1 p.2)).image fun a ↦ (a, p.1, p.2) := by
      intro ⟨a, b, c⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨htT, hbc⟩
      rcases mem_nonzeroIsoscelesTriples_iff.mp htT with ⟨ha, hb, hc, hiso, hanz⟩
      have hbc_dist : planarDistSq b c ≠ 0 :=
        planarDistSq_ne_zero_of_nonzero_isosceles hchar hbc hiso hanz
      have hpP : (b, c) ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, hc⟩, hbc, hbc_dist⟩
      have ha_mem : a ∈ Z ∩ lineFinset (perpBisector b c) :=
        Finset.mem_inter.mpr ⟨ha,
          mem_lineFinset_iff.mpr ((mem_perpBisector_iff hchar hbc).mpr hiso)⟩
      exact Finset.mem_biUnion.mpr ⟨(b, c), hpP, Finset.mem_image.mpr ⟨a, ha_mem, rfl⟩⟩
    calc T_off.card
        ≤ (P.biUnion fun p ↦
            (Z ∩ lineFinset (perpBisector p.1 p.2)).image fun a ↦ (a, p.1, p.2)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P,
            ((Z ∩ lineFinset (perpBisector p.1 p.2)).image fun a ↦ (a, p.1, p.2)).card :=
          Finset.card_biUnion_le
      _ = ∑ p ∈ P, (Z ∩ lineFinset (perpBisector p.1 p.2)).card :=
          Finset.sum_congr rfl (fun p _ ↦
            Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1))
      _ = ∑ ℓ : AffineLine F,
            ∑ _p ∈ P.filter (fun p ↦ perpBisector p.1 p.2 = ℓ), (Z ∩ lineFinset ℓ).card := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ perpBisector p.1 p.2)
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl (fun ℓ _ ↦ Finset.sum_congr rfl (fun p hp ↦ ?_))
          rw [(Finset.mem_filter.mp hp).2]
      _ = ∑ ℓ : AffineLine F, m ℓ * (Z ∩ lineFinset ℓ).card := by
          refine Finset.sum_congr rfl (fun ℓ _ ↦ ?_)
          rw [Finset.sum_const, smul_eq_mul]
  have hm_sum : ∑ ℓ : AffineLine F, m ℓ ≤ Z.card ^ 2 := by
    have hpart : P.card = ∑ ℓ : AffineLine F, m ℓ :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    rw [← hpart]
    exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product, sq])
  have hm_le : ∀ ℓ : AffineLine F, m ℓ ≤ Z.card := by
    intro ℓ
    let Fℓ := P.filter fun p ↦ perpBisector p.1 p.2 = ℓ
    have himg : Fℓ.image Prod.fst ⊆ Z := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    have hinj : Set.InjOn Prod.fst (Fℓ : Set ((F × F) × (F × F))) := by
      intro ⟨b₁, c₁⟩ h₁ ⟨b₂, c₂⟩ h₂ hb_eq
      dsimp only at hb_eq
      subst hb_eq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨hp₁, hℓ₁⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨hp₂, hℓ₂⟩
      rcases Finset.mem_filter.mp hp₁ with ⟨_, hbc₁, hd₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, hbc₂, _⟩
      exact Prod.ext rfl (perpBisector_inj_right hchar hbc₁ hbc₂ hd₁ (hℓ₁.trans hℓ₂.symm))
    calc m ℓ = (Fℓ.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Z.card := Finset.card_le_card himg
  have hm_sq_sum : ∑ ℓ : AffineLine F, (m ℓ : ℝ) ^ 2 ≤ (Z.card : ℝ) ^ 3 := by
    have hnat : ∑ ℓ : AffineLine F, m ℓ ^ 2 ≤ Z.card ^ 3 := by
      calc ∑ ℓ : AffineLine F, m ℓ ^ 2
          ≤ ∑ ℓ : AffineLine F, Z.card * m ℓ :=
            Finset.sum_le_sum (fun ℓ _ ↦ by rw [sq]; exact Nat.mul_le_mul_right _ (hm_le ℓ))
        _ = Z.card * ∑ ℓ : AffineLine F, m ℓ := (Finset.mul_sum ..).symm
        _ ≤ Z.card * Z.card ^ 2 := Nat.mul_le_mul_left _ hm_sum
        _ = Z.card ^ 3 := by ring
    exact_mod_cast hnat
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hdecomp :
      (∑ ℓ : AffineLine F, (m ℓ : ℝ) * ((Z ∩ lineFinset ℓ).card : ℝ)) =
        ((Z.card : ℝ) / q) * (∑ ℓ : AffineLine F, (m ℓ : ℝ)) +
          ∑ ℓ : AffineLine F,
            (m ℓ : ℝ) * (((Z ∩ lineFinset ℓ).card : ℝ) - (Z.card : ℝ) / q) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hmain_term :
      ((Z.card : ℝ) / q) * (∑ ℓ : AffineLine F, (m ℓ : ℝ)) ≤ (Z.card : ℝ) ^ 3 / q := by
    have hm_sum_real : ∑ ℓ : AffineLine F, (m ℓ : ℝ) ≤ (Z.card : ℝ) ^ 2 := by
      exact_mod_cast hm_sum
    calc ((Z.card : ℝ) / q) * (∑ ℓ : AffineLine F, (m ℓ : ℝ))
        ≤ ((Z.card : ℝ) / q) * (Z.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hm_sum_real (by positivity)
      _ = (Z.card : ℝ) ^ 3 / q := by ring
  let S : ℝ :=
    ∑ ℓ : AffineLine F, (m ℓ : ℝ) * (((Z ∩ lineFinset ℓ).card : ℝ) - (Z.card : ℝ) / q)
  have hS_sq : S ^ 2 ≤ (q ^ (1 / 2 : ℝ) * (Z.card : ℝ) ^ 2) ^ 2 := by
    calc S ^ 2
        ≤ (∑ ℓ : AffineLine F, (m ℓ : ℝ) ^ 2) *
            ∑ ℓ : AffineLine F, (((Z ∩ lineFinset ℓ).card : ℝ) - (Z.card : ℝ) / q) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ℓ ↦ (m ℓ : ℝ))
            (fun ℓ ↦ ((Z ∩ lineFinset ℓ).card : ℝ) - (Z.card : ℝ) / q)
      _ ≤ (Z.card : ℝ) ^ 3 * (q * (Z.card : ℝ)) :=
          mul_le_mul hm_sq_sum (sum_lineDiscrepancy_sq_le Z)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = q * (Z.card : ℝ) ^ 4 := by ring
      _ = (q ^ (1 / 2 : ℝ) * (Z.card : ℝ) ^ 2) ^ 2 := by
          rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt hq_pos)]
          ring
  have hS_le : S ≤ q ^ (1 / 2 : ℝ) * (Z.card : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ q ^ (1 / 2 : ℝ) * (Z.card : ℝ) ^ 2 := by positivity
    calc S ≤ |S| := le_abs_self S
      _ = Real.sqrt (S ^ 2) := (Real.sqrt_sq_eq_abs S).symm
      _ ≤ Real.sqrt ((q ^ (1 / 2 : ℝ) * (Z.card : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hS_sq
      _ = q ^ (1 / 2 : ℝ) * (Z.card : ℝ) ^ 2 := Real.sqrt_sq hnonneg
  have hoff_real :
      (T_off.card : ℝ) ≤ (Z.card : ℝ) ^ 3 / q + q ^ (1 / 2 : ℝ) * (Z.card : ℝ) ^ 2 := by
    have h1 :
        (T_off.card : ℝ) ≤ ∑ ℓ : AffineLine F, (m ℓ : ℝ) * ((Z ∩ lineFinset ℓ).card : ℝ) := by
      exact_mod_cast hoff_le_sum
    linarith [h1, hdecomp, hmain_term, hS_le]
  have hdiag_real : (T_diag.card : ℝ) ≤ (Z.card : ℝ) ^ 2 := by exact_mod_cast hdiag_le
  have hsplit_real :
      ((nonzeroIsoscelesTriples Z).card : ℝ) = (T_diag.card : ℝ) + (T_off.card : ℝ) := by
    exact_mod_cast hsplit
  linarith

end VinhNonzeroIsosceles

/-! ### 4. Isotropic-line blowup counterexample for unrestricted isosceles triples -/

section IsotropicBlowup

/-- Euclid-style proof that for every `N : ℕ`, there exists a prime `p > N` such that `-1` is a
square in `ZMod p`. -/
theorem exists_prime_gt_and_isSquare_neg_one (N : ℕ) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ IsSquare (-1 : ZMod p) := by
  let M : ℕ := 4 * (Nat.factorial N) ^ 2 + 1
  have hM_ne_one : M ≠ 1 := by
    have hpos : 0 < Nat.factorial N := Nat.factorial_pos N
    have hsq : 0 < 4 * (Nat.factorial N) ^ 2 := by positivity
    omega
  let p : ℕ := M.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hM_ne_one
  have hdvd : p ∣ M := Nat.minFac_dvd M
  have hgt : N < p := by
    by_contra hle
    push Not at hle
    have hdvd_fac : p ∣ Nat.factorial N := Nat.dvd_factorial hp.pos hle
    have hdvd_term : p ∣ 4 * (Nat.factorial N) ^ 2 := by
      rw [sq, ← mul_assoc]
      exact dvd_mul_of_dvd_right hdvd_fac _
    have hdvd_one : p ∣ 1 := (Nat.dvd_add_right hdvd_term).mp hdvd
    exact hp.not_dvd_one hdvd_one
  have hM_zero : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hdvd
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨2 * (Nat.factorial N : ZMod p), ?_⟩
    push_cast [M] at hM_zero
    linear_combination -hM_zero
  exact ⟨p, hgt, hp, hsq⟩

/-- Union of `|B|` parallel affine lines `{ (t, i * t + b) | t : F, b ∈ B }` of slope `i`. -/
noncomputable def isotropicLineUnion {F : Type*} [Ring F] [Fintype F]
    (i : F) (B : Finset F) : Finset (F × F) :=
  let _ := Classical.decEq F
  (Finset.univ ×ˢ B).image fun tb ↦ (tb.1, i * tb.1 + tb.2)

theorem isotropicLineUnion_def {F : Type*} [Ring F] [Fintype F] (i : F) (B : Finset F) :
    isotropicLineUnion i B =
      let _ := Classical.decEq F
      (Finset.univ ×ˢ B).image fun tb ↦ (tb.1, i * tb.1 + tb.2) := by rfl

@[simp, grind =]
theorem mem_isotropicLineUnion_iff {F : Type*} [Ring F] [Fintype F]
    {i : F} {B : Finset F} {x : F × F} :
    x ∈ isotropicLineUnion i B ↔ x.2 - i * x.1 ∈ B := by
  simp only [isotropicLineUnion_def, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨t, b, hb, h⟩
    rcases Prod.mk.inj h with ⟨hx1, hx2⟩
    rw [← hx2, ← hx1, add_sub_cancel_left]
    exact hb
  · intro hx
    exact ⟨x.1, x.2 - i * x.1, hx, Prod.ext rfl (add_sub_cancel (i * x.1) x.2)⟩

/-- The union `isotropicLineUnion i B` has cardinality `|B| * |F|`. -/
@[simp]
theorem card_isotropicLineUnion {F : Type*} [Ring F] [Fintype F] (i : F) (B : Finset F) :
    (isotropicLineUnion i B).card = B.card * Fintype.card F := by
  rw [isotropicLineUnion_def]
  let _ := Classical.decEq F
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_univ, mul_comm]
  · intro ⟨t₁, b₁⟩ ⟨t₂, b₂⟩ h
    rcases Prod.mk.inj h with ⟨rfl, hb⟩
    exact Prod.ext rfl (add_left_cancel hb)

/-- Whenever `i * i = -1` in a finite commutative ring `F`, `isotropicLineUnion i B` determines at
least `|B| * |F| ^ 3` ordered isosceles triples (via zero-distance collinear triples). -/
theorem card_isoscelesTriples_isotropicLineUnion_ge {F : Type*} [CommRing F] [Fintype F]
    {i : F} (hi : i * i = -1) (B : Finset F) :
    B.card * Fintype.card F ^ 3 ≤ (isoscelesTriples (isotropicLineUnion i B)).card := by
  classical
  let S : Finset (F × F × F × F) := B ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ
  let g : F × F × F × F → (F × F) × (F × F) × (F × F) := fun q ↦
    ((q.2.1, i * q.2.1 + q.1), (q.2.2.1, i * q.2.2.1 + q.1), (q.2.2.2, i * q.2.2.2 + q.1))
  have hsub : S.image g ⊆ isoscelesTriples (isotropicLineUnion i B) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨⟨b, t₁, t₂, t₃⟩, hq, rfl⟩
    have hb : b ∈ B := (Finset.mem_product.mp hq).1
    have hmem : ∀ u : F, (u, i * u + b) ∈ isotropicLineUnion i B := fun u ↦ by
      rw [mem_isotropicLineUnion_iff, add_sub_cancel_left]; exact hb
    have hzero : ∀ u v : F, planarDistSq (u, i * u + b) (v, i * v + b) = 0 := fun u v ↦ by
      rw [planarDistSq_apply]
      linear_combination (u - v) ^ 2 * hi
    exact mem_isoscelesTriples_iff.mpr
      ⟨hmem t₁, hmem t₂, hmem t₃, (hzero t₁ t₂).trans (hzero t₁ t₃).symm⟩
  have hinj : Function.Injective g := by
    intro ⟨b₁, u₁, v₁, w₁⟩ ⟨b₂, u₂, v₂, w₂⟩ heq
    rcases Prod.mk.inj heq with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    rcases Prod.mk.inj h1 with ⟨rfl, hb⟩
    rcases Prod.mk.inj h2 with ⟨rfl, _⟩
    rcases Prod.mk.inj h3 with ⟨rfl, _⟩
    exact Prod.ext (add_left_cancel hb) rfl
  calc B.card * Fintype.card F ^ 3
      = S.card := by
        simp only [S, Finset.card_product, Finset.card_univ]
        ring
    _ = (S.image g).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ (isoscelesTriples (isotropicLineUnion i B)).card := Finset.card_le_card hsub

/-- Hypothesis-sharpness blowup: no positive constant `C` can bound unrestricted
`isoscelesTriples Z` over all prime fields `ZMod p` by
`C * (|Z| ^ 3 / p + p ^ (2 / 3) * |Z| ^ (5 / 3) + p ^ (1 / 4) * |Z| ^ 2)`. -/
theorem not_exists_const_isoscelesTriples_bound :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (Z : Finset (ZMod p × ZMod p)),
      ((isoscelesTriples Z).card : ℝ) ≤
        C * ((Z.card : ℝ) ^ 3 / (p : ℝ) +
          (p : ℝ) ^ (2 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) +
          (p : ℝ) ^ (1 / 4 : ℝ) * (Z.card : ℝ) ^ 2) := by
  rintro ⟨C, hC, hbound⟩
  let N : ℕ := ⌈(16 * C) ^ 2⌉₊
  rcases exists_prime_gt_and_isSquare_neg_one N with ⟨p, hpN, hp, ⟨i, hi⟩⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let u : ℝ := (p : ℝ) ^ (1 / 12 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hp_pos _
  have hu1 : 1 ≤ u := Real.one_le_rpow hp1 (by norm_num)
  have hu12 : u ^ 12 = (p : ℝ) := by
    rw [← Real.rpow_natCast u 12, ← Real.rpow_mul (le_of_lt hp_pos)]
    norm_num
  have hu3 : (p : ℝ) ^ (1 / 4 : ℝ) = u ^ 3 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (le_of_lt hp_pos)]
    norm_num
  have hu8 : (p : ℝ) ^ (2 / 3 : ℝ) = u ^ 8 := by
    rw [← Real.rpow_natCast u 8, ← Real.rpow_mul (le_of_lt hp_pos)]
    norm_num
  set k : ℕ := ⌈(p : ℝ) ^ (1 / 4 : ℝ)⌉₊ with hk_def
  have hk_le_p : k ≤ p := by
    refine Nat.ceil_le.mpr ?_
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = (p : ℝ) := Real.rpow_one _
  have hk_lo : u ^ 3 ≤ (k : ℝ) := by
    rw [← hu3, hk_def]
    exact Nat.le_ceil _
  have hk_hi : (k : ℝ) ≤ 2 * u ^ 3 := by
    have hlt : (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ))).le
    have h1_le_u3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
    linarith [hlt, hu3, h1_le_u3]
  rcases Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (ZMod p)))
      (by simpa [ZMod.card] using hk_le_p) with ⟨B, _, hB_card⟩
  let Z : Finset (ZMod p × ZMod p) := isotropicLineUnion i B
  have hZ_card : (Z.card : ℝ) = (k : ℝ) * u ^ 12 := by
    rw [card_isotropicLineUnion, hB_card, ZMod.card, Nat.cast_mul, hu12]
  have hZ_hi : (Z.card : ℝ) ≤ 2 * u ^ 15 := by
    rw [hZ_card]
    calc (k : ℝ) * u ^ 12 ≤ (2 * u ^ 3) * u ^ 12 :=
          mul_le_mul_of_nonneg_right hk_hi (by positivity)
      _ = 2 * u ^ 15 := by ring
  have h_iso_lo : u ^ 39 ≤ ((isoscelesTriples Z).card : ℝ) := by
    have hge := card_isoscelesTriples_isotropicLineUnion_ge hi.symm B
    rw [hB_card, ZMod.card] at hge
    have hge_real : (k : ℝ) * (p : ℝ) ^ 3 ≤ ((isoscelesTriples Z).card : ℝ) := by
      exact_mod_cast hge
    rw [← hu12] at hge_real
    calc u ^ 39 = u ^ 3 * (u ^ 12) ^ 3 := by ring
      _ ≤ (k : ℝ) * (u ^ 12) ^ 3 :=
          mul_le_mul_of_nonneg_right hk_lo (by positivity)
      _ ≤ ((isoscelesTriples Z).card : ℝ) := hge_real
  have ht1 : (Z.card : ℝ) ^ 3 / (p : ℝ) ≤ 8 * u ^ 33 := by
    rw [← hu12, div_le_iff₀ (by positivity)]
    calc (Z.card : ℝ) ^ 3 ≤ (2 * u ^ 15) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_hi 3
      _ = 8 * u ^ 33 * u ^ 12 := by ring
  have ht2 : (p : ℝ) ^ (2 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) ≤ 4 * u ^ 33 := by
    have h2_53 : (2 : ℝ) ^ (5 / 3 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (5 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hu15_53 : (u ^ 15) ^ (5 / 3 : ℝ) = u ^ 25 := by
      rw [← Real.rpow_natCast u 15, ← Real.rpow_natCast u 25,
        ← Real.rpow_mul (le_of_lt hu_pos)]
      norm_num
    have hZ53 : (Z.card : ℝ) ^ (5 / 3 : ℝ) ≤ 4 * u ^ 25 := by
      calc (Z.card : ℝ) ^ (5 / 3 : ℝ) ≤ (2 * u ^ 15) ^ (5 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hZ_hi (by norm_num)
        _ = (2 : ℝ) ^ (5 / 3 : ℝ) * (u ^ 15) ^ (5 / 3 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * u ^ 25 := by
            rw [hu15_53]
            exact mul_le_mul_of_nonneg_right h2_53 (by positivity)
    rw [hu8]
    calc u ^ 8 * (Z.card : ℝ) ^ (5 / 3 : ℝ) ≤ u ^ 8 * (4 * u ^ 25) :=
          mul_le_mul_of_nonneg_left hZ53 (by positivity)
      _ = 4 * u ^ 33 := by ring
  have ht3 : (p : ℝ) ^ (1 / 4 : ℝ) * (Z.card : ℝ) ^ 2 ≤ 4 * u ^ 33 := by
    rw [hu3]
    calc u ^ 3 * (Z.card : ℝ) ^ 2 ≤ u ^ 3 * (2 * u ^ 15) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_hi 2) (by positivity)
      _ = 4 * u ^ 33 := by ring
  have h_iso_hi : ((isoscelesTriples Z).card : ℝ) ≤ 16 * C * u ^ 33 := by
    calc ((isoscelesTriples Z).card : ℝ)
        ≤ C * ((Z.card : ℝ) ^ 3 / (p : ℝ) +
            (p : ℝ) ^ (2 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) +
            (p : ℝ) ^ (1 / 4 : ℝ) * (Z.card : ℝ) ^ 2) := hbound p Z
      _ ≤ C * (8 * u ^ 33 + 4 * u ^ 33 + 4 * u ^ 33) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC)
      _ = 16 * C * u ^ 33 := by ring
  have hu6_le : u ^ 6 ≤ 16 * C := by
    have hmul : u ^ 6 * u ^ 33 ≤ (16 * C) * u ^ 33 := by
      calc u ^ 6 * u ^ 33 = u ^ 39 := by ring
        _ ≤ ((isoscelesTriples Z).card : ℝ) := h_iso_lo
        _ ≤ (16 * C) * u ^ 33 := h_iso_hi
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hp_le : (p : ℝ) ≤ (16 * C) ^ 2 := by
    calc (p : ℝ) = u ^ 12 := hu12.symm
      _ = (u ^ 6) ^ 2 := by ring
      _ ≤ (16 * C) ^ 2 := pow_le_pow_left₀ (by positivity) hu6_le 2
  have hp_gt : (16 * C) ^ 2 < (p : ℝ) := by
    calc (16 * C) ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
      _ < (p : ℝ) := by exact_mod_cast hpN
  linarith

end IsotropicBlowup

/-! ### 5. Prime-field witnesses on `ZMod 3` and `ZMod 5` -/

section Witnesses

/-- Concrete witness on `ZMod 3`: `{ (0, 0), (1, 0), (0, 1) }` contains a nondegenerate nonzero
isosceles triple and satisfies the non-isotropic diagonal split. -/
theorem witness_zmod3_nonzeroIsoscelesTriples :
    let Z : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (0, 1)}
    (((0 : ZMod 3), (0 : ZMod 3)), ((1 : ZMod 3), 0), ((0 : ZMod 3), 1)) ∈
        nonzeroIsoscelesTriples Z ∧
      (isoscelesTriples Z).card = (nonzeroIsoscelesTriples Z).card + 3 := by
  intro Z
  refine ⟨?_, ?_⟩
  · rw [mem_nonzeroIsoscelesTriples_iff]
    refine ⟨by simp [Z], by simp [Z], by simp [Z], by decide, by decide⟩
  · have hcard : Z.card = 3 := by decide
    rw [card_isoscelesTriples_of_not_isSquare_neg_one not_isSquare_neg_one_zmod3 Z, hcard]

/-- Concrete witness on `ZMod 5`: a single isotropic line of slope `2` has size `5` and determines
at least `125` ordered isosceles triples, while `PlanarDistance.planarCircleAt (0, 0) 0` has size
at most `10`. -/
theorem witness_zmod5_isotropicLineUnion :
    (isotropicLineUnion (2 : ZMod 5) ({0} : Finset (ZMod 5))).card = 5 ∧
      125 ≤ (isoscelesTriples (isotropicLineUnion (2 : ZMod 5) ({0} : Finset (ZMod 5)))).card ∧
      (PlanarDistance.planarCircleAt (0 : ZMod 5 × ZMod 5) 0).card ≤ 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_isotropicLineUnion, Finset.card_singleton, ZMod.card, one_mul]
  · simpa [ZMod.card] using
      card_isoscelesTriples_isotropicLineUnion_ge (F := ZMod 5) (i := 2) (by decide) {0}
  · simpa [ZMod.card] using card_planarCircleAt_zero_le (0 : ZMod 5 × ZMod 5)

end Witnesses

end FiniteFieldIncidence
