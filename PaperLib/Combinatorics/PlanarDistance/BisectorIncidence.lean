module

public import PaperLib.Combinatorics.PlanarDistance.BisectorEnergy

/-!
# Isosceles Triples and Bisector Energy over Arbitrary Fields

Over any field `F` with `(2 : F) ≠ 0`, the non-isotropic isosceles triples of `A` with base in `B`
are the incidences between `A` and the perpendicular bisectors of non-isotropic pairs of `B`,
weighted by bisector multiplicity. Only the finitely many bisectors that actually occur matter, so
no finiteness of `F` is needed. A Cauchy–Schwarz step then bounds the isosceles count by the
bisector energy:

`isoscelesTriples A B ^ 2 ≤ bisectorEnergy B * (|B| ^ 2 + 2 * |A| ^ 2)`.

This is the arbitrary-field form of the first reduction (equation (14) and Lemma 10) in
Murphy–Petridis–Pham–Rudnev–Stevens, *On the pinned distances problem in positive
characteristic*, J. Lond. Math. Soc. **105** (2022), 469–499. The finite-field identity
`isoscelesTriples_eq_weighted_bisector_incidences` sums over all affine lines and needs
`Fintype F`; the versions here sum over `bisectorLines B` instead.

## Main declarations

- `PlanarDistance.nonIsotropicPairs`, `PlanarDistance.bisectorLines`, `PlanarDistance.pointsOn`.
- `PlanarDistance.isoscelesTriples_eq_sum_bisectorLines`: the weighted incidence identity.
- `PlanarDistance.bisectorEnergy_eq_sum_bisectorLines`: `bisectorEnergy B` as a sum of squared
  multiplicities over `bisectorLines B`.
- `PlanarDistance.sum_bisectorLines_card_pointsOn_sq_le`: the second moment of line incidences.
- `PlanarDistance.isoscelesTriples_sq_le_bisectorEnergy_mul`: the Cauchy–Schwarz bound.
-/

@[expose] public section

namespace PlanarDistance

open Finset FiniteFieldIncidence

variable {F : Type*} [Field F] [DecidableEq F]

/-- The ordered pairs of points of `B` at nonzero quadratic distance. -/
def nonIsotropicPairs (B : Finset (F × F)) : Finset ((F × F) × (F × F)) :=
  (B ×ˢ B).filter fun p ↦ planarNormSq (p.1 - p.2) ≠ 0

/-- The finite set of perpendicular bisectors of non-isotropic pairs of points of `B`. -/
def bisectorLines (B : Finset (F × F)) : Finset (AffineLine F) :=
  (nonIsotropicPairs B).image fun p ↦ perpendicularBisector p.1 p.2

/-- The points of `A` lying on the affine line `ℓ`. -/
def pointsOn (A : Finset (F × F)) (ℓ : AffineLine F) : Finset (F × F) :=
  A.filter fun x ↦ ℓ.mem x

theorem mem_nonIsotropicPairs {B : Finset (F × F)} {p : (F × F) × (F × F)} :
    p ∈ nonIsotropicPairs B ↔ p.1 ∈ B ∧ p.2 ∈ B ∧ planarNormSq (p.1 - p.2) ≠ 0 := by
  simp [nonIsotropicPairs, and_assoc]

theorem ne_of_mem_nonIsotropicPairs {B : Finset (F × F)} {p : (F × F) × (F × F)}
    (hp : p ∈ nonIsotropicPairs B) : p.1 ≠ p.2 := by
  intro h
  apply (mem_nonIsotropicPairs.mp hp).2.2
  rw [h, sub_self, planarNormSq_def]
  simp

theorem card_nonIsotropicPairs_le (B : Finset (F × F)) :
    (nonIsotropicPairs B).card ≤ B.card ^ 2 :=
  (card_filter_le _ _).trans_eq (by rw [card_product, sq])

theorem card_bisectorLines_le (B : Finset (F × F)) : (bisectorLines B).card ≤ B.card ^ 2 :=
  card_image_le.trans (card_nonIsotropicPairs_le B)

theorem bisectorMult_eq_card_filter (B : Finset (F × F)) (ℓ : AffineLine F) :
    bisectorMult B ℓ =
      ((nonIsotropicPairs B).filter fun p ↦ perpendicularBisector p.1 p.2 = ℓ).card := by
  rw [bisectorMult_def]
  congr 1
  ext p
  simp [nonIsotropicPairs, and_assoc]

/-- Counting isosceles triples by their base pair. -/
theorem isoscelesTriples_eq_sum_nonIsotropicPairs (A B : Finset (F × F)) :
    isoscelesTriples A B =
      ∑ p ∈ nonIsotropicPairs B,
        (A.filter fun a ↦ planarNormSq (a - p.1) = planarNormSq (a - p.2)).card := by
  rw [isoscelesTriples_def, card_filter, sum_product, sum_comm, nonIsotropicPairs, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [card_filter]
  split_ifs with hp <;> simp [hp]

/-- For a non-isotropic pair `p`, the points of `A` equidistant from `p.1` and `p.2` are the points
of `A` on the perpendicular bisector of `p`. -/
theorem filter_equidistant_eq_pointsOn (h2 : (2 : F) ≠ 0) (A : Finset (F × F))
    {B : Finset (F × F)} {p : (F × F) × (F × F)} (hp : p ∈ nonIsotropicPairs B) :
    (A.filter fun a ↦ planarNormSq (a - p.1) = planarNormSq (a - p.2)) =
      pointsOn A (perpendicularBisector p.1 p.2) := by
  ext x
  simp only [pointsOn, mem_filter,
    mem_perpendicularBisector_iff h2 (ne_of_mem_nonIsotropicPairs hp)]

/-- **Weighted bisector incidence identity over arbitrary fields.** -/
theorem isoscelesTriples_eq_sum_bisectorLines (h2 : (2 : F) ≠ 0) (A B : Finset (F × F)) :
    isoscelesTriples A B =
      ∑ ℓ ∈ bisectorLines B, bisectorMult B ℓ * (pointsOn A ℓ).card := by
  calc isoscelesTriples A B
      = ∑ p ∈ nonIsotropicPairs B, (pointsOn A (perpendicularBisector p.1 p.2)).card :=
        (isoscelesTriples_eq_sum_nonIsotropicPairs A B).trans
          (sum_congr rfl fun p hp ↦ by rw [filter_equidistant_eq_pointsOn h2 A hp])
    _ = ∑ ℓ ∈ bisectorLines B,
          ((nonIsotropicPairs B).filter fun p ↦ perpendicularBisector p.1 p.2 = ℓ).card •
            (pointsOn A ℓ).card :=
        by
          rw [bisectorLines]
          exact sum_comp (fun ℓ ↦ (pointsOn A ℓ).card)
            (fun p : (F × F) × (F × F) ↦ perpendicularBisector p.1 p.2)
    _ = ∑ ℓ ∈ bisectorLines B, bisectorMult B ℓ * (pointsOn A ℓ).card :=
        sum_congr rfl fun ℓ _ ↦ by rw [smul_eq_mul, bisectorMult_eq_card_filter]

/-- `bisectorEnergy B` is the sum of the squared multiplicities of the bisectors that occur. -/
theorem bisectorEnergy_eq_sum_bisectorLines (B : Finset (F × F)) :
    bisectorEnergy B = ∑ ℓ ∈ bisectorLines B, bisectorMult B ℓ ^ 2 := by
  set S := nonIsotropicPairs B with hS
  set bis : (F × F) × (F × F) → AffineLine F := fun p ↦ perpendicularBisector p.1 p.2
  have heq :
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun q ↦
          planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧
            planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
            perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2) =
        (S ×ˢ S).filter fun q ↦ bis q.1 = bis q.2 := by
    ext ⟨p₁, p₂⟩; simp [S, bis, nonIsotropicPairs, and_assoc, and_left_comm]
  have hmaps : Set.MapsTo (fun q : ((F × F) × (F × F)) × ((F × F) × (F × F)) ↦ bis q.1)
      (((S ×ˢ S).filter fun q ↦ bis q.1 = bis q.2 : Finset _) : Set _)
      (bisectorLines B : Set (AffineLine F)) := by
    intro q hq
    rw [mem_coe, mem_filter, mem_product] at hq
    exact mem_coe.mpr (mem_image_of_mem _ hq.1.1)
  rw [bisectorEnergy_def, heq, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  set Sℓ := S.filter fun p ↦ bis p = ℓ
  have hfib :
      (((S ×ˢ S).filter fun q ↦ bis q.1 = bis q.2).filter fun q ↦ bis q.1 = ℓ) = Sℓ ×ˢ Sℓ := by
    ext ⟨p₁, p₂⟩
    simp only [Sℓ, mem_filter, mem_product]
    exact ⟨fun ⟨⟨⟨hp₁, hp₂⟩, heqB⟩, hℓ⟩ ↦ ⟨⟨hp₁, hℓ⟩, ⟨hp₂, heqB.symm.trans hℓ⟩⟩,
      fun ⟨⟨hp₁, hℓ₁⟩, ⟨hp₂, hℓ₂⟩⟩ ↦ ⟨⟨⟨hp₁, hp₂⟩, hℓ₁.trans hℓ₂.symm⟩, hℓ₁⟩⟩
  rw [hfib, card_product, ← sq, bisectorMult_eq_card_filter]

/-- Distinct lines share no pair of distinct points, so the sets of ordered pairs of distinct
points of `A` on each line are pairwise disjoint. -/
theorem sum_card_offDiag_pointsOn_le (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    ∑ ℓ ∈ L, (pointsOn A ℓ).offDiag.card ≤ A.offDiag.card := by
  have hdisj : (L : Set (AffineLine F)).PairwiseDisjoint fun ℓ ↦ (pointsOn A ℓ).offDiag := by
    intro ℓ₁ _ ℓ₂ _ hne
    refine disjoint_left.mpr fun q hq₁ hq₂ ↦ hne ?_
    simp only [mem_offDiag, pointsOn, mem_filter] at hq₁ hq₂
    exact eq_of_mem_of_mem_of_ne hq₁.2.2 hq₁.1.2 hq₁.2.1.2 hq₂.1.2 hq₂.2.1.2
  rw [← card_biUnion hdisj]
  refine card_le_card fun q hq ↦ ?_
  obtain ⟨ℓ, -, hq⟩ := mem_biUnion.mp hq
  simp only [mem_offDiag, pointsOn, mem_filter] at hq ⊢
  exact ⟨hq.1.1, hq.2.1.1, hq.2.2⟩

/-- **Second moment of line incidences.** For any finite family `L` of affine lines,
`∑ ℓ ∈ L, |A ∩ ℓ| ^ 2 ≤ |L| + 2 * |A| ^ 2`. -/
theorem sum_card_pointsOn_sq_le (A : Finset (F × F)) (L : Finset (AffineLine F)) :
    ∑ ℓ ∈ L, (pointsOn A ℓ).card ^ 2 ≤ L.card + 2 * A.card ^ 2 := by
  have hpt : ∀ ℓ, (pointsOn A ℓ).card ^ 2 ≤ 1 + 2 * (pointsOn A ℓ).offDiag.card := by
    intro ℓ
    rw [offDiag_card, sq]
    set c := (pointsOn A ℓ).card
    rcases Nat.eq_zero_or_pos c with hc | hc
    · simp [hc]
    · have h1 : c ≤ c * c := Nat.le_mul_self c
      have h2 : 2 * c ≤ c * c + 1 := by nlinarith [sq_nonneg ((c : ℤ) - 1)]
      omega
  have hoff : A.offDiag.card ≤ A.card ^ 2 := by
    rw [offDiag_card, sq]; exact Nat.sub_le _ _
  calc ∑ ℓ ∈ L, (pointsOn A ℓ).card ^ 2
      ≤ ∑ ℓ ∈ L, (1 + 2 * (pointsOn A ℓ).offDiag.card) := sum_le_sum fun ℓ _ ↦ hpt ℓ
    _ = L.card + 2 * ∑ ℓ ∈ L, (pointsOn A ℓ).offDiag.card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, mul_sum]
    _ ≤ L.card + 2 * A.card ^ 2 := by
        have := sum_card_offDiag_pointsOn_le A L
        omega

/-- **Cauchy–Schwarz reduction to bisector energy over arbitrary fields** (MPPRS, Lemma 10):
`isoscelesTriples A B ^ 2 ≤ bisectorEnergy B * (|B| ^ 2 + 2 * |A| ^ 2)`. -/
theorem isoscelesTriples_sq_le_bisectorEnergy_mul (h2 : (2 : F) ≠ 0) (A B : Finset (F × F)) :
    isoscelesTriples A B ^ 2 ≤ bisectorEnergy B * (B.card ^ 2 + 2 * A.card ^ 2) := by
  rw [isoscelesTriples_eq_sum_bisectorLines h2, bisectorEnergy_eq_sum_bisectorLines]
  calc (∑ ℓ ∈ bisectorLines B, bisectorMult B ℓ * (pointsOn A ℓ).card) ^ 2
      ≤ (∑ ℓ ∈ bisectorLines B, bisectorMult B ℓ ^ 2) *
          ∑ ℓ ∈ bisectorLines B, (pointsOn A ℓ).card ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ ℓ ∈ bisectorLines B, bisectorMult B ℓ ^ 2) * (B.card ^ 2 + 2 * A.card ^ 2) := by
        gcongr
        exact (sum_card_pointsOn_sq_le A _).trans
          (Nat.add_le_add_right (card_bisectorLines_le B) _)

/-- Square-root form for a single point set: `isoscelesTriples E E ≤ √3 · |E| · √(bisectorEnergy E)`
over any field with `(2 : F) ≠ 0`. -/
theorem isoscelesTriples_le_sqrt_three_mul (h2 : (2 : F) ≠ 0) (E : Finset (F × F)) :
    (isoscelesTriples E E : ℝ) ≤
      Real.sqrt 3 * (E.card : ℝ) * Real.sqrt (bisectorEnergy E : ℝ) := by
  have hnat := isoscelesTriples_sq_le_bisectorEnergy_mul h2 E E
  have hreal : (isoscelesTriples E E : ℝ) ^ 2 ≤
      (bisectorEnergy E : ℝ) * (3 * (E.card : ℝ) ^ 2) := by
    have : ((E.card ^ 2 + 2 * E.card ^ 2 : ℕ) : ℝ) = 3 * (E.card : ℝ) ^ 2 := by
      push_cast; ring
    rw [← this]; exact_mod_cast hnat
  have hrhs : (Real.sqrt 3 * (E.card : ℝ) * Real.sqrt (bisectorEnergy E : ℝ)) ^ 2 =
      (bisectorEnergy E : ℝ) * (3 * (E.card : ℝ) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [← hrhs] at hreal
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).mp hreal

end PlanarDistance
