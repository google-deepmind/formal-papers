module

public import PaperLib.Combinatorics.DifferenceSet.Supplementary

import PaperLib.Combinatorics.DifferenceSet.Singer

/-!
# Planar Conic-Sum Construction and the Koukouvinos D-Optimal Difference-Family Series

This module develops the general planar-difference-set / conic-sum construction of D-optimal
two-block supplementary difference families with parameters
`(1 + q + q ^ 2; q * (q + 1) / 2, q * (q - 1) / 2; q * (q - 1) / 2)`
(Spence 1975; Xia and Liu 1991; Koukouvinos, Kounias, and Seberry 1991) over an arbitrary finite
additive commutative group `G`, specializes to cyclic groups `ZMod (1 + q + q ^ 2)`
via Singer planar difference sets for prime powers `q` (as well as the degenerate orders `q ≤ 1`),
connects the resulting families to normalized D-optimal parameter sets and `{±1}` Cayley Gram
matrices, and establishes concrete witnesses together with unconditional non-existence of abelian
`(43, 7, 1)`-difference sets at the first non-prime-power order `q = 6`.

## Main declarations

- `Finset.planarDistinctSums`, `Finset.planarDoubles`, `Finset.planarNonSums`: distinct pairwise
  sums, doubled elements, and non-sums of a subset `D ⊆ G`, with membership, union, disjointness,
  and `AddEquiv` transport lemmas.
- `Finset.IsDifferenceSet.eq_or_swap_of_add_eq`,
  `Finset.IsDifferenceSet.disjoint_planarDistinctSums_planarDoubles`,
  `Finset.IsDifferenceSet.isDifferenceSet_planarDoubles`,
  `Finset.IsDifferenceSet.card_planarDoubles`,
  `Finset.IsDifferenceSet.card_planarDistinctSums`,
  `Finset.IsDifferenceSet.card_planarNonSums`.
- `Finset.IsDifferenceSet.isTwoBlockDifferenceFamily_planarDistinctSums`,
  `Finset.isNormalizedDOptimalDFParamSet_koukouvinos`,
  `Finset.IsDifferenceSet.cayleyPmOneMatrix_gram_planarDistinctSums`.
- `Finset.exists_isDifferenceSet_zmod_one_add_sq`,
  `Finset.exists_isTwoBlockDifferenceFamily_koukouvinos_of_or_le_one`,
  `Finset.exists_isTwoBlockDifferenceFamily_koukouvinos`,
  `Finset.dOptimalDifferenceFamilyConjectureAt_koukouvinos`.
- `Finset.isTwoBlockDifferenceFamily_zmod_seven_koukouvinos`,
  `Finset.isTwoBlockDifferenceFamily_zmod_thirteen_koukouvinos`,
  `Finset.not_isDifferenceSet_fortyThree_seven_one`.

## References

* Dragomir Ž. Djoković, *A few new orders for D-optimal matrices*, arXiv:2210.03931 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace Finset

section PlanarSumSets

/-- Distinct pairwise sums `{a + b | a ∈ D, b ∈ D, a ≠ b}` of a finite subset `D`. -/
def planarDistinctSums {G : Type*} [Add G] [DecidableEq G] (D : Finset G) : Finset G :=
  D.offDiag.image fun p ↦ p.1 + p.2

lemma planarDistinctSums_def {G : Type*} [Add G] [DecidableEq G] (D : Finset G) :
    planarDistinctSums D = D.offDiag.image fun p ↦ p.1 + p.2 := by rfl

@[simp, grind =]
lemma mem_planarDistinctSums_iff {G : Type*} [Add G] [DecidableEq G] {D : Finset G} {g : G} :
    g ∈ planarDistinctSums D ↔ ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ a + b = g := by
  simp only [planarDistinctSums_def, mem_image, mem_offDiag, Prod.exists]; tauto

/-- Doubled elements `{a + a | a ∈ D}` of a finite subset `D`. -/
def planarDoubles {G : Type*} [Add G] [DecidableEq G] (D : Finset G) : Finset G :=
  D.image fun a ↦ a + a

lemma planarDoubles_def {G : Type*} [Add G] [DecidableEq G] (D : Finset G) :
    planarDoubles D = D.image fun a ↦ a + a := by rfl

@[simp, grind =]
lemma mem_planarDoubles_iff {G : Type*} [Add G] [DecidableEq G] {D : Finset G} {g : G} :
    g ∈ planarDoubles D ↔ ∃ a ∈ D, a + a = g := by
  simp only [planarDoubles_def, mem_image]

/-- In an additive monoid, `planarDoubles D` coincides with `D.image (2 • ·)`. -/
theorem planarDoubles_eq_image_two_nsmul {G : Type*} [AddMonoid G] [DecidableEq G]
    (D : Finset G) : planarDoubles D = D.image (2 • ·) := by
  rw [planarDoubles_def]; congr 1; ext a; exact (two_nsmul a).symm

/-- Elements of `G` not representable as `a + b` for any `a, b ∈ D`. -/
def planarNonSums {G : Type*} [Add G] [Fintype G] [DecidableEq G] (D : Finset G) : Finset G :=
  (planarDistinctSums D ∪ planarDoubles D)ᶜ

lemma planarNonSums_def {G : Type*} [Add G] [Fintype G] [DecidableEq G] (D : Finset G) :
    planarNonSums D = (planarDistinctSums D ∪ planarDoubles D)ᶜ := by rfl

@[simp, grind =]
lemma mem_planarNonSums_iff {G : Type*} [Add G] [Fintype G] [DecidableEq G]
    {D : Finset G} {g : G} :
    g ∈ planarNonSums D ↔ ∀ a ∈ D, ∀ b ∈ D, a + b ≠ g := by
  rw [planarNonSums_def, mem_compl, mem_union, mem_planarDistinctSums_iff, mem_planarDoubles_iff]
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h u ↦ ?_⟩
  · by_cases hne : a = b
    · subst hne; exact h (Or.inr ⟨a, ha, hab⟩)
    · exact h (Or.inl ⟨a, ha, b, hb, hne, hab⟩)
  · rcases u with ⟨a, ha, b, hb, _, hab⟩ | ⟨a, ha, hab⟩
    · exact h a ha b hb hab
    · exact h a ha a ha hab

/-- The union `planarDistinctSums D ∪ planarDoubles D` equals all pairwise sums from `D ×ˢ D`. -/
theorem planarDistinctSums_union_planarDoubles {G : Type*} [Add G] [DecidableEq G]
    (D : Finset G) :
    planarDistinctSums D ∪ planarDoubles D = (D ×ˢ D).image fun p ↦ p.1 + p.2 := by
  ext g
  simp only [mem_union, mem_planarDistinctSums_iff, mem_planarDoubles_iff, mem_image,
    mem_product, Prod.exists]
  refine ⟨?_, fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ?_⟩
  · rintro (⟨a, ha, b, hb, _, hab⟩ | ⟨a, ha, hab⟩)
    · exact ⟨a, b, ⟨ha, hb⟩, hab⟩
    · exact ⟨a, a, ⟨ha, ha⟩, hab⟩
  · by_cases hne : a = b
    · subst hne; exact Or.inr ⟨a, ha, hab⟩
    · exact Or.inl ⟨a, ha, b, hb, hne, hab⟩

/-- `planarDistinctSums D` and `planarNonSums D` are disjoint. -/
theorem disjoint_planarDistinctSums_planarNonSums {G : Type*} [Add G] [Fintype G]
    [DecidableEq G] (D : Finset G) : Disjoint (planarDistinctSums D) (planarNonSums D) := by
  rw [planarNonSums_def]; exact disjoint_compl_right.mono_left subset_union_left

/-- `planarDoubles D` and `planarNonSums D` are disjoint. -/
theorem disjoint_planarDoubles_planarNonSums {G : Type*} [Add G] [Fintype G]
    [DecidableEq G] (D : Finset G) : Disjoint (planarDoubles D) (planarNonSums D) := by
  rw [planarNonSums_def]; exact disjoint_compl_right.mono_left subset_union_right

/-- Additive group isomorphisms commute with `Finset.planarDistinctSums`. -/
theorem planarDistinctSums_map_addEquiv {G H : Type*} [AddGroup G] [DecidableEq G]
    [AddGroup H] [DecidableEq H] (e : G ≃+ H) (D : Finset G) :
    planarDistinctSums (D.map e.toEmbedding) = (planarDistinctSums D).map e.toEmbedding := by
  ext y
  simp only [mem_planarDistinctSums_iff, mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, fun h ↦ hne (congrArg e.toEmbedding h), rfl⟩, map_add e a b⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hne, rfl⟩, rfl⟩
    refine ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, e.injective.ne hne, ?_⟩
    exact (map_add e a b).symm

/-- Additive group isomorphisms commute with `Finset.planarDoubles`. -/
theorem planarDoubles_map_addEquiv {G H : Type*} [AddGroup G] [DecidableEq G]
    [AddGroup H] [DecidableEq H] (e : G ≃+ H) (D : Finset G) :
    planarDoubles (D.map e.toEmbedding) = (planarDoubles D).map e.toEmbedding := by
  ext y
  simp only [mem_planarDoubles_iff, mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a + a, ⟨a, ha, rfl⟩, map_add e a a⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, (map_add e a a).symm⟩

/-- Additive group isomorphisms commute with `Finset.planarNonSums`. -/
theorem planarNonSums_map_addEquiv {G H : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) (D : Finset G) :
    planarNonSums (D.map e.toEmbedding) = (planarNonSums D).map e.toEmbedding := by
  ext y
  simp only [mem_planarNonSums_iff, mem_map]
  constructor
  · intro hy
    refine ⟨e.symm y, fun a ha b hb hab ↦ hy (e a) ⟨a, ha, rfl⟩ (e b) ⟨b, hb, rfl⟩ ?_,
      e.apply_symm_apply y⟩
    rw [← map_add e a b, hab, e.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hx a ha b hb (e.injective (by rw [map_add]; exact hab))

end PlanarSumSets

section SumFibersAndCardinalities

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Sidon sum-uniqueness for an abelian `(v, k, 1)`-difference set `D`: any equality
`a₁ + b₁ = a₂ + b₂` with `a₁, b₁, a₂, b₂ ∈ D` forces `(a₁, b₁) = (a₂, b₂)` or
`(a₁, b₁) = (b₂, a₂)`. -/
theorem IsDifferenceSet.eq_or_swap_of_add_eq {v k : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k 1) {a₁ b₁ a₂ b₂ : G}
    (ha₁ : a₁ ∈ D) (hb₁ : b₁ ∈ D) (ha₂ : a₂ ∈ D) (hb₂ : b₂ ∈ D) (hsum : a₁ + b₁ = a₂ + b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  by_cases ha : a₁ = a₂
  · subst ha; exact Or.inl ⟨rfl, add_left_cancel hsum⟩
  · have hsub : a₁ - a₂ = b₂ - b₁ := by
      calc a₁ - a₂ = (a₁ + b₁) - (a₂ + b₁) := by abel
        _ = (a₂ + b₂) - (a₂ + b₁) := by rw [hsum]
        _ = b₂ - b₁ := by abel
    have hb : b₂ ≠ b₁ := fun h ↦ ha (sub_eq_zero.mp (by rw [hsub, h, sub_self]))
    have hinj := hD.injOn_sub_of_one (mem_coe.mpr (mem_offDiag.mpr ⟨ha₁, ha₂, ha⟩))
      (mem_coe.mpr (mem_offDiag.mpr ⟨hb₂, hb₁, hb⟩))
      (show (fun p : G × G ↦ p.1 - p.2) (a₁, a₂) = (fun p : G × G ↦ p.1 - p.2) (b₂, b₁) from hsub)
    exact Or.inr ⟨congrArg Prod.fst hinj, (congrArg Prod.snd hinj).symm⟩

/-- For any abelian `(v, k, 1)`-difference set `D`, `planarDistinctSums D` and `planarDoubles D`
are disjoint. -/
theorem IsDifferenceSet.disjoint_planarDistinctSums_planarDoubles {v k : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k 1) : Disjoint (planarDistinctSums D) (planarDoubles D) := by
  rw [disjoint_left]; intro g hg₁ hg₂
  rcases mem_planarDistinctSums_iff.mp hg₁ with ⟨a, ha, b, hb, hne, rfl⟩
  rcases mem_planarDoubles_iff.mp hg₂ with ⟨c, hc, hcc⟩
  rcases hD.eq_or_swap_of_add_eq ha hb hc hc hcc.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact hne rfl

private lemma coprime_two_one_add_sq (q : ℕ) : Nat.Coprime 2 (1 + q + q ^ 2) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  rcases Nat.even_mul_succ_self q with ⟨m, hm⟩
  have heq : 1 + q + q ^ 2 = 2 * m + 1 := by
    calc 1 + q + q ^ 2 = q * (q + 1) + 1 := by ring
      _ = (m + m) + 1 := by rw [hm]
      _ = 2 * m + 1 := by ring
  omega

/-- If `D ⊆ G` is a `(1 + q + q ^ 2, q + 1, 1)`-difference set, then `planarDoubles D` is also a
`(1 + q + q ^ 2, q + 1, 1)`-difference set. -/
theorem IsDifferenceSet.isDifferenceSet_planarDoubles {q : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1) :
    (planarDoubles D).IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1 := by
  rw [planarDoubles_eq_image_two_nsmul]
  exact hD.image_nsmul (hD.card_group ▸ coprime_two_one_add_sq q)

/-- Cardinality `#(planarDoubles D) = q + 1` for a `(1 + q + q ^ 2, q + 1, 1)`-difference set. -/
theorem IsDifferenceSet.card_planarDoubles {q : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1) :
    #(planarDoubles D) = q + 1 := hD.isDifferenceSet_planarDoubles.card

private def sumRepCount {H : Type*} [Add H] [DecidableEq H] (D : Finset H) (g : H) : ℕ :=
  #((D ×ˢ D).filter fun p ↦ p.1 + p.2 = g)

private lemma sumRepCount_eq_ite {v k : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k 1) (g : G) :
    sumRepCount D g =
      if g ∈ planarDistinctSums D then 2 else if g ∈ planarDoubles D then 1 else 0 := by
  split_ifs with hg₁ hg₂
  · rcases mem_planarDistinctSums_iff.mp hg₁ with ⟨a, ha, b, hb, hne, rfl⟩
    have hfilt : ((D ×ˢ D).filter fun p ↦ p.1 + p.2 = a + b) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨hx, hy⟩, hsum⟩ ↦ hD.eq_or_swap_of_add_eq hx hy ha hb hsum, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨ha, hb⟩, rfl⟩
      · exact ⟨⟨hb, ha⟩, add_comm x y⟩
    rw [sumRepCount, hfilt, card_pair (fun h ↦ hne (Prod.mk.inj h).1)]
  · rcases mem_planarDoubles_iff.mp hg₂ with ⟨a, ha, rfl⟩
    have hfilt : ((D ×ˢ D).filter fun p ↦ p.1 + p.2 = a + a) = {(a, a)} := by
      ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨hx, hy⟩, hsum⟩ ↦ ?_,
        fun h ↦ by rcases h with ⟨rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩⟩
      rcases hD.eq_or_swap_of_add_eq hx hy ha ha hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨rfl, rfl⟩
    rw [sumRepCount, hfilt, card_singleton]
  · have hg₃ : g ∈ planarNonSums D := by
      rw [planarNonSums_def, mem_compl, mem_union]; push Not; exact ⟨hg₁, hg₂⟩
    rw [sumRepCount, filter_eq_empty_iff.mpr, card_empty]
    rintro ⟨x, y⟩ hxy; rw [mem_product] at hxy
    exact mem_planarNonSums_iff.mp hg₃ x hxy.1 y hxy.2

private lemma sum_sumRepCount (D : Finset G) :
    ∑ g : G, sumRepCount D g = #D * #D := by
  have hpart := card_eq_sum_card_fiberwise (f := fun p : G × G ↦ p.1 + p.2)
    (s := D ×ˢ D) (t := (univ : Finset G)) (fun _ _ ↦ mem_univ _)
  rw [card_product] at hpart; simpa [sumRepCount] using hpart.symm

/-- Cardinality `#(planarDistinctSums D) = q * (q + 1) / 2` for any
`(1 + q + q ^ 2, q + 1, 1)`-difference set `D`. -/
theorem IsDifferenceSet.card_planarDistinctSums {q : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1) :
    #(planarDistinctSums D) = q * (q + 1) / 2 := by
  have hsum := sum_sumRepCount D; rw [hD.card] at hsum
  have hdisj := hD.disjoint_planarDistinctSums_planarDoubles
  have hsplit :
      (∑ g : G, sumRepCount D g) = 2 * #(planarDistinctSums D) + #(planarDoubles D) := by
    simp only [sumRepCount_eq_ite hD]
    have hterm : ∀ g : G,
        (if g ∈ planarDistinctSums D then 2 else if g ∈ planarDoubles D then 1 else 0) =
        2 * (if g ∈ planarDistinctSums D then 1 else 0) +
          (if g ∈ planarDoubles D then 1 else 0) := fun g ↦ by
      by_cases h₁ : g ∈ planarDistinctSums D
      · simp [h₁, disjoint_left.mp hdisj h₁]
      · simp [h₁]
    simp only [hterm, sum_add_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter,
      Nat.cast_id]
  rw [hsplit, hD.card_planarDoubles] at hsum
  have hev := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self q)
  have hsq : (q + 1) * (q + 1) = q * (q + 1) + (q + 1) := by ring
  omega

private lemma two_mul_choose_sub (q : ℕ) : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
  rcases q with _ | m
  · simp
  · simpa [Nat.mul_comm] using Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)

/-- Cardinality `#(planarNonSums D) = q * (q - 1) / 2` for any
`(1 + q + q ^ 2, q + 1, 1)`-difference set `D`. -/
theorem IsDifferenceSet.card_planarNonSums {q : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1) :
    #(planarNonSums D) = q * (q - 1) / 2 := by
  have hdisj := hD.disjoint_planarDistinctSums_planarDoubles
  have hunion : #(planarDistinctSums D ∪ planarDoubles D) = q * (q + 1) / 2 + (q + 1) := by
    rw [card_union_of_disjoint hdisj, hD.card_planarDistinctSums, hD.card_planarDoubles]
  have hle : #(planarDistinctSums D ∪ planarDoubles D) ≤ 1 + q + q ^ 2 := by
    simpa only [hD.card_group] using card_le_univ (planarDistinctSums D ∪ planarDoubles D)
  rw [planarNonSums_def, card_compl, hD.card_group, hunion]
  have hev₁ := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self q)
  have hev₂ := two_mul_choose_sub q
  have hpoly : q * (q + 1) + q * (q - 1) + 2 * (q + 1) = 2 * (1 + q + q ^ 2) := by
    rcases q with _ | m <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
  omega

end SumFibersAndCardinalities

section MainDifferenceFamily

private lemma sum_card_filter_mul_card_filter {α H : Type*} [Fintype H]
    [DecidableEq H] (S : Finset α) (f₁ f₂ : α → H) (op : H → H) :
    ∑ g : H, #(S.filter fun x ↦ f₁ x = g) * #(S.filter fun y ↦ f₂ y = op g) =
      #((S ×ˢ S).filter fun p ↦ f₂ p.2 = op (f₁ p.1)) := by
  classical
  simp_rw [← card_product]
  rw [← card_biUnion (fun g₁ _ g₂ _ hne ↦ disjoint_left.mpr fun p hp₁ hp₂ ↦
    hne ((mem_filter.mp (mem_product.mp hp₁).1).2.symm.trans
      (mem_filter.mp (mem_product.mp hp₂).1).2))]
  congr 1; ext ⟨x, y⟩; simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_filter]
  exact ⟨fun ⟨_, ⟨hx, rfl⟩, hy, hfy⟩ ↦ ⟨⟨hx, hy⟩, hfy⟩,
    fun ⟨⟨hx, hy⟩, hfy⟩ ↦ ⟨f₁ x, ⟨hx, rfl⟩, hy, hfy⟩⟩

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private lemma sum_sumRepCount_mul_sub_eq (D : Finset G) (d : G) :
    ∑ g : G, sumRepCount D g * sumRepCount D (g - d) =
      ∑ u : G, addDiffCount D D u * addDiffCount D D (d - u) := by
  simp only [sumRepCount, addDiffCount_eq_card_filter_sub]
  rw [sum_card_filter_mul_card_filter (D ×ˢ D) (fun p ↦ p.1 + p.2) (fun p ↦ p.1 + p.2)
      (fun g ↦ g - d),
    sum_card_filter_mul_card_filter (D ×ˢ D) (fun p ↦ p.1 - p.2) (fun p ↦ p.1 - p.2)
      (fun u ↦ d - u)]
  refine card_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_ ?_
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp
    rw [mem_filter, mem_product, mem_product, mem_product] at hp ⊢
    rcases hp with ⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, heq⟩; dsimp only at heq ha₁ hb₁ ha₂ hb₂ ⊢
    refine ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, ?_⟩
    have hd_eq : (a₁ + b₁) - (a₂ + b₂) = d :=
      sub_eq_iff_eq_add.mpr ((eq_sub_iff_add_eq.mp heq).symm.trans (add_comm _ _))
    calc b₁ - b₂ = (a₁ + b₁) - (a₂ + b₂) - (a₁ - a₂) := by abel
      _ = d - (a₁ - a₂) := by rw [hd_eq]
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _ ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ _ h
    injection h with h₁ h₂; injection h₁ with ha₁ ha₂; injection h₂ with hb₁ hb₂
    subst ha₁ hb₁ ha₂ hb₂; rfl
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp
    rw [mem_filter, mem_product, mem_product, mem_product] at hp
    rcases hp with ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, heq⟩; dsimp only at heq ha₁ ha₂ hb₁ hb₂
    refine ⟨((a₁, b₁), (a₂, b₂)), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨ha₁, hb₁⟩, mem_product.mpr ⟨ha₂, hb₂⟩⟩, ?_⟩, rfl⟩
    dsimp only; calc a₂ + b₂ = a₁ + b₁ - ((a₁ - a₂) + (b₁ - b₂)) := by abel
      _ = a₁ + b₁ - d := by rw [heq, add_sub_cancel]

private lemma sum_addDiffCount_conv_planar {q : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1) {d : G} (hd : d ≠ 0) :
    ∑ u : G, addDiffCount D D u * addDiffCount D D (d - u) = 1 + 3 * q + q ^ 2 := by
  have h1lt : 1 < Fintype.card G := Fintype.one_lt_card_iff.mpr ⟨d, 0, hd⟩
  have hq1 : 1 ≤ q := by rw [hD.card_group] at h1lt; nlinarith
  have hd_diff : ∀ x : G, x ≠ 0 → addDiffCount D D x = 1 :=
    (isDifferenceSet_iff_addDiffCount.mp hD).2.2
  set f : G → ℕ := fun u ↦ addDiffCount D D u * addDiffCount D D (d - u)
  rw [← add_sum_erase univ f (mem_univ (0 : G)),
    ← add_sum_erase (univ.erase 0) f (mem_erase.mpr ⟨hd, mem_univ d⟩)]
  have hf0 : f 0 = q + 1 := by
    simp only [f, addDiffCount_self_zero, hD.card, sub_zero, hd_diff d hd, mul_one]
  have hfd : f d = q + 1 := by
    simp only [f, hd_diff d hd, sub_self, addDiffCount_self_zero, hD.card, one_mul]
  have hf_rest : ∑ u ∈ (univ.erase 0).erase d, f u = 1 + q + q ^ 2 - 2 := by
    have hcongr : ∀ u ∈ (univ.erase 0).erase d, f u = 1 := fun u hu ↦ by
      rcases mem_erase.mp hu with ⟨hud, hu0⟩
      simp only [f, hd_diff u (mem_erase.mp hu0).1,
        hd_diff (d - u) (sub_ne_zero.mpr (Ne.symm hud)), mul_one]
    rw [sum_congr rfl hcongr, sum_const, card_erase_of_mem (mem_erase.mpr ⟨hd, mem_univ d⟩),
      card_erase_of_mem (mem_univ (0 : G)), card_univ, hD.card_group, smul_eq_mul, mul_one]; omega
  rw [hf0, hfd, hf_rest]; omega

private lemma sum_ind_mul_sub (A : Finset G) (d : G) :
    (∑ g : G, (if g ∈ A then (1 : ℤ) else 0) * (if g - d ∈ A then 1 else 0)) =
      (addDiffCount A A d : ℤ) := by
  have hmul : ∀ g : G,
      (if g ∈ A then (1 : ℤ) else 0) * (if g - d ∈ A then 1 else 0) =
        if g ∈ A ∧ g - d ∈ A then 1 else 0 := fun g ↦ by
    by_cases h₁ : g ∈ A <;> by_cases h₂ : g - d ∈ A <;> simp [h₁, h₂]
  simp only [hmul, sum_boole]; rw [addDiffCount_eq_card_filter_sub_mem]; congr 2; ext g; simp

private lemma sum_centered_sumRepCount_eq_zero {q : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1) {d : G} (hd : d ≠ 0) :
    (∑ g : G, ((sumRepCount D g : ℤ) - 1) * ((sumRepCount D (g - d) : ℤ) - 1)) = 0 := by
  have hexp : ∀ g : G,
      ((sumRepCount D g : ℤ) - 1) * ((sumRepCount D (g - d) : ℤ) - 1) =
        ((sumRepCount D g * sumRepCount D (g - d) : ℕ) : ℤ) -
          (sumRepCount D g : ℤ) - (sumRepCount D (g - d) : ℤ) + 1 := fun _ ↦ by
    push_cast; ring
  simp only [hexp, sum_add_distrib, sum_sub_distrib, ← Nat.cast_sum]
  have hshift : (∑ g : G, sumRepCount D (g - d)) = ∑ g : G, sumRepCount D g :=
    Fintype.sum_equiv (Equiv.subRight d) _ (fun u ↦ sumRepCount D u) fun _ ↦ rfl
  rw [sum_sumRepCount_mul_sub_eq, sum_addDiffCount_conv_planar hD hd, hshift,
    sum_sumRepCount, hD.card, sum_const, card_univ, hD.card_group, Int.nsmul_eq_mul, mul_one]
  push_cast; ring

private lemma sum_one_sub_planarDoubles_eq {q : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1) {d : G} (hd : d ≠ 0) :
    (∑ g : G, (1 - if g ∈ planarDoubles D then (1 : ℤ) else 0) *
      (1 - if g - d ∈ planarDoubles D then (1 : ℤ) else 0)) = (q : ℤ) * ((q : ℤ) - 1) := by
  set T := planarDoubles D; have hT := hD.isDifferenceSet_planarDoubles
  have hexp : ∀ g : G,
      (1 - if g ∈ T then (1 : ℤ) else 0) * (1 - if g - d ∈ T then (1 : ℤ) else 0) =
        1 - (if g ∈ T then (1 : ℤ) else 0) - (if g - d ∈ T then (1 : ℤ) else 0) +
          (if g ∈ T then (1 : ℤ) else 0) * (if g - d ∈ T then (1 : ℤ) else 0) := fun _ ↦ by ring
  simp only [hexp, sum_add_distrib, sum_sub_distrib]
  have hs₁ : (∑ g : G, if g ∈ T then (1 : ℤ) else 0) = (q + 1 : ℤ) := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter, hT.card]; push_cast; rfl
  have hs₂ : (∑ g : G, if g - d ∈ T then (1 : ℤ) else 0) = (q + 1 : ℤ) :=
    (Fintype.sum_equiv (Equiv.subRight d) _ (fun u ↦ if u ∈ T then (1 : ℤ) else 0)
      fun _ ↦ rfl).trans hs₁
  rw [hs₁, hs₂, sum_ind_mul_sub T d, (isDifferenceSet_iff_addDiffCount.mp hT).2.2 d hd,
    sum_const, card_univ, hD.card_group, Int.nsmul_eq_mul, mul_one]
  push_cast; ring

/-- **Planar conic-sum construction of D-optimal two-block difference families** (Spence 1975;
Xia and Liu 1991; Koukouvinos, Kounias, and Seberry 1991): for every `(1 + q + q ^ 2, q + 1, 1)`
difference set `D` in a finite additive commutative group `G`, the blocks `planarDistinctSums D`
and `planarNonSums D` form a
`(1 + q + q ^ 2; q * (q + 1) / 2, q * (q - 1) / 2; q * (q - 1) / 2)` two-block supplementary
difference family in `G`. -/
theorem IsDifferenceSet.isTwoBlockDifferenceFamily_planarDistinctSums {q : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1) :
    IsTwoBlockDifferenceFamily (1 + q + q ^ 2) (q * (q + 1) / 2)
      (q * (q - 1) / 2) (q * (q - 1) / 2) (planarDistinctSums D) (planarNonSums D) := by
  rw [isTwoBlockDifferenceFamily_iff]
  refine ⟨hD.card_group, hD.card_planarDistinctSums, hD.card_planarNonSums, fun d hd ↦ ?_⟩
  have h1lt : 1 < Fintype.card G := Fintype.one_lt_card_iff.mpr ⟨d, 0, hd⟩
  have hq1 : 1 ≤ q := by rw [hD.card_group] at h1lt; nlinarith
  set X := planarDistinctSums D; set T := planarDoubles D; set Y := planarNonSums D
  have hdisj := hD.disjoint_planarDistinctSums_planarDoubles
  have hnot_mem_Y_of_X : ∀ g : G, g ∈ X → g ∉ Y := fun g hg ↦
    disjoint_left.mp (disjoint_planarDistinctSums_planarNonSums D) hg
  have hnot_mem_Y_of_T : ∀ g : G, g ∈ T → g ∉ Y := fun g hg ↦
    disjoint_left.mp (disjoint_planarDoubles_planarNonSums D) hg
  have hind_sub : ∀ g : G,
      (if g ∈ X then (1 : ℤ) else 0) - (if g ∈ Y then 1 else 0) =
        (sumRepCount D g : ℤ) - 1 := fun g ↦ by
    have hrep := sumRepCount_eq_ite hD g
    by_cases hX : g ∈ X
    · have hY := hnot_mem_Y_of_X g hX; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hX hn)] at hrep
      simp only [hX, ↓reduceIte, hY, hrep]; norm_num
    · by_cases hT : g ∈ T
      · have hY := hnot_mem_Y_of_T g hT
        rw [ite_eq_right_iff.mpr (fun hx ↦ absurd hx hX),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hT hn)] at hrep
        simp only [hX, ↓reduceIte, hY, hrep]; norm_num
      · have hY : g ∈ Y := by
          dsimp only [Y]; rw [planarNonSums_def, mem_compl, mem_union]; push Not; exact ⟨hX, hT⟩
        rw [ite_eq_right_iff.mpr (fun hx ↦ absurd hx hX),
          ite_eq_right_iff.mpr (fun ht ↦ absurd ht hT)] at hrep
        simp only [hX, ↓reduceIte, hY, hrep]; norm_num
  have hind_add : ∀ g : G,
      (if g ∈ X then (1 : ℤ) else 0) + (if g ∈ Y then 1 else 0) =
        1 - (if g ∈ T then 1 else 0) := fun g ↦ by
    by_cases hX : g ∈ X
    · have hT : g ∉ T := disjoint_left.mp hdisj hX
      simp only [hX, ↓reduceIte, hnot_mem_Y_of_X g hX, hT]; norm_num
    · by_cases hT : g ∈ T
      · simp only [hX, ↓reduceIte, hnot_mem_Y_of_T g hT, hT]; norm_num
      · have hY : g ∈ Y := by
          dsimp only [Y]; rw [planarNonSums_def, mem_compl, mem_union]; push Not; exact ⟨hX, hT⟩
        simp only [hX, ↓reduceIte, hY, hT]; norm_num
  have hcomb : 2 * ((addDiffCount X X d : ℤ) + (addDiffCount Y Y d : ℤ)) =
      (q : ℤ) * ((q : ℤ) - 1) := by
    rw [← sum_ind_mul_sub X d, ← sum_ind_mul_sub Y d, ← sum_add_distrib, mul_sum]
    have hpt : ∀ g : G,
        2 * ((if g ∈ X then (1 : ℤ) else 0) * (if g - d ∈ X then 1 else 0) +
          (if g ∈ Y then (1 : ℤ) else 0) * (if g - d ∈ Y then 1 else 0)) =
        ((sumRepCount D g : ℤ) - 1) * ((sumRepCount D (g - d) : ℤ) - 1) +
          (1 - if g ∈ T then (1 : ℤ) else 0) *
            (1 - if g - d ∈ T then (1 : ℤ) else 0) := fun g ↦ by
      rw [← hind_sub g, ← hind_sub (g - d), ← hind_add g, ← hind_add (g - d)]; ring
    simp only [hpt, sum_add_distrib]
    rw [sum_centered_sumRepCount_eq_zero hD hd, zero_add]
    exact sum_one_sub_planarDoubles_eq hD hd
  have hnat_eq : 2 * (addDiffCount X X d + addDiffCount Y Y d) = q * (q - 1) := by
    have hcast : ((q * (q - 1) : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
    rw [← hcast] at hcomb; exact_mod_cast hcomb
  have hev := two_mul_choose_sub q; omega

/-- Koukouvinos parameters `(1 + q + q ^ 2, q * (q + 1) / 2, q * (q - 1) / 2, q * (q - 1) / 2)`
are the `y = 0` normalized D-optimal difference-family parameters `dOptimalParamOfPair q 0`. -/
theorem isNormalizedDOptimalDFParamSet_koukouvinos (q : ℕ) :
    IsNormalizedDOptimalDFParamSet (1 + q + q ^ 2) (q * (q + 1) / 2)
      (q * (q - 1) / 2) (q * (q - 1) / 2) := by
  simpa only [dOptimalParamOfPair_zero_right] using
    isNormalizedDOptimalDFParamSet_dOptimalParamOfPair (Nat.zero_le q)

/-- `{±1}` Cayley Gram identity `A * Aᵀ + B * Bᵀ = (2v - 2) • 1 + 2 • J` for the blocks
`A = cayleyPmOneMatrix (planarDistinctSums D)` and `B = cayleyPmOneMatrix (planarNonSums D)` of a
`(1 + q + q ^ 2, q + 1, 1)`-difference set `D`. -/
theorem IsDifferenceSet.cayleyPmOneMatrix_gram_planarDistinctSums {q : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1) :
    Matrix.cayleyPmOneMatrix (planarDistinctSums D) *
        (Matrix.cayleyPmOneMatrix (planarDistinctSums D))ᵀ +
      Matrix.cayleyPmOneMatrix (planarNonSums D) *
        (Matrix.cayleyPmOneMatrix (planarNonSums D))ᵀ =
      (2 * ((1 + q + q ^ 2 : ℕ) : ℤ) - 2) • (1 : Matrix G G ℤ) +
        2 • Matrix.of fun _ _ ↦ (1 : ℤ) := by
  have hparam := isDOptimalDFParamSet_iff.mp
    (isNormalizedDOptimalDFParamSet_iff.mp (isNormalizedDOptimalDFParamSet_koukouvinos q)).1
  exact Matrix.cayleyPmOneMatrix_mul_transpose_add
    hD.isTwoBlockDifferenceFamily_planarDistinctSums hparam.2.2.2.2.1 hparam.2.2.2.2.2

end MainDifferenceFamily

section CyclicSingerSeries

/-- For every `q : ℕ` with `IsPrimePow q ∨ q ≤ 1`, `ZMod (1 + q + q ^ 2)` contains a cyclic
`(1 + q + q ^ 2, q + 1, 1)`-difference set. -/
theorem exists_isDifferenceSet_zmod_one_add_sq {q : ℕ} (hq : IsPrimePow q ∨ q ≤ 1) :
    ∃ D : Finset (ZMod (1 + q + q ^ 2)), D.IsDifferenceSet (1 + q + q ^ 2) (q + 1) 1 := by
  rcases hq with hpp | hle
  · rcases exists_isDifferenceSet_singer hpp with ⟨D, hD⟩
    have heq : q ^ 2 + q + 1 = 1 + q + q ^ 2 := by ring
    let e := (ZMod.ringEquivCongr heq).toAddEquiv
    have hmap := e.isDifferenceSet_map hD
    exact ⟨D.map e.toEmbedding, by simpa only [heq] using hmap⟩
  · interval_cases q
    · refine ⟨{0}, ?_⟩; rw [isDifferenceSet_iff, ZMod.card]; decide
    · refine ⟨{0, 1}, ?_⟩; rw [isDifferenceSet_iff, ZMod.card]; decide

/-- For every `q : ℕ` with `IsPrimePow q ∨ q ≤ 1`, there exist blocks
`X, Y ⊆ ZMod (1 + q + q ^ 2)` forming a
`(1 + q + q ^ 2; q * (q + 1) / 2, q * (q - 1) / 2; q * (q - 1) / 2)` two-block supplementary
difference family. -/
theorem exists_isTwoBlockDifferenceFamily_koukouvinos_of_or_le_one {q : ℕ}
    (hq : IsPrimePow q ∨ q ≤ 1) :
    ∃ X Y : Finset (ZMod (1 + q + q ^ 2)),
      IsTwoBlockDifferenceFamily (1 + q + q ^ 2) (q * (q + 1) / 2)
        (q * (q - 1) / 2) (q * (q - 1) / 2) X Y := by
  rcases exists_isDifferenceSet_zmod_one_add_sq hq with ⟨D, hD⟩
  exact ⟨planarDistinctSums D, planarNonSums D, hD.isTwoBlockDifferenceFamily_planarDistinctSums⟩

/-- **Koukouvinos–Kounias–Seberry cyclic D-optimal difference-family series**: for every prime
power `q`, `ZMod (1 + q + q ^ 2)` admits a two-block supplementary difference family with
parameters `(1 + q + q ^ 2; q * (q + 1) / 2, q * (q - 1) / 2; q * (q - 1) / 2)`. -/
theorem exists_isTwoBlockDifferenceFamily_koukouvinos {q : ℕ} (hq : IsPrimePow q) :
    ∃ X Y : Finset (ZMod (1 + q + q ^ 2)),
      IsTwoBlockDifferenceFamily (1 + q + q ^ 2) (q * (q + 1) / 2)
        (q * (q - 1) / 2) (q * (q - 1) / 2) X Y :=
  exists_isTwoBlockDifferenceFamily_koukouvinos_of_or_le_one (Or.inl hq)

/-- Resolution of `Finset.DOptimalDifferenceFamilyConjectureAt` on the borderline `y = 0` series
`dOptimalParamOfPair q 0` whenever `IsPrimePow q ∨ q ≤ 1`. -/
theorem dOptimalDifferenceFamilyConjectureAt_koukouvinos {q : ℕ} (hq : IsPrimePow q ∨ q ≤ 1) :
    DOptimalDifferenceFamilyConjectureAt (1 + q + q ^ 2) (q * (q + 1) / 2)
      (q * (q - 1) / 2) (q * (q - 1) / 2) := by
  rw [dOptimalDifferenceFamilyConjectureAt_iff]; intro _
  have : NeZero (1 + q + q ^ 2) := ⟨by positivity⟩
  rcases exists_isTwoBlockDifferenceFamily_koukouvinos_of_or_le_one hq with ⟨X, Y, hXY⟩
  exact ⟨ZMod (1 + q + q ^ 2), inferInstance, inferInstance, inferInstance, X, Y, hXY⟩

end CyclicSingerSeries

section WitnessesAndSharpness

/-- Concrete witness at `q = 2` (`v = 7`): from `D = {0, 1, 3} ⊆ ZMod 7`, the blocks
`planarDistinctSums D = {1, 3, 4}` and `planarNonSums D = {5}` form a `(7; 3, 1; 1)` two-block
difference family in `ZMod 7`. -/
theorem isTwoBlockDifferenceFamily_zmod_seven_koukouvinos :
    planarDistinctSums ({0, 1, 3} : Finset (ZMod 7)) = {1, 3, 4} ∧
      planarNonSums ({0, 1, 3} : Finset (ZMod 7)) = {5} ∧
      IsTwoBlockDifferenceFamily 7 3 1 1
        ({1, 3, 4} : Finset (ZMod 7)) ({5} : Finset (ZMod 7)) := by
  have hX : planarDistinctSums ({0, 1, 3} : Finset (ZMod 7)) = {1, 3, 4} := by decide
  have hY : planarNonSums ({0, 1, 3} : Finset (ZMod 7)) = {5} := by decide
  have hD : ({0, 1, 3} : Finset (ZMod 7)).IsDifferenceSet (1 + 2 + 2 ^ 2) (2 + 1) 1 :=
    isDifferenceSet_zero_one_three_zmod_seven
  refine ⟨hX, hY, ?_⟩; rw [← hX, ← hY]; exact hD.isTwoBlockDifferenceFamily_planarDistinctSums

/-- Concrete witness at `q = 3` (`v = 13`): from `D = {0, 1, 4, 6} ⊆ ZMod 13`, the blocks
`planarDistinctSums D = {1, 4, 5, 6, 7, 10}` and `planarNonSums D = {3, 9, 11}` form a
`(13; 6, 3; 3)` two-block difference family in `ZMod 13`. -/
theorem isTwoBlockDifferenceFamily_zmod_thirteen_koukouvinos :
    planarDistinctSums ({0, 1, 4, 6} : Finset (ZMod 13)) = {1, 4, 5, 6, 7, 10} ∧
      planarNonSums ({0, 1, 4, 6} : Finset (ZMod 13)) = {3, 9, 11} ∧
      IsTwoBlockDifferenceFamily 13 6 3 3
        ({1, 4, 5, 6, 7, 10} : Finset (ZMod 13)) ({3, 9, 11} : Finset (ZMod 13)) := by
  have hX : planarDistinctSums ({0, 1, 4, 6} : Finset (ZMod 13)) = {1, 4, 5, 6, 7, 10} := by
    decide
  have hY : planarNonSums ({0, 1, 4, 6} : Finset (ZMod 13)) = {3, 9, 11} := by decide
  have hD : ({0, 1, 4, 6} : Finset (ZMod 13)).IsDifferenceSet (1 + 3 + 3 ^ 2) (3 + 1) 1 :=
    isDifferenceSet_zero_one_four_six_zmod_thirteen
  refine ⟨hX, hY, ?_⟩; rw [← hX, ← hY]; exact hD.isTwoBlockDifferenceFamily_planarDistinctSums

private lemma even_card_of_involution_free {α : Type*} (T : Finset α)
    (φ : α → α) (hmem : ∀ x ∈ T, φ x ∈ T) (hinv : ∀ x ∈ T, φ (φ x) = x)
    (hne : ∀ x ∈ T, φ x ≠ x) : Even #T := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · set y := φ x; have hy : y ∈ T := hmem x hx; have hyx : y ≠ x := hne x hx
      let U := (T.erase y).erase x; have hx_er : x ∈ T.erase y := mem_erase.mpr ⟨hyx.symm, hx⟩
      have hcard : #U + 2 = #T := by
        have h1 : #U + 1 = #(T.erase y) := card_erase_add_one hx_er
        have h2 : #(T.erase y) + 1 = #T := card_erase_add_one hy
        omega
      have hsub : U ⊂ T := ssubset_iff_subset_ne.mpr
        ⟨(erase_subset x _).trans (erase_subset y T), fun h ↦ by rw [h] at hcard; omega⟩
      have hU_mem : ∀ z ∈ U, φ z ∈ U := fun z hz ↦ by
        rcases mem_erase.mp hz with ⟨hzx, hzy_mem⟩; rcases mem_erase.mp hzy_mem with ⟨hzy, hzT⟩
        refine mem_erase.mpr ⟨fun hφx ↦ hzy ?_, mem_erase.mpr ⟨fun hφy ↦ hzx ?_, hmem z hzT⟩⟩
        · rw [← hinv z hzT, hφx]
        · have hφφ := congrArg φ hφy; rwa [hinv z hzT, hinv x hx] at hφφ
      have hU_even := ih U hsub hU_mem (fun z hz ↦ hinv z (hsub.subset hz))
        (fun z hz ↦ hne z (hsub.subset hz))
      rw [← hcard]; exact hU_even.add ⟨1, rfl⟩

private def cayleyMod2 {G : Type*} [AddGroup G] [DecidableEq G] (S : Finset G) :
    Matrix G G (ZMod 2) :=
  Matrix.of fun i j ↦ if j - i ∈ S then 1 else 0

private lemma cayleyMod2_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcop : Nat.Coprime 2 (Fintype.card G)) (S : Finset G) :
    cayleyMod2 S ^ 2 = cayleyMod2 (S.image (2 • ·)) := by
  let e := AddEquiv.nsmulAddEquiv hcop; ext i j
  rw [sq, Matrix.mul_apply]; simp only [cayleyMod2, Matrix.of_apply]
  have hmul : ∀ k : G,
      (if k - i ∈ S then (1 : ZMod 2) else 0) * (if j - k ∈ S then 1 else 0) =
        if k - i ∈ S ∧ j - k ∈ S then 1 else 0 := fun k ↦ by
    by_cases h₁ : k - i ∈ S <;> by_cases h₂ : j - k ∈ S <;> simp [h₁, h₂]
  simp only [hmul, sum_boole]
  set T := univ.filter fun k : G ↦ k - i ∈ S ∧ j - k ∈ S
  set φ : G → G := fun k ↦ i + j - k; set k₀ : G := e.symm (i + j)
  have hk₀_two : 2 • k₀ = i + j := e.apply_symm_apply (i + j)
  have hφ_mem : ∀ k ∈ T, φ k ∈ T := fun k hk ↦ by
    rcases mem_filter.mp hk with ⟨_, h₁, h₂⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rwa [show φ k - i = j - k by simp only [φ]; abel]
    · rwa [show j - φ k = k - i by simp only [φ]; abel]
  have hφ_inv : ∀ k : G, φ (φ k) = k := fun k ↦ by simp only [φ]; abel
  have hφ_fix : ∀ k : G, φ k = k ↔ k = k₀ := fun k ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h2 : e k = i + j := by
        change 2 • k = i + j; rw [two_nsmul]; exact (sub_eq_iff_eq_add.mp h).symm
      exact e.injective (h2.trans (e.apply_symm_apply (i + j)).symm)
    · rintro rfl; apply sub_eq_iff_eq_add.mpr; rw [← two_nsmul, hk₀_two]
  have hT_er_even : Even #(T.erase k₀) := by
    refine even_card_of_involution_free (T.erase k₀) φ (fun k hk ↦ ?_)
      (fun k _ ↦ hφ_inv k) (fun k hk hfix ↦ (mem_erase.mp hk).1 ((hφ_fix k).mp hfix))
    rcases mem_erase.mp hk with ⟨hk_ne, hkT⟩
    refine mem_erase.mpr ⟨fun h ↦ hk_ne ?_, hφ_mem k hkT⟩
    rw [← hφ_inv k, h]; exact (hφ_fix k₀).mpr rfl
  have hmod2_zero : (#(T.erase k₀) : ZMod 2) = 0 := by
    rcases hT_er_even with ⟨m, hm⟩
    rw [hm, ← two_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hk₀_iff : k₀ ∈ T ↔ j - i ∈ S.image (2 • ·) := by
    have hjk₀ : j - k₀ = k₀ - i := by
      have hkk : k₀ + k₀ = i + j := by rwa [← two_nsmul]
      calc j - k₀ = (i + j) - k₀ - i := by abel
        _ = (k₀ + k₀) - k₀ - i := by rw [← hkk]
        _ = k₀ - i := by abel
    have h2sub : 2 • (k₀ - i) = j - i := by rw [nsmul_sub, hk₀_two, two_nsmul]; abel
    simp only [T, mem_filter, mem_univ, true_and, hjk₀, and_self, mem_image]
    exact ⟨fun h ↦ ⟨k₀ - i, h, h2sub⟩,
      fun ⟨a, ha, ha_eq⟩ ↦ e.injective (ha_eq.trans h2sub.symm) ▸ ha⟩
  split_ifs with hmem
  · have hcard : #T = #(T.erase k₀) + 1 := (card_erase_add_one (hk₀_iff.mpr hmem)).symm
    rw [hcard, Nat.cast_add, hmod2_zero, zero_add, Nat.cast_one]
  · have hk₀T : k₀ ∉ T := fun h ↦ hmem (hk₀_iff.mp h)
    rw [← erase_eq_of_notMem hk₀T, hmod2_zero]

private lemma cayleyMod2_pow_two_pow {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcop : Nat.Coprime 2 (Fintype.card G)) (S : Finset G) (m : ℕ) :
    cayleyMod2 S ^ (2 ^ m) = cayleyMod2 (S.image ((2 ^ m) • ·)) := by
  induction m with
  | zero => simp only [pow_zero, pow_one]; congr 1; ext x; simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, cayleyMod2_sq hcop, image_image]
    congr 2; ext x; dsimp only [Function.comp_apply]; rw [← mul_nsmul, mul_comm]

/-- Sharpness of `IsPrimePow q` at `q = 6` (`1 + 6 + 6 ^ 2 = 43`, `6 + 1 = 7`): no finite additive
commutative group `G` admits a `(43, 7, 1)`-difference set. -/
theorem not_isDifferenceSet_fortyThree_seven_one
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) :
    ¬ D.IsDifferenceSet 43 7 1 := by
  intro hD; have hcard : Fintype.card G = 43 := hD.card_group
  have hcop : Nat.Coprime 2 (Fintype.card G) := by rw [hcard]; decide
  have h43 : ∀ g : G, 43 • g = 0 := fun g ↦ by rw [← hcard]; exact card_nsmul_eq_zero
  set B := cayleyMod2 (Dᶜ)
  have hB128 : B ^ (2 ^ 7) = Bᵀ := by
    rw [cayleyMod2_pow_two_pow hcop (Dᶜ) 7]; ext i j
    simp only [B, cayleyMod2, Matrix.transpose_apply, Matrix.of_apply]
    have h128 : ∀ g : G, (2 ^ 7) • g = -g := fun g ↦ eq_neg_of_add_eq_zero_left (by
      rw [← succ_nsmul, show 2 ^ 7 + 1 = 3 * 43 by norm_num, mul_nsmul', h43, smul_zero])
    have himg : j - i ∈ Dᶜ.image ((2 ^ 7) • ·) ↔ i - j ∈ Dᶜ := by
      simp only [mem_image, h128]
      exact ⟨fun ⟨a, ha, ha_eq⟩ ↦ by rwa [show i - j = a by rw [← neg_sub j i, ← ha_eq, neg_neg]],
        fun hij ↦ ⟨i - j, hij, neg_sub i j⟩⟩
    by_cases h₂ : i - j ∈ Dᶜ
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (himg.mpr h₂) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h₂ hn)]
    · rw [ite_eq_right_iff.mpr (fun hm ↦ absurd (himg.mp hm) h₂),
        ite_eq_right_iff.mpr (fun hm ↦ absurd hm h₂)]
  have hB16384 : B ^ (2 ^ 14) = B := by
    rw [cayleyMod2_pow_two_pow hcop (Dᶜ) 14]
    have h16384 : ∀ g : G, (2 ^ 14) • g = g := fun g ↦ by
      rw [show (2 ^ 14 : ℕ) = 381 * 43 + 1 by norm_num, add_nsmul, mul_nsmul', h43, smul_zero,
        zero_add, one_nsmul]
    congr 1; ext g; simp only [mem_image, h16384]
    exact ⟨fun ⟨a, ha, ha_eq⟩ ↦ ha_eq ▸ ha, fun hg ↦ ⟨g, hg, rfl⟩⟩
  have hBBt : B * Bᵀ = 0 := by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [B, cayleyMod2, Matrix.transpose_apply, Matrix.of_apply]
    rw [Fintype.sum_equiv (Equiv.subRight j) _
      (fun u ↦ (if u - (i - j) ∈ Dᶜ then (1 : ZMod 2) else 0) * (if u ∈ Dᶜ then 1 else 0))
      fun k ↦ by rw [Equiv.subRight_apply, show k - j - (i - j) = k - i by abel]]
    have hmul : ∀ u : G,
        (if u - (i - j) ∈ Dᶜ then (1 : ZMod 2) else 0) * (if u ∈ Dᶜ then 1 else 0) =
          if u ∈ Dᶜ ∧ u - (i - j) ∈ Dᶜ then 1 else 0 := fun u ↦ by
      by_cases h₁ : u - (i - j) ∈ Dᶜ <;> by_cases h₂ : u ∈ Dᶜ <;> simp [h₁, h₂]
    simp only [hmul, sum_boole]
    have hfilt : #(univ.filter fun u : G ↦ u ∈ Dᶜ ∧ u - (i - j) ∈ Dᶜ) =
        addDiffCount Dᶜ Dᶜ (i - j) := by
      rw [addDiffCount_eq_card_filter_sub_mem]; congr 1; ext u; simp
    rw [hfilt]
    by_cases hij : i = j
    · subst hij; rw [sub_self, addDiffCount_self_zero, card_compl, hcard, hD.card]; decide
    · have hc := addDiffCount_compl_self_add_two_mul_card D (i - j)
      rw [hcard, hD.card,
        (isDifferenceSet_iff_addDiffCount.mp hD).2.2 (i - j) (sub_ne_zero.mpr hij)] at hc
      have h30 : addDiffCount Dᶜ Dᶜ (i - j) = 30 := by omega
      rw [h30]; decide
  have hB129 : B ^ 129 = 0 := by
    rw [show (129 : ℕ) = 1 + 2 ^ 7 by norm_num, pow_add, pow_one, hB128, hBBt]
  have hB0 : B = 0 := by
    rw [← hB16384, show (2 ^ 14 : ℕ) = 129 + 16255 by norm_num, pow_add, hB129, zero_mul]
  have hDc_card : #(Dᶜ) = 36 := by rw [card_compl, hcard, hD.card]
  rcases card_pos.mp (by omega : 0 < #(Dᶜ)) with ⟨x, hx⟩
  have h1 : B 0 x = 1 := by
    simp only [B, cayleyMod2, Matrix.of_apply, sub_zero, ite_eq_left_iff]
    intro hnx; exact absurd hx hnx
  rw [hB0, Matrix.zero_apply] at h1; exact one_ne_zero h1.symm

end WitnessesAndSharpness

end Finset
