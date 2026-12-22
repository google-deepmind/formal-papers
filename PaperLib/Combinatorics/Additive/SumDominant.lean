module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sum-Dominant (MSTD), Difference-Dominant (MDTS), and Balanced Sets in Groups

For a finite subset $A$ of a group $G$, the relative cardinalities of the product set $A \cdot A$
(written $A + A$ additively) and the quotient set $A / A = \{a_1 a_2^{-1} : a_1, a_2 \in A\}$
(written $A - A$ additively) partition finite subsets into three classes:

1. **Product-dominant / sum-dominant (MSTD) sets** (`Finset.IsMulDominant`,
   `Finset.IsSumDominant`): $|A / A| < |A \cdot A|$ (additively $|A - A| < |A + A|$).
2. **Quotient-dominant / difference-dominant (MDTS) sets** (`Finset.IsDivDominant`,
   `Finset.IsDiffDominant`): $|A \cdot A| < |A / A|$ (additively $|A + A| < |A - A|$).
3. **Balanced sets** (`Finset.IsMulDivBalanced`, `Finset.IsAddSubBalanced`):
   $|A \cdot A| = |A / A|$ (additively $|A + A| = |A - A|$).

We establish the trichotomy and mutual exclusion of the three classes, invariance under group
isomorphisms (and under translation and inversion in abelian groups), balancedness of all subsets of
size at most $1$ in arbitrary groups and size at most $2$ in abelian groups, the cardinality-indexed
and total counting functions `Group.mulDominantCardCount`, `Group.divDominantCardCount`,
`Group.mulDivBalancedCardCount`, `Group.mulDominantCount`, `Group.divDominantCount`, and
`Group.mulDivBalancedCount` (together with their additive counterparts), the pigeonhole theorem that
every subset $A \subseteq G$ with $|G| < 2|A|$ satisfies $A \cdot A = G = A / A$ and is therefore
balanced, classic integer and modular witnesses (including Conway's $8$-element sum-dominant subset
of $\mathbb{Z}$ and universal balancedness in $\mathbb{Z}/4\mathbb{Z}$), and the Miller--Vissuet
conjecture (`DihedralGroup.MillerVissuetConjecture`) verified on $D_6$ (`DihedralGroup 3`).

## Main declarations

* `Finset.IsMulDominant`, `Finset.IsSumDominant`, `Finset.IsDivDominant`, `Finset.IsDiffDominant`,
  `Finset.IsMulDivBalanced`, `Finset.IsAddSubBalanced`: sum/product-dominance,
  difference/quotient-dominance, and balancedness predicates with `_def` and `_iff` APIs.
* `Finset.isMulDominant_or_isMulDivBalanced_or_isDivDominant`,
  `Finset.isSumDominant_or_isAddSubBalanced_or_isDiffDominant`,
  `Finset.IsMulDominant.not_isDivDominant`, `Finset.IsMulDominant.not_isMulDivBalanced`,
  `Finset.IsDivDominant.not_isMulDivBalanced`: trichotomy and pairwise exclusion.
* `Finset.isMulDivBalanced_empty`, `Finset.isMulDivBalanced_singleton`,
  `Finset.isMulDivBalanced_of_card_le_one`, `Finset.isMulDivBalanced_of_card_le_two`,
  `Finset.isMulDominant_map_mulEquiv`, `Finset.isMulDominant_smul_finset`,
  `Finset.isMulDominant_inv`: small-set balancedness and structural invariances.
* `Finset.mul_self_eq_univ_of_card_lt_two_mul`, `Finset.div_self_eq_univ_of_card_lt_two_mul`,
  `Finset.isMulDivBalanced_of_card_lt_two_mul`: dense subsets exceeding half the group order cover
  $G$ under both $A \cdot A$ and $A / A$ and are balanced.
* `Group.mulDominantCardCount`, `Group.divDominantCardCount`, `Group.mulDivBalancedCardCount`,
  `Group.mulDominantCount`, `Group.divDominantCount`, `Group.mulDivBalancedCount` (and `AddGroup`
  additive versions): finite-group subset counts, `Fintype` filter characterizations, binomial
  partition identities, and vanishing for $2k > |G|$.
* `Finset.isSumDominant_conway`, `Finset.isDiffDominant_zero_one_three`,
  `ZMod.isAddSubBalanced_four`: classic MSTD/MDTS witnesses in $\mathbb{Z}$ and universal
  balancedness in $\mathbb{Z}/4\mathbb{Z}$.
* `DihedralGroup.MillerVissuetConjecture`, `DihedralGroup.millerVissuetConjecture_def`,
  `DihedralGroup.millerVissuetConjecture_iff`,
  `DihedralGroup.divDominantCount_lt_mulDominantCount_three`: the Miller--Vissuet conjecture for
  dihedral groups and its verification for $n = 3$.

## References

* Sagar Mandal, Neetu, *Exact and Asymptotic Counts of MSTD, MDTS, and Balanced Sets in Dicyclic
  Groups*, arXiv:2602.09073 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Pointwise

namespace Finset

/-! ### 1. MSTD, MDTS, and Balanced Set Predicates -/

section Group

variable {G : Type*} [Group G] [DecidableEq G]

/-- A finite subset `A` of a multiplicative group `G` is *product-dominant* (or an MSTD set in
multiplicative notation) if `#(A / A) < #(A * A)`. -/
@[to_additive IsSumDominant
/-- A finite subset `A` of an additive group `G` is *sum-dominant* (or a
more-sums-than-differences / MSTD set) if `#(A - A) < #(A + A)`. -/]
def IsMulDominant (A : Finset G) : Prop :=
  #(A / A) < #(A * A)

/-- Definitional unfolding of `Finset.IsMulDominant`. -/
@[to_additive isSumDominant_def /-- Definitional unfolding of `Finset.IsSumDominant`. -/]
theorem isMulDominant_def (A : Finset G) : A.IsMulDominant = (#(A / A) < #(A * A)) := by
  rfl

@[to_additive isSumDominant_iff]
theorem isMulDominant_iff {A : Finset G} : A.IsMulDominant ↔ #(A / A) < #(A * A) := by
  rfl

/-- Decidability of `Finset.IsMulDominant`. -/
@[to_additive instDecidablePredIsSumDominant /-- Decidability of `Finset.IsSumDominant`. -/]
instance instDecidablePredIsMulDominant : DecidablePred (IsMulDominant (G := G)) :=
  fun A ↦ inferInstanceAs (Decidable (#(A / A) < #(A * A)))

/-- A finite subset `A` of a multiplicative group `G` is *quotient-dominant* (or an MDTS set in
multiplicative notation) if `#(A * A) < #(A / A)`. -/
@[to_additive IsDiffDominant
/-- A finite subset `A` of an additive group `G` is *difference-dominant* (or a
more-differences-than-sums / MDTS set) if `#(A + A) < #(A - A)`. -/]
def IsDivDominant (A : Finset G) : Prop :=
  #(A * A) < #(A / A)

/-- Definitional unfolding of `Finset.IsDivDominant`. -/
@[to_additive isDiffDominant_def /-- Definitional unfolding of `Finset.IsDiffDominant`. -/]
theorem isDivDominant_def (A : Finset G) : A.IsDivDominant = (#(A * A) < #(A / A)) := by
  rfl

@[to_additive isDiffDominant_iff]
theorem isDivDominant_iff {A : Finset G} : A.IsDivDominant ↔ #(A * A) < #(A / A) := by
  rfl

/-- Decidability of `Finset.IsDivDominant`. -/
@[to_additive instDecidablePredIsDiffDominant /-- Decidability of `Finset.IsDiffDominant`. -/]
instance instDecidablePredIsDivDominant : DecidablePred (IsDivDominant (G := G)) :=
  fun A ↦ inferInstanceAs (Decidable (#(A * A) < #(A / A)))

/-- A finite subset `A` of a multiplicative group `G` is *product-quotient balanced* (or simply
*balanced*) if `#(A * A) = #(A / A)`. -/
@[to_additive
/-- A finite subset `A` of an additive group `G` is *sum-difference balanced* (or simply
*balanced*) if `#(A + A) = #(A - A)`. -/]
def IsMulDivBalanced (A : Finset G) : Prop :=
  #(A * A) = #(A / A)

/-- Definitional unfolding of `Finset.IsMulDivBalanced`. -/
@[to_additive /-- Definitional unfolding of `Finset.IsAddSubBalanced`. -/]
theorem isMulDivBalanced_def (A : Finset G) : A.IsMulDivBalanced = (#(A * A) = #(A / A)) := by
  rfl

@[to_additive]
theorem isMulDivBalanced_iff {A : Finset G} : A.IsMulDivBalanced ↔ #(A * A) = #(A / A) := by
  rfl

/-- Decidability of `Finset.IsMulDivBalanced`. -/
@[to_additive /-- Decidability of `Finset.IsAddSubBalanced`. -/]
instance instDecidablePredIsMulDivBalanced : DecidablePred (IsMulDivBalanced (G := G)) :=
  fun A ↦ inferInstanceAs (Decidable (#(A * A) = #(A / A)))

/-- Every finite subset of a group is product-dominant, balanced, or quotient-dominant. -/
@[to_additive isSumDominant_or_isAddSubBalanced_or_isDiffDominant
/-- Every finite subset of an additive group is sum-dominant, balanced, or difference-dominant. -/]
theorem isMulDominant_or_isMulDivBalanced_or_isDivDominant (A : Finset G) :
    A.IsMulDominant ∨ A.IsMulDivBalanced ∨ A.IsDivDominant := by
  rw [isMulDominant_iff, isMulDivBalanced_iff, isDivDominant_iff]
  rcases lt_trichotomy #(A / A) #(A * A) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h)

/-- A product-dominant subset is not quotient-dominant. -/
@[to_additive IsSumDominant.not_isDiffDominant
/-- A sum-dominant subset is not difference-dominant. -/]
theorem IsMulDominant.not_isDivDominant {A : Finset G} (h : A.IsMulDominant) :
    ¬ A.IsDivDominant :=
  Nat.lt_asymm h

/-- A product-dominant subset is not balanced. -/
@[to_additive /-- A sum-dominant subset is not balanced. -/]
theorem IsMulDominant.not_isMulDivBalanced {A : Finset G} (h : A.IsMulDominant) :
    ¬ A.IsMulDivBalanced :=
  fun heq ↦ Nat.ne_of_lt h heq.symm

/-- A quotient-dominant subset is not balanced. -/
@[to_additive /-- A difference-dominant subset is not balanced. -/]
theorem IsDivDominant.not_isMulDivBalanced {A : Finset G} (h : A.IsDivDominant) :
    ¬ A.IsMulDivBalanced :=
  Nat.ne_of_lt h

/-- The empty subset of any group is balanced. -/
@[to_additive (attr := simp) /-- The empty subset of any additive group is balanced. -/]
theorem isMulDivBalanced_empty : (∅ : Finset G).IsMulDivBalanced := by
  simp [IsMulDivBalanced]

/-- Every singleton subset of a group is balanced. -/
@[to_additive (attr := simp) /-- Every singleton subset of an additive group is balanced. -/]
theorem isMulDivBalanced_singleton (a : G) : ({a} : Finset G).IsMulDivBalanced := by
  simp [IsMulDivBalanced]

/-- Every subset of cardinality at most `1` in a group is balanced. -/
@[to_additive /-- Every subset of cardinality at most `1` in an additive group is balanced. -/]
theorem isMulDivBalanced_of_card_le_one {A : Finset G} (hA : #A ≤ 1) : A.IsMulDivBalanced := by
  rcases Finset.card_le_one_iff_subset_singleton.mp hA with ⟨a, ha⟩
  rcases Finset.subset_singleton_iff.mp ha with rfl | rfl
  · exact isMulDivBalanced_empty
  · exact isMulDivBalanced_singleton a

/-- Group isomorphisms preserve product-dominance. -/
@[to_additive isSumDominant_map_addEquiv
/-- Additive group isomorphisms preserve sum-dominance. -/]
theorem isMulDominant_map_mulEquiv {H : Type*} [Group H] [DecidableEq H] (e : G ≃* H)
    (A : Finset G) : (A.map e.toEmbedding).IsMulDominant ↔ A.IsMulDominant := by
  have hmul : A.map e.toEmbedding * A.map e.toEmbedding = (A * A).map e.toEmbedding := by
    ext y
    simp only [mem_mul, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul e a b⟩
    · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_mul e a b).symm⟩
  have hdiv : A.map e.toEmbedding / A.map e.toEmbedding = (A / A).map e.toEmbedding := by
    ext y
    simp only [mem_div, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a / b, ⟨a, ha, b, hb, rfl⟩, map_div e a b⟩
    · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_div e a b).symm⟩
  rw [isMulDominant_iff, isMulDominant_iff, hmul, hdiv, card_map, card_map]

/-- Group isomorphisms preserve quotient-dominance. -/
@[to_additive isDiffDominant_map_addEquiv
/-- Additive group isomorphisms preserve difference-dominance. -/]
theorem isDivDominant_map_mulEquiv {H : Type*} [Group H] [DecidableEq H] (e : G ≃* H)
    (A : Finset G) : (A.map e.toEmbedding).IsDivDominant ↔ A.IsDivDominant := by
  have hmul : A.map e.toEmbedding * A.map e.toEmbedding = (A * A).map e.toEmbedding := by
    ext y
    simp only [mem_mul, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul e a b⟩
    · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_mul e a b).symm⟩
  have hdiv : A.map e.toEmbedding / A.map e.toEmbedding = (A / A).map e.toEmbedding := by
    ext y
    simp only [mem_div, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a / b, ⟨a, ha, b, hb, rfl⟩, map_div e a b⟩
    · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_div e a b).symm⟩
  rw [isDivDominant_iff, isDivDominant_iff, hmul, hdiv, card_map, card_map]

/-- Group isomorphisms preserve balancedness. -/
@[to_additive /-- Additive group isomorphisms preserve balancedness. -/]
theorem isMulDivBalanced_map_mulEquiv {H : Type*} [Group H] [DecidableEq H] (e : G ≃* H)
    (A : Finset G) : (A.map e.toEmbedding).IsMulDivBalanced ↔ A.IsMulDivBalanced := by
  rcases isMulDominant_or_isMulDivBalanced_or_isDivDominant A with h | h | h
  · have hm := (isMulDominant_map_mulEquiv e A).mpr h
    exact iff_of_false hm.not_isMulDivBalanced h.not_isMulDivBalanced
  · refine iff_of_true ?_ h
    rcases isMulDominant_or_isMulDivBalanced_or_isDivDominant (A.map e.toEmbedding) with
      h1 | h1 | h1
    · exact absurd ((isMulDominant_map_mulEquiv e A).mp h1) (fun h' ↦ h'.not_isMulDivBalanced h)
    · exact h1
    · exact absurd ((isDivDominant_map_mulEquiv e A).mp h1) (fun h' ↦ h'.not_isMulDivBalanced h)
  · have hd := (isDivDominant_map_mulEquiv e A).mpr h
    exact iff_of_false hd.not_isMulDivBalanced h.not_isMulDivBalanced

end Group

/-! ### 2. Abelian Invariances and Small Subsets -/

section CommGroup

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- In a commutative group, every subset of cardinality at most `2` is balanced. -/
@[to_additive /-- In an additive commutative group, every subset of cardinality at most `2` is
balanced. -/]
theorem isMulDivBalanced_of_card_le_two {A : Finset G} (hA : #A ≤ 2) : A.IsMulDivBalanced := by
  rcases le_or_gt #A 1 with h1 | h2
  · exact isMulDivBalanced_of_card_le_one h1
  · have hcard2 : #A = 2 := by omega
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard2
    rw [IsMulDivBalanced]
    have hmul : ({x, y} : Finset G) * {x, y} = {x * x, x * y, y * y} := by
      ext z
      simp only [mem_mul, mem_insert, mem_singleton]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl (mul_comm _ _))
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨x, Or.inl rfl, x, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inl rfl, y, Or.inr rfl, rfl⟩
        · exact ⟨y, Or.inr rfl, y, Or.inr rfl, rfl⟩
    have hdiv : ({x, y} : Finset G) / {x, y} = {1, x / y, y / x} := by
      ext z
      simp only [mem_div, mem_insert, mem_singleton]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Or.inl (div_self' _)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (div_self' _)
      · rintro (rfl | rfl | rfl)
        · exact ⟨x, Or.inl rfl, x, Or.inl rfl, div_self' x⟩
        · exact ⟨x, Or.inl rfl, y, Or.inr rfl, rfl⟩
        · exact ⟨y, Or.inr rfl, x, Or.inl rfl, rfl⟩
    rw [hmul, hdiv]
    have hne1 : x * x ≠ x * y := fun h ↦ hxy (mul_left_cancel h)
    have hne2 : x * y ≠ y * y := fun h ↦ hxy (mul_right_cancel h)
    have hd1 : (1 : G) ≠ x / y := fun h ↦ hxy (div_eq_one.mp h.symm)
    have hd2 : (1 : G) ≠ y / x := fun h ↦ hxy (div_eq_one.mp h.symm).symm
    have hiff : x * x = y * y ↔ x / y = y / x := by
      rw [div_eq_div_iff_mul_eq_mul]
    by_cases hsq : x * x = y * y
    · have hdeq : x / y = y / x := hiff.mp hsq
      have hm_eq : ({x * x, x * y, y * y} : Finset G) = {x * x, x * y} := by
        ext z
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inl hsq.symm
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      have hd_eq : ({1, x / y, y / x} : Finset G) = {1, x / y} := by
        ext z
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr hdeq.symm
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      rw [hm_eq, hd_eq, Finset.card_pair hne1, Finset.card_pair hd1]
    · have hdne : x / y ≠ y / x := mt hiff.mpr hsq
      have hm3 : #({x * x, x * y, y * y} : Finset G) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hsq]),
          Finset.card_pair hne2]
      have hd3 : #({1, x / y, y / x} : Finset G) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hd1, hd2]),
          Finset.card_pair hdne]
      rw [hm3, hd3]

@[to_additive]
private lemma card_smul_eq {c : G} (S : Finset G) : #(c • S) = #S := by
  have heq : c • S = S.image (c * ·) := by
    ext x
    simp only [mem_smul_finset, smul_eq_mul, mem_image]
  rw [heq, Finset.card_image_of_injective S (mul_right_injective c)]

/-- Left translation in a commutative group preserves product-dominance. -/
@[to_additive (attr := simp) isSumDominant_vadd_finset
/-- Translation in an additive commutative group preserves sum-dominance. -/]
theorem isMulDominant_smul_finset (g : G) (A : Finset G) :
    (g • A).IsMulDominant ↔ A.IsMulDominant := by
  have hmul : (g • A) * (g • A) = (g * g) • (A * A) := by
    ext x
    simp only [mem_mul, mem_smul_finset, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, (mul_mul_mul_comm g a g b).symm⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨g * a, ⟨a, ha, rfl⟩, g * b, ⟨b, hb, rfl⟩, mul_mul_mul_comm g a g b⟩
  have hdiv : (g • A) / (g • A) = A / A := by
    ext x
    simp only [mem_div, mem_smul_finset, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, (mul_div_mul_left_eq_div a b g).symm⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨g * a, ⟨a, ha, rfl⟩, g * b, ⟨b, hb, rfl⟩, mul_div_mul_left_eq_div a b g⟩
  rw [isMulDominant_iff, isMulDominant_iff, hmul, hdiv, card_smul_eq]

/-- Left translation in a commutative group preserves quotient-dominance. -/
@[to_additive (attr := simp) isDiffDominant_vadd_finset
/-- Translation in an additive commutative group preserves difference-dominance. -/]
theorem isDivDominant_smul_finset (g : G) (A : Finset G) :
    (g • A).IsDivDominant ↔ A.IsDivDominant := by
  have hmul : (g • A) * (g • A) = (g * g) • (A * A) := by
    ext x
    simp only [mem_mul, mem_smul_finset, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, (mul_mul_mul_comm g a g b).symm⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨g * a, ⟨a, ha, rfl⟩, g * b, ⟨b, hb, rfl⟩, mul_mul_mul_comm g a g b⟩
  have hdiv : (g • A) / (g • A) = A / A := by
    ext x
    simp only [mem_div, mem_smul_finset, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, (mul_div_mul_left_eq_div a b g).symm⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨g * a, ⟨a, ha, rfl⟩, g * b, ⟨b, hb, rfl⟩, mul_div_mul_left_eq_div a b g⟩
  rw [isDivDominant_iff, isDivDominant_iff, hmul, hdiv, card_smul_eq]

/-- Left translation in a commutative group preserves balancedness. -/
@[to_additive (attr := simp)
/-- Translation in an additive commutative group preserves balancedness. -/]
theorem isMulDivBalanced_smul_finset (g : G) (A : Finset G) :
    (g • A).IsMulDivBalanced ↔ A.IsMulDivBalanced := by
  rcases isMulDominant_or_isMulDivBalanced_or_isDivDominant A with h | h | h
  · exact iff_of_false ((isMulDominant_smul_finset g A).mpr h).not_isMulDivBalanced
      h.not_isMulDivBalanced
  · refine iff_of_true ?_ h
    rcases isMulDominant_or_isMulDivBalanced_or_isDivDominant (g • A) with h1 | h1 | h1
    · exact absurd ((isMulDominant_smul_finset g A).mp h1) (fun h' ↦ h'.not_isMulDivBalanced h)
    · exact h1
    · exact absurd ((isDivDominant_smul_finset g A).mp h1) (fun h' ↦ h'.not_isMulDivBalanced h)
  · exact iff_of_false ((isDivDominant_smul_finset g A).mpr h).not_isMulDivBalanced
      h.not_isMulDivBalanced

/-- Pointwise inversion in a commutative group preserves product-dominance. -/
@[to_additive (attr := simp) isSumDominant_neg
/-- Pointwise negation in an additive commutative group preserves sum-dominance. -/]
theorem isMulDominant_inv (A : Finset G) : A⁻¹.IsMulDominant ↔ A.IsMulDominant := by
  have heq : A.map (MulEquiv.inv G).toEmbedding = A⁻¹ := by
    ext x
    simp
  rw [← heq]
  exact isMulDominant_map_mulEquiv (MulEquiv.inv G) A

/-- Pointwise inversion in a commutative group preserves quotient-dominance. -/
@[to_additive (attr := simp) isDiffDominant_neg
/-- Pointwise negation in an additive commutative group preserves difference-dominance. -/]
theorem isDivDominant_inv (A : Finset G) : A⁻¹.IsDivDominant ↔ A.IsDivDominant := by
  have heq : A.map (MulEquiv.inv G).toEmbedding = A⁻¹ := by
    ext x
    simp
  rw [← heq]
  exact isDivDominant_map_mulEquiv (MulEquiv.inv G) A

/-- Pointwise inversion in a commutative group preserves balancedness. -/
@[to_additive (attr := simp)
/-- Pointwise negation in an additive commutative group preserves balancedness. -/]
theorem isMulDivBalanced_inv (A : Finset G) : A⁻¹.IsMulDivBalanced ↔ A.IsMulDivBalanced := by
  have heq : A.map (MulEquiv.inv G).toEmbedding = A⁻¹ := by
    ext x
    simp
  rw [← heq]
  exact isMulDivBalanced_map_mulEquiv (MulEquiv.inv G) A

end CommGroup

/-! ### 3. Dense Subsets Exceeding Half the Group Order -/

section HalfGroup

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- In any finite group `G`, if `Fintype.card G < 2 * #A`, then `A * A = Finset.univ`. -/
@[to_additive add_self_eq_univ_of_card_lt_two_mul
/-- In any finite additive group `G`, if `Fintype.card G < 2 * #A`, then `A + A = Finset.univ`. -/]
theorem mul_self_eq_univ_of_card_lt_two_mul {A : Finset G} (hA : Fintype.card G < 2 * #A) :
    A * A = Finset.univ := by
  ext g
  simp only [mem_univ, iff_true, mem_mul]
  let B : Finset G := A.image fun a ↦ g * a⁻¹
  have hB_card : #B = #A := Finset.card_image_of_injective A fun a b h ↦
    inv_injective (mul_left_cancel h)
  have hnot_disj : ¬ Disjoint A B := by
    intro hdisj
    have hle : #(A ∪ B) ≤ Fintype.card G := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdisj, hB_card] at hle
    omega
  obtain ⟨a, haA, haB⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨b, hbA, hab⟩ := Finset.mem_image.mp haB
  refine ⟨a, haA, b, hbA, ?_⟩
  rw [← hab, inv_mul_cancel_right]

/-- In any finite group `G`, if `Fintype.card G < 2 * #A`, then `A / A = Finset.univ`. -/
@[to_additive sub_self_eq_univ_of_card_lt_two_mul
/-- In any finite additive group `G`, if `Fintype.card G < 2 * #A`, then `A - A = Finset.univ`. -/]
theorem div_self_eq_univ_of_card_lt_two_mul {A : Finset G} (hA : Fintype.card G < 2 * #A) :
    A / A = Finset.univ := by
  ext g
  simp only [mem_univ, iff_true, mem_div]
  let B : Finset G := A.image fun a ↦ g * a
  have hB_card : #B = #A := Finset.card_image_of_injective A fun a b h ↦ mul_left_cancel h
  have hnot_disj : ¬ Disjoint A B := by
    intro hdisj
    have hle : #(A ∪ B) ≤ Fintype.card G := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdisj, hB_card] at hle
    omega
  obtain ⟨a, haA, haB⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨b, hbA, hab⟩ := Finset.mem_image.mp haB
  refine ⟨a, haA, b, hbA, ?_⟩
  rw [← hab, mul_div_cancel_right]

/-- Every subset `A` of a finite group `G` satisfying `Fintype.card G < 2 * #A` is balanced. -/
@[to_additive isAddSubBalanced_of_card_lt_two_mul
/-- Every subset `A` of a finite additive group `G` satisfying `Fintype.card G < 2 * #A` is
balanced. -/]
theorem isMulDivBalanced_of_card_lt_two_mul {A : Finset G} (hA : Fintype.card G < 2 * #A) :
    A.IsMulDivBalanced := by
  rw [IsMulDivBalanced, mul_self_eq_univ_of_card_lt_two_mul hA,
    div_self_eq_univ_of_card_lt_two_mul hA]

end HalfGroup

end Finset

/-! ### 4. Cardinality-Stratified and Total Subset Counts -/

namespace Group

section Counts

@[to_additive]
private lemma mul_self_congr_decidableEq {G : Type*} [Group G]
    (inst₁ inst₂ : DecidableEq G) (A : Finset G) :
    @HMul.hMul (Finset G) (Finset G) (Finset G) (let _ := inst₁; inferInstance) A A =
      @HMul.hMul (Finset G) (Finset G) (Finset G) (let _ := inst₂; inferInstance) A A := by
  ext x
  simp only [Finset.mem_mul]

@[to_additive]
private lemma div_self_congr_decidableEq {G : Type*} [Group G]
    (inst₁ inst₂ : DecidableEq G) (A : Finset G) :
    @HDiv.hDiv (Finset G) (Finset G) (Finset G) (let _ := inst₁; inferInstance) A A =
      @HDiv.hDiv (Finset G) (Finset G) (Finset G) (let _ := inst₂; inferInstance) A A := by
  ext x
  simp only [Finset.mem_div]

@[to_additive]
private lemma isMulDominant_congr_decidableEq {G : Type*} [Group G]
    (inst₁ inst₂ : DecidableEq G) (A : Finset G) :
    @Finset.IsMulDominant G _ inst₁ A ↔ @Finset.IsMulDominant G _ inst₂ A := by
  unfold Finset.IsMulDominant
  rw [mul_self_congr_decidableEq inst₁ inst₂ A, div_self_congr_decidableEq inst₁ inst₂ A]

@[to_additive]
private lemma isDivDominant_congr_decidableEq {G : Type*} [Group G]
    (inst₁ inst₂ : DecidableEq G) (A : Finset G) :
    @Finset.IsDivDominant G _ inst₁ A ↔ @Finset.IsDivDominant G _ inst₂ A := by
  unfold Finset.IsDivDominant
  rw [mul_self_congr_decidableEq inst₁ inst₂ A, div_self_congr_decidableEq inst₁ inst₂ A]

@[to_additive]
private lemma isMulDivBalanced_congr_decidableEq {G : Type*} [Group G]
    (inst₁ inst₂ : DecidableEq G) (A : Finset G) :
    @Finset.IsMulDivBalanced G _ inst₁ A ↔ @Finset.IsMulDivBalanced G _ inst₂ A := by
  unfold Finset.IsMulDivBalanced
  rw [mul_self_congr_decidableEq inst₁ inst₂ A, div_self_congr_decidableEq inst₁ inst₂ A]

/-- The number of product-dominant (MSTD) subsets of `G` of cardinality `k` (taking the value `0`
if infinitely many such subsets exist). -/
@[to_additive AddGroup.sumDominantCardCount
/-- The number of sum-dominant (MSTD) subsets of `G` of cardinality `k` (taking the value `0` if
infinitely many such subsets exist). -/]
noncomputable def mulDominantCardCount (G : Type*) [Group G] (k : ℕ) : ℕ := by
  classical
  exact Nat.card {A : Finset G // #A = k ∧ A.IsMulDominant}

/-- The number of quotient-dominant (MDTS) subsets of `G` of cardinality `k` (taking the value `0`
if infinitely many such subsets exist). -/
@[to_additive AddGroup.diffDominantCardCount
/-- The number of difference-dominant (MDTS) subsets of `G` of cardinality `k` (taking the value
`0` if infinitely many such subsets exist). -/]
noncomputable def divDominantCardCount (G : Type*) [Group G] (k : ℕ) : ℕ := by
  classical
  exact Nat.card {A : Finset G // #A = k ∧ A.IsDivDominant}

/-- The number of product-quotient balanced subsets of `G` of cardinality `k` (taking the value `0`
if infinitely many such subsets exist). -/
@[to_additive
/-- The number of sum-difference balanced subsets of `G` of cardinality `k` (taking the value `0`
if infinitely many such subsets exist). -/]
noncomputable def mulDivBalancedCardCount (G : Type*) [Group G] (k : ℕ) : ℕ := by
  classical
  exact Nat.card {A : Finset G // #A = k ∧ A.IsMulDivBalanced}

/-- The total number of finite product-dominant (MSTD) subsets of `G`. -/
@[to_additive AddGroup.sumDominantCount
/-- The total number of finite sum-dominant (MSTD) subsets of `G`. -/]
noncomputable def mulDominantCount (G : Type*) [Group G] : ℕ := by
  classical
  exact Nat.card {A : Finset G // A.IsMulDominant}

/-- The total number of finite quotient-dominant (MDTS) subsets of `G`. -/
@[to_additive AddGroup.diffDominantCount
/-- The total number of finite difference-dominant (MDTS) subsets of `G`. -/]
noncomputable def divDominantCount (G : Type*) [Group G] : ℕ := by
  classical
  exact Nat.card {A : Finset G // A.IsDivDominant}

/-- The total number of finite product-quotient balanced subsets of `G`. -/
@[to_additive
/-- The total number of finite sum-difference balanced subsets of `G`. -/]
noncomputable def mulDivBalancedCount (G : Type*) [Group G] : ℕ := by
  classical
  exact Nat.card {A : Finset G // A.IsMulDivBalanced}

/-- Explicit `Finset.filter` characterization of `Group.mulDominantCardCount` on a `Fintype`. -/
@[to_additive AddGroup.sumDominantCardCount_eq_card_filter
/-- Explicit `Finset.filter` characterization of `AddGroup.sumDominantCardCount` on a
`Fintype`. -/]
theorem mulDominantCardCount_eq_card_filter (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (k : ℕ) :
    mulDominantCardCount G k =
      #(((Finset.univ : Finset G).powersetCard k).filter Finset.IsMulDominant) := by
  unfold mulDominantCardCount
  let S := ((Finset.univ : Finset G).powersetCard k).filter Finset.IsMulDominant
  have hequiv : {A : Finset G // #A = k ∧ @Finset.IsMulDominant G _ (Classical.decEq G) A} ≃ S :=
    { toFun := fun ⟨A, hk, hA⟩ ↦ ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hk⟩,
          (isMulDominant_congr_decidableEq (Classical.decEq G) _ A).mp hA⟩⟩
      invFun := fun ⟨A, hA⟩ ↦
        let ⟨hk, hdom⟩ := Finset.mem_filter.mp hA
        ⟨A, (Finset.mem_powersetCard.mp hk).2,
          (isMulDominant_congr_decidableEq _ (Classical.decEq G) A).mp hdom⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Explicit `Finset.filter` characterization of `Group.divDominantCardCount` on a `Fintype`. -/
@[to_additive AddGroup.diffDominantCardCount_eq_card_filter
/-- Explicit `Finset.filter` characterization of `AddGroup.diffDominantCardCount` on a
`Fintype`. -/]
theorem divDominantCardCount_eq_card_filter (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (k : ℕ) :
    divDominantCardCount G k =
      #(((Finset.univ : Finset G).powersetCard k).filter Finset.IsDivDominant) := by
  unfold divDominantCardCount
  let S := ((Finset.univ : Finset G).powersetCard k).filter Finset.IsDivDominant
  have hequiv : {A : Finset G // #A = k ∧ @Finset.IsDivDominant G _ (Classical.decEq G) A} ≃ S :=
    { toFun := fun ⟨A, hk, hA⟩ ↦ ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hk⟩,
          (isDivDominant_congr_decidableEq (Classical.decEq G) _ A).mp hA⟩⟩
      invFun := fun ⟨A, hA⟩ ↦
        let ⟨hk, hdom⟩ := Finset.mem_filter.mp hA
        ⟨A, (Finset.mem_powersetCard.mp hk).2,
          (isDivDominant_congr_decidableEq _ (Classical.decEq G) A).mp hdom⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Explicit `Finset.filter` characterization of `Group.mulDivBalancedCardCount` on a `Fintype`. -/
@[to_additive
/-- Explicit `Finset.filter` characterization of `AddGroup.addSubBalancedCardCount` on a
`Fintype`. -/]
theorem mulDivBalancedCardCount_eq_card_filter (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (k : ℕ) :
    mulDivBalancedCardCount G k =
      #(((Finset.univ : Finset G).powersetCard k).filter Finset.IsMulDivBalanced) := by
  unfold mulDivBalancedCardCount
  let S := ((Finset.univ : Finset G).powersetCard k).filter Finset.IsMulDivBalanced
  have hequiv :
      {A : Finset G // #A = k ∧ @Finset.IsMulDivBalanced G _ (Classical.decEq G) A} ≃ S :=
    { toFun := fun ⟨A, hk, hA⟩ ↦ ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hk⟩,
          (isMulDivBalanced_congr_decidableEq (Classical.decEq G) _ A).mp hA⟩⟩
      invFun := fun ⟨A, hA⟩ ↦
        let ⟨hk, hdom⟩ := Finset.mem_filter.mp hA
        ⟨A, (Finset.mem_powersetCard.mp hk).2,
          (isMulDivBalanced_congr_decidableEq _ (Classical.decEq G) A).mp hdom⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Explicit `Finset.filter` characterization of `Group.mulDominantCount` on a `Fintype`. -/
@[to_additive AddGroup.sumDominantCount_eq_card_filter
/-- Explicit `Finset.filter` characterization of `AddGroup.sumDominantCount` on a `Fintype`. -/]
theorem mulDominantCount_eq_card_filter (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    mulDominantCount G = #((Finset.univ : Finset G).powerset.filter Finset.IsMulDominant) := by
  unfold mulDominantCount
  let S := (Finset.univ : Finset G).powerset.filter Finset.IsMulDominant
  have hequiv : {A : Finset G // @Finset.IsMulDominant G _ (Classical.decEq G) A} ≃ S :=
    { toFun := fun ⟨A, hA⟩ ↦ ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ A),
          (isMulDominant_congr_decidableEq (Classical.decEq G) _ A).mp hA⟩⟩
      invFun := fun ⟨A, hA⟩ ↦ ⟨A,
        (isMulDominant_congr_decidableEq _ (Classical.decEq G) A).mp (Finset.mem_filter.mp hA).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Explicit `Finset.filter` characterization of `Group.divDominantCount` on a `Fintype`. -/
@[to_additive AddGroup.diffDominantCount_eq_card_filter
/-- Explicit `Finset.filter` characterization of `AddGroup.diffDominantCount` on a `Fintype`. -/]
theorem divDominantCount_eq_card_filter (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    divDominantCount G = #((Finset.univ : Finset G).powerset.filter Finset.IsDivDominant) := by
  unfold divDominantCount
  let S := (Finset.univ : Finset G).powerset.filter Finset.IsDivDominant
  have hequiv : {A : Finset G // @Finset.IsDivDominant G _ (Classical.decEq G) A} ≃ S :=
    { toFun := fun ⟨A, hA⟩ ↦ ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ A),
          (isDivDominant_congr_decidableEq (Classical.decEq G) _ A).mp hA⟩⟩
      invFun := fun ⟨A, hA⟩ ↦ ⟨A,
        (isDivDominant_congr_decidableEq _ (Classical.decEq G) A).mp (Finset.mem_filter.mp hA).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Explicit `Finset.filter` characterization of `Group.mulDivBalancedCount` on a `Fintype`. -/
@[to_additive
/-- Explicit `Finset.filter` characterization of `AddGroup.addSubBalancedCount` on a `Fintype`. -/]
theorem mulDivBalancedCount_eq_card_filter (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    mulDivBalancedCount G =
      #((Finset.univ : Finset G).powerset.filter Finset.IsMulDivBalanced) := by
  unfold mulDivBalancedCount
  let S := (Finset.univ : Finset G).powerset.filter Finset.IsMulDivBalanced
  have hequiv : {A : Finset G // @Finset.IsMulDivBalanced G _ (Classical.decEq G) A} ≃ S :=
    { toFun := fun ⟨A, hA⟩ ↦ ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ A),
          (isMulDivBalanced_congr_decidableEq (Classical.decEq G) _ A).mp hA⟩⟩
      invFun := fun ⟨A, hA⟩ ↦ ⟨A,
        (isMulDivBalanced_congr_decidableEq _ (Classical.decEq G) A).mp
          (Finset.mem_filter.mp hA).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- In any finite group `G`, the numbers of product-dominant, quotient-dominant, and balanced
subsets of cardinality `k` sum to `(Fintype.card G).choose k`. -/
@[to_additive AddGroup.sumDominantCardCount_add_diffDominantCardCount_add_balanced
/-- In any finite additive group `G`, the numbers of sum-dominant, difference-dominant, and
balanced subsets of cardinality `k` sum to `(Fintype.card G).choose k`. -/]
theorem mulDominantCardCount_add_divDominantCardCount_add_balanced (G : Type*) [Group G]
    [Fintype G] (k : ℕ) :
    mulDominantCardCount G k + divDominantCardCount G k + mulDivBalancedCardCount G k =
      (Fintype.card G).choose k := by
  classical
  rw [mulDominantCardCount_eq_card_filter, divDominantCardCount_eq_card_filter,
    mulDivBalancedCardCount_eq_card_filter]
  let P := (Finset.univ : Finset G).powersetCard k
  have hd12 : Disjoint (P.filter Finset.IsMulDominant) (P.filter Finset.IsDivDominant) :=
    Finset.disjoint_filter.mpr fun _ _ hm hd ↦ hm.not_isDivDominant hd
  have hd123 : Disjoint (P.filter Finset.IsMulDominant ∪ P.filter Finset.IsDivDominant)
      (P.filter Finset.IsMulDivBalanced) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ hm hb ↦ hm.not_isMulDivBalanced hb,
      Finset.disjoint_filter.mpr fun _ _ hd hb ↦ hd.not_isMulDivBalanced hb⟩
  have hunion : (P.filter Finset.IsMulDominant ∪ P.filter Finset.IsDivDominant) ∪
      P.filter Finset.IsMulDivBalanced = P := by
    ext A
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ by rcases h with (⟨hP, _⟩ | ⟨hP, _⟩) | ⟨hP, _⟩ <;> exact hP, fun hP ↦ ?_⟩
    rcases Finset.isMulDominant_or_isMulDivBalanced_or_isDivDominant A with hm | hb | hd
    · exact Or.inl (Or.inl ⟨hP, hm⟩)
    · exact Or.inr ⟨hP, hb⟩
    · exact Or.inl (Or.inr ⟨hP, hd⟩)
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hunion,
    Finset.card_powersetCard, Finset.card_univ]

/-- When `Fintype.card G < 2 * k`, no `k`-element subset of `G` is product-dominant. -/
@[to_additive AddGroup.sumDominantCardCount_eq_zero_of_card_lt
/-- When `Fintype.card G < 2 * k`, no `k`-element subset of `G` is sum-dominant. -/]
theorem mulDominantCardCount_eq_zero_of_card_lt (G : Type*) [Group G] [Fintype G] {k : ℕ}
    (hk : Fintype.card G < 2 * k) : mulDominantCardCount G k = 0 := by
  classical
  rw [mulDominantCardCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A hA hm
  have hcard : #A = k := (Finset.mem_powersetCard.mp hA).2
  exact hm.not_isMulDivBalanced (Finset.isMulDivBalanced_of_card_lt_two_mul (hcard ▸ hk))

/-- When `Fintype.card G < 2 * k`, no `k`-element subset of `G` is quotient-dominant. -/
@[to_additive AddGroup.diffDominantCardCount_eq_zero_of_card_lt
/-- When `Fintype.card G < 2 * k`, no `k`-element subset of `G` is difference-dominant. -/]
theorem divDominantCardCount_eq_zero_of_card_lt (G : Type*) [Group G] [Fintype G] {k : ℕ}
    (hk : Fintype.card G < 2 * k) : divDominantCardCount G k = 0 := by
  classical
  rw [divDominantCardCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A hA hd
  have hcard : #A = k := (Finset.mem_powersetCard.mp hA).2
  exact hd.not_isMulDivBalanced (Finset.isMulDivBalanced_of_card_lt_two_mul (hcard ▸ hk))

/-- When `Fintype.card G < 2 * k`, all `(Fintype.card G).choose k` subsets of size `k` are
balanced. -/
@[to_additive
/-- When `Fintype.card G < 2 * k`, all `(Fintype.card G).choose k` subsets of size `k` are
balanced. -/]
theorem mulDivBalancedCardCount_eq_choose_of_card_lt (G : Type*) [Group G] [Fintype G] {k : ℕ}
    (hk : Fintype.card G < 2 * k) :
    mulDivBalancedCardCount G k = (Fintype.card G).choose k := by
  have hsum := mulDominantCardCount_add_divDominantCardCount_add_balanced G k
  rw [mulDominantCardCount_eq_zero_of_card_lt G hk,
    divDominantCardCount_eq_zero_of_card_lt G hk, zero_add, zero_add] at hsum
  exact hsum

/-- Group isomorphisms preserve `Group.mulDominantCardCount`. -/
@[to_additive AddGroup.sumDominantCardCount_congr
/-- Additive group isomorphisms preserve `AddGroup.sumDominantCardCount`. -/]
theorem mulDominantCardCount_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    mulDominantCardCount G k = mulDominantCardCount H k := by
  classical
  unfold mulDominantCardCount
  refine Nat.card_congr
    { toFun := fun ⟨A, hk, hA⟩ ↦
        ⟨A.map e.toEmbedding, by simp [hk], (Finset.isMulDominant_map_mulEquiv e A).mpr hA⟩
      invFun := fun ⟨B, hk, hB⟩ ↦
        ⟨B.map e.symm.toEmbedding, by simp [hk],
          (Finset.isMulDominant_map_mulEquiv e.symm B).mpr hB⟩
      left_inv := fun ⟨A, _, _⟩ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun ⟨B, _, _⟩ ↦ Subtype.ext (by ext y; simp) }

/-- Group isomorphisms preserve `Group.divDominantCardCount`. -/
@[to_additive AddGroup.diffDominantCardCount_congr
/-- Additive group isomorphisms preserve `AddGroup.diffDominantCardCount`. -/]
theorem divDominantCardCount_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    divDominantCardCount G k = divDominantCardCount H k := by
  classical
  unfold divDominantCardCount
  refine Nat.card_congr
    { toFun := fun ⟨A, hk, hA⟩ ↦
        ⟨A.map e.toEmbedding, by simp [hk], (Finset.isDivDominant_map_mulEquiv e A).mpr hA⟩
      invFun := fun ⟨B, hk, hB⟩ ↦
        ⟨B.map e.symm.toEmbedding, by simp [hk],
          (Finset.isDivDominant_map_mulEquiv e.symm B).mpr hB⟩
      left_inv := fun ⟨A, _, _⟩ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun ⟨B, _, _⟩ ↦ Subtype.ext (by ext y; simp) }

/-- Group isomorphisms preserve `Group.mulDivBalancedCardCount`. -/
@[to_additive
/-- Additive group isomorphisms preserve `AddGroup.addSubBalancedCardCount`. -/]
theorem mulDivBalancedCardCount_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    mulDivBalancedCardCount G k = mulDivBalancedCardCount H k := by
  classical
  unfold mulDivBalancedCardCount
  refine Nat.card_congr
    { toFun := fun ⟨A, hk, hA⟩ ↦
        ⟨A.map e.toEmbedding, by simp [hk], (Finset.isMulDivBalanced_map_mulEquiv e A).mpr hA⟩
      invFun := fun ⟨B, hk, hB⟩ ↦
        ⟨B.map e.symm.toEmbedding, by simp [hk],
          (Finset.isMulDivBalanced_map_mulEquiv e.symm B).mpr hB⟩
      left_inv := fun ⟨A, _, _⟩ ↦ Subtype.ext (by ext x; simp)
      right_inv := fun ⟨B, _, _⟩ ↦ Subtype.ext (by ext y; simp) }

end Counts

end Group

/-! ### 5. Concrete Integer & Modular Witnesses and the Miller--Vissuet Conjecture -/

namespace Finset

/-- Conway's 8-element subset `{0, 2, 3, 4, 7, 11, 12, 14}` of `ℤ` is sum-dominant (MSTD), with
`26` sums and `25` differences. -/
theorem isSumDominant_conway :
    ({0, 2, 3, 4, 7, 11, 12, 14} : Finset ℤ).IsSumDominant := by
  rw [isSumDominant_iff]
  let C : Finset ℤ := {0, 2, 3, 4, 7, 11, 12, 14}
  have hadd : C + C = (Finset.range 29).image (fun n : ℕ ↦ (n : ℤ)) \ {1, 20, 27} := by
    ext x
    simp only [C, mem_add, mem_sdiff, mem_image, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨(a + b).toNat, ?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨⟨k, hk, rfl⟩, hnot⟩
      rcases (by omega :
          k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
          k = 18 ∨ k = 19 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 28) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
        [exact ⟨0, by simp, 0, by simp, rfl⟩;
         exact ⟨0, by simp, 2, by simp, rfl⟩;
         exact ⟨0, by simp, 3, by simp, rfl⟩;
         exact ⟨0, by simp, 4, by simp, rfl⟩;
         exact ⟨2, by simp, 3, by simp, rfl⟩;
         exact ⟨2, by simp, 4, by simp, rfl⟩;
         exact ⟨0, by simp, 7, by simp, rfl⟩;
         exact ⟨4, by simp, 4, by simp, rfl⟩;
         exact ⟨2, by simp, 7, by simp, rfl⟩;
         exact ⟨3, by simp, 7, by simp, rfl⟩;
         exact ⟨0, by simp, 11, by simp, rfl⟩;
         exact ⟨0, by simp, 12, by simp, rfl⟩;
         exact ⟨2, by simp, 11, by simp, rfl⟩;
         exact ⟨0, by simp, 14, by simp, rfl⟩;
         exact ⟨3, by simp, 12, by simp, rfl⟩;
         exact ⟨2, by simp, 14, by simp, rfl⟩;
         exact ⟨3, by simp, 14, by simp, rfl⟩;
         exact ⟨4, by simp, 14, by simp, rfl⟩;
         exact ⟨7, by simp, 12, by simp, rfl⟩;
         exact ⟨7, by simp, 14, by simp, rfl⟩;
         exact ⟨11, by simp, 11, by simp, rfl⟩;
         exact ⟨11, by simp, 12, by simp, rfl⟩;
         exact ⟨12, by simp, 12, by simp, rfl⟩;
         exact ⟨11, by simp, 14, by simp, rfl⟩;
         exact ⟨12, by simp, 14, by simp, rfl⟩;
         exact ⟨14, by simp, 14, by simp, rfl⟩]
  have hsub : C - C = (Finset.range 29).image (fun n : ℕ ↦ (n : ℤ) - 14) \ {-13, -6, 6, 13} := by
    ext x
    simp only [C, mem_sub, mem_sdiff, mem_image, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨(a - b + 14).toNat, ?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨⟨k, hk, rfl⟩, hnot⟩
      rcases (by omega :
          k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨
          k = 19 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 28) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        [exact ⟨0, by simp, 14, by simp, rfl⟩;
         exact ⟨0, by simp, 12, by simp, rfl⟩;
         exact ⟨0, by simp, 11, by simp, rfl⟩;
         exact ⟨2, by simp, 12, by simp, rfl⟩;
         exact ⟨2, by simp, 11, by simp, rfl⟩;
         exact ⟨3, by simp, 11, by simp, rfl⟩;
         exact ⟨0, by simp, 7, by simp, rfl⟩;
         exact ⟨2, by simp, 7, by simp, rfl⟩;
         exact ⟨0, by simp, 4, by simp, rfl⟩;
         exact ⟨0, by simp, 3, by simp, rfl⟩;
         exact ⟨0, by simp, 2, by simp, rfl⟩;
         exact ⟨2, by simp, 3, by simp, rfl⟩;
         exact ⟨0, by simp, 0, by simp, rfl⟩;
         exact ⟨3, by simp, 2, by simp, rfl⟩;
         exact ⟨2, by simp, 0, by simp, rfl⟩;
         exact ⟨3, by simp, 0, by simp, rfl⟩;
         exact ⟨4, by simp, 0, by simp, rfl⟩;
         exact ⟨7, by simp, 2, by simp, rfl⟩;
         exact ⟨7, by simp, 0, by simp, rfl⟩;
         exact ⟨11, by simp, 3, by simp, rfl⟩;
         exact ⟨11, by simp, 2, by simp, rfl⟩;
         exact ⟨12, by simp, 2, by simp, rfl⟩;
         exact ⟨11, by simp, 0, by simp, rfl⟩;
         exact ⟨12, by simp, 0, by simp, rfl⟩;
         exact ⟨14, by simp, 0, by simp, rfl⟩]
  rw [hadd, hsub]
  decide

/-- The 3-element subset `{0, 1, 3}` of `ℤ` is difference-dominant (MDTS), with `6` sums and `7`
differences. -/
theorem isDiffDominant_zero_one_three :
    ({0, 1, 3} : Finset ℤ).IsDiffDominant := by
  rw [isDiffDominant_iff]
  decide

end Finset

namespace ZMod

/-- Every subset of `ZMod 4` is sum-difference balanced. -/
theorem isAddSubBalanced_four (A : Finset (ZMod 4)) : A.IsAddSubBalanced := by
  rcases le_or_gt #A 2 with hle | hgt
  · exact A.isAddSubBalanced_of_card_le_two hle
  · exact A.isAddSubBalanced_of_card_lt_two_mul (by rw [ZMod.card]; omega)

end ZMod

namespace DihedralGroup

/-- **Miller--Vissuet Conjecture** (Miller and Vissuet, 2014): for every integer `n ≥ 3`, the
dihedral group `DihedralGroup n` (of order `2 * n`) has strictly more product-dominant (MSTD)
subsets than quotient-dominant (MDTS) subsets. -/
def MillerVissuetConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    Group.divDominantCount (DihedralGroup n) < Group.mulDominantCount (DihedralGroup n)

/-- Definitional unfolding of `DihedralGroup.MillerVissuetConjecture`. -/
theorem millerVissuetConjecture_def :
    MillerVissuetConjecture =
      ∀ n : ℕ, 3 ≤ n →
        Group.divDominantCount (DihedralGroup n) < Group.mulDominantCount (DihedralGroup n) := by
  rfl

@[simp]
theorem millerVissuetConjecture_iff :
    MillerVissuetConjecture ↔
      ∀ n : ℕ, 3 ≤ n →
        Group.divDominantCount (DihedralGroup n) < Group.mulDominantCount (DihedralGroup n) := by
  rfl

/-- Unconditional base case `n = 3` of the Miller--Vissuet Conjecture: `DihedralGroup 3` (of order
`6`) has `18` product-dominant subsets and `0` quotient-dominant subsets. -/
theorem divDominantCount_lt_mulDominantCount_three :
    Group.divDominantCount (DihedralGroup 3) < Group.mulDominantCount (DihedralGroup 3) := by
  rw [Group.divDominantCount_eq_card_filter, Group.mulDominantCount_eq_card_filter]
  decide

end DihedralGroup
