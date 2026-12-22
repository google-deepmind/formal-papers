module

public import PaperLib.Combinatorics.Matroid.Greedoid.Basic
public import PaperLib.Combinatorics.Matroid.UniformTutte

import Mathlib.Data.Fintype.Pi

/-!
# Greedoid Rank, Loops, Direct Sums, and the Gordon–McMahon Tutte Polynomial

This module develops the rank function, loop structure, binary and finite indexed direct sums, and
two-variable corank–nullity Tutte polynomial of finite greedoids on canonical `Finset α`, following
Gordon–McMahon (1989), Korte–Lovász–Schrader (1991), and Knapp–Noble (2025).

1. **Greedoid rank and loops**: `PaperLib.Greedoid.greedoidRank ℱ A` is the largest cardinality
   of a feasible set contained in `A`, satisfying `greedoidRank ℱ ∅ = 0`, monotonicity, cardinality
   bounds, attainment whenever `∅ ∈ ℱ`, base characterization on greedoids, the Knapp–Noble
   rank-union theorem (`PaperLib.Greedoid.IsGreedoid.greedoidRank_union_eq_of_forall_insert`),
   and loop invariance (`PaperLib.Greedoid.IsGreedoidLoop`,
   `PaperLib.Greedoid.greedoidRank_insert_of_isGreedoidLoop`,
   `PaperLib.Greedoid.IsGreedoid.greedoidRank_union_of_forall_isGreedoidLoop`).
2. **Binary and finite indexed direct sums**: `PaperLib.Greedoid.greedoidDirectSum` and
   `PaperLib.Greedoid.greedoidPiDirectSum` preserve the greedoid axioms on disjoint ground sets and
   satisfy exact rank additivity (`PaperLib.Greedoid.greedoidRank_greedoidDirectSum` and
   `PaperLib.Greedoid.greedoidRank_greedoidPiDirectSum`).
3. **Gordon–McMahon greedoid Tutte polynomial**: `PaperLib.Greedoid.greedoidTuttePoly E ℱ` in
   `MvPolynomial (Fin 2) ℤ` evaluates to `2 ^ #E` at `(2, 2)` (hence never vanishes), factors out
   `y ^ #L` under disjoint loop adjunction, is multiplicative across binary and finite indexed
   direct sums, agrees with `Matroid.tuttePoly` on all hereditary greedoids and finite matroids,
   and takes the value `(x - 1)^2 y + x = x^2 y - 2 x y + x + y` on
   `PaperLib.Greedoid.chainGreedoidFin2`, exhibiting a negative `[x y]` coefficient `-2 < 0`
   impossible for any finite matroid.

## Main declarations

- `PaperLib.Greedoid.greedoidRank`, `PaperLib.Greedoid.greedoidRank_def`,
  `PaperLib.Greedoid.greedoidRank_empty`, `PaperLib.Greedoid.greedoidRank_le_card`,
  `PaperLib.Greedoid.greedoidRank_mono`,
  `PaperLib.Greedoid.exists_mem_subset_card_eq_greedoidRank`,
  `PaperLib.Greedoid.le_greedoidRank_of_mem_of_subset`,
  `PaperLib.Greedoid.greedoidRank_eq_card_of_mem`,
  `PaperLib.Greedoid.IsGreedoid.isGreedoidBase_iff_mem_and_card_eq_greedoidRank`,
  `PaperLib.Greedoid.greedoidRank_map_equiv`,
  `PaperLib.Greedoid.IsGreedoid.greedoidRank_union_eq_of_forall_insert`: greedoid rank API and
  Knapp–Noble rank-union theorem.
- `PaperLib.Greedoid.IsGreedoidLoop`, `PaperLib.Greedoid.isGreedoidLoop_def`,
  `PaperLib.Greedoid.isGreedoidLoop_iff`,
  `PaperLib.Greedoid.greedoidRank_insert_of_isGreedoidLoop`,
  `PaperLib.Greedoid.greedoidRank_union_of_forall_isGreedoidLoop`,
  `PaperLib.Greedoid.IsGreedoid.greedoidRank_union_of_forall_isGreedoidLoop`: greedoid loops and
  rank invariance.
- `PaperLib.Greedoid.greedoidDirectSum`, `PaperLib.Greedoid.greedoidDirectSum_def`,
  `PaperLib.Greedoid.mem_greedoidDirectSum_iff`, `PaperLib.Greedoid.greedoidPiDirectSum`,
  `PaperLib.Greedoid.greedoidPiDirectSum_def`, `PaperLib.Greedoid.mem_greedoidPiDirectSum_iff`,
  `PaperLib.Greedoid.IsGreedoid.greedoidDirectSum`,
  `PaperLib.Greedoid.IsGreedoid.greedoidPiDirectSum`,
  `PaperLib.Greedoid.greedoidRank_greedoidDirectSum`,
  `PaperLib.Greedoid.IsGreedoid.greedoidRank_greedoidDirectSum`,
  `PaperLib.Greedoid.greedoidRank_greedoidPiDirectSum`: binary and finite indexed direct sums of
  greedoids and rank additivity.
- `PaperLib.Greedoid.greedoidTuttePoly`, `PaperLib.Greedoid.greedoidTuttePoly_def`,
  `PaperLib.Greedoid.greedoidTuttePoly_empty`, `PaperLib.Greedoid.greedoidTuttePoly_map_equiv`,
  `PaperLib.Greedoid.aeval_two_two_greedoidTuttePoly`,
  `PaperLib.Greedoid.greedoidTuttePoly_ne_zero`,
  `PaperLib.Greedoid.IsGreedoid.greedoidTuttePoly_union_loops`,
  `PaperLib.Greedoid.IsGreedoid.greedoidTuttePoly_greedoidDirectSum`,
  `PaperLib.Greedoid.IsGreedoid.greedoidTuttePoly_greedoidPiDirectSum`,
  `PaperLib.Greedoid.IsGreedoid.toMatroid_tuttePoly_eq`,
  `PaperLib.Matroid.tuttePoly_eq_greedoidTuttePoly`,
  `PaperLib.Greedoid.greedoidTuttePoly_chainGreedoidFin2`,
  `PaperLib.Greedoid.coeff_one_one_greedoidTuttePoly_chainGreedoidFin2`,
  `PaperLib.Greedoid.not_exists_matroid_tuttePoly_eq_chainGreedoidFin2`: Gordon–McMahon greedoid
  Tutte polynomial, structural properties, matroid agreement, and separation from matroid Tutte
  polynomials.

## References

* Jianxuan Luo, Tingzeng Wu, Hong-Jian Lai, *On the Greedoid Tutte Polynomial for simple rooted
  graphs*, arXiv:2608.20843 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

variable {α β : Type*}

namespace Greedoid

/-! ### 1. Greedoid Rank, Attainment, Knapp–Noble Rank-Union, and Loops -/

section RankAndLoops

/-- The *greedoid rank* `greedoidRank ℱ A` of a finite set `A : Finset α` with respect to a family
`ℱ : Set (Finset α)` is the supremum of `#F` over all `F ∈ ℱ` satisfying `F ⊆ A`. -/
@[expose]
noncomputable def greedoidRank (ℱ : Set (Finset α)) (A : Finset α) : ℕ :=
  sSup (Finset.card '' {F ∈ ℱ | F ⊆ A})

/-- Definitional equality for `PaperLib.Greedoid.greedoidRank`. -/
theorem greedoidRank_def (ℱ : Set (Finset α)) (A : Finset α) :
    greedoidRank ℱ A = sSup (Finset.card '' {F ∈ ℱ | F ⊆ A}) :=
  rfl

private lemma bddAbove_card_image_subset (ℱ : Set (Finset α)) (A : Finset α) :
    BddAbove (Finset.card '' {F ∈ ℱ | F ⊆ A}) := by
  refine ⟨A.card, ?_⟩
  rintro _ ⟨F, ⟨_, hFA⟩, rfl⟩
  exact Finset.card_le_card hFA

/-- The greedoid rank of `A` is at most `#A`. -/
theorem greedoidRank_le_card (ℱ : Set (Finset α)) (A : Finset α) :
    greedoidRank ℱ A ≤ A.card := by
  rcases (Finset.card '' {F ∈ ℱ | F ⊆ A}).eq_empty_or_nonempty with hemp | hne
  · rw [greedoidRank_def, hemp, sSup_empty]
    exact bot_le
  · refine csSup_le hne ?_
    rintro _ ⟨F, ⟨_, hFA⟩, rfl⟩
    exact Finset.card_le_card hFA

/-- The greedoid rank of `∅` is `0`. -/
@[simp]
theorem greedoidRank_empty (ℱ : Set (Finset α)) : greedoidRank ℱ ∅ = 0 :=
  Nat.eq_zero_of_le_zero (greedoidRank_le_card ℱ ∅)

/-- Every feasible subset `F ∈ ℱ` contained in `A` satisfies `#F ≤ greedoidRank ℱ A`. -/
theorem le_greedoidRank_of_mem_of_subset {ℱ : Set (Finset α)} {F A : Finset α}
    (hF : F ∈ ℱ) (hFA : F ⊆ A) : F.card ≤ greedoidRank ℱ A :=
  le_csSup (bddAbove_card_image_subset ℱ A) ⟨F, ⟨hF, hFA⟩, rfl⟩

/-- Every feasible set `F ∈ ℱ` satisfies `greedoidRank ℱ F = #F`. -/
theorem greedoidRank_eq_card_of_mem {ℱ : Set (Finset α)} {F : Finset α} (hF : F ∈ ℱ) :
    greedoidRank ℱ F = F.card :=
  le_antisymm (greedoidRank_le_card ℱ F) (le_greedoidRank_of_mem_of_subset hF Finset.Subset.rfl)

/-- Greedoid rank is monotone with respect to inclusion. -/
theorem greedoidRank_mono (ℱ : Set (Finset α)) {A B : Finset α} (hAB : A ⊆ B) :
    greedoidRank ℱ A ≤ greedoidRank ℱ B := by
  rcases (Finset.card '' {F ∈ ℱ | F ⊆ A}).eq_empty_or_nonempty with hemp | hne
  · rw [greedoidRank_def, hemp, sSup_empty]
    exact bot_le
  · refine csSup_le hne ?_
    rintro _ ⟨F, ⟨hF, hFA⟩, rfl⟩
    exact le_greedoidRank_of_mem_of_subset hF (hFA.trans hAB)

/-- Whenever `∅ ∈ ℱ`, the greedoid rank of `A` is attained by some feasible subset `F ⊆ A`. -/
theorem exists_mem_subset_card_eq_greedoidRank {ℱ : Set (Finset α)} (hemp : ∅ ∈ ℱ)
    (A : Finset α) : ∃ F ∈ ℱ, F ⊆ A ∧ F.card = greedoidRank ℱ A := by
  have hne : (Finset.card '' {F ∈ ℱ | F ⊆ A}).Nonempty :=
    ⟨0, ∅, ⟨hemp, Finset.empty_subset A⟩, Finset.card_empty⟩
  obtain ⟨F, ⟨hF, hFA⟩, hcard⟩ := Nat.sSup_mem hne (bddAbove_card_image_subset ℱ A)
  exact ⟨F, hF, hFA, hcard⟩

/-- In a finite greedoid `(E, ℱ)`, a set `B` is a base of `ℱ` if and only if `B ∈ ℱ` and
`#B = greedoidRank ℱ E`. -/
theorem IsGreedoid.isGreedoidBase_iff_mem_and_card_eq_greedoidRank [DecidableEq α]
    {E : Finset α} {ℱ : Set (Finset α)} (hG : IsGreedoid E ℱ) {B : Finset α} :
    IsGreedoidBase ℱ B ↔ B ∈ ℱ ∧ B.card = greedoidRank ℱ E := by
  rw [isGreedoidBase_iff]
  constructor
  · rintro ⟨hB, hmax⟩
    obtain ⟨F, hF, -, hFcard⟩ := exists_mem_subset_card_eq_greedoidRank hG.empty_mem E
    refine ⟨hB, le_antisymm ?_ ?_⟩
    · exact le_greedoidRank_of_mem_of_subset hB (hG.subset_ground hB)
    · rw [← hFcard]
      exact hmax F hF
  · rintro ⟨hB, hBcard⟩
    refine ⟨hB, fun X hX ↦ ?_⟩
    rw [hBcard]
    exact le_greedoidRank_of_mem_of_subset hX (hG.subset_ground hX)

/-- Greedoid rank is invariant under transporting both `ℱ` and `A` along an equivalence
`e : α ≃ β`. -/
theorem greedoidRank_map_equiv (ℱ : Set (Finset α)) (A : Finset α) (e : α ≃ β) :
    greedoidRank ((fun X : Finset α ↦ X.map e.toEmbedding) '' ℱ) (A.map e.toEmbedding) =
      greedoidRank ℱ A := by
  rw [greedoidRank_def, greedoidRank_def]
  congr 1
  ext n
  constructor
  · rintro ⟨_, ⟨⟨F, hF, rfl⟩, hsub⟩, rfl⟩
    exact ⟨F, ⟨hF, Finset.map_subset_map.mp hsub⟩, (Finset.card_map _).symm⟩
  · rintro ⟨F, ⟨hF, hsub⟩, rfl⟩
    exact ⟨F.map e.toEmbedding, ⟨⟨F, hF, rfl⟩, Finset.map_subset_map.mpr hsub⟩, Finset.card_map _⟩

/-- **Knapp–Noble Rank-Union Theorem**: In a finite greedoid `(E, ℱ)`, if adjoining each single
element `b ∈ B` to `A` leaves the greedoid rank unchanged, then adjoining all of `B` leaves the
greedoid rank unchanged: `greedoidRank ℱ (A ∪ B) = greedoidRank ℱ A`. -/
theorem IsGreedoid.greedoidRank_union_eq_of_forall_insert [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hG : IsGreedoid E ℱ) {A B : Finset α}
    (hB : ∀ b ∈ B, greedoidRank ℱ (insert b A) = greedoidRank ℱ A) :
    greedoidRank ℱ (A ∪ B) = greedoidRank ℱ A := by
  refine le_antisymm ?_ (greedoidRank_mono ℱ Finset.subset_union_left)
  by_contra hlt
  replace hlt : greedoidRank ℱ A < greedoidRank ℱ (A ∪ B) := Nat.lt_of_not_ge hlt
  obtain ⟨X, hX, hXA, hXcard⟩ := exists_mem_subset_card_eq_greedoidRank hG.empty_mem A
  obtain ⟨Y, hY, hYAB, hYcard⟩ := exists_mem_subset_card_eq_greedoidRank hG.empty_mem (A ∪ B)
  have hXY : X.card < Y.card := by omega
  obtain ⟨y, hy, hins⟩ := hG.augment hX hY hXY
  rcases Finset.mem_sdiff.mp hy with ⟨hyY, hyX⟩
  have hins_card : (insert y X).card = greedoidRank ℱ A + 1 := by
    rw [Finset.card_insert_of_notMem hyX, hXcard]
  rcases Finset.mem_union.mp (hYAB hyY) with hyA | hyB
  · have hle := le_greedoidRank_of_mem_of_subset hins (Finset.insert_subset hyA hXA)
    omega
  · have hle := le_greedoidRank_of_mem_of_subset hins (Finset.insert_subset_insert y hXA)
    have hrank_ins := hB y hyB
    omega

/-- An element `e : α` is a *greedoid loop* of a set family `ℱ : Set (Finset α)` if no feasible set
`F ∈ ℱ` contains `e`. -/
@[expose]
def IsGreedoidLoop (ℱ : Set (Finset α)) (e : α) : Prop :=
  ∀ ⦃F : Finset α⦄, F ∈ ℱ → e ∉ F

/-- Definitional equality for `PaperLib.Greedoid.IsGreedoidLoop`. -/
theorem isGreedoidLoop_def (ℱ : Set (Finset α)) (e : α) :
    IsGreedoidLoop ℱ e = (∀ ⦃F : Finset α⦄, F ∈ ℱ → e ∉ F) :=
  rfl

/-- Logical characterization of `PaperLib.Greedoid.IsGreedoidLoop`. -/
@[grind =]
theorem isGreedoidLoop_iff (ℱ : Set (Finset α)) (e : α) :
    IsGreedoidLoop ℱ e ↔ ∀ ⦃F : Finset α⦄, F ∈ ℱ → e ∉ F :=
  Iff.rfl

/-- Inserting a greedoid loop leaves the greedoid rank of any finite set unchanged. -/
theorem greedoidRank_insert_of_isGreedoidLoop [DecidableEq α] {ℱ : Set (Finset α)} {e : α}
    (he : IsGreedoidLoop ℱ e) (A : Finset α) :
    greedoidRank ℱ (insert e A) = greedoidRank ℱ A := by
  rw [greedoidRank_def, greedoidRank_def]
  congr 2
  ext F
  refine ⟨fun ⟨hF, hsub⟩ ↦ ⟨hF, fun x hx ↦ ?_⟩,
    fun ⟨hF, hsub⟩ ↦ ⟨hF, hsub.trans (Finset.subset_insert e A)⟩⟩
  rcases Finset.mem_insert.mp (hsub hx) with rfl | hxA
  · exact (he hF hx).elim
  · exact hxA

/-- Taking the union with a finite set of greedoid loops leaves the greedoid rank unchanged. -/
theorem greedoidRank_union_of_forall_isGreedoidLoop [DecidableEq α] {ℱ : Set (Finset α)}
    (A : Finset α) {L : Finset α} (hL : ∀ e ∈ L, IsGreedoidLoop ℱ e) :
    greedoidRank ℱ (A ∪ L) = greedoidRank ℱ A := by
  rw [greedoidRank_def, greedoidRank_def]
  congr 2
  ext F
  refine ⟨fun ⟨hF, hsub⟩ ↦ ⟨hF, fun x hx ↦ ?_⟩,
    fun ⟨hF, hsub⟩ ↦ ⟨hF, hsub.trans Finset.subset_union_left⟩⟩
  rcases Finset.mem_union.mp (hsub hx) with hxA | hxL
  · exact hxA
  · exact (hL x hxL hF hx).elim

/-- In a finite greedoid `(E, ℱ)`, adjoining any finite set `L` of greedoid loops leaves the
greedoid rank of `A` unchanged. -/
theorem IsGreedoid.greedoidRank_union_of_forall_isGreedoidLoop [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hG : IsGreedoid E ℱ) (A : Finset α) {L : Finset α}
    (hL : ∀ e ∈ L, IsGreedoidLoop ℱ e) :
    greedoidRank ℱ (A ∪ L) = greedoidRank ℱ A :=
  hG.greedoidRank_union_eq_of_forall_insert fun e he ↦
    greedoidRank_insert_of_isGreedoidLoop (hL e he) A

end RankAndLoops

/-! ### 2. Binary and Finite Indexed Direct Sums of Greedoids -/

section DirectSum

/-- The *binary direct sum* of two set families `ℱ₁, ℱ₂ : Set (Finset α)`, consisting of all
unions `F₁ ∪ F₂` with `F₁ ∈ ℱ₁` and `F₂ ∈ ℱ₂`. -/
@[expose]
def greedoidDirectSum [DecidableEq α] (ℱ₁ ℱ₂ : Set (Finset α)) : Set (Finset α) :=
  {F | ∃ F₁ ∈ ℱ₁, ∃ F₂ ∈ ℱ₂, F = F₁ ∪ F₂}

/-- Definitional equality for `PaperLib.Greedoid.greedoidDirectSum`. -/
theorem greedoidDirectSum_def [DecidableEq α] (ℱ₁ ℱ₂ : Set (Finset α)) :
    greedoidDirectSum ℱ₁ ℱ₂ = {F | ∃ F₁ ∈ ℱ₁, ∃ F₂ ∈ ℱ₂, F = F₁ ∪ F₂} :=
  rfl

/-- Membership characterization for `PaperLib.Greedoid.greedoidDirectSum`. -/
@[grind =]
theorem mem_greedoidDirectSum_iff [DecidableEq α] (ℱ₁ ℱ₂ : Set (Finset α)) (F : Finset α) :
    F ∈ greedoidDirectSum ℱ₁ ℱ₂ ↔ ∃ F₁ ∈ ℱ₁, ∃ F₂ ∈ ℱ₂, F = F₁ ∪ F₂ :=
  Iff.rfl

/-- The *finite indexed direct sum* of a family `ℱ : ι → Set (Finset α)` over `s : Finset ι`,
consisting of all indexed unions `s.biUnion f` with `f i ∈ ℱ i` for every `i ∈ s`. -/
@[expose]
def greedoidPiDirectSum [DecidableEq α] {ι : Type*} (s : Finset ι)
    (ℱ : ι → Set (Finset α)) : Set (Finset α) :=
  {F | ∃ f : ι → Finset α, (∀ i ∈ s, f i ∈ ℱ i) ∧ F = s.biUnion f}

/-- Definitional equality for `PaperLib.Greedoid.greedoidPiDirectSum`. -/
theorem greedoidPiDirectSum_def [DecidableEq α] {ι : Type*} (s : Finset ι)
    (ℱ : ι → Set (Finset α)) :
    greedoidPiDirectSum s ℱ =
      {F | ∃ f : ι → Finset α, (∀ i ∈ s, f i ∈ ℱ i) ∧ F = s.biUnion f} :=
  rfl

/-- Membership characterization for `PaperLib.Greedoid.greedoidPiDirectSum`. -/
@[grind =]
theorem mem_greedoidPiDirectSum_iff [DecidableEq α] {ι : Type*} (s : Finset ι)
    (ℱ : ι → Set (Finset α)) (F : Finset α) :
    F ∈ greedoidPiDirectSum s ℱ ↔
      ∃ f : ι → Finset α, (∀ i ∈ s, f i ∈ ℱ i) ∧ F = s.biUnion f :=
  Iff.rfl

private lemma pairwiseDisjoint_of_subset {ι : Type*} {s : Finset ι}
    {E f : ι → Finset α} (hdisj : (s : Set ι).PairwiseDisjoint E)
    (hsub : ∀ i ∈ s, f i ⊆ E i) : (s : Set ι).PairwiseDisjoint f :=
  fun i hi j hj hij ↦ (hdisj hi hj hij).mono (hsub i hi) (hsub j hj)

/-- **Finite Indexed Direct Sum of Greedoids**: If `(E i, ℱ i)` is a finite greedoid for each
`i ∈ s` and the ground sets `(E i)_{i ∈ s}` are pairwise disjoint, then
`(s.biUnion E, greedoidPiDirectSum s ℱ)` is a finite greedoid. -/
theorem IsGreedoid.greedoidPiDirectSum [DecidableEq α] {ι : Type*} {s : Finset ι}
    {E : ι → Finset α} {ℱ : ι → Set (Finset α)} (hG : ∀ i ∈ s, IsGreedoid (E i) (ℱ i))
    (hdisj : (s : Set ι).PairwiseDisjoint E) :
    IsGreedoid (s.biUnion E) (Greedoid.greedoidPiDirectSum s ℱ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact Finset.biUnion_mono fun i hi ↦ (hG i hi).subset_ground (hf i hi)
  · exact ⟨fun _ ↦ ∅, fun i hi ↦ (hG i hi).empty_mem, by ext; simp⟩
  · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hcard
    have hf_sub : ∀ i ∈ s, f i ⊆ E i := fun i hi ↦ (hG i hi).subset_ground (hf i hi)
    have hg_sub : ∀ i ∈ s, g i ⊆ E i := fun i hi ↦ (hG i hi).subset_ground (hg i hi)
    rw [Finset.card_biUnion (pairwiseDisjoint_of_subset hdisj hf_sub),
      Finset.card_biUnion (pairwiseDisjoint_of_subset hdisj hg_sub)] at hcard
    obtain ⟨j, hj, hj_lt⟩ : ∃ j ∈ s, (f j).card < (g j).card := by
      by_contra hno
      push Not at hno
      exact Nat.not_le_of_gt hcard (Finset.sum_le_sum hno)
    obtain ⟨y, hy, hins⟩ := (hG j hj).augment (hf j hj) (hg j hj) hj_lt
    rcases Finset.mem_sdiff.mp hy with ⟨hyg, hyf⟩
    have hyE : y ∈ E j := hg_sub j hj hyg
    refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hj, hyg⟩, ?_⟩, ?_⟩
    · intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨i, hi, hyfi⟩
      by_cases hij : i = j
      · exact hyf (hij ▸ hyfi)
      · exact Finset.disjoint_left.mp (hdisj hi hj hij) (hf_sub i hi hyfi) hyE
    · refine ⟨Function.update f j (insert y (f j)), ?_, ?_⟩
      · intro i hi
        by_cases hij : i = j
        · subst hij
          simpa using hins
        · simpa [hij] using hf i hi
      · ext x
        simp only [Finset.mem_insert, Finset.mem_biUnion]
        constructor
        · rintro (rfl | ⟨i, hi, hx⟩)
          · exact ⟨j, hj, by simp⟩
          · by_cases hij : i = j
            · subst hij
              exact ⟨i, hi, by simp [hx]⟩
            · exact ⟨i, hi, by simp [hij, hx]⟩
        · rintro ⟨i, hi, hx⟩
          by_cases hij : i = j
          · subst hij
            rw [Function.update_self, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact Or.inl rfl
            · exact Or.inr ⟨i, hi, hx⟩
          · rw [Function.update_of_ne hij] at hx
            exact Or.inr ⟨i, hi, hx⟩

/-- **Binary Direct Sum of Greedoids**: If `(E₁, ℱ₁)` and `(E₂, ℱ₂)` are finite greedoids on
disjoint ground sets `Disjoint E₁ E₂`, then `(E₁ ∪ E₂, greedoidDirectSum ℱ₁ ℱ₂)` is a finite
greedoid. -/
theorem IsGreedoid.greedoidDirectSum [DecidableEq α] {E₁ E₂ : Finset α}
    {ℱ₁ ℱ₂ : Set (Finset α)} (hG₁ : IsGreedoid E₁ ℱ₁) (hG₂ : IsGreedoid E₂ ℱ₂)
    (hdisj : Disjoint E₁ E₂) :
    IsGreedoid (E₁ ∪ E₂) (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) := by
  refine ⟨?_, ⟨∅, hG₁.empty_mem, ∅, hG₂.empty_mem, by simp⟩, ?_⟩
  · rintro _ ⟨F₁, hF₁, F₂, hF₂, rfl⟩
    exact Finset.union_subset_union (hG₁.subset_ground hF₁) (hG₂.subset_ground hF₂)
  · rintro _ _ ⟨X₁, hX₁, X₂, hX₂, rfl⟩ ⟨Y₁, hY₁, Y₂, hY₂, rfl⟩ hcard
    have hXdisj : Disjoint X₁ X₂ :=
      hdisj.mono (hG₁.subset_ground hX₁) (hG₂.subset_ground hX₂)
    have hYdisj : Disjoint Y₁ Y₂ :=
      hdisj.mono (hG₁.subset_ground hY₁) (hG₂.subset_ground hY₂)
    rw [Finset.card_union_of_disjoint hXdisj, Finset.card_union_of_disjoint hYdisj] at hcard
    by_cases hlt₁ : X₁.card < Y₁.card
    · obtain ⟨y, hy, hins⟩ := hG₁.augment hX₁ hY₁ hlt₁
      rcases Finset.mem_sdiff.mp hy with ⟨hyY₁, hyX₁⟩
      have hyX₂ : y ∉ X₂ :=
        Finset.disjoint_left.mp (hdisj.mono (hG₁.subset_ground hY₁) (hG₂.subset_ground hX₂)) hyY₁
      refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hyY₁, ?_⟩,
        ⟨insert y X₁, hins, X₂, hX₂, (Finset.insert_union y X₁ X₂).symm⟩⟩
      simpa [Finset.mem_union, hyX₁] using hyX₂
    · have hlt₂ : X₂.card < Y₂.card := by omega
      obtain ⟨y, hy, hins⟩ := hG₂.augment hX₂ hY₂ hlt₂
      rcases Finset.mem_sdiff.mp hy with ⟨hyY₂, hyX₂⟩
      have hyX₁ : y ∉ X₁ :=
        Finset.disjoint_right.mp (hdisj.mono (hG₁.subset_ground hX₁) (hG₂.subset_ground hY₂)) hyY₂
      refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hyY₂, ?_⟩,
        ⟨X₁, hX₁, insert y X₂, hins, ?_⟩⟩
      · simpa [Finset.mem_union, hyX₂] using hyX₁
      · ext x
        simp

/-- **Rank Additivity for Finite Indexed Direct Sums**: For pairwise-disjoint greedoids
`(E i, ℱ i)_{i ∈ s}`, the greedoid rank of any finite set `A` in `greedoidPiDirectSum s ℱ` equals
`∑ i ∈ s, greedoidRank (ℱ i) (A ∩ E i)`. -/
theorem greedoidRank_greedoidPiDirectSum [DecidableEq α] {ι : Type*} {s : Finset ι}
    {E : ι → Finset α} {ℱ : ι → Set (Finset α)} (hG : ∀ i ∈ s, IsGreedoid (E i) (ℱ i))
    (hdisj : (s : Set ι).PairwiseDisjoint E) (A : Finset α) :
    greedoidRank (greedoidPiDirectSum s ℱ) A =
      ∑ i ∈ s, greedoidRank (ℱ i) (A ∩ E i) := by
  have hemp : (∅ : Finset α) ∈ greedoidPiDirectSum s ℱ :=
    (IsGreedoid.greedoidPiDirectSum hG hdisj).empty_mem
  refine le_antisymm ?_ ?_
  · obtain ⟨F, ⟨f, hf, rfl⟩, hFA, hFcard⟩ := exists_mem_subset_card_eq_greedoidRank hemp A
    rw [← hFcard]
    have hf_sub : ∀ i ∈ s, f i ⊆ E i := fun i hi ↦ (hG i hi).subset_ground (hf i hi)
    rw [Finset.card_biUnion (pairwiseDisjoint_of_subset hdisj hf_sub)]
    refine Finset.sum_le_sum fun i hi ↦ le_greedoidRank_of_mem_of_subset (hf i hi) ?_
    exact Finset.subset_inter ((Finset.subset_biUnion_of_mem f hi).trans hFA) (hf_sub i hi)
  · classical
    have hex : ∀ i : {i // i ∈ s},
        ∃ F ∈ ℱ i.val, F ⊆ A ∩ E i.val ∧ F.card = greedoidRank (ℱ i.val) (A ∩ E i.val) :=
      fun i ↦ exists_mem_subset_card_eq_greedoidRank (hG i.val i.property).empty_mem (A ∩ E i.val)
    choose g hg_mem hg_sub hg_card using hex
    let f : ι → Finset α := fun i ↦ if hi : i ∈ s then g ⟨i, hi⟩ else ∅
    have hf_mem : ∀ i ∈ s, f i ∈ ℱ i := fun i hi ↦ by simpa [f, hi] using hg_mem ⟨i, hi⟩
    have hf_subE : ∀ i ∈ s, f i ⊆ E i := fun i hi ↦
      (hG i hi).subset_ground (hf_mem i hi)
    have hf_subA : s.biUnion f ⊆ A := by
      refine Finset.biUnion_subset.mpr fun i hi ↦ ?_
      have hsub : f i ⊆ A ∩ E i := by simpa [f, hi] using hg_sub ⟨i, hi⟩
      exact hsub.trans Finset.inter_subset_left
    have hmem : s.biUnion f ∈ greedoidPiDirectSum s ℱ := ⟨f, hf_mem, rfl⟩
    calc
      ∑ i ∈ s, greedoidRank (ℱ i) (A ∩ E i)
        = ∑ i ∈ s, (f i).card := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simpa [f, hi] using (hg_card ⟨i, hi⟩).symm
      _ = (s.biUnion f).card :=
            (Finset.card_biUnion (pairwiseDisjoint_of_subset hdisj hf_subE)).symm
      _ ≤ greedoidRank (greedoidPiDirectSum s ℱ) A :=
            le_greedoidRank_of_mem_of_subset hmem hf_subA

/-- **Rank Additivity for Binary Direct Sums**: For disjoint greedoids `(E₁, ℱ₁)` and `(E₂, ℱ₂)`,
the greedoid rank of any finite set `A` in `greedoidDirectSum ℱ₁ ℱ₂` equals
`greedoidRank ℱ₁ (A ∩ E₁) + greedoidRank ℱ₂ (A ∩ E₂)`. -/
theorem greedoidRank_greedoidDirectSum [DecidableEq α] {E₁ E₂ : Finset α}
    {ℱ₁ ℱ₂ : Set (Finset α)} (hG₁ : IsGreedoid E₁ ℱ₁) (hG₂ : IsGreedoid E₂ ℱ₂)
    (hdisj : Disjoint E₁ E₂) (A : Finset α) :
    greedoidRank (greedoidDirectSum ℱ₁ ℱ₂) A =
      greedoidRank ℱ₁ (A ∩ E₁) + greedoidRank ℱ₂ (A ∩ E₂) := by
  have hemp : (∅ : Finset α) ∈ greedoidDirectSum ℱ₁ ℱ₂ :=
    (hG₁.greedoidDirectSum hG₂ hdisj).empty_mem
  refine le_antisymm ?_ ?_
  · obtain ⟨F, ⟨F₁, hF₁, F₂, hF₂, rfl⟩, hFA, hFcard⟩ :=
      exists_mem_subset_card_eq_greedoidRank hemp A
    rw [← hFcard,
      Finset.card_union_of_disjoint (hdisj.mono (hG₁.subset_ground hF₁) (hG₂.subset_ground hF₂))]
    exact Nat.add_le_add
      (le_greedoidRank_of_mem_of_subset hF₁
        (Finset.subset_inter (Finset.subset_union_left.trans hFA) (hG₁.subset_ground hF₁)))
      (le_greedoidRank_of_mem_of_subset hF₂
        (Finset.subset_inter (Finset.subset_union_right.trans hFA) (hG₂.subset_ground hF₂)))
  · obtain ⟨F₁, hF₁, hF₁sub, hF₁card⟩ :=
      exists_mem_subset_card_eq_greedoidRank hG₁.empty_mem (A ∩ E₁)
    obtain ⟨F₂, hF₂, hF₂sub, hF₂card⟩ :=
      exists_mem_subset_card_eq_greedoidRank hG₂.empty_mem (A ∩ E₂)
    have hdisjF : Disjoint F₁ F₂ :=
      hdisj.mono (hG₁.subset_ground hF₁) (hG₂.subset_ground hF₂)
    have hsubA : F₁ ∪ F₂ ⊆ A :=
      Finset.union_subset (hF₁sub.trans Finset.inter_subset_left)
        (hF₂sub.trans Finset.inter_subset_left)
    rw [← hF₁card, ← hF₂card, ← Finset.card_union_of_disjoint hdisjF]
    exact le_greedoidRank_of_mem_of_subset ⟨F₁, hF₁, F₂, hF₂, rfl⟩ hsubA

/-- Dot-notation alias for `greedoidRank_greedoidDirectSum`. -/
theorem IsGreedoid.greedoidRank_greedoidDirectSum [DecidableEq α] {E₁ E₂ : Finset α}
    {ℱ₁ ℱ₂ : Set (Finset α)} (hG₁ : IsGreedoid E₁ ℱ₁) (hG₂ : IsGreedoid E₂ ℱ₂)
    (hdisj : Disjoint E₁ E₂) (A : Finset α) :
    greedoidRank (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) A =
      greedoidRank ℱ₁ (A ∩ E₁) + greedoidRank ℱ₂ (A ∩ E₂) :=
  Greedoid.greedoidRank_greedoidDirectSum hG₁ hG₂ hdisj A

end DirectSum

/-! ### 3. The Gordon–McMahon Greedoid Tutte Polynomial -/

section TuttePolynomial

/-- The **Gordon–McMahon greedoid Tutte polynomial** (corank–nullity generating polynomial) of a
set family `ℱ : Set (Finset α)` on a finite ground set `E : Finset α`, valued in
`MvPolynomial (Fin 2) ℤ` with `X 0 = x` and `X 1 = y`:
`∑ A ∈ E.powerset, (X 0 - 1) ^ (ρ(E) - ρ(A)) * (X 1 - 1) ^ (#A - ρ(A))`. -/
@[expose]
noncomputable def greedoidTuttePoly (E : Finset α) (ℱ : Set (Finset α)) :
    MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ E.powerset,
    (MvPolynomial.X 0 - 1) ^ (greedoidRank ℱ E - greedoidRank ℱ A) *
      (MvPolynomial.X 1 - 1) ^ (A.card - greedoidRank ℱ A)

/-- Definitional equality for `PaperLib.Greedoid.greedoidTuttePoly`. -/
theorem greedoidTuttePoly_def (E : Finset α) (ℱ : Set (Finset α)) :
    greedoidTuttePoly E ℱ =
      ∑ A ∈ E.powerset,
        (MvPolynomial.X 0 - 1) ^ (greedoidRank ℱ E - greedoidRank ℱ A) *
          (MvPolynomial.X 1 - 1) ^ (A.card - greedoidRank ℱ A) :=
  rfl

/-- On the empty ground set, the greedoid Tutte polynomial equals `1`. -/
@[simp]
theorem greedoidTuttePoly_empty (ℱ : Set (Finset α)) :
    greedoidTuttePoly (∅ : Finset α) ℱ = 1 := by
  simp [greedoidTuttePoly_def]

/-- Transporting `(E, ℱ)` along an equivalence `e : α ≃ β` preserves `greedoidTuttePoly`. -/
theorem greedoidTuttePoly_map_equiv (E : Finset α) (ℱ : Set (Finset α)) (e : α ≃ β) :
    greedoidTuttePoly (E.map e.toEmbedding) ((fun X : Finset α ↦ X.map e.toEmbedding) '' ℱ) =
      greedoidTuttePoly E ℱ := by
  rw [greedoidTuttePoly_def, greedoidTuttePoly_def]
  symm
  refine Finset.sum_bij (fun A _ ↦ A.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro A hA
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hA))
  · intro A₁ _ A₂ _ hEq
    exact Finset.map_injective e.toEmbedding hEq
  · intro B hB
    refine ⟨B.map e.symm.toEmbedding, ?_, ?_⟩
    · refine Finset.mem_powerset.mpr ?_
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hyB, rfl⟩
      have hyE : y ∈ E.map e.toEmbedding := Finset.mem_powerset.mp hB hyB
      rcases Finset.mem_map.mp hyE with ⟨z, hzE, rfl⟩
      simpa using hzE
    · ext y
      simp
  · intro A _
    simp [greedoidRank_map_equiv]

/-- Evaluating `greedoidTuttePoly E ℱ` at `(2, 2)` yields `2 ^ #E`. -/
theorem aeval_two_two_greedoidTuttePoly (E : Finset α) (ℱ : Set (Finset α)) :
    MvPolynomial.aeval ![2, 2] (greedoidTuttePoly E ℱ) = (2 : ℤ) ^ E.card := by
  rw [greedoidTuttePoly_def, map_sum]
  have h21 : (2 : ℤ) - 1 = 1 := by norm_num
  have hterm :
      ∀ A ∈ E.powerset,
        (MvPolynomial.aeval ![(2 : ℤ), 2])
          ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
              (greedoidRank ℱ E - greedoidRank ℱ A) *
            (MvPolynomial.X 1 - 1) ^ (A.card - greedoidRank ℱ A)) = (1 : ℤ) := by
    intro A _
    simp [h21]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]

/-- The greedoid Tutte polynomial is never identically zero. -/
theorem greedoidTuttePoly_ne_zero (E : Finset α) (ℱ : Set (Finset α)) :
    greedoidTuttePoly E ℱ ≠ 0 := by
  intro hzero
  have heval := aeval_two_two_greedoidTuttePoly E ℱ
  rw [hzero, map_zero] at heval
  exact pow_ne_zero E.card (by decide : (2 : ℤ) ≠ 0) heval.symm

private lemma sum_powerset_pow_sub_one (L : Finset α) (p : MvPolynomial (Fin 2) ℤ) :
    (∑ S ∈ L.powerset, (p - 1) ^ S.card) = p ^ L.card := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht hmem
        rcases Finset.mem_image.mp hmem with ⟨u, _, rfl⟩
        exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))
      have hinj : ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, insert a A = insert a B → A = B := by
        intro A hA B hB hAB
        have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
        have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
        rw [← Finset.erase_insert haA, hAB, Finset.erase_insert haB]
      rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hcard :
          ∑ x ∈ s.powerset, (p - 1) ^ (insert a x).card =
            (p - 1) * ∑ x ∈ s.powerset, (p - 1) ^ x.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hax : a ∉ x := fun hmem ↦ ha (Finset.mem_powerset.mp hx hmem)
        rw [Finset.card_insert_of_notMem hax, pow_succ']
      rw [hcard, ih, Finset.card_insert_of_notMem ha, pow_succ']
      ring

private lemma sum_powerset_union_disjoint [DecidableEq α] {R : Type*} [AddCommMonoid R]
    {E₁ E₂ : Finset α} (hdisj : Disjoint E₁ E₂) (f : Finset α → R) :
    ∑ A ∈ (E₁ ∪ E₂).powerset, f A =
      ∑ p ∈ E₁.powerset ×ˢ E₂.powerset, f (p.1 ∪ p.2) := by
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨A₁, A₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hA₁, hA₂⟩
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp hA₁) (Finset.mem_powerset.mp hA₂))
  · rintro ⟨A₁, A₂⟩ hp ⟨B₁, B₂⟩ hq (heq : A₁ ∪ A₂ = B₁ ∪ B₂)
    rcases Finset.mem_product.mp hp with ⟨hA₁, hA₂⟩
    rcases Finset.mem_product.mp hq with ⟨hB₁, hB₂⟩
    replace hA₁ := Finset.mem_powerset.mp hA₁
    replace hA₂ := Finset.mem_powerset.mp hA₂
    replace hB₁ := Finset.mem_powerset.mp hB₁
    replace hB₂ := Finset.mem_powerset.mp hB₂
    have h₁ : A₁ = B₁ := by
      have hcongr := congrArg (· ∩ E₁) heq
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA₁,
        Finset.inter_eq_left.mpr hB₁, (hdisj.symm.mono_left hA₂).eq_bot,
        (hdisj.symm.mono_left hB₂).eq_bot] using hcongr
    have h₂ : A₂ = B₂ := by
      have hcongr := congrArg (· ∩ E₂) heq
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA₂,
        Finset.inter_eq_left.mpr hB₂, (hdisj.mono_left hA₁).eq_bot,
        (hdisj.mono_left hB₁).eq_bot] using hcongr
    exact Prod.ext h₁ h₂
  · intro A hA
    replace hA := Finset.mem_powerset.mp hA
    refine ⟨(A ∩ E₁, A ∩ E₂),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA]

/-- **Loop Factorization of the Greedoid Tutte Polynomial**: Adjoining a disjoint finite set `L` of
greedoid loops to the ground set `E` multiplies `greedoidTuttePoly` by `y ^ #L`. -/
theorem IsGreedoid.greedoidTuttePoly_union_loops [DecidableEq α] {E L : Finset α}
    {ℱ : Set (Finset α)} (hG : IsGreedoid E ℱ) (hdisj : Disjoint E L)
    (hL : ∀ e ∈ L, IsGreedoidLoop ℱ e) :
    greedoidTuttePoly (E ∪ L) ℱ = MvPolynomial.X 1 ^ L.card * greedoidTuttePoly E ℱ := by
  rw [greedoidTuttePoly_def, sum_powerset_union_disjoint hdisj, Finset.sum_product]
  have hrEL : greedoidRank ℱ (E ∪ L) = greedoidRank ℱ E :=
    hG.greedoidRank_union_of_forall_isGreedoidLoop E hL
  have hterm :
      ∀ A₀ ∈ E.powerset, ∀ S ∈ L.powerset,
        (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
            (greedoidRank ℱ (E ∪ L) - greedoidRank ℱ (A₀ ∪ S)) *
          (MvPolynomial.X 1 - 1) ^ ((A₀ ∪ S).card - greedoidRank ℱ (A₀ ∪ S)) =
        ((MvPolynomial.X 0 - 1) ^ (greedoidRank ℱ E - greedoidRank ℱ A₀) *
            (MvPolynomial.X 1 - 1) ^ (A₀.card - greedoidRank ℱ A₀)) *
          (MvPolynomial.X 1 - 1) ^ S.card := by
    intro A₀ hA₀ S hS
    have hA₀E : A₀ ⊆ E := Finset.mem_powerset.mp hA₀
    have hSL : S ⊆ L := Finset.mem_powerset.mp hS
    have hrAS : greedoidRank ℱ (A₀ ∪ S) = greedoidRank ℱ A₀ :=
      hG.greedoidRank_union_of_forall_isGreedoidLoop A₀ (fun e he ↦ hL e (hSL he))
    have hcard : (A₀ ∪ S).card = A₀.card + S.card :=
      Finset.card_union_of_disjoint (hdisj.mono hA₀E hSL)
    have hle : greedoidRank ℱ A₀ ≤ A₀.card := greedoidRank_le_card ℱ A₀
    have hsub : A₀.card + S.card - greedoidRank ℱ A₀ = (A₀.card - greedoidRank ℱ A₀) + S.card := by
      omega
    rw [hrEL, hrAS, hcard, hsub, pow_add]
    ring
  calc
    ∑ A₀ ∈ E.powerset, ∑ S ∈ L.powerset,
        (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
            (greedoidRank ℱ (E ∪ L) - greedoidRank ℱ (A₀ ∪ S)) *
          (MvPolynomial.X 1 - 1) ^ ((A₀ ∪ S).card - greedoidRank ℱ (A₀ ∪ S))
      = ∑ A₀ ∈ E.powerset, ∑ S ∈ L.powerset,
          ((MvPolynomial.X 0 - 1) ^ (greedoidRank ℱ E - greedoidRank ℱ A₀) *
            (MvPolynomial.X 1 - 1) ^ (A₀.card - greedoidRank ℱ A₀)) *
            (MvPolynomial.X 1 - 1) ^ S.card :=
        Finset.sum_congr rfl fun A₀ hA₀ ↦ Finset.sum_congr rfl fun S hS ↦ hterm A₀ hA₀ S hS
    _ = (∑ A₀ ∈ E.powerset,
          (MvPolynomial.X 0 - 1) ^ (greedoidRank ℱ E - greedoidRank ℱ A₀) *
            (MvPolynomial.X 1 - 1) ^ (A₀.card - greedoidRank ℱ A₀)) *
          (∑ S ∈ L.powerset, (MvPolynomial.X 1 - 1) ^ S.card) := by
        rw [← Finset.sum_mul_sum]
    _ = MvPolynomial.X 1 ^ L.card * greedoidTuttePoly E ℱ := by
        rw [sum_powerset_pow_sub_one, mul_comm, ← greedoidTuttePoly_def]

/-- **Gordon–McMahon Binary Direct-Sum Multiplicativity**: For finite greedoids `(E₁, ℱ₁)` and
`(E₂, ℱ₂)` on disjoint ground sets `Disjoint E₁ E₂`, the greedoid Tutte polynomial of their direct
sum equals the product of their greedoid Tutte polynomials. -/
theorem IsGreedoid.greedoidTuttePoly_greedoidDirectSum [DecidableEq α] {E₁ E₂ : Finset α}
    {ℱ₁ ℱ₂ : Set (Finset α)} (hG₁ : IsGreedoid E₁ ℱ₁) (hG₂ : IsGreedoid E₂ ℱ₂)
    (hdisj : Disjoint E₁ E₂) :
    greedoidTuttePoly (E₁ ∪ E₂) (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) =
      greedoidTuttePoly E₁ ℱ₁ * greedoidTuttePoly E₂ ℱ₂ := by
  rw [greedoidTuttePoly_def, sum_powerset_union_disjoint hdisj, Finset.sum_product]
  have hinter₁ : (E₁ ∪ E₂) ∩ E₁ = E₁ := by simp
  have hinter₂ : (E₁ ∪ E₂) ∩ E₂ = E₂ := by simp
  have hrE :
      greedoidRank (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) (E₁ ∪ E₂) =
        greedoidRank ℱ₁ E₁ + greedoidRank ℱ₂ E₂ := by
    rw [hG₁.greedoidRank_greedoidDirectSum hG₂ hdisj (E₁ ∪ E₂), hinter₁, hinter₂]
  have hterm :
      ∀ A₁ ∈ E₁.powerset, ∀ A₂ ∈ E₂.powerset,
        (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
            (greedoidRank (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) (E₁ ∪ E₂) -
              greedoidRank (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) (A₁ ∪ A₂)) *
          (MvPolynomial.X 1 - 1) ^
            ((A₁ ∪ A₂).card - greedoidRank (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) (A₁ ∪ A₂)) =
        ((MvPolynomial.X 0 - 1) ^ (greedoidRank ℱ₁ E₁ - greedoidRank ℱ₁ A₁) *
            (MvPolynomial.X 1 - 1) ^ (A₁.card - greedoidRank ℱ₁ A₁)) *
          ((MvPolynomial.X 0 - 1) ^ (greedoidRank ℱ₂ E₂ - greedoidRank ℱ₂ A₂) *
            (MvPolynomial.X 1 - 1) ^ (A₂.card - greedoidRank ℱ₂ A₂)) := by
    intro A₁ hA₁ A₂ hA₂
    replace hA₁ := Finset.mem_powerset.mp hA₁
    replace hA₂ := Finset.mem_powerset.mp hA₂
    have hAi₁ : (A₁ ∪ A₂) ∩ E₁ = A₁ := by
      simp [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA₁,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hA₂)]
    have hAi₂ : (A₁ ∪ A₂) ∩ E₂ = A₂ := by
      simp [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA₂,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hA₁)]
    have hrA :
        greedoidRank (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) (A₁ ∪ A₂) =
          greedoidRank ℱ₁ A₁ + greedoidRank ℱ₂ A₂ := by
      rw [hG₁.greedoidRank_greedoidDirectSum hG₂ hdisj (A₁ ∪ A₂), hAi₁, hAi₂]
    have hcard : (A₁ ∪ A₂).card = A₁.card + A₂.card :=
      Finset.card_union_of_disjoint (hdisj.mono hA₁ hA₂)
    have hleE₁ : greedoidRank ℱ₁ A₁ ≤ greedoidRank ℱ₁ E₁ := greedoidRank_mono ℱ₁ hA₁
    have hleE₂ : greedoidRank ℱ₂ A₂ ≤ greedoidRank ℱ₂ E₂ := greedoidRank_mono ℱ₂ hA₂
    have hleC₁ : greedoidRank ℱ₁ A₁ ≤ A₁.card := greedoidRank_le_card ℱ₁ A₁
    have hleC₂ : greedoidRank ℱ₂ A₂ ≤ A₂.card := greedoidRank_le_card ℱ₂ A₂
    have hsub₁ :
        (greedoidRank ℱ₁ E₁ + greedoidRank ℱ₂ E₂) - (greedoidRank ℱ₁ A₁ + greedoidRank ℱ₂ A₂) =
          (greedoidRank ℱ₁ E₁ - greedoidRank ℱ₁ A₁) + (greedoidRank ℱ₂ E₂ - greedoidRank ℱ₂ A₂) :=
      by omega
    have hsub₂ :
        (A₁.card + A₂.card) - (greedoidRank ℱ₁ A₁ + greedoidRank ℱ₂ A₂) =
          (A₁.card - greedoidRank ℱ₁ A₁) + (A₂.card - greedoidRank ℱ₂ A₂) :=
      by omega
    rw [hrE, hrA, hcard, hsub₁, hsub₂, pow_add, pow_add]
    ring
  calc
    ∑ A₁ ∈ E₁.powerset, ∑ A₂ ∈ E₂.powerset,
        (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
            (greedoidRank (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) (E₁ ∪ E₂) -
              greedoidRank (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) (A₁ ∪ A₂)) *
          (MvPolynomial.X 1 - 1) ^
            ((A₁ ∪ A₂).card - greedoidRank (Greedoid.greedoidDirectSum ℱ₁ ℱ₂) (A₁ ∪ A₂))
      = ∑ A₁ ∈ E₁.powerset, ∑ A₂ ∈ E₂.powerset,
          ((MvPolynomial.X 0 - 1) ^ (greedoidRank ℱ₁ E₁ - greedoidRank ℱ₁ A₁) *
            (MvPolynomial.X 1 - 1) ^ (A₁.card - greedoidRank ℱ₁ A₁)) *
          ((MvPolynomial.X 0 - 1) ^ (greedoidRank ℱ₂ E₂ - greedoidRank ℱ₂ A₂) *
            (MvPolynomial.X 1 - 1) ^ (A₂.card - greedoidRank ℱ₂ A₂)) :=
        Finset.sum_congr rfl fun A₁ hA₁ ↦ Finset.sum_congr rfl fun A₂ hA₂ ↦ hterm A₁ hA₁ A₂ hA₂
    _ = greedoidTuttePoly E₁ ℱ₁ * greedoidTuttePoly E₂ ℱ₂ := by
        rw [← Finset.sum_mul_sum, ← greedoidTuttePoly_def, ← greedoidTuttePoly_def]

private lemma greedoidPiDirectSum_insert {ι : Type*} [DecidableEq α] [DecidableEq ι] {a : ι}
    {s : Finset ι} (ha : a ∉ s) (ℱ : ι → Set (Finset α)) :
    greedoidPiDirectSum (insert a s) ℱ =
      greedoidDirectSum (ℱ a) (greedoidPiDirectSum s ℱ) := by
  ext F
  simp only [mem_greedoidPiDirectSum_iff, mem_greedoidDirectSum_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f a, hf a (Finset.mem_insert_self a s), s.biUnion f,
      ⟨f, fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), rfl⟩, Finset.biUnion_insert⟩
  · rintro ⟨F₁, hF₁, _, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨Function.update g a F₁, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using hF₁
      · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
        simpa [hia] using hg i his
    · rw [Finset.biUnion_insert, Function.update_self]
      congr 1
      refine Finset.biUnion_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp [hia]

/-- **Gordon–McMahon Finite-Family Direct-Sum Product Formula**: For any finite family
`(E i, ℱ i)_{i ∈ s}` of greedoids on pairwise-disjoint ground sets, the greedoid Tutte polynomial
of `greedoidPiDirectSum s ℱ` on `s.biUnion E` equals `∏ i ∈ s, greedoidTuttePoly (E i) (ℱ i)`. -/
theorem IsGreedoid.greedoidTuttePoly_greedoidPiDirectSum [DecidableEq α] {ι : Type*}
    {s : Finset ι} {E : ι → Finset α} {ℱ : ι → Set (Finset α)}
    (hG : ∀ i ∈ s, IsGreedoid (E i) (ℱ i)) (hdisj : (s : Set ι).PairwiseDisjoint E) :
    greedoidTuttePoly (s.biUnion E) (Greedoid.greedoidPiDirectSum s ℱ) =
      ∏ i ∈ s, greedoidTuttePoly (E i) (ℱ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have hGa : IsGreedoid (E a) (ℱ a) := hG a (Finset.mem_insert_self a t)
      have hGt : ∀ i ∈ t, IsGreedoid (E i) (ℱ i) :=
        fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
      have hdisj_t : (t : Set ι).PairwiseDisjoint E :=
        hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
      have hdisj_at : Disjoint (E a) (t.biUnion E) := by
        rw [Finset.disjoint_biUnion_right]
        intro i hi
        have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
        exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) hai
      rw [Finset.biUnion_insert, greedoidPiDirectSum_insert ha, Finset.prod_insert ha,
        hGa.greedoidTuttePoly_greedoidDirectSum (IsGreedoid.greedoidPiDirectSum hGt hdisj_t)
          hdisj_at,
        ih hGt hdisj_t]

end TuttePolynomial

/-! ### 4. Exact Agreement with the Matroid Tutte Polynomial -/

section MatroidAgreement

private lemma matroid_rk_eq_greedoidRank (M : _root_.Matroid α) {E A : Finset α}
    (hE : M.E = (E : Set α)) (hAE : A ⊆ E) :
    M.rk (A : Set α) = greedoidRank {S : Finset α | M.Indep (S : Set α)} A := by
  have hAfin : (A : Set α).Finite := A.finite_toSet
  have hsubE : (A : Set α) ⊆ M.E := hE ▸ Finset.coe_subset.mpr hAE
  obtain ⟨I, hI⟩ := M.exists_isBasis (A : Set α) hsubE
  have hIfin : I.Finite := hAfin.subset hI.subset
  let If : Finset α := hIfin.toFinset
  have hIf_coe : (If : Set α) = I := hIfin.coe_toFinset
  have hIf_indep : M.Indep (If : Set α) := hIf_coe.symm ▸ hI.indep
  have hIf_sub : If ⊆ A := by
    rw [← Finset.coe_subset, hIf_coe]
    exact hI.subset
  refine le_antisymm ?_ ?_
  · rw [hI.rk_eq_ncard, ← hIf_coe, Set.ncard_coe_finset]
    exact le_greedoidRank_of_mem_of_subset hIf_indep hIf_sub
  · have hemp : (∅ : Finset α) ∈ {S : Finset α | M.Indep (S : Set α)} := by
      change M.Indep (↑(∅ : Finset α) : Set α)
      simp
    obtain ⟨F, hF, hFA, hFcard⟩ := exists_mem_subset_card_eq_greedoidRank hemp A
    have hMfin : M.Finite := ⟨hE ▸ E.finite_toSet⟩
    rw [← hFcard, ← Set.ncard_coe_finset, ← hF.rk_eq_ncard]
    exact M.rk_mono (Finset.coe_subset.mpr hFA)

end MatroidAgreement

end Greedoid

namespace Matroid

/-- **Matroid Tutte Polynomial Equals Greedoid Tutte Polynomial**: For any `M : Matroid α` whose
ground set equals `(E : Set α)`, `M.tuttePoly` coincides with the Gordon–McMahon greedoid Tutte
polynomial of the finite independent sets of `M` on `E`. -/
theorem tuttePoly_eq_greedoidTuttePoly (M : _root_.Matroid α) (E : Finset α)
    (hE : M.E = (E : Set α)) :
    M.tuttePoly = Greedoid.greedoidTuttePoly E {S : Finset α | M.Indep (S : Set α)} := by
  classical
  let ℱM : Set (Finset α) := {S : Finset α | M.Indep (S : Set α)}
  have hMfin : M.Finite := ⟨hE ▸ E.finite_toSet⟩
  have hrE : M.rk M.E = Greedoid.greedoidRank ℱM E := by
    rw [hE]
    exact Greedoid.matroid_rk_eq_greedoidRank M hE Finset.Subset.rfl
  rw [_root_.Matroid.tuttePoly_def,
    finsum_subtype_eq_finsum_cond
      (f := fun A : Set α ↦
        (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A)
      (· ⊆ M.E)]
  change (∑ᶠ A ∈ Set.powerset M.E,
      (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A) =
    Greedoid.greedoidTuttePoly E ℱM
  rw [finsum_mem_eq_finite_toFinset_sum _ M.ground_finite.powerset,
    Greedoid.greedoidTuttePoly_def]
  symm
  refine Finset.sum_bij (fun (A : Finset α) _ ↦ (A : Set α)) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Set.Finite.mem_toFinset, Set.mem_powerset_iff, hE]
    exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)
  · intro A₁ _ A₂ _ hEq
    exact Finset.coe_inj.mp hEq
  · intro S hS
    rw [Set.Finite.mem_toFinset, Set.mem_powerset_iff, hE] at hS
    have hSfin : S.Finite := E.finite_toSet.subset hS
    refine ⟨hSfin.toFinset, Finset.mem_powerset.mpr ?_, hSfin.coe_toFinset⟩
    rw [← Finset.coe_subset, hSfin.coe_toFinset]
    exact hS
  · intro A hA
    have hAE : A ⊆ E := Finset.mem_powerset.mp hA
    have hAS : (A : Set α) ⊆ M.E := hE ▸ Finset.coe_subset.mpr hAE
    have hrA : M.rk (A : Set α) = Greedoid.greedoidRank ℱM A :=
      Greedoid.matroid_rk_eq_greedoidRank M hE hAE
    have hcorank :
        M.corank (A : Set α) = Greedoid.greedoidRank ℱM E - Greedoid.greedoidRank ℱM A := by
      have h1 := M.rk_add_corank (A : Set α)
      have h2 : M.rank = M.rk M.E := M.rk_ground.symm
      omega
    have hnullity : M.nullity (A : Set α) = A.card - Greedoid.greedoidRank ℱM A := by
      have hsub : (A : Set α) ∩ M.E = (A : Set α) := Set.inter_eq_self_of_subset_left hAS
      have h1 := M.rk_add_nullity (X := (A : Set α)) (hsub.symm ▸ A.finite_toSet)
      rw [hsub, Set.ncard_coe_finset] at h1
      omega
    rw [hcorank, hnullity]

end Matroid

namespace Greedoid

section MatroidAgreementBridge

/-- For any hereditary finite greedoid `(E, ℱ)`, the Tutte polynomial of its associated matroid
`hG.toMatroid hhered` equals `greedoidTuttePoly E ℱ`. -/
theorem IsGreedoid.toMatroid_tuttePoly_eq [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) (hhered : ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ) :
    (hG.toMatroid hhered).tuttePoly = greedoidTuttePoly E ℱ := by
  rw [PaperLib.Matroid.tuttePoly_eq_greedoidTuttePoly (hG.toMatroid hhered) E
    (hG.toMatroid_ground hhered)]
  congr 1
  ext S
  exact hG.toMatroid_indep_coe_iff hhered S

end MatroidAgreementBridge

/-! ### 5. Separation Benchmark on `chainGreedoidFin2` -/

section Separation

private lemma greedoidRank_chainGreedoidFin2_singleton_zero :
    greedoidRank chainGreedoidFin2 ({0} : Finset (Fin 2)) = 1 :=
  greedoidRank_eq_card_of_mem (Or.inr (Or.inl rfl))

private lemma greedoidRank_chainGreedoidFin2_singleton_one :
    greedoidRank chainGreedoidFin2 ({1} : Finset (Fin 2)) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  obtain ⟨F, hF, hsub, hcard⟩ :=
    exists_mem_subset_card_eq_greedoidRank isGreedoid_chainGreedoidFin2.empty_mem
      ({1} : Finset (Fin 2))
  rw [← hcard]
  rcases hF with rfl | rfl | rfl
  · simp
  · exfalso
    exact absurd hsub (by decide)
  · exfalso
    exact absurd hsub (by decide)

private lemma greedoidRank_chainGreedoidFin2_univ :
    greedoidRank chainGreedoidFin2 (Finset.univ : Finset (Fin 2)) = 2 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv]
  exact greedoidRank_eq_card_of_mem (Or.inr (Or.inr rfl))

/-- **Explicit Tutte Polynomial of `chainGreedoidFin2`**: On `E = Finset.univ : Finset (Fin 2)`,
the non-hereditary chain greedoid `{∅, {0}, {0, 1}}` has greedoid Tutte polynomial
`(x - 1)^2 y + x`. -/
theorem greedoidTuttePoly_chainGreedoidFin2 :
    greedoidTuttePoly (Finset.univ : Finset (Fin 2)) chainGreedoidFin2 =
      (MvPolynomial.X 0 - 1) ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 := by
  have hpow :
      (Finset.univ : Finset (Fin 2)).powerset =
        {∅, ({0} : Finset (Fin 2)), ({1} : Finset (Fin 2)), (Finset.univ : Finset (Fin 2))} := by
    decide
  rw [greedoidTuttePoly_def, hpow]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [greedoidRank_empty, greedoidRank_chainGreedoidFin2_singleton_zero,
    greedoidRank_chainGreedoidFin2_singleton_one, greedoidRank_chainGreedoidFin2_univ]
  have hc0 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have hc1 : ({1} : Finset (Fin 2)).card = 1 := by decide
  have hcu : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  rw [Finset.card_empty, hc0, hc1, hcu]
  ring

/-- The `[x y]` coefficient (`Finsupp.equivFunOnFinite.symm ![1, 1]`) of
`greedoidTuttePoly Finset.univ chainGreedoidFin2` equals `-2` (in particular, it is strictly
negative, contrasting with `Matroid.tuttePoly_coeff_nonneg`). -/
theorem coeff_one_one_greedoidTuttePoly_chainGreedoidFin2 :
    (greedoidTuttePoly (Finset.univ : Finset (Fin 2)) chainGreedoidFin2).coeff
        (Finsupp.equivFunOnFinite.symm ![1, 1]) = -2 := by
  let m : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1]
  have hm_eq : m = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext i
    fin_cases i <;> simp [m]
  have hexp :
      greedoidTuttePoly (Finset.univ : Finset (Fin 2)) chainGreedoidFin2 =
        MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 +
          MvPolynomial.monomial m (-2) +
          MvPolynomial.monomial (Finsupp.single 0 1) 1 +
          MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
    have h1 :
        (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
          MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul]
    have h2 :
        (MvPolynomial.C (-2) * (MvPolynomial.X 0 * MvPolynomial.X 1) :
          MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial m (-2) := by
      rw [hm_eq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [greedoidTuttePoly_chainGreedoidFin2, ← h1, ← h2, ← MvPolynomial.X, ← MvPolynomial.X,
      map_neg, map_ofNat]
    ring
  have hne1 : m ≠ Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 := by
    intro hEq
    have hval := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
    simp [m] at hval
  have hne3 : m ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro hEq
    have hval := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
    simp [m] at hval
  have hne4 : m ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro hEq
    have hval := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
    simp [m] at hval
  change (greedoidTuttePoly (Finset.univ : Finset (Fin 2)) chainGreedoidFin2).coeff m = -2
  rw [hexp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
  simp only [add_apply, MvPolynomial.coeff_monomial, ↓reduceIte, ite_eq_right hne1,
    ite_eq_right hne3, ite_eq_right hne4]
  norm_num

/-- **Strict Separation from Matroid Tutte Polynomials**: No finite matroid on any ground type has
Tutte polynomial equal to `greedoidTuttePoly Finset.univ chainGreedoidFin2`. -/
theorem not_exists_matroid_tuttePoly_eq_chainGreedoidFin2 {γ : Type*} :
    ¬ ∃ (M : _root_.Matroid γ) (_ : M.Finite),
        M.tuttePoly = greedoidTuttePoly (Finset.univ : Finset (Fin 2)) chainGreedoidFin2 := by
  rintro ⟨M, hfin, hEq⟩
  have hnonneg : 0 ≤ M.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![1, 1]) :=
    @_root_.Matroid.tuttePoly_coeff_nonneg _ M hfin (Finsupp.equivFunOnFinite.symm ![1, 1])
  rw [hEq, coeff_one_one_greedoidTuttePoly_chainGreedoidFin2] at hnonneg
  omega

end Separation

end Greedoid

end PaperLib
