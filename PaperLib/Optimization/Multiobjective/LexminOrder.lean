module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Lexicographic Minimax Order and Midpoint Improvement

Reusable optimization theory for normalized ratio vectors, superlevel counting functions, and the
weighted lexicographic minimax ("lexmin") strict order on real coordinate spaces `ι → ℝ`:

1. **Normalized ratio vectors (`Optimization.ratioVec`)**: coordinatewise ratio
   `ratioVec lam x i = x i / lam i`, linearity (`ratioVec_add`, `ratioVec_smul`,
   `ratioVec_midpoint`), continuity (`continuous_ratioVec`), and injectivity under nonzero or
   strictly positive weights (`ratioVec_injective_of_ne_zero`, `ratioVec_injective_of_pos`).
2. **Superlevel counting (`Optimization.levelSetSize`)**: the number `levelSetSize lam x z` of
   coordinates with `z ≤ ratioVec lam x i`, antitonicity (`levelSetSize_antitone`), vanishing and
   saturation characterizations, equivalence invariance (`levelSetSize_comp_equiv`), and sum-type
   additivity (`levelSetSize_sum`).
3. **Lexicographic minimax strict order (`Optimization.LexminLt`)**: strict order defined by the
   highest threshold `z` where the superlevel counts differ (`isStrictOrder_lexminLt`), total
   trichotomy up to equal superlevel counts (`exists_eq_or_lexminLt`), permutation-equivalence
   characterization of equal level-set counts (`levelSetSize_eq_iff_exists_perm`), and strict
   midpoint improvement between distinct tied vectors (`lexminLt_midpoint_of_not_lexminLt`).
4. **Coordinate splitting and restriction**: invariance of `LexminLt` when right/left sum
   coordinates or complementary subtype coordinates agree (`lexminLt_sum_iff_of_eq_right`,
   `lexminLt_sum_iff_of_eq_left`, `lexminLt_subtype_iff_of_eq`).

## Main declarations

- `Optimization.ratioVec`, `Optimization.ratioVec_def`, `Optimization.ratioVec_apply`,
  `Optimization.ratioVec_zero`, `Optimization.ratioVec_add`, `Optimization.ratioVec_sub`,
  `Optimization.ratioVec_neg`, `Optimization.ratioVec_smul`, `Optimization.ratioVec_midpoint`,
  `Optimization.ratioVec_comp`, `Optimization.ratioVec_nonneg_of_nonneg`,
  `Optimization.ratioVec_injective_of_ne_zero`, `Optimization.ratioVec_injective_of_pos`,
  `Optimization.continuous_ratioVec`.
- `Optimization.levelSetSize`, `Optimization.levelSetSize_def`, `Optimization.levelSetSize_eq`,
  `Optimization.levelSetSize_le_card`, `Optimization.levelSetSize_antitone`,
  `Optimization.levelSetSize_eq_zero_of_lt`, `Optimization.levelSetSize_eq_zero_iff`,
  `Optimization.levelSetSize_pos_iff`, `Optimization.levelSetSize_eq_card_of_le`,
  `Optimization.levelSetSize_eq_card_iff`, `Optimization.levelSetSize_congr_ratioVec`,
  `Optimization.levelSetSize_comp_equiv`, `Optimization.levelSetSize_sum`.
- `Optimization.LexminLt`, `Optimization.lexminLt_def`, `Optimization.lexminLt_iff`,
  `Optimization.lexminLt_irrefl`, `Optimization.lexminLt_asymm`, `Optimization.lexminLt_trans`,
  `Optimization.isStrictOrder_lexminLt`, `Optimization.lexminLt_comp_equiv`,
  `Optimization.exists_eq_or_lexminLt`, `Optimization.levelSetSize_eq_iff_exists_perm`,
  `Optimization.lexminLt_midpoint_of_not_lexminLt`,
  `Optimization.lexminLt_midpoint_of_not_lexminLt_midpoint`.
- `Optimization.lexminLt_sum_iff_of_eq_right`, `Optimization.lexminLt_sum_iff_of_eq_left`,
  `Optimization.lexminLt_subtype_iff_of_eq`.

## References

* Vladimir Gurvich, *Balanced flows for transshipment problems*, arXiv:2011.05481 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Set

namespace Optimization

/-! ### Normalized Ratio Vectors -/

section RatioVec

variable {ι κ : Type*}

/-- Coordinatewise weighted ratio vector `i ↦ x i / lam i`. -/
noncomputable def ratioVec (lam x : ι → ℝ) : ι → ℝ :=
  fun i ↦ x i / lam i

/-- Definitional unfolding of `Optimization.ratioVec`. -/
theorem ratioVec_def (lam x : ι → ℝ) :
    ratioVec lam x = fun i ↦ x i / lam i :=
  rfl

/-- Evaluation of `Optimization.ratioVec` at a coordinate `i`. -/
@[simp, grind =]
theorem ratioVec_apply (lam x : ι → ℝ) (i : ι) :
    ratioVec lam x i = x i / lam i :=
  rfl

/-- `ratioVec` sends the zero vector to `0`. -/
@[simp]
theorem ratioVec_zero (lam : ι → ℝ) :
    ratioVec lam 0 = 0 := by
  ext i
  simp

/-- `ratioVec` is additive in `x`. -/
@[simp]
theorem ratioVec_add (lam x y : ι → ℝ) :
    ratioVec lam (x + y) = ratioVec lam x + ratioVec lam y := by
  ext i
  simp [add_div]

/-- `ratioVec` is subtractive in `x`. -/
@[simp]
theorem ratioVec_sub (lam x y : ι → ℝ) :
    ratioVec lam (x - y) = ratioVec lam x - ratioVec lam y := by
  ext i
  simp [sub_div]

/-- `ratioVec` commutes with negation in `x`. -/
@[simp]
theorem ratioVec_neg (lam x : ι → ℝ) :
    ratioVec lam (-x) = -ratioVec lam x := by
  ext i
  simp [neg_div]

/-- `ratioVec` commutes with scalar multiplication in `x`. -/
@[simp]
theorem ratioVec_smul (lam : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    ratioVec lam (c • x) = c • ratioVec lam x := by
  ext i
  simp [mul_div_assoc']

/-- `ratioVec` commutes with `midpoint ℝ`. -/
theorem ratioVec_midpoint (lam x y : ι → ℝ) :
    ratioVec lam (midpoint ℝ x y) = midpoint ℝ (ratioVec lam x) (ratioVec lam y) := by
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, ratioVec_smul, ratioVec_add]

/-- Reindexing both weights and vectors commutes with `ratioVec`. -/
theorem ratioVec_comp (lam x : ι → ℝ) (f : κ → ι) :
    ratioVec (lam ∘ f) (x ∘ f) = ratioVec lam x ∘ f :=
  rfl

/-- Nonnegativity of `x` and `lam` imply nonnegativity of `ratioVec lam x`. -/
theorem ratioVec_nonneg_of_nonneg {lam x : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hx : ∀ i, 0 ≤ x i)
    (i : ι) : 0 ≤ ratioVec lam x i :=
  div_nonneg (hx i) (hlam i)

/-- If every weight `lam i` is nonzero, then `ratioVec lam` is injective. -/
theorem ratioVec_injective_of_ne_zero {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    Function.Injective (ratioVec lam) := by
  intro x y hxy
  ext i
  have hi := congr_fun hxy i
  simp only [ratioVec_apply] at hi
  exact (div_left_inj₀ (hlam i)).mp hi

/-- If every weight `lam i` is strictly positive, then `ratioVec lam` is injective. -/
theorem ratioVec_injective_of_pos {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    Function.Injective (ratioVec lam) :=
  ratioVec_injective_of_ne_zero fun i ↦ (hlam i).ne'

/-- `ratioVec lam` is continuous on `ι → ℝ`. -/
theorem continuous_ratioVec (lam : ι → ℝ) :
    Continuous (ratioVec lam) := by
  change Continuous fun (x : ι → ℝ) i ↦ x i / lam i
  exact continuous_pi fun i ↦
    ((continuous_apply i : Continuous fun x : ι → ℝ ↦ x i).div_const (lam i))

end RatioVec

/-! ### Superlevel Counting Function -/

section LevelSetSize

variable {ι κ : Type*} [Fintype ι]

/-- Number of coordinates `i : ι` whose weighted ratio `ratioVec lam x i` is at least `z`. -/
noncomputable def levelSetSize (lam x : ι → ℝ) (z : ℝ) : ℕ :=
  (@Finset.filter ι (fun i : ι ↦ z ≤ ratioVec lam x i) (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `Optimization.levelSetSize`. -/
theorem levelSetSize_def (lam x : ι → ℝ) (z : ℝ) :
    levelSetSize lam x z =
      (@Finset.filter ι (fun i : ι ↦ z ≤ ratioVec lam x i) (Classical.decPred _)
        Finset.univ).card :=
  rfl

/-- Explicit cardinality-of-filter formula for `Optimization.levelSetSize`. -/
theorem levelSetSize_eq (lam x : ι → ℝ) (z : ℝ) :
    levelSetSize lam x z =
      (@Finset.filter ι (fun i : ι ↦ z ≤ x i / lam i) (Classical.decPred _) Finset.univ).card :=
  rfl

/-- `levelSetSize lam x z` never exceeds `Fintype.card ι`. -/
theorem levelSetSize_le_card (lam x : ι → ℝ) (z : ℝ) :
    levelSetSize lam x z ≤ Fintype.card ι := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- `levelSetSize lam x` is antitone in the threshold `z`. -/
theorem levelSetSize_antitone (lam x : ι → ℝ) :
    Antitone (levelSetSize lam x) := by
  classical
  intro z₁ z₂ hz
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hz.trans hi.2⟩

/-- If every coordinate ratio is strictly below `z`, then `levelSetSize lam x z = 0`. -/
theorem levelSetSize_eq_zero_of_lt {lam x : ι → ℝ} {z : ℝ}
    (h : ∀ i, ratioVec lam x i < z) :
    levelSetSize lam x z = 0 := by
  classical
  rw [levelSetSize_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact not_le_of_gt (h i)

/-- Characterization of `levelSetSize lam x z = 0`. -/
theorem levelSetSize_eq_zero_iff (lam x : ι → ℝ) (z : ℝ) :
    levelSetSize lam x z = 0 ↔ ∀ i, ratioVec lam x i < z := by
  classical
  rw [levelSetSize_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [not_le]

/-- Characterization of `0 < levelSetSize lam x z`. -/
theorem levelSetSize_pos_iff (lam x : ι → ℝ) (z : ℝ) :
    0 < levelSetSize lam x z ↔ ∃ i, z ≤ ratioVec lam x i := by
  rw [Nat.pos_iff_ne_zero, ne_eq, levelSetSize_eq_zero_iff]
  push Not
  rfl

/-- If every coordinate ratio is at least `z`, then `levelSetSize lam x z = Fintype.card ι`. -/
theorem levelSetSize_eq_card_of_le {lam x : ι → ℝ} {z : ℝ}
    (h : ∀ i, z ≤ ratioVec lam x i) :
    levelSetSize lam x z = Fintype.card ι := by
  classical
  rw [levelSetSize_def, Finset.filter_true_of_mem fun i _ ↦ h i, Finset.card_univ]

/-- Characterization of `levelSetSize lam x z = Fintype.card ι`. -/
theorem levelSetSize_eq_card_iff (lam x : ι → ℝ) (z : ℝ) :
    levelSetSize lam x z = Fintype.card ι ↔ ∀ i, z ≤ ratioVec lam x i := by
  classical
  rw [levelSetSize_def, ← Finset.card_univ, Finset.card_filter_eq_iff]
  simp

/-- Two weight-vector pairs with the same `ratioVec` have equal `levelSetSize`. -/
theorem levelSetSize_congr_ratioVec {lam₁ x₁ lam₂ x₂ : ι → ℝ}
    (h : ratioVec lam₁ x₁ = ratioVec lam₂ x₂) (z : ℝ) :
    levelSetSize lam₁ x₁ z = levelSetSize lam₂ x₂ z := by
  classical
  simp only [levelSetSize_def, h]

/-- `levelSetSize` is invariant under reindexing by any equivalence `e : κ ≃ ι`. -/
@[simp]
theorem levelSetSize_comp_equiv [Fintype κ] (e : κ ≃ ι) (lam x : ι → ℝ) (z : ℝ) :
    levelSetSize (lam ∘ e) (x ∘ e) z = levelSetSize lam x z := by
  rw [levelSetSize_def, levelSetSize_def]
  exact Finset.card_equiv e fun i ↦ by
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [ratioVec_apply]

/-- Additivity of `levelSetSize` over a disjoint union `ι ⊕ κ`. -/
theorem levelSetSize_sum [Fintype κ] (lam x : ι ⊕ κ → ℝ) (z : ℝ) :
    levelSetSize lam x z =
      levelSetSize (lam ∘ Sum.inl) (x ∘ Sum.inl) z +
        levelSetSize (lam ∘ Sum.inr) (x ∘ Sum.inr) z := by
  rw [levelSetSize_def, levelSetSize_def, levelSetSize_def]
  have hdisj : Disjoint
      ((@Finset.filter ι (fun i ↦ z ≤ ratioVec (lam ∘ Sum.inl) (x ∘ Sum.inl) i)
        (Classical.decPred _) Finset.univ).map Function.Embedding.inl)
      ((@Finset.filter κ (fun j ↦ z ≤ ratioVec (lam ∘ Sum.inr) (x ∘ Sum.inr) j)
        (Classical.decPred _) Finset.univ).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    rintro _ hi hj
    rcases Finset.mem_map.mp hi with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hj with ⟨_, _, h⟩
    cases h
  have hunion :
      (@Finset.filter (ι ⊕ κ) (fun s ↦ z ≤ ratioVec lam x s) (Classical.decPred _) Finset.univ) =
        Finset.disjUnion
          ((@Finset.filter ι (fun i ↦ z ≤ ratioVec (lam ∘ Sum.inl) (x ∘ Sum.inl) i)
            (Classical.decPred _) Finset.univ).map Function.Embedding.inl)
          ((@Finset.filter κ (fun j ↦ z ≤ ratioVec (lam ∘ Sum.inr) (x ∘ Sum.inr) j)
            (Classical.decPred _) Finset.univ).map Function.Embedding.inr)
          hdisj := by
    ext s
    rw [Finset.mem_filter, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
    cases s with
    | inl i =>
      simp only [Finset.mem_univ, true_and, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply, Sum.inl.injEq, exists_eq_right]
      rw [Finset.mem_filter]
      simp [ratioVec_apply]
    | inr j =>
      simp only [Finset.mem_univ, true_and, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right]
      rw [Finset.mem_filter]
      simp [ratioVec_apply]
  rw [hunion, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

end LevelSetSize

/-! ### Lexicographic Minimax Order and Permutation Equivalence -/

section LexminOrder

variable {ι κ : Type*} [Fintype ι]

/-- Weighted lexicographic minimax ("lexmin") strict order on `ι → ℝ`: `x` is strictly lexmin
smaller than `y` with respect to `lam` if there exists a threshold `z` where `x` has strictly fewer
coordinates with `ratioVec lam x i ≥ z` than `y`, while for every `z' > z` both have the same
number of coordinates with ratio at least `z'`. -/
def LexminLt (lam x y : ι → ℝ) : Prop :=
  ∃ z : ℝ, levelSetSize lam x z < levelSetSize lam y z ∧
    ∀ z' : ℝ, z < z' → levelSetSize lam x z' = levelSetSize lam y z'

/-- Definitional unfolding of `Optimization.LexminLt`. -/
theorem lexminLt_def (lam x y : ι → ℝ) :
    LexminLt lam x y ↔
      ∃ z : ℝ, levelSetSize lam x z < levelSetSize lam y z ∧
        ∀ z' : ℝ, z < z' → levelSetSize lam x z' = levelSetSize lam y z' :=
  Iff.rfl

/-- Threshold characterization of `Optimization.LexminLt`. -/
theorem lexminLt_iff (lam x y : ι → ℝ) :
    LexminLt lam x y ↔
      ∃ z : ℝ, levelSetSize lam x z < levelSetSize lam y z ∧
        ∀ z' : ℝ, z < z' → levelSetSize lam x z' = levelSetSize lam y z' :=
  Iff.rfl

/-- `LexminLt lam` is irreflexive. -/
theorem lexminLt_irrefl (lam x : ι → ℝ) : ¬ LexminLt lam x x := by
  rintro ⟨z, hz, _⟩
  exact lt_irrefl _ hz

/-- `LexminLt lam` is asymmetric. -/
theorem lexminLt_asymm {lam x y : ι → ℝ} (hxy : LexminLt lam x y) : ¬ LexminLt lam y x := by
  rintro ⟨z₂, hz₂, heq₂⟩
  rcases hxy with ⟨z₁, hz₁, heq₁⟩
  rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
  · have h := heq₁ z₂ hlt
    omega
  · omega
  · have h := heq₂ z₁ hgt
    omega

/-- `LexminLt lam` is transitive. -/
theorem lexminLt_trans {lam x y w : ι → ℝ}
    (hxy : LexminLt lam x y) (hyw : LexminLt lam y w) : LexminLt lam x w := by
  rcases hxy with ⟨z₁, hz₁, heq₁⟩
  rcases hyw with ⟨z₂, hz₂, heq₂⟩
  rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
  · refine ⟨z₂, ?_, fun z' hz' ↦ (heq₁ z' (hlt.trans hz')).trans (heq₂ z' hz')⟩
    rw [heq₁ z₂ hlt]
    exact hz₂
  · refine ⟨z₁, hz₁.trans hz₂, fun z' hz' ↦ (heq₁ z' hz').trans (heq₂ z' hz')⟩
  · refine ⟨z₁, ?_, fun z' hz' ↦ (heq₁ z' hz').trans (heq₂ z' (hgt.trans hz'))⟩
    rw [← heq₂ z₁ hgt]
    exact hz₁

/-- `LexminLt lam` is a strict partial order on `ι → ℝ`. -/
theorem isStrictOrder_lexminLt (lam : ι → ℝ) : IsStrictOrder (ι → ℝ) (LexminLt lam) where
  irrefl := lexminLt_irrefl lam
  trans _ _ _ := lexminLt_trans

/-- `LexminLt` is invariant under reindexing by any equivalence `e : κ ≃ ι`. -/
@[simp]
theorem lexminLt_comp_equiv [Fintype κ] (e : κ ≃ ι) (lam x y : ι → ℝ) :
    LexminLt (lam ∘ e) (x ∘ e) (y ∘ e) ↔ LexminLt lam x y := by
  simp only [lexminLt_def, levelSetSize_comp_equiv]

private lemma exists_ratio_witness_of_levelSetSize_ne (lam x y : ι → ℝ) {z : ℝ}
    (hz : levelSetSize lam x z ≠ levelSetSize lam y z) :
    ∃ m : ℝ, (m ∈ Finset.univ.image (ratioVec lam x) ∨
        m ∈ Finset.univ.image (ratioVec lam y)) ∧
      z ≤ m ∧ levelSetSize lam x m ≠ levelSetSize lam y m := by
  classical
  let Ax := Finset.univ.filter fun i : ι ↦ z ≤ ratioVec lam x i
  let Ay := Finset.univ.filter fun i : ι ↦ z ≤ ratioVec lam y i
  let U := Ax.image (ratioVec lam x) ∪ Ay.image (ratioVec lam y)
  have hU_ne : U.Nonempty := by
    by_contra hU
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.image_eq_empty,
      Finset.image_eq_empty] at hU
    apply hz
    simp only [levelSetSize_def]
    change Ax.card = Ay.card
    rw [hU.1, hU.2]
  let m := U.min' hU_ne
  have hm_mem : m ∈ U := Finset.min'_mem U hU_ne
  have hzm : z ≤ m := by
    rcases Finset.mem_union.mp hm_mem with hx | hy
    · rcases Finset.mem_image.mp hx with ⟨i, hi, him⟩
      exact him ▸ (Finset.mem_filter.mp hi).2
    · rcases Finset.mem_image.mp hy with ⟨i, hi, him⟩
      exact him ▸ (Finset.mem_filter.mp hi).2
  have hfx : ∀ i : ι, z ≤ ratioVec lam x i ↔ m ≤ ratioVec lam x i := fun i ↦ by
    refine ⟨fun hzi ↦ ?_, fun hmi ↦ hzm.trans hmi⟩
    apply Finset.min'_le
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩))
  have hfy : ∀ i : ι, z ≤ ratioVec lam y i ↔ m ≤ ratioVec lam y i := fun i ↦ by
    refine ⟨fun hzi ↦ ?_, fun hmi ↦ hzm.trans hmi⟩
    apply Finset.min'_le
    exact Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩))
  have hcardx : levelSetSize lam x z = levelSetSize lam x m := by
    simp only [levelSetSize_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfx i
  have hcardy : levelSetSize lam y z = levelSetSize lam y m := by
    simp only [levelSetSize_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfy i
  refine ⟨m, ?_, hzm, ?_⟩
  · rcases Finset.mem_union.mp hm_mem with hx | hy
    · left
      rcases Finset.mem_image.mp hx with ⟨i, _, him⟩
      rw [← him]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · right
      rcases Finset.mem_image.mp hy with ⟨i, _, him⟩
      rw [← him]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · rwa [← hcardx, ← hcardy]

/-- **Total trichotomy up to equal level-set sizes**: for any `x, y : ι → ℝ`, either `x` and `y`
have the same `levelSetSize` at every threshold `z`, or `LexminLt lam x y`, or
`LexminLt lam y x`. -/
theorem exists_eq_or_lexminLt (lam x y : ι → ℝ) :
    (∀ z, levelSetSize lam x z = levelSetSize lam y z) ∨ LexminLt lam x y ∨ LexminLt lam y x := by
  classical
  by_cases heq : ∀ z, levelSetSize lam x z = levelSetSize lam y z
  · exact Or.inl heq
  push Not at heq
  obtain ⟨z, hz⟩ := heq
  let T := (Finset.univ.image (ratioVec lam x) ∪ Finset.univ.image (ratioVec lam y)).filter
    fun t ↦ levelSetSize lam x t ≠ levelSetSize lam y t
  obtain ⟨m, hmU, _, hmne⟩ := exists_ratio_witness_of_levelSetSize_ne lam x y hz
  have hmT : m ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hmU, hmne⟩
  let z₀ := T.max' ⟨m, hmT⟩
  have hz₀_mem : z₀ ∈ T := Finset.max'_mem T ⟨m, hmT⟩
  have hz₀_ne : levelSetSize lam x z₀ ≠ levelSetSize lam y z₀ := (Finset.mem_filter.mp hz₀_mem).2
  have hgt_eq : ∀ z' : ℝ, z₀ < z' → levelSetSize lam x z' = levelSetSize lam y z' := by
    intro z' hz'
    by_contra hne'
    obtain ⟨m', hmU', _, hmne'⟩ := exists_ratio_witness_of_levelSetSize_ne lam x y hne'
    have hmT' : m' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hmU', hmne'⟩
    have hm_le : m' ≤ z₀ := Finset.le_max' T m' hmT'
    linarith
  rcases lt_or_gt_of_ne hz₀_ne with hlt | hgt
  · exact Or.inr (Or.inl ⟨z₀, hlt, hgt_eq⟩)
  · exact Or.inr (Or.inr ⟨z₀, hgt, fun z' hz' ↦ (hgt_eq z' hz').symm⟩)

private lemma card_filter_eq_add_card_filter_gt (lam x : ι → ℝ) (a : ℝ) :
    (@Finset.filter ι (fun i ↦ ratioVec lam x i = a) (Classical.decPred _) Finset.univ).card +
      (@Finset.filter ι (fun i ↦ a < ratioVec lam x i) (Classical.decPred _) Finset.univ).card =
        levelSetSize lam x a := by
  classical
  have hdisj : Disjoint
      (@Finset.filter ι (fun i ↦ ratioVec lam x i = a) (Classical.decPred _) Finset.univ)
      (@Finset.filter ι (fun i ↦ a < ratioVec lam x i) (Classical.decPred _) Finset.univ) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_filter] at hi1 hi2
    linarith
  have hunion :
      (@Finset.filter ι (fun i ↦ a ≤ ratioVec lam x i) (Classical.decPred _) Finset.univ) =
        (@Finset.filter ι (fun i ↦ ratioVec lam x i = a) (Classical.decPred _) Finset.univ) ∪
          (@Finset.filter ι (fun i ↦ a < ratioVec lam x i)
            (Classical.decPred _) Finset.univ) := by
    ext i
    rw [Finset.mem_union]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun hle ↦ (eq_or_lt_of_le hle).imp Eq.symm id,
      fun hor ↦ hor.elim (fun heq ↦ le_of_eq heq.symm) le_of_lt⟩
  rw [levelSetSize_def, hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_filter_eq_of_forall_levelSetSize_eq {lam x y : ι → ℝ}
    (h : ∀ z, levelSetSize lam x z = levelSetSize lam y z) (a : ℝ) :
    (@Finset.filter ι (fun i ↦ ratioVec lam x i = a) (Classical.decPred _) Finset.univ).card =
      (@Finset.filter ι (fun i ↦ ratioVec lam y i = a) (Classical.decPred _) Finset.univ).card := by
  classical
  let T := (Finset.univ.image (ratioVec lam x) ∪ Finset.univ.image (ratioVec lam y)).filter
    fun t ↦ a < t
  have hgt_card :
      (@Finset.filter ι (fun i ↦ a < ratioVec lam x i) (Classical.decPred _) Finset.univ).card =
        (@Finset.filter ι (fun i ↦ a < ratioVec lam y i)
          (Classical.decPred _) Finset.univ).card := by
    by_cases hT : T.Nonempty
    · let z' := T.min' hT
      have hz'_gt : a < z' := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
      have hfx : ∀ i : ι, a < ratioVec lam x i ↔ z' ≤ ratioVec lam x i := fun i ↦ by
        refine ⟨fun hai ↦ Finset.min'_le T _ ?_, fun hzi ↦ hz'_gt.trans_le hzi⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hai⟩
      have hfy : ∀ i : ι, a < ratioVec lam y i ↔ z' ≤ ratioVec lam y i := fun i ↦ by
        refine ⟨fun hai ↦ Finset.min'_le T _ ?_, fun hzi ↦ hz'_gt.trans_le hzi⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hai⟩
      have hx_eq : (@Finset.filter ι (fun i ↦ a < ratioVec lam x i)
          (Classical.decPred _) Finset.univ).card = levelSetSize lam x z' := by
        simp only [levelSetSize_def]
        congr 1
        ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        exact hfx i
      have hy_eq : (@Finset.filter ι (fun i ↦ a < ratioVec lam y i)
          (Classical.decPred _) Finset.univ).card = levelSetSize lam y z' := by
        simp only [levelSetSize_def]
        congr 1
        ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        exact hfy i
      rw [hx_eq, hy_eq, h z']
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      have hx0 : ∀ i : ι, ¬ (a < ratioVec lam x i) := fun i hi ↦ by
        have hmem : ratioVec lam x i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩
        rw [hT] at hmem
        exact Finset.notMem_empty _ hmem
      have hy0 : ∀ i : ι, ¬ (a < ratioVec lam y i) := fun i hi ↦ by
        have hmem : ratioVec lam y i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩
        rw [hT] at hmem
        exact Finset.notMem_empty _ hmem
      have hx_empty : @Finset.filter ι (fun i ↦ a < ratioVec lam x i)
          (Classical.decPred _) Finset.univ = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun i _ ↦ hx0 i
      have hy_empty : @Finset.filter ι (fun i ↦ a < ratioVec lam y i)
          (Classical.decPred _) Finset.univ = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun i _ ↦ hy0 i
      rw [hx_empty, hy_empty]
  have hpartx := card_filter_eq_add_card_filter_gt lam x a
  have hparty := card_filter_eq_add_card_filter_gt lam y a
  have ha := h a
  omega

/-- Two vectors `x, y : ι → ℝ` have identical `levelSetSize` at every threshold if and only if
their normalized ratio vectors differ by a permutation `σ : Equiv.Perm ι`. -/
theorem levelSetSize_eq_iff_exists_perm (lam x y : ι → ℝ) :
    (∀ z, levelSetSize lam x z = levelSetSize lam y z) ↔
      ∃ σ : Equiv.Perm ι, ratioVec lam x = ratioVec lam y ∘ σ := by
  classical
  constructor
  · intro h
    have hfiber : ∀ a : ℝ, Nonempty ({i : ι // ratioVec lam x i = a} ≃
        {i : ι // ratioVec lam y i = a}) := fun a ↦ by
      rw [← Fintype.card_eq]
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact card_filter_eq_of_forall_levelSetSize_eq h a
    let eFib : (a : ℝ) → {i : ι // ratioVec lam x i = a} ≃ {i : ι // ratioVec lam y i = a} :=
      fun a ↦ Classical.choice (hfiber a)
    refine ⟨Equiv.ofFiberEquiv eFib, ?_⟩
    ext i
    exact (Equiv.ofFiberEquiv_map eFib i).symm
  · rintro ⟨σ, hσ⟩ z
    rw [← ratioVec_comp] at hσ
    rw [levelSetSize_congr_ratioVec hσ z, levelSetSize_comp_equiv]

/-- **Strict midpoint improvement**: if `x ≠ y`, weights are strictly positive, and `x` and `y` are
incomparable under `LexminLt lam`, then their midpoint `(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y` is
strictly lexmin smaller than both `x` and `y`. -/
theorem lexminLt_midpoint_of_not_lexminLt {lam x y : ι → ℝ} (hne : x ≠ y)
    (hlam : ∀ i, 0 < lam i) (hnxy : ¬ LexminLt lam x y) (hnyx : ¬ LexminLt lam y x) :
    LexminLt lam ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) x ∧
      LexminLt lam ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) y := by
  classical
  have hlevel : ∀ z, levelSetSize lam x z = levelSetSize lam y z := by
    rcases exists_eq_or_lexminLt lam x y with h | h | h
    · exact h
    · exact (hnxy h).elim
    · exact (hnyx h).elim
  let m : ι → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hrne : ratioVec lam x ≠ ratioVec lam y := fun h ↦ hne (ratioVec_injective_of_pos hlam h)
  let D : Finset ι := Finset.univ.filter fun i ↦ ratioVec lam x i ≠ ratioVec lam y i
  have hD : D.Nonempty := by
    by_contra hDe
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hDe
    apply hrne
    ext i
    by_contra hne_i
    exact hDe (Finset.mem_univ i) hne_i
  let z₀ : ℝ := D.sup' hD fun i ↦ max (ratioVec lam x i) (ratioVec lam y i)
  have hm_apply : ∀ i, ratioVec lam m i = (ratioVec lam x i + ratioVec lam y i) / 2 := fun i ↦ by
    simp only [m, ratioVec_add, ratioVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hD_lt : ∀ i ∈ D, ratioVec lam m i < z₀ := fun i hi ↦ by
    have hmax : max (ratioVec lam x i) (ratioVec lam y i) ≤ z₀ :=
      Finset.le_sup' (fun j ↦ max (ratioVec lam x j) (ratioVec lam y j)) hi
    have hax : ratioVec lam x i ≤ z₀ := (le_max_left _ _).trans hmax
    have hay : ratioVec lam y i ≤ z₀ := (le_max_right _ _).trans hmax
    have hne_i : ratioVec lam x i ≠ ratioVec lam y i := (Finset.mem_filter.mp hi).2
    rw [hm_apply]
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · linarith
    · linarith
  have hD_le : ∀ i ∈ D, ratioVec lam x i ≤ z₀ ∧ ratioVec lam y i ≤ z₀ := fun i hi ↦ by
    have hmax : max (ratioVec lam x i) (ratioVec lam y i) ≤ z₀ :=
      Finset.le_sup' (fun j ↦ max (ratioVec lam x j) (ratioVec lam y j)) hi
    exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩
  have hnD_eq :
      ∀ i ∉ D, ratioVec lam x i = ratioVec lam y i ∧ ratioVec lam m i = ratioVec lam x i :=
    fun i hi ↦ by
      have hxy : ratioVec lam x i = ratioVec lam y i := by
        by_contra hne_i
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩)
      refine ⟨hxy, ?_⟩
      rw [hm_apply, ← hxy]
      ring
  have hgt_eq : ∀ z' : ℝ, z₀ < z' → levelSetSize lam m z' = levelSetSize lam x z' := by
    intro z' hz'
    simp only [levelSetSize_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hiD : i ∈ D
    · have hm_lt : ratioVec lam m i < z' := (hD_lt i hiD).trans hz'
      have hx_lt : ratioVec lam x i < z' := (hD_le i hiD).1.trans_lt hz'
      exact ⟨fun h ↦ (not_le_of_gt hm_lt h).elim, fun h ↦ (not_le_of_gt hx_lt h).elim⟩
    · rw [(hnD_eq i hiD).2]
  have hsub :
      (Finset.univ.filter fun i : ι ↦ z₀ ≤ ratioVec lam m i) ⊆
        (Finset.univ.filter fun i : ι ↦ z₀ ≤ ratioVec lam x i) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_cases hiD : i ∈ D
    · exact ((not_le_of_gt (hD_lt i hiD)) hi.2).elim
    · rw [← (hnD_eq i hiD).2]
      exact hi.2
  have hle_z₀ : levelSetSize lam m z₀ ≤ levelSetSize lam x z₀ := by
    rw [levelSetSize_def, levelSetSize_def]
    exact Finset.card_le_card hsub
  have hlt_z₀ : levelSetSize lam m z₀ < levelSetSize lam x z₀ := by
    refine lt_of_le_of_ne hle_z₀ fun heq_card ↦ ?_
    have hset_eq :
        (Finset.univ.filter fun i : ι ↦ z₀ ≤ ratioVec lam m i) =
          (Finset.univ.filter fun i : ι ↦ z₀ ≤ ratioVec lam x i) :=
      Finset.eq_of_subset_of_card_le hsub (by simpa only [levelSetSize_def] using heq_card.ge)
    have hno_x_D : ∀ i ∈ D, ¬ (z₀ ≤ ratioVec lam x i) := fun i hiD hzx ↦ by
      have hi_mem : i ∈ Finset.univ.filter fun j : ι ↦ z₀ ≤ ratioVec lam m j := by
        rw [hset_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzx⟩
      exact not_le_of_gt (hD_lt i hiD) (Finset.mem_filter.mp hi_mem).2
    obtain ⟨j, hjD, hj_max⟩ :=
      Finset.exists_mem_eq_sup' hD fun i ↦ max (ratioVec lam x i) (ratioVec lam y i)
    have hjy : z₀ ≤ ratioVec lam y j := by
      have hz₀_eq : z₀ = max (ratioVec lam x j) (ratioVec lam y j) := hj_max
      rcases le_total (ratioVec lam x j) (ratioVec lam y j) with hle | hle
      · rw [max_eq_right hle] at hz₀_eq
        exact le_of_eq hz₀_eq
      · rw [max_eq_left hle] at hz₀_eq
        exact (hno_x_D j hjD (le_of_eq hz₀_eq)).elim
    have hsub_y :
        (Finset.univ.filter fun i : ι ↦ z₀ ≤ ratioVec lam x i) ⊂
          (Finset.univ.filter fun i : ι ↦ z₀ ≤ ratioVec lam y i) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjy⟩, fun hjx ↦ ?_⟩
        exact hno_x_D j hjD (Finset.mem_filter.mp hjx).2
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, ?_⟩
        by_cases hiD : i ∈ D
        · exact (hno_x_D i hiD hi.2).elim
        · rw [← (hnD_eq i hiD).1]
          exact hi.2
    have hcard_lt := Finset.card_lt_card hsub_y
    change levelSetSize lam x z₀ < levelSetSize lam y z₀ at hcard_lt
    exact hcard_lt.ne (hlevel z₀)
  have hmx : LexminLt lam m x := ⟨z₀, hlt_z₀, hgt_eq⟩
  have hmy : LexminLt lam m y := by
    refine ⟨z₀, ?_, fun z' hz' ↦ (hgt_eq z' hz').trans (hlevel z')⟩
    rwa [← hlevel z₀]
  exact ⟨hmx, hmy⟩

/-- `midpoint ℝ` version of `Optimization.lexminLt_midpoint_of_not_lexminLt`. -/
theorem lexminLt_midpoint_of_not_lexminLt_midpoint {lam x y : ι → ℝ} (hne : x ≠ y)
    (hlam : ∀ i, 0 < lam i) (hnxy : ¬ LexminLt lam x y) (hnyx : ¬ LexminLt lam y x) :
    LexminLt lam (midpoint ℝ x y) x ∧ LexminLt lam (midpoint ℝ x y) y := by
  have hm : midpoint ℝ x y = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add]
  rw [hm]
  exact lexminLt_midpoint_of_not_lexminLt hne hlam hnxy hnyx

end LexminOrder

/-! ### Coordinate Splitting and Restriction -/

section CoordinateSplitting

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- If `x` and `y` agree on all right-summand coordinates `Sum.inr j`, then `LexminLt` on
`ι ⊕ κ` reduces to `LexminLt` on the left summand `ι`. -/
theorem lexminLt_sum_iff_of_eq_right {lam x y : ι ⊕ κ → ℝ}
    (hr : ∀ j : κ, x (Sum.inr j) = y (Sum.inr j)) :
    LexminLt lam x y ↔ LexminLt (lam ∘ Sum.inl) (x ∘ Sum.inl) (y ∘ Sum.inl) := by
  have heq_right : ∀ z : ℝ,
      levelSetSize (lam ∘ Sum.inr) (x ∘ Sum.inr) z =
        levelSetSize (lam ∘ Sum.inr) (y ∘ Sum.inr) z := fun z ↦ by
    apply levelSetSize_congr_ratioVec
    ext j
    simp [ratioVec_apply, hr j]
  simp only [lexminLt_def, levelSetSize_sum, heq_right]
  refine exists_congr fun z ↦ and_congr ?_ (forall₂_congr fun z' _ ↦ ?_) <;> omega

/-- If `x` and `y` agree on all left-summand coordinates `Sum.inl i`, then `LexminLt` on
`ι ⊕ κ` reduces to `LexminLt` on the right summand `κ`. -/
theorem lexminLt_sum_iff_of_eq_left {lam x y : ι ⊕ κ → ℝ}
    (hl : ∀ i : ι, x (Sum.inl i) = y (Sum.inl i)) :
    LexminLt lam x y ↔ LexminLt (lam ∘ Sum.inr) (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  have heq_left : ∀ z : ℝ,
      levelSetSize (lam ∘ Sum.inl) (x ∘ Sum.inl) z =
        levelSetSize (lam ∘ Sum.inl) (y ∘ Sum.inl) z := fun z ↦ by
    apply levelSetSize_congr_ratioVec
    ext i
    simp [ratioVec_apply, hl i]
  simp only [lexminLt_def, levelSetSize_sum, heq_left]
  refine exists_congr fun z ↦ and_congr ?_ (forall₂_congr fun z' _ ↦ ?_) <;> omega

end CoordinateSplitting

section SubtypeRestriction

variable {ι : Type*} [Fintype ι]

/-- If `x` and `y` agree on every coordinate outside `P`, then `LexminLt lam x y` reduces to
`LexminLt` restricted to `{i : ι // P i}`. -/
theorem lexminLt_subtype_iff_of_eq (P : ι → Prop) [DecidablePred P] {lam x y : ι → ℝ}
    (h : ∀ i : ι, ¬ P i → x i = y i) :
    LexminLt lam x y ↔
      LexminLt (fun i : {i : ι // P i} ↦ lam i.val) (fun i : {i : ι // P i} ↦ x i.val)
        (fun i : {i : ι // P i} ↦ y i.val) := by
  let e : {i : ι // P i} ⊕ {i : ι // ¬ P i} ≃ ι := Equiv.sumCompl P
  rw [← lexminLt_comp_equiv e lam x y]
  exact lexminLt_sum_iff_of_eq_right fun j ↦ h j.val j.property

end SubtypeRestriction

end Optimization
