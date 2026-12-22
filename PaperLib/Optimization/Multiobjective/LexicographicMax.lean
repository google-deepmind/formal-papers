module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.PiLex

/-!
# Lexicographic Maximization, Sorting Order, and Algorithmic Stability

This module develops order-sorted coordinate functions on finite-dimensional vectors, the
lexicographic dominance preorder on sorted vectors, lexicographic maxima, asymmetric
lexicographic distortion, progressive-filling (iterative) approximate lexicographic maximization,
and lexicographic stability under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Order-sorted coordinates and Lipschitz continuity**: `Multiobjective.sortedCoord` maps a
   vector `x : Fin n → α` (for `[LinearOrder α]`) to its nondecreasingly sorted coordinate
   `x (Tuple.sort x i)`. Over `ℝ`, `Multiobjective.abs_sortedCoord_sub_le` proves the uniform
   Lipschitz bound `|sortedCoord x i - sortedCoord y i| ≤ 3 * ‖x - y‖`.
2. **Lexicographic dominance, maxima, and asymmetric distortion**: `Multiobjective.lexSortedLe`
   orders vectors by comparing their sorted coordinate tuples lexicographically;
   `Multiobjective.lexmaxSet X` collects all lexicographic maxima of `X : Set (Fin n → ℝ)`; and
   `Multiobjective.lexDistort I x y` measures the one-sided coordinatewise shortfall
   `max_{k ∈ I} max(0, sortedCoord x k - sortedCoord y k)`.
3. **Existence and uniqueness of lexicographic maxima**:
   `Multiobjective.lexmaxSet_nonempty_of_isCompact` proves that every nonempty compact subset of
   `Fin n → ℝ` admits a lexicographic maximum, and
   `Multiobjective.lexmaxSet_subsingleton_of_convex` proves that any convex subset has at most one
   lexicographic maximum.
4. **Progressive filling and lexicographic stability**: `Multiobjective.lexPrefixConstraintSet`
   models the nested lower-bound constraint sets `X_k(x)`, `Multiobjective.iterativeLexMaxSet X ε`
   models the set of possible outputs of the `n`-round progressive filling procedure with tolerance
   `ε`, `Multiobjective.iterativeLexMaxSet_zero_eq_lexmaxSet` proves equality with `lexmaxSet X`
   at `ε = 0`, `Multiobjective.mem_iterativeLexMaxSet_iff_forall_le` characterizes valid outputs
   in `X`, and `Multiobjective.IsLexStable X` formalizes stability of `X` as `ε → 0`.

## Main declarations

- `Multiobjective.sortedCoord`, `Multiobjective.monotone_sortedCoord`,
  `Multiobjective.sortedCoord_eq_of_monotone`, `Multiobjective.sortedCoord_comp_perm`,
  `Multiobjective.lt_card_le_iff_sortedCoord_le`, `Multiobjective.lt_card_lt_iff_sortedCoord_lt`,
  `Multiobjective.exists_notMem_le_sortedCoord`, `Multiobjective.abs_sortedCoord_sub_le`,
  `Multiobjective.lipschitzWith_sortedCoord`, `Multiobjective.continuous_sortedCoord`.
- `Multiobjective.lexSortedLe`, `Multiobjective.lexmaxSet`, `Multiobjective.lexDistort`,
  `Multiobjective.lexDistort_nonneg`, `Multiobjective.lexDistort_le_iff`,
  `Multiobjective.lexDistort_eq_zero_iff`, `Multiobjective.lexDistort_eq_zero_iff_mem_lexmaxSet`.
- `Multiobjective.lexmaxSet_nonempty_of_isCompact`,
  `Multiobjective.lexmaxSet_subsingleton_of_convex`.
- `Multiobjective.lexPrefixConstraintSet`, `Multiobjective.iterativeLexMaxSet`,
  `Multiobjective.iterativeLexMaxSet_zero_eq_lexmaxSet`,
  `Multiobjective.mem_iterativeLexMaxSet_iff_forall_le`, `Multiobjective.IsLexStable`.

## References

* Jacob Abernethy, Robert E. Schapire, Umar Syed, *Lexicographic Optimization: Algorithms and
  Stability*, arXiv:2405.01387 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Multiobjective

open scoped NNReal

section SortedCoord

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- The `i`-th smallest coordinate (`0`-indexed) of a tuple `x : Fin n → α`. -/
@[expose] def sortedCoord (x : Fin n → α) (i : Fin n) : α :=
  x (Tuple.sort x i)

theorem sortedCoord_def (x : Fin n → α) :
    sortedCoord x = fun i ↦ x (Tuple.sort x i) :=
  rfl

@[simp]
theorem sortedCoord_apply (x : Fin n → α) (i : Fin n) :
    sortedCoord x i = x (Tuple.sort x i) :=
  rfl

/-- The sorted coordinates of any tuple are monotone nondecreasing. -/
theorem monotone_sortedCoord (x : Fin n → α) : Monotone (sortedCoord x) :=
  Tuple.monotone_sort x

/-- Any monotone permutation of `x` coincides pointwise with `sortedCoord x`. -/
theorem sortedCoord_eq_of_monotone {x : Fin n → α} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) (i : Fin n) :
    sortedCoord x i = x (σ i) := by
  have h := Tuple.comp_sort_eq_comp_iff_monotone.mpr hσ
  exact congr_fun h.symm i

/-- Permuting the coordinates of `x` leaves `sortedCoord x` unchanged. -/
@[simp]
theorem sortedCoord_comp_perm (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    sortedCoord (x ∘ σ) = sortedCoord x :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

/-- Characterizes `sortedCoord x j ≤ a` by the number of coordinates of `x` that are `≤ a`. -/
theorem lt_card_le_iff_sortedCoord_le (x : Fin n → α) (j : Fin n) (a : α) :
    j.val < (Finset.univ.filter fun i : Fin n ↦ x i ≤ a).card ↔ sortedCoord x j ≤ a := by
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ sortedCoord x i ≤ a).card =
        (Finset.univ.filter fun i : Fin n ↦ x i ≤ a).card :=
    Finset.card_equiv (Tuple.sort x) fun i ↦ by
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [sortedCoord_apply]
  rw [← hcard]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_sortedCoord x)

/-- Characterizes `sortedCoord x j < a` by the number of coordinates of `x` that are `< a`. -/
theorem lt_card_lt_iff_sortedCoord_lt (x : Fin n → α) (j : Fin n) (a : α) :
    j.val < (Finset.univ.filter fun i : Fin n ↦ x i < a).card ↔ sortedCoord x j < a := by
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ sortedCoord x i < a).card =
        (Finset.univ.filter fun i : Fin n ↦ x i < a).card :=
    Finset.card_equiv (Tuple.sort x) fun i ↦ by
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [sortedCoord_apply]
  rw [← hcard]
  exact Tuple.lt_card_lt_iff_apply_lt_of_monotone (monotone_sortedCoord x)

/-- Every `sortedCoord x i` is realized as an actual coordinate `x j`. -/
theorem exists_apply_eq_sortedCoord (x : Fin n → α) (i : Fin n) :
    ∃ j : Fin n, x j = sortedCoord x i :=
  ⟨Tuple.sort x i, rfl⟩

/-- If `J : Finset (Fin n)` has cardinality `> i.val`, then `sortedCoord x i` is bounded above by
any upper bound of `x` on `J`. -/
theorem sortedCoord_le_of_card_gt {x : Fin n → α} {i : Fin n} {J : Finset (Fin n)}
    (hcard : i.val < J.card) {a : α} (ha : ∀ j ∈ J, x j ≤ a) :
    sortedCoord x i ≤ a := by
  rw [← lt_card_le_iff_sortedCoord_le]
  refine lt_of_lt_of_le hcard (Finset.card_le_card fun j hj ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ha j hj

/-- For any `I : Finset (Fin n)` with `I.card ≤ k.val`, there exists an index `j ∉ I` whose
coordinate satisfies `x j ≤ sortedCoord x k`. -/
theorem exists_notMem_le_sortedCoord {x : Fin n → α} {I : Finset (Fin n)} {k : Fin n}
    (hI : I.card ≤ k.val) :
    ∃ j : Fin n, j ∉ I ∧ x j ≤ sortedCoord x k := by
  let S : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ m ≤ k
  let J : Finset (Fin n) := S.image (Tuple.sort x)
  have hScard : S.card = k.val + 1 := by
    have hS : S = Finset.Iic k := by
      ext m
      simp [S]
    rw [hS, Fin.card_Iic]
  have hJcard : J.card = k.val + 1 := by
    rw [Finset.card_image_of_injective _ (Tuple.sort x).injective, hScard]
  have hnot_sub : ¬ J ⊆ I := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨j, hjJ, hjI⟩ := Finset.not_subset.mp hnot_sub
  rcases Finset.mem_image.mp hjJ with ⟨m, hmS, rfl⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
  exact ⟨Tuple.sort x m, hjI, monotone_sortedCoord x hmS⟩

end SortedCoord

section Continuity

private theorem sortedCoord_sub_le_three_norm {n : ℕ} (x y : Fin n → ℝ) (k : Fin n) :
    sortedCoord y k - sortedCoord x k ≤ 3 * ‖x - y‖ := by
  set ε : ℝ := ‖x - y‖
  have hε_nonneg : 0 ≤ ε := norm_nonneg _
  obtain ⟨i, hi⟩ := exists_apply_eq_sortedCoord x k
  obtain ⟨j, hj⟩ := exists_apply_eq_sortedCoord y k
  have hcoord : ∀ l : Fin n, |x l - y l| ≤ ε := fun l ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) l
  by_cases hcase : x j - 2 * ε ≤ x i
  · have h1 : y j ≤ x j + ε := by
      have := (abs_le.mp (hcoord j)).1
      linarith
    linarith
  · push Not at hcase
    exfalso
    have hk_le : k.val < (Finset.univ.filter fun l : Fin n ↦ x l ≤ x i).card := by
      rw [lt_card_le_iff_sortedCoord_le, hi]
    have hsub :
        (Finset.univ.filter fun l : Fin n ↦ x l ≤ x i) ⊆
          (Finset.univ.filter fun l : Fin n ↦ y l < y j) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have hl1 : y l ≤ x l + ε := by
        have := (abs_le.mp (hcoord l)).1
        linarith
      have hj1 : x j - ε ≤ y j := by
        have := (abs_le.mp (hcoord j)).2
        linarith
      linarith
    have hk_lt_y : sortedCoord y k < y j := by
      rw [← lt_card_lt_iff_sortedCoord_lt]
      exact lt_of_lt_of_le hk_le (Finset.card_le_card hsub)
    linarith

/-- Each sorted coordinate map `x ↦ sortedCoord x k` is `3`-Lipschitz in the `ℓ∞` norm. -/
theorem abs_sortedCoord_sub_le {n : ℕ} (x y : Fin n → ℝ) (k : Fin n) :
    |sortedCoord x k - sortedCoord y k| ≤ 3 * ‖x - y‖ := by
  rw [abs_sub_le_iff]
  refine ⟨?_, sortedCoord_sub_le_three_norm x y k⟩
  have h := sortedCoord_sub_le_three_norm y x k
  rwa [norm_sub_rev] at h

/-- `sortedCoord · k` satisfies `LipschitzWith 3`. -/
theorem lipschitzWith_sortedCoord {n : ℕ} (k : Fin n) :
    LipschitzWith 3 (fun x : Fin n → ℝ ↦ sortedCoord x k) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_ofNat] using abs_sortedCoord_sub_le x y k

/-- Each sorted coordinate map `x ↦ sortedCoord x k` is continuous. -/
theorem continuous_sortedCoord {n : ℕ} (k : Fin n) :
    Continuous (fun x : Fin n → ℝ ↦ sortedCoord x k) :=
  (lipschitzWith_sortedCoord k).continuous

end Continuity

section LexOrder

variable {n : ℕ}

/-- Lexicographic dominance preorder on `Fin n → ℝ` obtained by comparing sorted coordinate
vectors lexicographically (`x ≤_σ y`). -/
@[expose] def lexSortedLe (x y : Fin n → ℝ) : Prop :=
  toLex (sortedCoord x) ≤ toLex (sortedCoord y)

theorem lexSortedLe_def (x y : Fin n → ℝ) :
    lexSortedLe x y = (toLex (sortedCoord x) ≤ toLex (sortedCoord y)) :=
  rfl

@[simp]
theorem lexSortedLe_iff (x y : Fin n → ℝ) :
    lexSortedLe x y ↔ toLex (sortedCoord x) ≤ toLex (sortedCoord y) :=
  Iff.rfl

@[refl]
theorem lexSortedLe_refl (x : Fin n → ℝ) : lexSortedLe x x :=
  le_rfl

theorem lexSortedLe_trans {x y z : Fin n → ℝ} (hxy : lexSortedLe x y) (hyz : lexSortedLe y z) :
    lexSortedLe x z :=
  le_trans hxy hyz

theorem lexSortedLe_total (x y : Fin n → ℝ) : lexSortedLe x y ∨ lexSortedLe y x :=
  le_total (toLex (sortedCoord x)) (toLex (sortedCoord y))

/-- Unfolds `lexSortedLe x y` into equality of sorted vectors or strict inequality at the
first differing sorted index. -/
theorem lexSortedLe_iff_forall_eq_or_exists_lt (x y : Fin n → ℝ) :
    lexSortedLe x y ↔
      (∀ i : Fin n, sortedCoord x i = sortedCoord y i) ∨
        ∃ i : Fin n, (∀ j : Fin n, j < i → sortedCoord x j = sortedCoord y j) ∧
          sortedCoord x i < sortedCoord y i := by
  change (sortedCoord x = sortedCoord y ∨
      ∃ i : Fin n, (∀ j : Fin n, j < i → sortedCoord x j = sortedCoord y j) ∧
        sortedCoord x i < sortedCoord y i) ↔ _
  constructor
  · rintro (heq | hlt)
    · exact Or.inl fun i ↦ congr_fun heq i
    · exact Or.inr hlt
  · rintro (heq | hlt)
    · exact Or.inl (funext heq)
    · exact Or.inr hlt

/-- The set of lexicographic maxima of a subset `X ⊆ ℝ^n`. -/
@[expose] def lexmaxSet (X : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ X | ∀ y ∈ X, lexSortedLe y x}

theorem lexmaxSet_def (X : Set (Fin n → ℝ)) :
    lexmaxSet X = {x ∈ X | ∀ y ∈ X, lexSortedLe y x} :=
  rfl

@[simp]
theorem mem_lexmaxSet_iff {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ lexmaxSet X ↔ x ∈ X ∧ ∀ y ∈ X, lexSortedLe y x :=
  Iff.rfl

theorem lexmaxSet_subset (X : Set (Fin n → ℝ)) : lexmaxSet X ⊆ X :=
  fun _ hx ↦ hx.1

/-- Any two lexicographic maxima of `X` share the exact same sorted coordinate vector. -/
theorem sortedCoord_eq_of_mem_lexmaxSet {X : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hx : x ∈ lexmaxSet X) (hy : y ∈ lexmaxSet X) :
    sortedCoord x = sortedCoord y := by
  have h1 : toLex (sortedCoord x) ≤ toLex (sortedCoord y) := hy.2 x hx.1
  have h2 : toLex (sortedCoord y) ≤ toLex (sortedCoord x) := hx.2 y hy.1
  exact congrArg ofLex (le_antisymm h1 h2)

/-- Asymmetric lexicographic distortion `d_I(x | y) = max_{k ∈ I} max(0, σ_k(x) - σ_k(y))`. -/
@[expose] noncomputable def lexDistort (I : Set (Fin n)) (x y : Fin n → ℝ) : ℝ := by
  classical
  exact (((Finset.univ.filter fun k : Fin n ↦ k ∈ I).sup
    fun k ↦ Real.toNNReal (sortedCoord x k - sortedCoord y k) : ℝ≥0) : ℝ)

theorem lexDistort_def (I : Set (Fin n)) (x y : Fin n → ℝ) :
    lexDistort I x y = by
      classical
      exact (((Finset.univ.filter fun k : Fin n ↦ k ∈ I).sup
        fun k ↦ Real.toNNReal (sortedCoord x k - sortedCoord y k) : ℝ≥0) : ℝ) :=
  rfl

theorem lexDistort_nonneg (I : Set (Fin n)) (x y : Fin n → ℝ) :
    0 ≤ lexDistort I x y :=
  NNReal.coe_nonneg _

/-- For `0 ≤ r`, `lexDistort I x y ≤ r` holds iff `sortedCoord x k - sortedCoord y k ≤ r`
for every `k ∈ I`. -/
theorem lexDistort_le_iff {I : Set (Fin n)} {x y : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    lexDistort I x y ≤ r ↔ ∀ k ∈ I, sortedCoord x k - sortedCoord y k ≤ r := by
  classical
  unfold lexDistort
  lift r to ℝ≥0 using hr
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Real.toNNReal_le_iff_le_coe]

/-- `lexDistort I x y = 0` iff `sortedCoord x k ≤ sortedCoord y k` for every `k ∈ I`. -/
theorem lexDistort_eq_zero_iff {I : Set (Fin n)} {x y : Fin n → ℝ} :
    lexDistort I x y = 0 ↔ ∀ k ∈ I, sortedCoord x k ≤ sortedCoord y k := by
  rw [le_antisymm_iff]
  simp only [lexDistort_nonneg, and_true, lexDistort_le_iff le_rfl, sub_nonpos]

theorem lexDistort_mono {I J : Set (Fin n)} (hIJ : I ⊆ J) (x y : Fin n → ℝ) :
    lexDistort I x y ≤ lexDistort J x y := by
  rw [lexDistort_le_iff (lexDistort_nonneg J x y)]
  intro k hk
  exact (lexDistort_le_iff (lexDistort_nonneg J x y)).mp le_rfl k (hIJ hk)

/-- When `xStar ∈ lexmaxSet X` and `x ∈ X`, zero full lexicographic distortion
`lexDistort Set.univ xStar x = 0` characterizes `x ∈ lexmaxSet X`. -/
theorem lexDistort_eq_zero_iff_mem_lexmaxSet {X : Set (Fin n → ℝ)} {xStar x : Fin n → ℝ}
    (hxStar : xStar ∈ lexmaxSet X) (hx : x ∈ X) :
    lexDistort Set.univ xStar x = 0 ↔ x ∈ lexmaxSet X := by
  rw [lexDistort_eq_zero_iff]
  constructor
  · intro hle
    have hsorted : sortedCoord x = sortedCoord xStar := by
      ext k
      have h1 : sortedCoord xStar k ≤ sortedCoord x k := hle k (Set.mem_univ k)
      have h2 : lexSortedLe x xStar := hxStar.2 x hx
      by_contra hne
      rw [lexSortedLe_iff_forall_eq_or_exists_lt] at h2
      rcases h2 with heq | ⟨j, hpre, hjlt⟩
      · exact hne (heq k)
      · rcases lt_trichotomy j k with hjk | rfl | hkj
        · exact not_lt.mpr (hle j (Set.mem_univ j)) hjlt
        · exact not_lt.mpr h1 hjlt
        · exact absurd (hpre k hkj) hne
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [lexSortedLe_iff, hsorted]
    exact hxStar.2 y hy
  · intro hx' k _
    rw [sortedCoord_eq_of_mem_lexmaxSet hxStar hx']

end LexOrder

section ExistenceUniqueness

private def seqMaxSet {n : ℕ} (X : Set (Fin n → ℝ)) : ℕ → Set (Fin n → ℝ)
  | 0 => X
  | k + 1 =>
    if hk : k < n then
      {x ∈ seqMaxSet X k |
        ∀ y ∈ seqMaxSet X k, sortedCoord y ⟨k, hk⟩ ≤ sortedCoord x ⟨k, hk⟩}
    else
      seqMaxSet X k

private lemma seqMaxSet_subset {n : ℕ} (X : Set (Fin n → ℝ)) (k : ℕ) :
    seqMaxSet X k ⊆ X := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    simp only [seqMaxSet]
    split_ifs with hk
    · exact fun x hx ↦ ih hx.1
    · exact ih

private lemma seqMaxSet_nonempty_and_compact {n : ℕ} {X : Set (Fin n → ℝ)}
    (hne : X.Nonempty) (hcomp : IsCompact X) (k : ℕ) :
    (seqMaxSet X k).Nonempty ∧ IsCompact (seqMaxSet X k) := by
  induction k with
  | zero => exact ⟨hne, hcomp⟩
  | succ k ih =>
    obtain ⟨hne_k, hcomp_k⟩ := ih
    simp only [seqMaxSet]
    split_ifs with hk
    · let idx : Fin n := ⟨k, hk⟩
      have hcont : ContinuousOn (fun x : Fin n → ℝ ↦ sortedCoord x idx) (seqMaxSet X k) :=
        (continuous_sortedCoord idx).continuousOn
      obtain ⟨xMax, hxMax_mem, hxMax_max⟩ := hcomp_k.exists_isMaxOn hne_k hcont
      have heq_closed :
          {x ∈ seqMaxSet X k | ∀ y ∈ seqMaxSet X k, sortedCoord y idx ≤ sortedCoord x idx} =
            seqMaxSet X k ∩ (fun x : Fin n → ℝ ↦ sortedCoord x idx) ⁻¹'
              Set.Ici (sortedCoord xMax idx) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
        refine ⟨fun h ↦ ⟨h.1, h.2 xMax hxMax_mem⟩, fun h ↦ ⟨h.1, fun y hy ↦ ?_⟩⟩
        exact le_trans (hxMax_max hy) h.2
      rw [heq_closed]
      refine ⟨⟨xMax, hxMax_mem, le_rfl⟩, hcomp_k.inter_right ?_⟩
      exact isClosed_Ici.preimage (continuous_sortedCoord idx)
    · exact ⟨hne_k, hcomp_k⟩

private lemma seqMaxSet_prefix_eq {n : ℕ} {X : Set (Fin n → ℝ)} {k : ℕ}
    {x y : Fin n → ℝ} (hx : x ∈ seqMaxSet X k) (hy : y ∈ seqMaxSet X k)
    {i : Fin n} (hi : i.val < k) :
    sortedCoord x i = sortedCoord y i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [seqMaxSet] at hx hy
    split_ifs at hx hy with hk
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih hx.1 hy.1 hlt
      · have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
        subst hi_eq
        exact le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
    · exact ih hx hy (by omega)

private lemma seqMaxSet_succ_mem_of_le {n : ℕ} {X : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ seqMaxSet X n) {m : ℕ} (hm : m < n) :
    x ∈ seqMaxSet X (m + 1) := by
  suffices h : ∀ d : ℕ, m + 1 + d ≤ n → x ∈ seqMaxSet X (m + 1 + d) →
      x ∈ seqMaxSet X (m + 1) by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    have heq : n = m + 1 + d := by omega
    exact h d (by omega) (heq ▸ hx)
  intro d
  induction d with
  | zero => intro _ h1; simpa using h1
  | succ d ih =>
    intro hle hstep
    have hprev : x ∈ seqMaxSet X (m + 1 + d) := by
      have heq : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
      rw [heq] at hstep
      simp only [seqMaxSet] at hstep
      split_ifs at hstep with hlt
      · exact hstep.1
      · exact hstep
    exact ih (by omega) hprev

private lemma seqMaxSet_n_eq_lexmaxSet {n : ℕ} (X : Set (Fin n → ℝ)) :
    seqMaxSet X n = lexmaxSet X := by
  ext x
  simp only [mem_lexmaxSet_iff]
  constructor
  · intro hx
    refine ⟨seqMaxSet_subset X n hx, fun y hy ↦ ?_⟩
    rw [lexSortedLe_iff_forall_eq_or_exists_lt]
    by_cases hall : ∀ i : Fin n, sortedCoord y i = sortedCoord x i
    · exact Or.inl hall
    · push Not at hall
      have hex : ∃ m : ℕ, ∃ hm : m < n, sortedCoord y ⟨m, hm⟩ ≠ sortedCoord x ⟨m, hm⟩ := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i.val, i.isLt, hi⟩
      let m₀ := Nat.find hex
      obtain ⟨hm₀_lt, hm₀_ne⟩ := Nat.find_spec hex
      have hprefix : ∀ j : Fin n, j.val < m₀ → sortedCoord y j = sortedCoord x j := by
        intro j hj
        by_contra hne
        exact Nat.find_min hex hj ⟨j.isLt, hne⟩
      have hy_mem : y ∈ seqMaxSet X m₀ := by
        suffices h : ∀ r ≤ m₀, y ∈ seqMaxSet X r from h m₀ le_rfl
        intro r hr
        induction r with
        | zero => exact hy
        | succ r ihr =>
          have hyr := ihr (by omega)
          have hr_lt : r < n := by omega
          simp only [seqMaxSet, hr_lt, dite_true]
          refine ⟨hyr, fun z hz ↦ ?_⟩
          have hxr := seqMaxSet_succ_mem_of_le hx hr_lt
          simp only [seqMaxSet, hr_lt, dite_true] at hxr
          have hr_fin : (⟨r, hr_lt⟩ : Fin n).val < m₀ := by dsimp; omega
          rw [hprefix ⟨r, hr_lt⟩ hr_fin]
          exact hxr.2 z hz
      have hxm := seqMaxSet_succ_mem_of_le hx hm₀_lt
      simp only [seqMaxSet, hm₀_lt, dite_true] at hxm
      have hle_m₀ : sortedCoord y ⟨m₀, hm₀_lt⟩ ≤ sortedCoord x ⟨m₀, hm₀_lt⟩ := hxm.2 y hy_mem
      exact Or.inr ⟨⟨m₀, hm₀_lt⟩, fun j hj ↦ hprefix j hj, lt_of_le_of_ne hle_m₀ hm₀_ne⟩
  · rintro ⟨hxX, hmax⟩
    suffices h : ∀ k ≤ n, x ∈ seqMaxSet X k from h n le_rfl
    intro k hk
    induction k with
    | zero => exact hxX
    | succ k ih =>
      have hxk := ih (by omega)
      have hk_lt : k < n := by omega
      simp only [seqMaxSet, hk_lt, dite_true]
      refine ⟨hxk, fun y hy ↦ ?_⟩
      have hyX := seqMaxSet_subset X k hy
      have hle := hmax y hyX
      rw [lexSortedLe_iff_forall_eq_or_exists_lt] at hle
      rcases hle with heq | ⟨j, hpre, hjlt⟩
      · exact le_of_eq (heq ⟨k, hk_lt⟩)
      · rcases lt_trichotomy j.val k with hjk | hjk | hkj
        · exact absurd (seqMaxSet_prefix_eq hy hxk hjk) (ne_of_lt hjlt)
        · have hj_eq : j = ⟨k, hk_lt⟩ := Fin.ext hjk
          subst hj_eq
          exact le_of_lt hjlt
        · exact le_of_eq (hpre ⟨k, hk_lt⟩ hkj)

/-- Every nonempty compact subset of `Fin n → ℝ` has at least one lexicographic maximum. -/
theorem lexmaxSet_nonempty_of_isCompact {n : ℕ} {X : Set (Fin n → ℝ)}
    (hne : X.Nonempty) (hcomp : IsCompact X) :
    (lexmaxSet X).Nonempty := by
  rw [← seqMaxSet_n_eq_lexmaxSet]
  exact (seqMaxSet_nonempty_and_compact hne hcomp n).1

private lemma exists_tiebreak_perm {n : ℕ} (x y : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i j : Fin n, i ≤ j → x (σ i) ≤ x (σ j)) ∧
        (∀ i j : Fin n, i ≤ j → x (σ i) = x (σ j) → y (σ i) ≤ y (σ j)) := by
  let f : Fin n → ℝ ×ₗ ℝ := fun i ↦ toLex (x i, y i)
  refine ⟨Tuple.sort f, ?_, ?_⟩
  · intro i j hij
    have hmon : f (Tuple.sort f i) ≤ f (Tuple.sort f j) := Tuple.monotone_sort f hij
    rcases Prod.Lex.le_iff.mp hmon with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · intro i j hij heqx
    have hmon : f (Tuple.sort f i) ≤ f (Tuple.sort f j) := Tuple.monotone_sort f hij
    rcases Prod.Lex.le_iff.mp hmon with hlt | ⟨_, hle⟩
    · exact absurd heqx (ne_of_lt hlt)
    · exact hle

/-- Any convex subset of `Fin n → ℝ` has at most one lexicographic maximum. -/
theorem lexmaxSet_subsingleton_of_convex {n : ℕ} {X : Set (Fin n → ℝ)}
    (hconv : Convex ℝ X) :
    (lexmaxSet X).Subsingleton := by
  intro x hx y hy
  by_contra hne
  obtain ⟨σ, hσx, hσy⟩ := exists_tiebreak_perm x y
  have hsorted_x : ∀ i : Fin n, sortedCoord x i = x (σ i) :=
    sortedCoord_eq_of_monotone hσx
  have hsorted_y : ∀ i : Fin n, sortedCoord y i = sortedCoord x i :=
    fun i ↦ congr_fun (sortedCoord_eq_of_mem_lexmaxSet hy hx) i
  have hex_diff : ∃ k : ℕ, ∃ hk : k < n, x (σ ⟨k, hk⟩) ≠ y (σ ⟨k, hk⟩) := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    have h := hall (σ.symm i).val (σ.symm i).isLt
    simpa using h
  let k₀ := Nat.find hex_diff
  obtain ⟨hk₀_lt, hk₀_ne⟩ := Nat.find_spec hex_diff
  let k : Fin n := ⟨k₀, hk₀_lt⟩
  have hprefix : ∀ i : Fin n, i < k → x (σ i) = y (σ i) := by
    intro i hi
    by_contra hdiff
    exact Nat.find_min hex_diff hi ⟨i.isLt, hdiff⟩
  have hy_ge_xk : ∀ j : Fin n, k ≤ j → x (σ k) ≤ y (σ j) := by
    intro j hkj
    by_contra! hgt
    let a : ℝ := x (σ k)
    have hcard_eq :
        (Finset.univ.filter fun u : Fin n ↦ y u < a).card =
          (Finset.univ.filter fun u : Fin n ↦ x u < a).card := by
      have hsub : ∀ {u v : Fin n → ℝ}, (∀ i, sortedCoord u i = sortedCoord v i) →
          (Finset.univ.filter fun i : Fin n ↦ v i < a).card ≤
            (Finset.univ.filter fun i : Fin n ↦ u i < a).card := by
        intro u v huv
        by_contra! hlt_card
        have hlt_n : (Finset.univ.filter fun i : Fin n ↦ u i < a).card < n := by
          have hle := Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ v i < a)
          simp only [Fintype.card_fin] at hle
          omega
        let idx : Fin n := ⟨(Finset.univ.filter fun i : Fin n ↦ u i < a).card, hlt_n⟩
        have h1 := (lt_card_lt_iff_sortedCoord_lt v idx a).mp hlt_card
        have h2 := (lt_card_lt_iff_sortedCoord_lt u idx a).mpr.mt (lt_irrefl _)
        rw [← huv] at h1
        exact h2 h1
      exact le_antisymm (hsub fun i ↦ (hsorted_y i).symm) (hsub hsorted_y)
    let S_x : Finset (Fin n) := (Finset.univ.filter fun m : Fin n ↦ m < k ∧ x (σ m) < a).image σ
    have hSx_eq : (Finset.univ.filter fun u : Fin n ↦ x u < a) = S_x := by
      ext u
      simp only [S_x, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        refine ⟨σ.symm u, ⟨?_, ?_⟩, σ.apply_symm_apply u⟩
        · by_contra! hge
          have hle := hσx k (σ.symm u) hge
          rw [σ.apply_symm_apply] at hle
          linarith
        · rwa [σ.apply_symm_apply]
      · rintro ⟨m, ⟨_, hm⟩, rfl⟩
        exact hm
    have hSx_sub : S_x ⊆ Finset.univ.filter fun u : Fin n ↦ y u < a := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rw [← hprefix m hm.1]
      exact hm.2
    have hnot_mem_Sx : σ j ∉ S_x := by
      simp only [S_x, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨m, ⟨hmk, _⟩, hmj⟩
      have := σ.injective hmj
      omega
    have hcard_strict : S_x.card < (Finset.univ.filter fun u : Fin n ↦ y u < a).card := by
      refine Finset.card_lt_card ⟨hSx_sub, ?_⟩
      intro hsub
      exact hnot_mem_Sx (hsub (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hgt))
    rw [hSx_eq] at hcard_eq
    omega
  have hyk_gt : x (σ k) < y (σ k) :=
    lt_of_le_of_ne (hy_ge_xk k le_rfl) hk₀_ne
  let z : Fin n → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz_mem : z ∈ X := hconv hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hz_lt : ∀ i : Fin n, i < k → z (σ i) = x (σ i) ∧ z (σ i) ≤ x (σ k) := by
    intro i hi
    have h1 : z (σ i) = x (σ i) := by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hprefix i hi]
      ring
    exact ⟨h1, h1 ▸ hσx i k (le_of_lt hi)⟩
  have hz_ge : ∀ i : Fin n, k ≤ i → x (σ k) < z (σ i) := by
    intro i hki
    rcases eq_or_lt_of_le hki with rfl | hgt
    · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · rcases eq_or_lt_of_le (hσx k i (le_of_lt hgt)) with heq | hlt_x
      · have hyi : y (σ k) ≤ y (σ i) := hσy k i (le_of_lt hgt) heq
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · have hyi : x (σ k) ≤ y (σ i) := hy_ge_xk i (le_of_lt hgt)
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
  have hzk_gt : x (σ k) < sortedCoord z k := by
    by_contra! hle_zk
    rw [← lt_card_le_iff_sortedCoord_le] at hle_zk
    have hsub :
        (Finset.univ.filter fun u : Fin n ↦ z u ≤ x (σ k)) ⊆
          (Finset.univ.filter fun m : Fin n ↦ m < k).image σ := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨σ.symm u, ?_, σ.apply_symm_apply u⟩
      by_contra! hge
      have := hz_ge (σ.symm u) hge
      rw [σ.apply_symm_apply] at this
      linarith
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.injective] at hcard_le
    have hIio : (Finset.univ.filter fun m : Fin n ↦ m < k) = Finset.Iio k := by
      ext m; simp
    rw [hIio, Fin.card_Iio] at hcard_le
    omega
  have hz_prefix : ∀ i : Fin n, i < k → sortedCoord z i = sortedCoord x i := by
    intro i hi
    have hle_i : sortedCoord z i ≤ x (σ i) := by
      apply sortedCoord_le_of_card_gt (J := (Finset.univ.filter fun m : Fin n ↦ m ≤ i).image σ)
      · rw [Finset.card_image_of_injective _ σ.injective]
        have hIic : (Finset.univ.filter fun m : Fin n ↦ m ≤ i) = Finset.Iic i := by
          ext m; simp
        rw [hIic, Fin.card_Iic]
        omega
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rw [(hz_lt m (lt_of_le_of_lt hm hi)).1]
        exact hσx m i hm
    have hge_i : x (σ i) ≤ sortedCoord z i := by
      by_contra! hlt_i
      rw [← lt_card_lt_iff_sortedCoord_lt] at hlt_i
      have hsub :
          (Finset.univ.filter fun u : Fin n ↦ z u < x (σ i)) ⊆
            (Finset.univ.filter fun m : Fin n ↦ m < i).image σ := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨σ.symm u, ?_, σ.apply_symm_apply u⟩
        by_contra! hge
        have hmk_le : σ.symm u < k ∨ k ≤ σ.symm u := lt_or_ge (σ.symm u) k
        rcases hmk_le with hmk | hge_k
        · have hzm := (hz_lt (σ.symm u) hmk).1
          rw [σ.apply_symm_apply] at hzm
          have := hσx i (σ.symm u) hge
          rw [σ.apply_symm_apply] at this
          linarith
        · have hzk := hz_ge (σ.symm u) hge_k
          rw [σ.apply_symm_apply] at hzk
          have := hσx i k (le_of_lt hi)
          linarith
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.injective] at hcard_le
      have hIio : (Finset.univ.filter fun m : Fin n ↦ m < i) = Finset.Iio i := by
        ext m; simp
      rw [hIio, Fin.card_Iio] at hcard_le
      omega
    rw [hsorted_x]
    exact le_antisymm hle_i hge_i
  have hz_le_x : lexSortedLe z x := hx.2 z hz_mem
  rw [lexSortedLe_iff_forall_eq_or_exists_lt] at hz_le_x
  rcases hz_le_x with heq | ⟨j, hpre, hjlt⟩
  · have := heq k
    rw [hsorted_x] at this
    linarith
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact absurd (hz_prefix j hjk) (ne_of_lt hjlt)
    · rw [hsorted_x] at hjlt
      linarith
    · exact absurd (hpre k hkj) (by
        rw [hsorted_x]
        exact ne_of_gt hzk_gt)

end ExistenceUniqueness

section IterativeAndStability

variable {n : ℕ}

/-- The nested constraint set `X_k(x) = {z ∈ X | ∀ i < k, σ_i(z) ≥ σ_i(x)}` of vectors in `X`
whose `k` smallest coordinates dominate those of `x`. -/
@[expose] def lexPrefixConstraintSet (X : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {z ∈ X | ∀ i : Fin n, i.val < k → sortedCoord x i ≤ sortedCoord z i}

theorem lexPrefixConstraintSet_def (X : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    lexPrefixConstraintSet X k x =
      {z ∈ X | ∀ i : Fin n, i.val < k → sortedCoord x i ≤ sortedCoord z i} :=
  rfl

@[simp]
theorem mem_lexPrefixConstraintSet_iff {X : Set (Fin n → ℝ)} {k : ℕ} {x z : Fin n → ℝ} :
    z ∈ lexPrefixConstraintSet X k x ↔
      z ∈ X ∧ ∀ i : Fin n, i.val < k → sortedCoord x i ≤ sortedCoord z i :=
  Iff.rfl

/-- The set `A(X, ε)` of possible outputs of the `n`-round progressive filling algorithm on
`(X, ε)` (`0 ≤ ε`). -/
@[expose] def iterativeLexMaxSet (X : Set (Fin n → ℝ)) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∃ u : Fin (n + 1) → Fin n → ℝ,
    u 0 ∈ X ∧
    u (Fin.last n) = x ∧
    ∀ k : Fin n,
      u k.succ ∈ lexPrefixConstraintSet X k.val (u k.castSucc) ∧
      ∀ z ∈ lexPrefixConstraintSet X k.val (u k.castSucc),
        sortedCoord z k ≤ sortedCoord (u k.succ) k + ε}

theorem iterativeLexMaxSet_def (X : Set (Fin n → ℝ)) (ε : ℝ) :
    iterativeLexMaxSet X ε =
      {x : Fin n → ℝ | ∃ u : Fin (n + 1) → Fin n → ℝ,
        u 0 ∈ X ∧
        u (Fin.last n) = x ∧
        ∀ k : Fin n,
          u k.succ ∈ lexPrefixConstraintSet X k.val (u k.castSucc) ∧
          ∀ z ∈ lexPrefixConstraintSet X k.val (u k.castSucc),
            sortedCoord z k ≤ sortedCoord (u k.succ) k + ε} :=
  rfl

theorem iterativeLexMaxSet_subset {X : Set (Fin n → ℝ)} {ε : ℝ} :
    iterativeLexMaxSet X ε ⊆ X := by
  rintro x ⟨u, hu0, rfl, hstep⟩
  cases n with
  | zero => exact hu0
  | succ m => exact (hstep (Fin.last m)).1.1

theorem iterativeLexMaxSet_mono {X : Set (Fin n → ℝ)} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    iterativeLexMaxSet X ε₁ ⊆ iterativeLexMaxSet X ε₂ := by
  rintro x ⟨u, hu0, hlast, hstep⟩
  refine ⟨u, hu0, hlast, fun k ↦ ⟨(hstep k).1, fun z hz ↦ ?_⟩⟩
  linarith [(hstep k).2 z hz]

/-- Characterization of possible outputs `x ∈ X` of progressive filling with tolerance `ε`:
`x ∈ iterativeLexMaxSet X ε` iff `x` is simultaneously `ε`-optimal in `lexPrefixConstraintSet X k x`
for every round `k`. -/
theorem mem_iterativeLexMaxSet_iff_forall_le {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} {ε : ℝ}
    (hx : x ∈ X) :
    x ∈ iterativeLexMaxSet X ε ↔
      ∀ k : Fin n, ∀ z ∈ lexPrefixConstraintSet X k.val x,
        sortedCoord z k ≤ sortedCoord x k + ε := by
  constructor
  · rintro ⟨u, _, hlast, hstep⟩ k z hz
    have hmono_iter : ∀ b a : Fin (n + 1), ∀ i : Fin n,
        i.succ ≤ a → a ≤ b → sortedCoord (u a) i ≤ sortedCoord (u b) i := by
      intro b
      refine Fin.induction ?_ ?_ b
      · intro a i hia hab
        have h0 : a = 0 := le_antisymm hab (Fin.zero_le a)
        subst h0
        have hsucc : (0 : Fin (n + 1)).val = 0 := rfl
        have : i.succ.val = i.val + 1 := Fin.val_succ i
        omega
      · intro m ihm a i hia hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have ham : a ≤ m.castSucc := Fin.le_castSucc_iff.mpr hlt
          have him : i.val < m.val := by
            have h1 : i.succ.val ≤ m.castSucc.val := le_trans hia ham
            simpa using h1
          exact le_trans (ihm a i hia ham) ((hstep m).1.2 i him)
    have hle_last : ∀ i : Fin n, sortedCoord (u i.succ) i ≤ sortedCoord x i := by
      intro i
      rw [← hlast]
      exact hmono_iter (Fin.last n) i.succ i le_rfl (Fin.le_last _)
    have hz_in : z ∈ lexPrefixConstraintSet X k.val (u k.castSucc) := by
      refine ⟨hz.1, fun i hik ↦ ?_⟩
      have hia : i.succ ≤ k.castSucc := by
        rw [Fin.le_iff_val_le_val]
        simpa using Nat.succ_le_of_lt hik
      have h1 : sortedCoord (u k.castSucc) i ≤ sortedCoord x i := by
        rw [← hlast]
        exact hmono_iter (Fin.last n) k.castSucc i hia (Fin.le_last _)
      exact le_trans h1 (hz.2 i hik)
    linarith [(hstep k).2 z hz_in, hle_last k]
  · intro hall
    refine ⟨fun _ ↦ x, hx, rfl, fun k ↦ ?_⟩
    refine ⟨⟨hx, fun _ _ ↦ le_rfl⟩, hall k⟩

/-- With zero tolerance (`ε = 0`), the set of possible outputs of progressive filling coincides
with `lexmaxSet X`. -/
theorem iterativeLexMaxSet_zero_eq_lexmaxSet (X : Set (Fin n → ℝ)) :
    iterativeLexMaxSet X 0 = lexmaxSet X := by
  ext x
  constructor
  · intro hx
    have hxX : x ∈ X := iterativeLexMaxSet_subset hx
    rw [mem_iterativeLexMaxSet_iff_forall_le hxX] at hx
    refine ⟨hxX, fun y hy ↦ ?_⟩
    rw [lexSortedLe_iff_forall_eq_or_exists_lt]
    by_cases hall : ∀ i : Fin n, sortedCoord y i = sortedCoord x i
    · exact Or.inl hall
    · push Not at hall
      have hex : ∃ m : ℕ, ∃ hm : m < n, sortedCoord y ⟨m, hm⟩ ≠ sortedCoord x ⟨m, hm⟩ := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i.val, i.isLt, hi⟩
      let m₀ := Nat.find hex
      obtain ⟨hm₀_lt, hm₀_ne⟩ := Nat.find_spec hex
      have hprefix : ∀ j : Fin n, j.val < m₀ → sortedCoord y j = sortedCoord x j := by
        intro j hj
        by_contra hne
        exact Nat.find_min hex hj ⟨j.isLt, hne⟩
      have hy_in : y ∈ lexPrefixConstraintSet X m₀ x :=
        ⟨hy, fun j hj ↦ le_of_eq (hprefix j hj).symm⟩
      have hle : sortedCoord y ⟨m₀, hm₀_lt⟩ ≤ sortedCoord x ⟨m₀, hm₀_lt⟩ := by
        simpa using hx ⟨m₀, hm₀_lt⟩ y hy_in
      exact Or.inr ⟨⟨m₀, hm₀_lt⟩, fun j hj ↦ hprefix j hj, lt_of_le_of_ne hle hm₀_ne⟩
  · intro hx
    rw [mem_iterativeLexMaxSet_iff_forall_le hx.1]
    intro k z hz
    simp only [add_zero]
    have hle := hx.2 z hz.1
    rw [lexSortedLe_iff_forall_eq_or_exists_lt] at hle
    rcases hle with heq | ⟨j, hpre, hjlt⟩
    · exact le_of_eq (heq k)
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · have hge := hz.2 j hjk
        linarith
      · exact le_of_lt hjlt
      · have heqk := hpre k hkj
        exact le_of_eq heqk

/-- A subset `X ⊆ ℝ^n` is *lexicographically stable* if for every `δ > 0` there exists `ε > 0`
such that every output `xHat ∈ iterativeLexMaxSet X ε` has `lexDistort Set.univ xStar xHat < δ`
for every `xStar ∈ lexmaxSet X`. -/
@[expose] def IsLexStable (X : Set (Fin n → ℝ)) : Prop :=
  ∀ δ > 0, ∃ ε > 0, ∀ xHat ∈ iterativeLexMaxSet X ε, ∀ xStar ∈ lexmaxSet X,
    lexDistort Set.univ xStar xHat < δ

theorem isLexStable_def (X : Set (Fin n → ℝ)) :
    IsLexStable X =
      ∀ δ > 0, ∃ ε > 0, ∀ xHat ∈ iterativeLexMaxSet X ε, ∀ xStar ∈ lexmaxSet X,
        lexDistort Set.univ xStar xHat < δ :=
  rfl

theorem isLexStable_iff (X : Set (Fin n → ℝ)) :
    IsLexStable X ↔
      ∀ δ > 0, ∃ ε > 0, ∀ xHat ∈ iterativeLexMaxSet X ε, ∀ xStar ∈ lexmaxSet X,
        lexDistort Set.univ xStar xHat < δ :=
  Iff.rfl

end IterativeAndStability

end Multiobjective
