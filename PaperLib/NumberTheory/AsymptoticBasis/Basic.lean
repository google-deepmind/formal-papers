module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Asymptotic Additive Bases, Counting Functions, and Essential Sumsets

This module develops the foundational theory of positive counting functions on subsets of `ℕ`,
unordered `h`-fold additive representation counts, essential sumsets, and asymptotic additive
bases of order `h` (including minimal, thin, and strongly minimal asymptotic bases).

## Main declarations

- `Set.posNatCount`, `Set.posNatCount_def`, `Set.posNatCount_empty`, `Set.posNatCount_zero`,
  `Set.posNatCount_univ`, `Set.posNatCount_mono`, `Set.posNatCount_subset_le`,
  `Set.posNatCount_le_self`, `Set.posNatCount_sub_eq_ncard_Ico`,
  `Set.posNatCount_eq_ncard_Iio_of_zero_notMem`, `Set.posNatCount_add_ncard_compl_Icc`,
  `Set.tendsto_posNatCount_atTop_of_infinite`, `Set.infinite_iff_tendsto_posNatCount_atTop`:
  discrete positive counting function `|A ∩ [1, n]|` and its monotonicity, interval-difference,
  complement, and divergence properties.
- `Set.posRealCount`, `Set.posRealCount_def`, `Set.posRealCount_empty`,
  `Set.posRealCount_of_lt_one`, `Set.posRealCount_eq_posNatCount_floor`,
  `Set.posRealCount_natCast`, `Set.posRealCount_mono`, `Set.posRealCount_subset_le`,
  `Set.posRealCount_le_natFloor`, `Set.posRealCount_disjoint_iUnion`,
  `Set.tendsto_posRealCount_atTop_of_infinite`, `Set.infinite_iff_tendsto_posRealCount_atTop`,
  `Set.isBigO_posRealCount_sub_iff_posNatCount_sub`: real-argument positive counting function
  `A(x) = |{a ∈ A : 1 ≤ a ≤ x}|`, finite disjoint additivity, and equivalence of bounded
  linear-error asymptotics along `ℝ` and `ℕ`.
- `Set.unorderedAddRepCount`, `Set.unorderedAddRepCount_def`, `Set.mem_nsmul_iff_exists_fin_sum`,
  `Set.unorderedAddRepCount_pos_iff_mem_nsmul`,
  `Set.unorderedAddRepCount_eq_one_of_perm_unique`: unordered `h`-fold additive representation
  count `|{a : Fin h → ℕ | (∀ p, a p ∈ A) ∧ Monotone a ∧ ∑ p, a p = n}|` and uniqueness up to
  coordinate permutation.
- `Set.essentialSumset`, `Set.essentialSumset_def`, `Set.mem_essentialSumset_iff`,
  `Set.essentialSumset_eq_empty_of_notMem`, `Set.mem_essentialSumset_of_perm_unique`: essential
  sumset `(h • A) \ (h • (A \ {a}))` of an element `a` in `h • A`.
- `Set.IsAsymptoticAddBasisOfOrder`, `Set.isAsymptoticAddBasisOfOrder_def`,
  `Set.isAsymptoticAddBasisOfOrder_iff_eventually`, `Set.IsAsymptoticAddBasisOfOrder.mono`,
  `Set.IsAsymptoticAddBasisOfOrder.infinite`: asymptotic additive bases of order `h`.
- `Set.IsMinimalAsymptoticAddBasisOfOrder`, `Set.isMinimalAsymptoticAddBasisOfOrder_def`,
  `Set.IsMinimalAsymptoticAddBasisOfOrder.isAsymptoticAddBasisOfOrder`,
  `Set.isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset`: minimal asymptotic
  additive bases of order `h` and their characterization via infinite essential sumsets.
- `Set.IsThinAsymptoticAddBasisOfOrder`, `Set.isThinAsymptoticAddBasisOfOrder_def`,
  `Set.IsThinAsymptoticAddBasisOfOrder.isAsymptoticAddBasisOfOrder`,
  `Set.IsThinAsymptoticAddBasisOfOrder.of_eventually_le`: thin asymptotic additive bases of
  order `h`.
- `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder`,
  `Set.isStronglyMinimalAsymptoticAddBasisOfOrder_def`,
  `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder.isAsymptoticAddBasisOfOrder`,
  `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder.of_eventually_le`,
  `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder.isMinimalAsymptoticAddBasisOfOrder`: strongly
  minimal asymptotic additive bases of order `h` and the implication to minimality for `h ≥ 2`.
- `Set.isAsymptoticAddBasisOfOrder_univ`, `Set.isAsymptoticAddBasisOfOrder_Ici`,
  `Set.not_isMinimalAsymptoticAddBasisOfOrder_univ`,
  `Set.not_isAsymptoticAddBasisOfOrder_even`: positive and negative witnesses for asymptotic
  bases and minimality.

## References

* Min Tang, *Minimal asymptotic \(g\)-adic bases from arbitrary partitions*, arXiv:2610.23152
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set

open scoped Pointwise Asymptotics Topology

/-! ### 1. Discrete Positive Counting Function -/

private lemma ncard_Icc_one (n : ℕ) : (Set.Icc 1 n).ncard = n := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- The number of positive elements of `A : Set ℕ` not exceeding `n`, i.e., `|A ∩ [1, n]|`. -/
noncomputable def posNatCount (A : Set ℕ) (n : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 n).ncard

/-- Definitional equality for `Set.posNatCount`. -/
theorem posNatCount_def (A : Set ℕ) (n : ℕ) :
    A.posNatCount n = (A ∩ Set.Icc 1 n).ncard :=
  rfl

/-- The empty set has zero positive elements up to any `n`. -/
@[simp, grind =]
theorem posNatCount_empty (n : ℕ) : (∅ : Set ℕ).posNatCount n = 0 := by
  simp [posNatCount]

/-- No positive natural number lies in `[1, 0]`, so `A.posNatCount 0 = 0`. -/
@[simp, grind =]
theorem posNatCount_zero (A : Set ℕ) : A.posNatCount 0 = 0 := by
  simp [posNatCount]

/-- The ambient set `Set.univ` has exactly `n` positive elements up to `n`. -/
@[simp, grind =]
theorem posNatCount_univ (n : ℕ) : (Set.univ : Set ℕ).posNatCount n = n := by
  rw [posNatCount, Set.univ_inter, ncard_Icc_one]

/-- The discrete positive counting function `A.posNatCount` is monotone in `n`. -/
theorem posNatCount_mono {A : Set ℕ} : Monotone A.posNatCount := by
  intro m n hmn
  exact Set.ncard_le_ncard (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right hmn))
    ((Set.finite_Icc 1 n).subset Set.inter_subset_right)

/-- Inclusion of subsets `A ⊆ B` implies `A.posNatCount n ≤ B.posNatCount n` for all `n`. -/
theorem posNatCount_subset_le {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    A.posNatCount n ≤ B.posNatCount n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left (Set.Icc 1 n) hAB)
    ((Set.finite_Icc 1 n).subset Set.inter_subset_right)

/-- For every `A : Set ℕ` and `n : ℕ`, `A.posNatCount n ≤ n`. -/
theorem posNatCount_le_self (A : Set ℕ) (n : ℕ) : A.posNatCount n ≤ n := by
  calc
    A.posNatCount n ≤ (Set.univ : Set ℕ).posNatCount n :=
      posNatCount_subset_le (Set.subset_univ A) n
    _ = n := posNatCount_univ n

/-- For `1 ≤ M ≤ m`, the number of elements of `A` in `[M, m)` equals
`A.posNatCount (m - 1) - A.posNatCount (M - 1)`. -/
theorem posNatCount_sub_eq_ncard_Ico {A : Set ℕ} {M m : ℕ} (hM : 1 ≤ M) (hMm : M ≤ m) :
    (A ∩ Set.Ico M m).ncard = A.posNatCount (m - 1) - A.posNatCount (M - 1) := by
  have hunion :
      (A ∩ Set.Icc 1 (M - 1)) ∪ (A ∩ Set.Ico M m) = A ∩ Set.Icc 1 (m - 1) := by
    ext k
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico]
    by_cases hk : k ∈ A <;> simp only [hk, true_and, false_and, or_self]
    omega
  have hdisj : Disjoint (A ∩ Set.Icc 1 (M - 1)) (A ∩ Set.Ico M m) := by
    rw [Set.disjoint_left]
    intro k hk1 hk2
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico] at hk1 hk2
    omega
  have hfin1 : (A ∩ Set.Icc 1 (M - 1)).Finite :=
    (Set.finite_Icc 1 (M - 1)).subset Set.inter_subset_right
  have hfin2 : (A ∩ Set.Ico M m).Finite :=
    (Set.finite_Ico M m).subset Set.inter_subset_right
  have hadd :
      A.posNatCount (m - 1) = A.posNatCount (M - 1) + (A ∩ Set.Ico M m).ncard := by
    rw [posNatCount, posNatCount, ← hunion, Set.ncard_union_eq hdisj hfin1 hfin2]
  omega

/-- If `0 ∉ A` and `1 ≤ N`, then `A.posNatCount (N - 1)` counts `A ∩ [0, N)`. -/
theorem posNatCount_eq_ncard_Iio_of_zero_notMem {A : Set ℕ} (h0 : 0 ∉ A) {N : ℕ} (hN : 1 ≤ N) :
    A.posNatCount (N - 1) = (A ∩ Set.Iio N).ncard := by
  rw [posNatCount]
  congr 1
  ext k
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio]
  constructor
  · rintro ⟨hkA, _, hkN⟩
    exact ⟨hkA, by omega⟩
  · rintro ⟨hkA, hkN⟩
    have hk0 : k ≠ 0 := fun h ↦ h0 (h ▸ hkA)
    exact ⟨hkA, by omega, by omega⟩

/-- Complementary counting identity on `{1, ..., n}`:
`A.posNatCount n + |{k : 1 ≤ k ≤ n ∧ k ∉ A}| = n`. -/
theorem posNatCount_add_ncard_compl_Icc (A : Set ℕ) (n : ℕ) :
    A.posNatCount n + ({k : ℕ | 1 ≤ k ∧ k ≤ n ∧ k ∉ A}).ncard = n := by
  let C : Set ℕ := {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ k ∉ A}
  have hunion : (A ∩ Set.Icc 1 n) ∪ C = Set.Icc 1 n := by
    ext k
    simp only [C, Set.mem_union, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred]
    by_cases hk : k ∈ A <;> simp [hk]
  have hdisj : Disjoint (A ∩ Set.Icc 1 n) C := by
    rw [Set.disjoint_left]
    intro k hk1 hk2
    exact hk2.2.2 hk1.1
  have hfin1 : (A ∩ Set.Icc 1 n).Finite :=
    (Set.finite_Icc 1 n).subset Set.inter_subset_right
  have hfin2 : C.Finite :=
    (Set.finite_Icc 1 n).subset fun k hk ↦ ⟨hk.1, hk.2.1⟩
  calc
    A.posNatCount n + C.ncard = ((A ∩ Set.Icc 1 n) ∪ C).ncard :=
      (Set.ncard_union_eq hdisj hfin1 hfin2).symm
    _ = (Set.Icc 1 n).ncard := by rw [hunion]
    _ = n := ncard_Icc_one n

/-- If `A : Set ℕ` is infinite, then `A.posNatCount n → ∞` as `n → ∞`. -/
theorem tendsto_posNatCount_atTop_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    Filter.Tendsto A.posNatCount Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  have hA0 : (A \ {0}).Infinite := hA.sdiff (Set.finite_singleton 0)
  obtain ⟨F, hFA, hFcard⟩ := hA0.exists_subset_card_eq k
  refine ⟨F.sup id, fun n hn ↦ ?_⟩
  have hsub : (F : Set ℕ) ⊆ A ∩ Set.Icc 1 n := by
    intro x hx
    have hxF : x ∈ F := hx
    have hxA0 : x ∈ A \ {0} := hFA hx
    have hxle : x ≤ F.sup id := Finset.le_sup (f := id) hxF
    exact ⟨hxA0.1, Nat.one_le_iff_ne_zero.mpr hxA0.2, hxle.trans hn⟩
  calc
    k = F.card := hFcard.symm
    _ = (F : Set ℕ).ncard := (Set.ncard_coe_finset F).symm
    _ ≤ A.posNatCount n :=
      Set.ncard_le_ncard hsub ((Set.finite_Icc 1 n).subset Set.inter_subset_right)

/-- A subset `A : Set ℕ` is infinite if and only if `A.posNatCount` tends to `∞` along `atTop`. -/
theorem infinite_iff_tendsto_posNatCount_atTop {A : Set ℕ} :
    A.Infinite ↔ Filter.Tendsto A.posNatCount Filter.atTop Filter.atTop := by
  refine ⟨tendsto_posNatCount_atTop_of_infinite, fun htend ↦ ?_⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨N, hN⟩ := htend (A.ncard + 1)
  have hle : A.posNatCount N ≤ A.ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hfin
  have hge : A.ncard + 1 ≤ A.posNatCount N := hN N le_rfl
  omega

/-! ### 2. Real-Argument Positive Counting Function -/

private lemma finite_posRealSet (A : Set ℕ) (x : ℝ) :
    {a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.Finite := by
  refine (Set.finite_Icc 1 ⌊x⌋₊).subset ?_
  intro a ha
  exact ⟨ha.2.1, Nat.le_floor ha.2.2⟩

/-- The real-argument positive counting function `A(x) = |{a ∈ A : 1 ≤ a ≤ x}|` for `A : Set ℕ`
and `x : ℝ`. -/
noncomputable def posRealCount (A : Set ℕ) (x : ℝ) : ℕ :=
  {a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.ncard

/-- Definitional equality for `Set.posRealCount`. -/
theorem posRealCount_def (A : Set ℕ) (x : ℝ) :
    A.posRealCount x = {a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.ncard :=
  rfl

/-- The empty set has zero positive elements up to any real threshold `x`. -/
@[simp, grind =]
theorem posRealCount_empty (x : ℝ) : (∅ : Set ℕ).posRealCount x = 0 := by
  simp [posRealCount]

/-- For `x < 1`, no positive integer satisfies `a ≤ x`, so `A.posRealCount x = 0`. -/
theorem posRealCount_of_lt_one {A : Set ℕ} {x : ℝ} (hx : x < 1) : A.posRealCount x = 0 := by
  rw [posRealCount, Set.ncard_eq_zero (finite_posRealSet A x)]
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, ha1, hax⟩
  have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  linarith

/-- For `0 ≤ x`, `A.posRealCount x` agrees with `A.posNatCount ⌊x⌋₊`. -/
theorem posRealCount_eq_posNatCount_floor {A : Set ℕ} {x : ℝ} (hx : 0 ≤ x) :
    A.posRealCount x = A.posNatCount ⌊x⌋₊ := by
  rw [posRealCount, posNatCount]
  congr 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_Icc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ (Nat.le_floor_iff hx).symm

/-- At a natural-number argument `(n : ℝ)`, `A.posRealCount` agrees with `A.posNatCount n`. -/
@[simp, grind =]
theorem posRealCount_natCast (A : Set ℕ) (n : ℕ) :
    A.posRealCount (n : ℝ) = A.posNatCount n := by
  rw [posRealCount_eq_posNatCount_floor (Nat.cast_nonneg n), Nat.floor_natCast]

/-- The real-argument positive counting function `A.posRealCount` is monotone on `ℝ`. -/
theorem posRealCount_mono {A : Set ℕ} : Monotone A.posRealCount := by
  intro x y hxy
  exact Set.ncard_le_ncard (fun a ha ↦ ⟨ha.1, ha.2.1, ha.2.2.trans hxy⟩) (finite_posRealSet A y)

/-- Inclusion of subsets `A ⊆ B` implies `A.posRealCount x ≤ B.posRealCount x` for all `x : ℝ`. -/
theorem posRealCount_subset_le {A B : Set ℕ} (hAB : A ⊆ B) (x : ℝ) :
    A.posRealCount x ≤ B.posRealCount x :=
  Set.ncard_le_ncard (fun _ ha ↦ ⟨hAB ha.1, ha.2⟩) (finite_posRealSet B x)

/-- For `0 ≤ x`, `A.posRealCount x ≤ ⌊x⌋₊`. -/
theorem posRealCount_le_natFloor {A : Set ℕ} {x : ℝ} (hx : 0 ≤ x) :
    A.posRealCount x ≤ ⌊x⌋₊ :=
  (posRealCount_eq_posNatCount_floor hx).trans_le (A.posNatCount_le_self ⌊x⌋₊)

/-- Finite additivity of `Set.posRealCount` over a finite family of pairwise disjoint sets. -/
theorem posRealCount_disjoint_iUnion {ι : Type*} [Fintype ι] {W : ι → Set ℕ}
    (hdisj : Pairwise (Function.onFun Disjoint W)) (x : ℝ) :
    (⋃ i, W i).posRealCount x = ∑ i, (W i).posRealCount x := by
  classical
  let F : ι → Finset ℕ := fun i ↦ (finite_posRealSet (W i) x).toFinset
  have hFcard : ∀ i, (F i).card = (W i).posRealCount x := fun i ↦
    (Set.ncard_eq_toFinset_card _ (finite_posRealSet (W i) x)).symm
  have hFdisj : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) F := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun a hai haj ↦
      Set.disjoint_left.mp (hdisj hij)
        (((Set.Finite.mem_toFinset _).mp hai).1) (((Set.Finite.mem_toFinset _).mp haj).1)
  have hset :
      {a : ℕ | a ∈ ⋃ i, W i ∧ 1 ≤ a ∧ (a : ℝ) ≤ x} =
        ((Finset.univ.biUnion F : Finset ℕ) : Set ℕ) := by
    ext a
    simp only [F, Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ,
      Set.Finite.coe_toFinset]
    exact ⟨fun ⟨⟨i, hi⟩, h1, hx'⟩ ↦ ⟨i, trivial, hi, h1, hx'⟩,
      fun ⟨i, _, hi, h1, hx'⟩ ↦ ⟨⟨i, hi⟩, h1, hx'⟩⟩
  rw [posRealCount, hset, Set.ncard_coe_finset, Finset.card_biUnion hFdisj]
  exact Finset.sum_congr rfl fun i _ ↦ hFcard i

/-- If `A : Set ℕ` is infinite, then `A.posRealCount x → ∞` as `x → ∞`. -/
theorem tendsto_posRealCount_atTop_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    Filter.Tendsto A.posRealCount Filter.atTop Filter.atTop := by
  have hcomp : Filter.Tendsto (fun x : ℝ ↦ A.posNatCount ⌊x⌋₊) Filter.atTop Filter.atTop :=
    (tendsto_posNatCount_atTop_of_infinite hA).comp tendsto_nat_floor_atTop
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  exact (posRealCount_eq_posNatCount_floor hx).symm

/-- A subset `A : Set ℕ` is infinite if and only if `A.posRealCount` tends to `∞` along `atTop`. -/
theorem infinite_iff_tendsto_posRealCount_atTop {A : Set ℕ} :
    A.Infinite ↔ Filter.Tendsto A.posRealCount Filter.atTop Filter.atTop := by
  refine ⟨tendsto_posRealCount_atTop_of_infinite, fun htend ↦ ?_⟩
  rw [infinite_iff_tendsto_posNatCount_atTop]
  have hcomp := htend.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, posRealCount_natCast] using hcomp

/-- Equivalence between `A(x) = θ x + O(1)` along real `x → ∞` and `A(m) = θ m + O(1)` along
natural `m → ∞`. -/
theorem isBigO_posRealCount_sub_iff_posNatCount_sub (A : Set ℕ) (θ : ℝ) :
    ((fun x : ℝ ↦ (A.posRealCount x : ℝ) - θ * x) =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ))) ↔
      ((fun m : ℕ ↦ (A.posNatCount m : ℝ) - θ * (m : ℝ)) =O[Filter.atTop]
        (fun _ : ℕ ↦ (1 : ℝ))) := by
  simp only [Asymptotics.isBigO_iff, norm_one, mul_one, Real.norm_eq_abs, Filter.eventually_atTop]
  constructor
  · rintro ⟨c, X, hX⟩
    refine ⟨c, ⌈X⌉₊, fun m hm ↦ ?_⟩
    have hmX : X ≤ (m : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hm)
    simpa only [posRealCount_natCast] using hX (m : ℝ) hmX
  · rintro ⟨c, M, hM⟩
    refine ⟨c + |θ|, (M : ℝ), fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x := (Nat.cast_nonneg M).trans hx
    have hMfloor : M ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hstep := hM ⌊x⌋₊ hMfloor
    have hfrac0 : 0 ≤ x - (⌊x⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hx0)
    have hfrac1 : x - (⌊x⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one x]
    have hsplit :
        (A.posRealCount x : ℝ) - θ * x =
          ((A.posNatCount ⌊x⌋₊ : ℝ) - θ * (⌊x⌋₊ : ℝ)) - θ * (x - (⌊x⌋₊ : ℝ)) := by
      rw [posRealCount_eq_posNatCount_floor hx0]
      ring
    rw [hsplit]
    calc
      |((A.posNatCount ⌊x⌋₊ : ℝ) - θ * (⌊x⌋₊ : ℝ)) - θ * (x - (⌊x⌋₊ : ℝ))|
          ≤ |(A.posNatCount ⌊x⌋₊ : ℝ) - θ * (⌊x⌋₊ : ℝ)| + |θ * (x - (⌊x⌋₊ : ℝ))| :=
        abs_sub _ _
      _ ≤ c + |θ| * 1 := by
        rw [abs_mul, abs_of_nonneg hfrac0]
        exact add_le_add hstep (mul_le_mul_of_nonneg_left hfrac1 (abs_nonneg θ))
      _ = c + |θ| := by ring

/-! ### 3. Unordered Additive Representation Count -/

private lemma finite_unorderedAddReps (A : Set ℕ) (h n : ℕ) :
    {a : Fin h → ℕ | (∀ p, a p ∈ A) ∧ Monotone a ∧ ∑ p, a p = n}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin h ↦ Set.Iic n) fun _ ↦ Set.finite_Iic n).subset ?_
  intro a ha p _
  rw [Set.mem_Iic, ← ha.2.2]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)

/-- The number of unordered `h`-fold additive representations of `n` by elements of `A`, modeled
canonically via monotone tuples `a : Fin h → ℕ` with entries in `A` and sum `n`. -/
noncomputable def unorderedAddRepCount (A : Set ℕ) (h n : ℕ) : ℕ :=
  {a : Fin h → ℕ | (∀ p, a p ∈ A) ∧ Monotone a ∧ ∑ p, a p = n}.ncard

/-- Definitional equality for `Set.unorderedAddRepCount`. -/
theorem unorderedAddRepCount_def (A : Set ℕ) (h n : ℕ) :
    A.unorderedAddRepCount h n =
      {a : Fin h → ℕ | (∀ p, a p ∈ A) ∧ Monotone a ∧ ∑ p, a p = n}.ncard :=
  rfl

/-- Membership in the iterated sumset `h • A` is equivalent to existence of an `h`-tuple in `A`
summing to `n`. -/
theorem mem_nsmul_iff_exists_fin_sum (A : Set ℕ) (h n : ℕ) :
    n ∈ h • A ↔ ∃ x : Fin h → ℕ, (∀ p, x p ∈ A) ∧ ∑ p, x p = n := by
  induction h generalizing n with
  | zero =>
    rw [zero_nsmul, Set.mem_zero]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun p ↦ p.elim0, by simp⟩
    · rintro ⟨x, _, hx⟩
      simpa using hx.symm
  | succ h ih =>
    rw [succ_nsmul, Set.mem_add]
    constructor
    · rintro ⟨b, hb, a, ha, rfl⟩
      rw [ih] at hb
      obtain ⟨y, hyA, rfl⟩ := hb
      refine ⟨Fin.snoc y a, ?_, ?_⟩
      · intro p
        refine Fin.lastCases ?_ ?_ p
        · simpa using ha
        · intro i
          simpa using hyA i
      · rw [Fin.sum_univ_castSucc]
        simp
    · rintro ⟨x, hxA, rfl⟩
      rw [Fin.sum_univ_castSucc]
      refine ⟨∑ i : Fin h, x i.castSucc, ?_, x (Fin.last h), hxA (Fin.last h), rfl⟩
      rw [ih]
      exact ⟨fun i ↦ x i.castSucc, fun i ↦ hxA i.castSucc, rfl⟩

/-- `n` has at least one unordered `h`-fold representation in `A` if and only if `n ∈ h • A`. -/
theorem unorderedAddRepCount_pos_iff_mem_nsmul (A : Set ℕ) (h n : ℕ) :
    0 < A.unorderedAddRepCount h n ↔ n ∈ h • A := by
  rw [unorderedAddRepCount, Set.ncard_pos (finite_unorderedAddReps A h n),
    mem_nsmul_iff_exists_fin_sum]
  constructor
  · rintro ⟨a, haA, _, hasum⟩
    exact ⟨a, haA, hasum⟩
  · rintro ⟨x, hxA, hxsum⟩
    refine ⟨x ∘ Tuple.sort x, fun p ↦ hxA (Tuple.sort x p), Tuple.monotone_sort x, ?_⟩
    exact (Equiv.sum_comp (Tuple.sort x) x).trans hxsum

/-- If every `h`-tuple in `A` summing to `n` is a coordinate permutation of a fixed tuple `v` in `A`
summing to `n`, then `A.unorderedAddRepCount h n = 1`. -/
theorem unorderedAddRepCount_eq_one_of_perm_unique {A : Set ℕ} {h n : ℕ} (v : Fin h → ℕ)
    (hvA : ∀ j, v j ∈ A) (hvsum : ∑ j, v j = n)
    (huniq : ∀ x : Fin h → ℕ, (∀ p, x p ∈ A) → ∑ p, x p = n →
      ∃ σ : Equiv.Perm (Fin h), x = v ∘ σ) :
    A.unorderedAddRepCount h n = 1 := by
  have hset :
      {a : Fin h → ℕ | (∀ p, a p ∈ A) ∧ Monotone a ∧ ∑ p, a p = n} = {v ∘ Tuple.sort v} := by
    ext a
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨haA, hamono, hasum⟩
      obtain ⟨σ, rfl⟩ := huniq a haA hasum
      exact Tuple.comp_sort_eq_comp_iff_monotone.mpr hamono
    · rintro rfl
      exact ⟨fun p ↦ hvA (Tuple.sort v p), Tuple.monotone_sort v,
        (Equiv.sum_comp (Tuple.sort v) v).trans hvsum⟩
  rw [unorderedAddRepCount, hset, Set.ncard_singleton]

/-! ### 4. Essential Sumsets -/

/-- The essential sumset `(h • A) \ (h • (A \ {a}))` consisting of elements of `h • A` that cannot
be represented as a sum of `h` elements of `A \ {a}`. -/
def essentialSumset (A : Set ℕ) (h a : ℕ) : Set ℕ :=
  (h • A) \ (h • (A \ {a}))

/-- Definitional equality for `Set.essentialSumset`. -/
theorem essentialSumset_def (A : Set ℕ) (h a : ℕ) :
    A.essentialSumset h a = (h • A) \ (h • (A \ {a})) :=
  rfl

/-- Membership characterization for `Set.essentialSumset`. -/
@[simp, grind =]
theorem mem_essentialSumset_iff {A : Set ℕ} {h a n : ℕ} :
    n ∈ A.essentialSumset h a ↔ n ∈ h • A ∧ n ∉ h • (A \ {a}) :=
  Iff.rfl

/-- Removing an element `a ∉ A` leaves `A` unchanged, so `A.essentialSumset h a = ∅`. -/
theorem essentialSumset_eq_empty_of_notMem {A : Set ℕ} {h a : ℕ} (ha : a ∉ A) :
    A.essentialSumset h a = ∅ := by
  rw [essentialSumset, Set.sdiff_singleton_eq_self ha, Set.sdiff_self]

/-- If every `h`-tuple in `A` summing to `n` is a permutation of `v`, then `n` belongs to the
essential sumset `A.essentialSumset h (v i)` of every entry `v i`. -/
theorem mem_essentialSumset_of_perm_unique {A : Set ℕ} {h n : ℕ} (v : Fin h → ℕ)
    (hvA : ∀ j, v j ∈ A) (hvsum : ∑ j, v j = n)
    (huniq : ∀ x : Fin h → ℕ, (∀ p, x p ∈ A) → ∑ p, x p = n →
      ∃ σ : Equiv.Perm (Fin h), x = v ∘ σ)
    (i : Fin h) :
    n ∈ A.essentialSumset h (v i) := by
  rw [mem_essentialSumset_iff]
  refine ⟨(mem_nsmul_iff_exists_fin_sum A h n).mpr ⟨v, hvA, hvsum⟩, fun hmem ↦ ?_⟩
  obtain ⟨x, hx, hxsum⟩ := (mem_nsmul_iff_exists_fin_sum (A \ {v i}) h n).mp hmem
  obtain ⟨σ, hσ⟩ := huniq x (fun p ↦ (hx p).1) hxsum
  have hval : x (σ.symm i) = v i := by
    rw [hσ, Function.comp_apply, Equiv.apply_symm_apply]
  exact (hx (σ.symm i)).2 hval

/-! ### 5. Asymptotic Additive Bases of Order `h` -/

/-- A set `A : Set ℕ` is an *asymptotic additive basis of order `h`* if `ℕ \ (h • A)` is finite. -/
def IsAsymptoticAddBasisOfOrder (A : Set ℕ) (h : ℕ) : Prop :=
  (Set.univ \ (h • A)).Finite

/-- Definitional characterization of `Set.IsAsymptoticAddBasisOfOrder`. -/
theorem isAsymptoticAddBasisOfOrder_def (A : Set ℕ) (h : ℕ) :
    A.IsAsymptoticAddBasisOfOrder h ↔ (Set.univ \ (h • A)).Finite :=
  Iff.rfl

/-- `A` is an asymptotic additive basis of order `h` if and only if every sufficiently large
natural number belongs to `h • A`. -/
theorem isAsymptoticAddBasisOfOrder_iff_eventually {A : Set ℕ} {h : ℕ} :
    A.IsAsymptoticAddBasisOfOrder h ↔ ∀ᶠ n in Filter.atTop, n ∈ h • A := by
  rw [IsAsymptoticAddBasisOfOrder, ← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  have heq : {n : ℕ | n ∉ h • A} = Set.univ \ (h • A) := by
    ext n
    simp
  rw [heq]

/-- Enlarging `A ⊆ B` preserves being an asymptotic additive basis of order `h`. -/
theorem IsAsymptoticAddBasisOfOrder.mono {A B : Set ℕ} {h : ℕ}
    (hA : A.IsAsymptoticAddBasisOfOrder h) (hAB : A ⊆ B) :
    B.IsAsymptoticAddBasisOfOrder h :=
  hA.subset (Set.sdiff_subset_sdiff_right (Set.nsmul_subset_nsmul_left hAB))

/-- Every asymptotic additive basis of positive order `h ≥ 1` is infinite. -/
theorem IsAsymptoticAddBasisOfOrder.infinite {A : Set ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hA : A.IsAsymptoticAddBasisOfOrder h) : A.Infinite := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [IsAsymptoticAddBasisOfOrder, Set.nsmul_empty (Nat.one_le_iff_ne_zero.mp hh),
      Set.sdiff_empty] at hA
    exact (Set.infinite_univ hA).elim
  · by_contra hfin
    rw [Set.not_infinite] at hfin
    let M : ℕ := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)
    have hnsmul_sub : h • A ⊆ Set.Iic (h * M) := by
      intro n hn
      obtain ⟨x, hxA, rfl⟩ := (mem_nsmul_iff_exists_fin_sum A h n).mp hn
      rw [Set.mem_Iic]
      calc
        ∑ p : Fin h, x p ≤ ∑ _p : Fin h, M := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          exact Finset.le_max' hfin.toFinset (x p) ((hfin.mem_toFinset).mpr (hxA p))
        _ = h * M := by simp
    have hnsmul_fin : (h • A).Finite := (Set.finite_Iic (h * M)).subset hnsmul_sub
    have huniv_fin : (Set.univ : Set ℕ).Finite := by
      refine (hA.union hnsmul_fin).subset fun n _ ↦ ?_
      by_cases hn : n ∈ h • A
      · exact Or.inr hn
      · exact Or.inl ⟨Set.mem_univ n, hn⟩
    exact Set.infinite_univ huniv_fin

/-! ### 6. Minimal Asymptotic Additive Bases of Order `h` -/

/-- A set `A : Set ℕ` is a *minimal asymptotic additive basis of order `h`* if `A` is an
asymptotic additive basis of order `h` and no proper subset `B ⊂ A` is one. -/
def IsMinimalAsymptoticAddBasisOfOrder (A : Set ℕ) (h : ℕ) : Prop :=
  A.IsAsymptoticAddBasisOfOrder h ∧ ∀ B ⊂ A, ¬ B.IsAsymptoticAddBasisOfOrder h

/-- Definitional characterization of `Set.IsMinimalAsymptoticAddBasisOfOrder`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_def (A : Set ℕ) (h : ℕ) :
    A.IsMinimalAsymptoticAddBasisOfOrder h ↔
      A.IsAsymptoticAddBasisOfOrder h ∧ ∀ B ⊂ A, ¬ B.IsAsymptoticAddBasisOfOrder h :=
  Iff.rfl

/-- Every minimal asymptotic additive basis of order `h` is an asymptotic additive basis of
order `h`. -/
theorem IsMinimalAsymptoticAddBasisOfOrder.isAsymptoticAddBasisOfOrder {A : Set ℕ} {h : ℕ}
    (hA : A.IsMinimalAsymptoticAddBasisOfOrder h) : A.IsAsymptoticAddBasisOfOrder h :=
  hA.1

/-- An asymptotic additive basis `A` of order `h` is minimal if and only if for every `a ∈ A`, its
essential sumset `A.essentialSumset h a` is infinite. -/
theorem isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset {A : Set ℕ} {h : ℕ} :
    A.IsMinimalAsymptoticAddBasisOfOrder h ↔
      A.IsAsymptoticAddBasisOfOrder h ∧ ∀ a ∈ A, (A.essentialSumset h a).Infinite := by
  refine ⟨fun ⟨hA, hmin⟩ ↦ ⟨hA, fun a ha ↦ ?_⟩, fun ⟨hA, hinf⟩ ↦ ⟨hA, fun B hBA hB ↦ ?_⟩⟩
  · have hnot : ¬ (A \ {a}).IsAsymptoticAddBasisOfOrder h :=
      hmin (A \ {a}) ⟨Set.sdiff_subset, fun hsub ↦ (hsub ha).2 rfl⟩
    by_contra hfin
    rw [Set.not_infinite] at hfin
    apply hnot
    have hsub : Set.univ \ (h • (A \ {a})) ⊆ (Set.univ \ (h • A)) ∪ A.essentialSumset h a := by
      intro n hn
      by_cases hnA : n ∈ h • A
      · exact Or.inr ⟨hnA, hn.2⟩
      · exact Or.inl ⟨Set.mem_univ n, hnA⟩
    exact (hA.union hfin).subset hsub
  · obtain ⟨a, haA, haB⟩ := Set.exists_of_ssubset hBA
    have hBAa : B ⊆ A \ {a} := fun x hx ↦ ⟨hBA.subset hx, fun hxa ↦ haB (hxa ▸ hx)⟩
    have hAa : (A \ {a}).IsAsymptoticAddBasisOfOrder h := hB.mono hBAa
    have hfin : (A.essentialSumset h a).Finite :=
      hAa.subset fun n hn ↦ ⟨Set.mem_univ n, hn.2⟩
    exact hinf a haA hfin

/-! ### 7. Thin Asymptotic Additive Bases of Order `h` -/

/-- An asymptotic additive basis `A` of order `h` is *thin* if there exists `c > 0` such that
`A.posRealCount x < c * x ^ (1 / h)` for all sufficiently large real `x`. -/
def IsThinAsymptoticAddBasisOfOrder (A : Set ℕ) (h : ℕ) : Prop :=
  A.IsAsymptoticAddBasisOfOrder h ∧
    ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop, (A.posRealCount x : ℝ) < c * x ^ (1 / (h : ℝ))

/-- Definitional characterization of `Set.IsThinAsymptoticAddBasisOfOrder`. -/
theorem isThinAsymptoticAddBasisOfOrder_def (A : Set ℕ) (h : ℕ) :
    A.IsThinAsymptoticAddBasisOfOrder h ↔
      A.IsAsymptoticAddBasisOfOrder h ∧
        ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop, (A.posRealCount x : ℝ) < c * x ^ (1 / (h : ℝ)) :=
  Iff.rfl

/-- Every thin asymptotic additive basis of order `h` is an asymptotic additive basis of
order `h`. -/
theorem IsThinAsymptoticAddBasisOfOrder.isAsymptoticAddBasisOfOrder {A : Set ℕ} {h : ℕ}
    (hA : A.IsThinAsymptoticAddBasisOfOrder h) : A.IsAsymptoticAddBasisOfOrder h :=
  hA.1

/-- An eventual non-strict upper bound `A.posRealCount x ≤ c * x ^ (1 / h)` with `c > 0` suffices
for `A` to be a thin asymptotic additive basis of order `h`. -/
theorem IsThinAsymptoticAddBasisOfOrder.of_eventually_le {A : Set ℕ} {h : ℕ}
    (hA : A.IsAsymptoticAddBasisOfOrder h) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ x : ℝ in Filter.atTop, (A.posRealCount x : ℝ) ≤ c * x ^ (1 / (h : ℝ))) :
    A.IsThinAsymptoticAddBasisOfOrder h := by
  refine ⟨hA, c + 1, by linarith, ?_⟩
  filter_upwards [hle, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hrpow : 0 < x ^ (1 / (h : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hlt : c * x ^ (1 / (h : ℝ)) < (c + 1) * x ^ (1 / (h : ℝ)) :=
    mul_lt_mul_of_pos_right (by linarith) hrpow
  exact hx.trans_lt hlt

/-! ### 8. Strongly Minimal Asymptotic Additive Bases of Order `h` -/

/-- An asymptotic additive basis `A` of order `h` is *strongly minimal* if for every `a ∈ A` there
exists `c > 0` such that `c * (A.posRealCount x) ^ (h - 1) < (A.essentialSumset h a).posRealCount x`
for all sufficiently large real `x`. -/
def IsStronglyMinimalAsymptoticAddBasisOfOrder (A : Set ℕ) (h : ℕ) : Prop :=
  A.IsAsymptoticAddBasisOfOrder h ∧
    ∀ a ∈ A, ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c * (A.posRealCount x : ℝ) ^ (h - 1) < ((A.essentialSumset h a).posRealCount x : ℝ)

/-- Definitional characterization of `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder`. -/
theorem isStronglyMinimalAsymptoticAddBasisOfOrder_def (A : Set ℕ) (h : ℕ) :
    A.IsStronglyMinimalAsymptoticAddBasisOfOrder h ↔
      A.IsAsymptoticAddBasisOfOrder h ∧
        ∀ a ∈ A, ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
          c * (A.posRealCount x : ℝ) ^ (h - 1) < ((A.essentialSumset h a).posRealCount x : ℝ) :=
  Iff.rfl

/-- Every strongly minimal asymptotic additive basis of order `h` is an asymptotic additive basis
of order `h`. -/
theorem IsStronglyMinimalAsymptoticAddBasisOfOrder.isAsymptoticAddBasisOfOrder {A : Set ℕ} {h : ℕ}
    (hA : A.IsStronglyMinimalAsymptoticAddBasisOfOrder h) : A.IsAsymptoticAddBasisOfOrder h :=
  hA.1

/-- For `h ≥ 1`, eventual non-strict lower bounds
`c * (A.posRealCount x) ^ (h - 1) ≤ (A.essentialSumset h a).posRealCount x` with `c > 0` imply
strong minimality (by halving the positive constant once `A.posRealCount x ≥ 1`). -/
theorem IsStronglyMinimalAsymptoticAddBasisOfOrder.of_eventually_le {A : Set ℕ} {h : ℕ}
    (hh : 1 ≤ h) (hA : A.IsAsymptoticAddBasisOfOrder h)
    (hle : ∀ a ∈ A, ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c * (A.posRealCount x : ℝ) ^ (h - 1) ≤ ((A.essentialSumset h a).posRealCount x : ℝ)) :
    A.IsStronglyMinimalAsymptoticAddBasisOfOrder h := by
  have hAinf : A.Infinite := hA.infinite hh
  have htend := tendsto_posRealCount_atTop_of_infinite hAinf
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ A.posRealCount x :=
    htend.eventually (Filter.eventually_ge_atTop 1)
  refine ⟨hA, fun a ha ↦ ?_⟩
  obtain ⟨c, hc, hac⟩ := hle a ha
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [hac, hev1] with x hx hx1
  have hpow : 0 < (A.posRealCount x : ℝ) ^ (h - 1) := by
    refine pow_pos ?_ (h - 1)
    have : (1 : ℝ) ≤ (A.posRealCount x : ℝ) := by exact_mod_cast hx1
    linarith
  have hlt :
      c / 2 * (A.posRealCount x : ℝ) ^ (h - 1) < c * (A.posRealCount x : ℝ) ^ (h - 1) :=
    mul_lt_mul_of_pos_right (half_lt_self hc) hpow
  exact hlt.trans_le hx

/-- For `h ≥ 2`, every strongly minimal asymptotic additive basis of order `h` is minimal. -/
theorem IsStronglyMinimalAsymptoticAddBasisOfOrder.isMinimalAsymptoticAddBasisOfOrder
    {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (hA : A.IsStronglyMinimalAsymptoticAddBasisOfOrder h) :
    A.IsMinimalAsymptoticAddBasisOfOrder h := by
  rw [isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset]
  refine ⟨hA.1, fun a ha ↦ ?_⟩
  obtain ⟨c, hc, hev⟩ := hA.2 a ha
  have hAinf : A.Infinite := hA.1.infinite (by omega)
  have htend := tendsto_posRealCount_atTop_of_infinite hAinf
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let M : ℕ := (A.essentialSumset h a).ncard
  let K : ℕ := max (⌊(M : ℝ) / c⌋₊ + 1) 1
  have hevK : ∀ᶠ x : ℝ in Filter.atTop, K ≤ A.posRealCount x :=
    htend.eventually (Filter.eventually_ge_atTop K)
  obtain ⟨x, hxlt, hxK⟩ := (hev.and hevK).exists
  have hx1 : (1 : ℝ) ≤ (A.posRealCount x : ℝ) := by
    have : 1 ≤ A.posRealCount x := (le_max_right _ _).trans hxK
    exact_mod_cast this
  have hpow : (A.posRealCount x : ℝ) ≤ (A.posRealCount x : ℝ) ^ (h - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hx1 (show 1 ≤ h - 1 by omega)
  have hMK : (M : ℝ) < c * (A.posRealCount x : ℝ) := by
    have h1 : (M : ℝ) / c < (K : ℝ) := by
      have hfloor : (M : ℝ) / c < ((⌊(M : ℝ) / c⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one ((M : ℝ) / c)
      exact hfloor.trans_le (by exact_mod_cast le_max_left _ _)
    have h2 : (M : ℝ) < c * (K : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 hc
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    exact h2.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hxK) hc.le)
  have hEbound : (A.essentialSumset h a).posRealCount x ≤ M :=
    Set.ncard_le_ncard (fun n hn ↦ hn.1) hfin
  have hEboundR : ((A.essentialSumset h a).posRealCount x : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hEbound
  have hchain : (M : ℝ) < (M : ℝ) :=
    calc
      (M : ℝ) < c * (A.posRealCount x : ℝ) := hMK
      _ ≤ c * (A.posRealCount x : ℝ) ^ (h - 1) :=
        mul_le_mul_of_nonneg_left hpow hc.le
      _ < ((A.essentialSumset h a).posRealCount x : ℝ) := hxlt
      _ ≤ (M : ℝ) := hEboundR
  exact lt_irrefl (M : ℝ) hchain

/-! ### 9. Positive and Negative Witnesses -/

/-- For `h ≥ 1`, `Set.univ` is an asymptotic additive basis of order `h`. -/
theorem isAsymptoticAddBasisOfOrder_univ {h : ℕ} (hh : 1 ≤ h) :
    (Set.univ : Set ℕ).IsAsymptoticAddBasisOfOrder h := by
  rw [IsAsymptoticAddBasisOfOrder, Set.nsmul_univ (Nat.one_le_iff_ne_zero.mp hh), Set.sdiff_self]
  exact Set.finite_empty

/-- For `h ≥ 1` and every `k : ℕ`, the upper ray `Set.Ici k` is an asymptotic additive basis of
order `h`. -/
theorem isAsymptoticAddBasisOfOrder_Ici (k : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    (Set.Ici k).IsAsymptoticAddBasisOfOrder h := by
  rw [isAsymptoticAddBasisOfOrder_iff_eventually, Filter.eventually_atTop]
  refine ⟨h * k, fun n hn ↦ ?_⟩
  rw [mem_nsmul_iff_exists_fin_sum]
  let p0 : Fin h := ⟨0, hh⟩
  have hhk : h * k = (h - 1) * k + k := by
    calc
      h * k = ((h - 1) + 1) * k := by rw [Nat.sub_add_cancel hh]
      _ = (h - 1) * k + k := by ring
  refine ⟨fun p ↦ if p = p0 then n - (h - 1) * k else k, ?_, ?_⟩
  · intro p
    rw [Set.mem_Ici]
    dsimp only
    split_ifs
    · omega
    · exact le_rfl
  · classical
    dsimp only
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun p : Fin h ↦ if p = p0 then n - (h - 1) * k else k) (Finset.mem_univ p0)
    have hrest :
        ∑ x ∈ Finset.univ.erase p0, (if x = p0 then n - (h - 1) * k else k) = (h - 1) * k := by
      calc
        ∑ x ∈ Finset.univ.erase p0, (if x = p0 then n - (h - 1) * k else k) =
            ∑ _x ∈ Finset.univ.erase p0, k := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp only [Finset.ne_of_mem_erase hx, ↓reduceIte]
        _ = (Finset.univ.erase p0).card * k := by simp
        _ = (h - 1) * k := by simp [Finset.card_erase_of_mem]
    rw [← hsplit, hrest]
    simp only [↓reduceIte]
    omega

/-- For `h ≥ 1`, `Set.univ` is not a minimal asymptotic additive basis of order `h`, since the
proper subset `Set.Ici 1` is still an asymptotic additive basis of order `h`. -/
theorem not_isMinimalAsymptoticAddBasisOfOrder_univ {h : ℕ} (hh : 1 ≤ h) :
    ¬ (Set.univ : Set ℕ).IsMinimalAsymptoticAddBasisOfOrder h := by
  rintro ⟨_, hmin⟩
  have hssub : Set.Ici 1 ⊂ (Set.univ : Set ℕ) := by
    rw [Set.ssubset_univ_iff]
    intro heq
    have h0 : (0 : ℕ) ∈ Set.Ici 1 := heq ▸ Set.mem_univ 0
    simp at h0
  exact hmin (Set.Ici 1) hssub (isAsymptoticAddBasisOfOrder_Ici 1 hh)

/-- For `h ≥ 1`, the set of even natural numbers is not an asymptotic additive basis of order `h`,
since every `h`-fold sum of even numbers is even. -/
theorem not_isAsymptoticAddBasisOfOrder_even {h : ℕ} (hh : 1 ≤ h) :
    ¬ {n : ℕ | Even n}.IsAsymptoticAddBasisOfOrder h := by
  intro hbasis
  let f : ℕ → ℕ := fun m ↦ 2 * (h * m) + 1
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ hm
    dsimp only [f] at hm
    have hm' : h * m₁ = h * m₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < h) hm'
  have hsub : Set.range f ⊆ Set.univ \ (h • {n : ℕ | Even n}) := by
    rintro _ ⟨m, rfl⟩
    refine ⟨Set.mem_univ _, fun hmem ↦ ?_⟩
    obtain ⟨x, hx, hsum⟩ := (mem_nsmul_iff_exists_fin_sum {n : ℕ | Even n} h (f m)).mp hmem
    have heven : Even (∑ p : Fin h, x p) :=
      Finset.even_sum (s := Finset.univ) (f := x) fun p _ ↦ Set.mem_ofPred.mp (hx p)
    rw [hsum] at heven
    obtain ⟨k, hk⟩ := heven
    have hk' : 2 * (h * m) + 1 = k + k := hk
    omega
  exact Set.infinite_range_of_injective hf_inj (hbasis.subset hsub)

end Set
