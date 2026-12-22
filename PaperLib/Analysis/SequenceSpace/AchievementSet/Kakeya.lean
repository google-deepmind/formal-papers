module

public import PaperLib.Analysis.SequenceSpace.AchievementSet.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Gap Geometry and the Kakeya–Hornich–Menon Theorems on Achievement Sets

This module establishes the gap geometry of achievement sets of non-increasing summable sequences
and proves **Theorem A** (Kakeya 1914, Hornich 1941, Menon 1948), characterizing single closed
intervals, finite unions of bounded closed intervals, and Cantor achievement sets:

1. **Finite unions of closed intervals and Kakeya's condition**: predicates
   `PaperLib.Real.IsFiniteUnionClosedIntervals` (with stability under finite unions and
   translations, plus finiteness of connected components
   `PaperLib.Real.IsFiniteUnionClosedIntervals.finite_connectedComponents`) and
   `PaperLib.Real.SatisfiesKakeyaCondition`.
2. **Open-gap lemma and greedy single-interval theorem**: when `seriesTail u n < u n`, the open
   interval `Set.Ioo (seriesTail u n) (u n)` is disjoint from `achievementSet u`
   (`PaperLib.Real.disjoint_achievementSet_Ioo`), whereas `achievementSet u =
   Set.Icc 0 (∑' n, u n) ↔ ∀ n, u n ≤ seriesTail u n`
   (`PaperLib.Real.achievementSet_eq_Icc_iff`).
3. **Kakeya–Hornich–Menon characterizations**:
   - `PaperLib.Real.isFiniteUnionClosedIntervals_achievementSet_iff`:
     `IsFiniteUnionClosedIntervals (achievementSet u) ↔ ∀ᶠ n in atTop, u n ≤ seriesTail u n`.
   - `PaperLib.Real.nonempty_homeomorph_cantorSet_of_eventually_seriesTail_lt`: if
     `∀ᶠ n in atTop, seriesTail u n < u n`, then `interior (achievementSet u) = ∅` and
     `Nonempty (↥(achievementSet u) ≃ₜ cantorSet)`.
4. **Concrete benchmarks**: `achievementSet (fun n ↦ (1 / 2) ^ (n + 1)) = Set.Icc 0 1` and
   `achievementSet (fun n ↦ 2 * (1 / 3) ^ (n + 1)) = cantorSet`.

## Main declarations

- `PaperLib.Real.IsFiniteUnionClosedIntervals`
- `PaperLib.Real.IsFiniteUnionClosedIntervals.finite_connectedComponents`
- `PaperLib.Real.SatisfiesKakeyaCondition`
- `PaperLib.Real.not_satisfiesKakeyaCondition_iff`
- `PaperLib.Real.disjoint_achievementSet_Ioo`
- `PaperLib.Real.nonempty_Ioo_and_disjoint_achievementSet_of_seriesTail_lt`
- `PaperLib.Real.achievementSet_eq_Icc_of_forall_le_seriesTail`
- `PaperLib.Real.achievementSet_eq_Icc_iff`
- `PaperLib.Real.exists_achievementSet_eq_Icc_iff`
- `PaperLib.Real.isFiniteUnionClosedIntervals_achievementSet_iff`
- `PaperLib.Real.interior_biUnion_finset_eq_empty_of_isClosed`
- `PaperLib.Real.totallyDisconnectedSpace_of_interior_eq_empty`
- `PaperLib.Real.nonempty_homeomorph_cantorSet_of_interior_achievementSet_eq_empty`
- `PaperLib.Real.interior_achievementSet_eq_empty_of_eventually_seriesTail_lt`
- `PaperLib.Real.nonempty_homeomorph_cantorSet_of_eventually_seriesTail_lt`
- `PaperLib.Real.isFiniteUnionClosedIntervals_or_homeomorph_cantorSet_of_satisfiesKakeyaCondition`
- `PaperLib.Real.achievementSet_half_pow`
- `PaperLib.Real.achievementSet_two_mul_third_pow`

## References

* Dmytro Karvatskyi, *Topological, metric and fractal properties of one family of self-similar
  sets*, arXiv:2603.07575 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

namespace PaperLib.Real

/-! ### Finite unions of closed intervals and Kakeya's condition -/

/-- A subset `S : Set ℝ` is a finite union of bounded closed intervals if there exists a finite
set `F : Finset (ℝ × ℝ)` of endpoint pairs `p.1 ≤ p.2` whose closed intervals `Set.Icc p.1 p.2`
have union `S`. -/
def IsFiniteUnionClosedIntervals (S : Set ℝ) : Prop :=
  ∃ F : Finset (ℝ × ℝ), (∀ p ∈ F, p.1 ≤ p.2) ∧ S = ⋃ p ∈ F, Set.Icc p.1 p.2

theorem isFiniteUnionClosedIntervals_def (S : Set ℝ) :
    IsFiniteUnionClosedIntervals S =
      ∃ F : Finset (ℝ × ℝ), (∀ p ∈ F, p.1 ≤ p.2) ∧ S = ⋃ p ∈ F, Set.Icc p.1 p.2 := by
  rfl

@[grind =]
theorem isFiniteUnionClosedIntervals_iff {S : Set ℝ} :
    IsFiniteUnionClosedIntervals S ↔
      ∃ F : Finset (ℝ × ℝ), (∀ p ∈ F, p.1 ≤ p.2) ∧ S = ⋃ p ∈ F, Set.Icc p.1 p.2 := by
  rfl

/-- The empty set is a finite union of bounded closed intervals. -/
theorem isFiniteUnionClosedIntervals_empty : IsFiniteUnionClosedIntervals ∅ := by
  exact ⟨∅, by simp, by simp⟩

/-- Every nonempty bounded closed interval `Set.Icc a b` (`a ≤ b`) is a finite union of bounded
closed intervals. -/
theorem isFiniteUnionClosedIntervals_Icc {a b : ℝ} (hab : a ≤ b) :
    IsFiniteUnionClosedIntervals (Set.Icc a b) := by
  exact ⟨{(a, b)}, by simp [hab], by simp⟩

/-- Binary unions preserve `IsFiniteUnionClosedIntervals`. -/
theorem IsFiniteUnionClosedIntervals.union {S T : Set ℝ}
    (hS : IsFiniteUnionClosedIntervals S) (hT : IsFiniteUnionClosedIntervals T) :
    IsFiniteUnionClosedIntervals (S ∪ T) := by
  classical
  obtain ⟨F₁, hF₁, rfl⟩ := hS
  obtain ⟨F₂, hF₂, rfl⟩ := hT
  refine ⟨F₁ ∪ F₂, fun p hp ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact hF₁ p hp1
    · exact hF₂ p hp2
  · rw [Finset.set_biUnion_union]

/-- Translating a finite union of bounded closed intervals on the left preserves
`IsFiniteUnionClosedIntervals`. -/
theorem IsFiniteUnionClosedIntervals.image_add_left {S : Set ℝ}
    (hS : IsFiniteUnionClosedIntervals S) (c : ℝ) :
    IsFiniteUnionClosedIntervals ((fun y ↦ c + y) '' S) := by
  classical
  obtain ⟨F, hF, rfl⟩ := hS
  refine ⟨F.image (fun p ↦ (c + p.1, c + p.2)), ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    linarith [hF p hp]
  · ext x
    simp only [mem_image, mem_iUnion, Finset.mem_image, mem_Icc]
    constructor
    · rintro ⟨y, ⟨p, hp, hpy⟩, rfl⟩
      exact ⟨(c + p.1, c + p.2), ⟨p, hp, rfl⟩, by linarith [hpy.1], by linarith [hpy.2]⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hx1, hx2⟩
      exact ⟨x - c, ⟨p, hp, by linarith, by linarith⟩, by ring⟩

/-- Finite indexed unions over a `Finset` preserve `IsFiniteUnionClosedIntervals`. -/
theorem IsFiniteUnionClosedIntervals.biUnion_finset {ι : Type*} (s : Finset ι) {f : ι → Set ℝ}
    (hf : ∀ i ∈ s, IsFiniteUnionClosedIntervals (f i)) :
    IsFiniteUnionClosedIntervals (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFiniteUnionClosedIntervals_empty
  | insert a s _ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite indexed unions over a finite type preserve `IsFiniteUnionClosedIntervals`. -/
theorem IsFiniteUnionClosedIntervals.iUnion_fintype {ι : Type*} [Finite ι] {f : ι → Set ℝ}
    (hf : ∀ i, IsFiniteUnionClosedIntervals (f i)) :
    IsFiniteUnionClosedIntervals (⋃ i, f i) := by
  cases nonempty_fintype ι
  simpa using IsFiniteUnionClosedIntervals.biUnion_finset Finset.univ fun i _ ↦ hf i

/-- Every finite union of bounded closed intervals has only finitely many connected components in
the subspace topology. -/
theorem IsFiniteUnionClosedIntervals.finite_connectedComponents {S : Set ℝ}
    (hS : IsFiniteUnionClosedIntervals S) :
    Finite (ConnectedComponents ↥S) := by
  obtain ⟨F, hF, hSU⟩ := hS
  have hmem_left (p : ↥F) : p.val.1 ∈ S := by
    rw [hSU]
    exact mem_biUnion p.property ⟨le_rfl, hF p.val p.property⟩
  let φ : ↥F → ConnectedComponents ↥S := fun p ↦ ConnectedComponents.mk ⟨p.val.1, hmem_left p⟩
  have hsurj : Surjective φ := by
    intro c
    obtain ⟨⟨x, hxS⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    have hxU : x ∈ ⋃ p ∈ F, Set.Icc p.1 p.2 := hSU ▸ hxS
    obtain ⟨p, hpF, hxp⟩ := mem_iUnion₂.mp hxU
    refine ⟨⟨p, hpF⟩, ?_⟩
    symm
    change ((⟨x, hxS⟩ : ↥S) : ConnectedComponents ↥S) =
      ((⟨p.1, hmem_left ⟨p, hpF⟩⟩ : ↥S) : ConnectedComponents ↥S)
    rw [ConnectedComponents.coe_eq_coe']
    have hsub : Set.Icc p.1 p.2 ⊆ S := by
      intro z hz
      rw [hSU]
      exact mem_biUnion hpF hz
    let g : ↥(Set.Icc p.1 p.2) → ↥S := fun z ↦ ⟨z.val, hsub z.property⟩
    have hg_cont : Continuous g := continuous_subtypeVal.subtype_mk _
    have : PreconnectedSpace ↥(Set.Icc p.1 p.2) := Subtype.preconnectedSpace isPreconnected_Icc
    have hpre : IsPreconnected (Set.range g) := isPreconnected_range hg_cont
    exact hpre.subset_connectedComponent ⟨⟨p.1, le_rfl, hF p hpF⟩, rfl⟩ ⟨⟨x, hxp⟩, rfl⟩
  exact Finite.of_surjective φ hsurj

/-- A real sequence `u : ℕ → ℝ` *satisfies Kakeya's condition* if either `u n ≤ seriesTail u n`
eventually or `seriesTail u n < u n` eventually. -/
def SatisfiesKakeyaCondition (u : ℕ → ℝ) : Prop :=
  (∀ᶠ n in Filter.atTop, u n ≤ seriesTail u n) ∨ (∀ᶠ n in Filter.atTop, seriesTail u n < u n)

theorem satisfiesKakeyaCondition_def (u : ℕ → ℝ) :
    SatisfiesKakeyaCondition u =
      ((∀ᶠ n in Filter.atTop, u n ≤ seriesTail u n) ∨
        (∀ᶠ n in Filter.atTop, seriesTail u n < u n)) := by
  rfl

@[grind =]
theorem satisfiesKakeyaCondition_iff {u : ℕ → ℝ} :
    SatisfiesKakeyaCondition u ↔
      (∀ᶠ n in Filter.atTop, u n ≤ seriesTail u n) ∨
        (∀ᶠ n in Filter.atTop, seriesTail u n < u n) := by
  rfl

/-- Negation of `SatisfiesKakeyaCondition`: both `seriesTail u n < u n` and
`u n ≤ seriesTail u n` hold frequently along `atTop`. -/
theorem not_satisfiesKakeyaCondition_iff {u : ℕ → ℝ} :
    ¬ SatisfiesKakeyaCondition u ↔
      (∃ᶠ n in Filter.atTop, seriesTail u n < u n) ∧
        (∃ᶠ n in Filter.atTop, u n ≤ seriesTail u n) := by
  rw [satisfiesKakeyaCondition_iff, not_or, Filter.not_eventually, Filter.not_eventually]
  simp only [not_le, not_lt]

/-! ### Open-gap lemma and single closed interval characterization -/

/-- **Gap Lemma**: for a non-increasing summable sequence `u` of non-negative real numbers and
every `n : ℕ`, the open interval `Set.Ioo (seriesTail u n) (u n)` is disjoint from
`achievementSet u`. -/
theorem disjoint_achievementSet_Ioo {u : ℕ → ℝ}
    (hu_nonneg : ∀ n, 0 ≤ u n) (hu_anti : Antitone u) (hu_sum : Summable u) (n : ℕ) :
    Disjoint (achievementSet u) (Set.Ioo (seriesTail u n) (u n)) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨hgt, hlt⟩
  obtain ⟨ε, rfl⟩ := mem_achievementSet_iff.mp hx
  rw [achievementMap_eq_sum_add_shift hu_sum (n + 1) ε] at hgt hlt
  by_cases hex : ∃ i : Fin (n + 1), ε i = true
  · obtain ⟨i, hi⟩ := hex
    have hsum_ge : u i ≤ ∑ j : Fin (n + 1), if ε j then u j else 0 := by
      have hterm : u i = (if ε i then u i else 0) := by simp [hi]
      rw [hterm]
      exact Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ if ε j then u j else 0)
        (fun j _ ↦ by split_ifs <;> [exact hu_nonneg j; exact le_rfl]) (Finset.mem_univ i)
    have htail_nn : 0 ≤ achievementMap (fun k ↦ u (n + 1 + k)) (fun k ↦ ε (n + 1 + k)) :=
      achievementMap_nonneg (fun k ↦ hu_nonneg (n + 1 + k)) _
    have hun_le : u n ≤ u i := hu_anti (Nat.lt_succ_iff.mp i.isLt)
    linarith
  · push Not at hex
    have hsum_zero : (∑ j : Fin (n + 1), if ε j then u j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : ε j = false := Bool.eq_false_iff.mpr (hex j)
      simp [hj]
    have hshift_sum : Summable (fun k ↦ u (n + 1 + k)) := by
      have h := (_root_.summable_nat_add_iff (n + 1)).mpr hu_sum
      simpa only [Nat.add_comm] using h
    have htail_le :
        achievementMap (fun k ↦ u (n + 1 + k)) (fun k ↦ ε (n + 1 + k)) ≤ seriesTail u n := by
      rw [seriesTail_def]
      exact achievementMap_le_tsum (fun k ↦ hu_nonneg (n + 1 + k)) hshift_sum _
    linarith

/-- Whenever `seriesTail u n < u n`, `Set.Ioo (seriesTail u n) (u n)` is a nonempty open gap
disjoint from `achievementSet u`. -/
theorem nonempty_Ioo_and_disjoint_achievementSet_of_seriesTail_lt {u : ℕ → ℝ}
    (hu_nonneg : ∀ n, 0 ≤ u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    {n : ℕ} (hn : seriesTail u n < u n) :
    (Set.Ioo (seriesTail u n) (u n)).Nonempty ∧
      Disjoint (achievementSet u) (Set.Ioo (seriesTail u n) (u n)) :=
  ⟨nonempty_Ioo.mpr hn, disjoint_achievementSet_Ioo hu_nonneg hu_anti hu_sum n⟩

/-- Greedy binary-subsum theorem: if `u` is a summable non-negative sequence satisfying
`u n ≤ seriesTail u n` for every `n`, then `achievementSet u = Set.Icc 0 (∑' n, u n)`. -/
theorem achievementSet_eq_Icc_of_forall_le_seriesTail {u : ℕ → ℝ}
    (hu_nonneg : ∀ n, 0 ≤ u n) (hu_sum : Summable u) (h : ∀ n, u n ≤ seriesTail u n) :
    achievementSet u = Set.Icc 0 (∑' n, u n) := by
  classical
  refine Subset.antisymm (achievementSet_subset_Icc hu_nonneg hu_sum) ?_
  rintro x ⟨hx0, hx1⟩
  let r : ℕ → ℝ := Nat.rec (motive := fun _ ↦ ℝ) x fun k rk ↦
    if u k ≤ rk then rk - u k else rk
  let ε : ℕ → Bool := fun k ↦ decide (u k ≤ r k)
  have hr_succ (k : ℕ) : r (k + 1) = if u k ≤ r k then r k - u k else r k := rfl
  have hr_bounds : ∀ k : ℕ, 0 ≤ r (k + 1) ∧ r (k + 1) ≤ seriesTail u k := by
    intro k
    induction k with
    | zero =>
      rw [hr_succ 0]
      have h0 : u 0 + seriesTail u 0 = ∑' n, u n := add_seriesTail_zero hu_sum
      have hu0 : u 0 ≤ seriesTail u 0 := h 0
      change 0 ≤ (if u 0 ≤ x then x - u 0 else x) ∧
        (if u 0 ≤ x then x - u 0 else x) ≤ seriesTail u 0
      split_ifs with hle <;> constructor <;> linarith
    | succ k ih =>
      rw [hr_succ (k + 1)]
      have hrec : seriesTail u k = u (k + 1) + seriesTail u (k + 1) :=
        seriesTail_eq_add hu_sum k
      have huk : u (k + 1) ≤ seriesTail u (k + 1) := h (k + 1)
      split_ifs with hle <;> constructor <;> linarith [ih.1, ih.2]
  have htele (N : ℕ) : (∑ i ∈ Finset.range N, if ε i then u i else 0) + r N = x := by
    induction N with
    | zero => simp [r]
    | succ N ih =>
      have hεN : (if ε N then u N else 0) = if u N ≤ r N then u N else 0 := by simp [ε]
      rw [Finset.sum_range_succ, hr_succ N, hεN]
      split_ifs <;> linarith
  have hr_tendsto_succ : Tendsto (fun k ↦ r (k + 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_seriesTail_atTop_nhds_zero hu_sum) (fun k ↦ (hr_bounds k).1)
      (fun k ↦ (hr_bounds k).2)
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hr_tendsto_succ
  have hsum_norm : Summable (fun i ↦ ‖if ε i then u i else 0‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ by split_ifs <;> simp) hu_sum.norm
  have hhas : HasSum (fun i ↦ if ε i then u i else 0) x := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
    have hsub : Tendsto (fun N ↦ x - r N) atTop (𝓝 (x - 0)) :=
      tendsto_const_nhds.sub hr_tendsto
    rw [sub_zero] at hsub
    refine hsub.congr fun N ↦ ?_
    linarith [htele N]
  rw [mem_achievementSet_iff]
  exact ⟨ε, by rw [achievementMap_def]; exact hhas.tsum_eq⟩

/-- **Single Closed Interval Characterization**: for a positive non-increasing summable sequence
`u`, `achievementSet u = Set.Icc 0 (∑' n, u n)` if and only if `u n ≤ seriesTail u n` for all
`n : ℕ`. -/
theorem achievementSet_eq_Icc_iff {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u)
    (hu_sum : Summable u) :
    achievementSet u = Set.Icc 0 (∑' n, u n) ↔ ∀ n, u n ≤ seriesTail u n where
  mp hIcc n := by
    by_contra hlt
    replace hlt : seriesTail u n < u n := not_le.mp hlt
    have hdisj := disjoint_achievementSet_Ioo (fun k ↦ (hu_pos k).le) hu_anti hu_sum n
    have hm_oo : (seriesTail u n + u n) / 2 ∈ Set.Ioo (seriesTail u n) (u n) :=
      ⟨by linarith, by linarith⟩
    have ht_pos : 0 < seriesTail u n := seriesTail_pos hu_pos hu_sum n
    have hun_le : u n ≤ ∑' k, u k :=
      (achievementSet_subset_Icc (fun k ↦ (hu_pos k).le) hu_sum
        (term_mem_achievementSet u n)).2
    have hm_ach : (seriesTail u n + u n) / 2 ∈ achievementSet u := by
      rw [hIcc]
      exact ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp hdisj hm_ach hm_oo
  mpr h := achievementSet_eq_Icc_of_forall_le_seriesTail (fun k ↦ (hu_pos k).le) hu_sum h

/-- Variant of `achievementSet_eq_Icc_iff`: `achievementSet u` equals *some* nonempty closed
bounded interval `Set.Icc a b` (`a ≤ b`) if and only if `u n ≤ seriesTail u n` for all `n : ℕ`. -/
theorem exists_achievementSet_eq_Icc_iff {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_anti : Antitone u) (hu_sum : Summable u) :
    (∃ a b : ℝ, a ≤ b ∧ achievementSet u = Set.Icc a b) ↔ ∀ n, u n ≤ seriesTail u n where
  mp := by
    rintro ⟨a, b, hab, heq⟩
    have ha : a = 0 := by
      have hinf := csInf_achievementSet (fun k ↦ (hu_pos k).le)
      rw [heq, csInf_Icc hab] at hinf
      exact hinf
    have hb : b = ∑' n, u n := by
      have hsup := csSup_achievementSet (fun k ↦ (hu_pos k).le) hu_sum
      rw [heq, csSup_Icc hab] at hsup
      exact hsup
    rw [ha, hb] at heq
    exact (achievementSet_eq_Icc_iff hu_pos hu_anti hu_sum).mp heq
  mpr h :=
    ⟨0, ∑' n, u n, tsum_nonneg fun k ↦ (hu_pos k).le,
      (achievementSet_eq_Icc_iff hu_pos hu_anti hu_sum).mpr h⟩

/-! ### Theorem A (1): Finite union of closed intervals characterization -/

/-- **Kakeya–Hornich–Menon Finite-Interval Theorem**: for a positive non-increasing summable
sequence `u`, `achievementSet u` is a finite union of bounded closed intervals if and only if
`u n ≤ seriesTail u n` holds eventually along `atTop`. -/
theorem isFiniteUnionClosedIntervals_achievementSet_iff {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u) :
    IsFiniteUnionClosedIntervals (achievementSet u) ↔
      ∀ᶠ n in Filter.atTop, u n ≤ seriesTail u n where
  mp := by
    rintro ⟨F, _hF, hSU⟩
    by_contra hnot
    have hfreq : ∃ᶠ n in Filter.atTop, seriesTail u n < u n := by
      rw [Filter.not_eventually] at hnot
      exact hnot.mono fun _ hn ↦ not_le.mp hn
    have hex : ∀ b : ℕ, ∃ n ≥ b, seriesTail u n < u n := hfreq.forall_exists_of_atTop
    let idx : ℕ → ℕ := Nat.rec (hex 0).choose fun _ m ↦ (hex (m + 1)).choose
    have hidx_lt (k : ℕ) : idx k < idx (k + 1) := (hex (idx k + 1)).choose_spec.1
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ hidx_lt
    have hidx_gap (k : ℕ) : seriesTail u (idx k) < u (idx k) := by
      cases k with
      | zero => exact (hex 0).choose_spec.2
      | succ k => exact (hex (idx k + 1)).choose_spec.2
    let M : ℕ := F.card
    have hmem_F (k : Fin (M + 1)) : ∃ p ∈ F, u (idx k) ∈ Set.Icc p.1 p.2 := by
      have hm : u (idx k) ∈ ⋃ p ∈ F, Set.Icc p.1 p.2 :=
        hSU ▸ term_mem_achievementSet u (idx k)
      simpa only [mem_iUnion, exists_prop] using hm
    let pickP : Fin (M + 1) → ↥F := fun k ↦
      ⟨(hmem_F k).choose, (hmem_F k).choose_spec.1⟩
    have hpick_mem (k : Fin (M + 1)) : u (idx k) ∈ Set.Icc (pickP k).val.1 (pickP k).val.2 :=
      (hmem_F k).choose_spec.2
    have hsep {k₁ k₂ : Fin (M + 1)} (hlt : k₁ < k₂) : pickP k₁ ≠ pickP k₂ := by
      intro heq
      have hn_lt : idx k₁ < idx k₂ := hidx_mono hlt
      have hu_le : u (idx k₂) ≤ u (idx k₁ + 1) := hu_anti (Nat.succ_le_of_lt hn_lt)
      have htail_gt : u (idx k₁ + 1) < seriesTail u (idx k₁) := by
        rw [seriesTail_eq_add hu_sum (idx k₁)]
        linarith [seriesTail_pos hu_pos hu_sum (idx k₁ + 1)]
      have hgap := hidx_gap k₁
      have hg_oo :
          (seriesTail u (idx k₁) + u (idx k₁)) / 2 ∈
            Set.Ioo (seriesTail u (idx k₁)) (u (idx k₁)) :=
        ⟨by linarith, by linarith⟩
      have hm1 := hpick_mem k₁
      have hm2 := hpick_mem k₂
      rw [← heq] at hm2
      have hg_p :
          (seriesTail u (idx k₁) + u (idx k₁)) / 2 ∈
            Set.Icc (pickP k₁).val.1 (pickP k₁).val.2 :=
        ⟨by linarith [hm2.1], by linarith [hm1.2]⟩
      have hg_ach : (seriesTail u (idx k₁) + u (idx k₁)) / 2 ∈ achievementSet u := by
        rw [hSU]
        exact mem_biUnion (pickP k₁).property hg_p
      exact Set.disjoint_left.mp
        (disjoint_achievementSet_Ioo (fun m ↦ (hu_pos m).le) hu_anti hu_sum (idx k₁))
        hg_ach hg_oo
    have hinj : Injective pickP := by
      intro k₁ k₂ hk
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact absurd hk (hsep hlt)
      · rfl
      · exact absurd hk.symm (hsep hgt)
    have hcard := Fintype.card_le_of_injective pickP hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  mpr hev := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let v : ℕ → ℝ := fun k ↦ u (N + k)
    have hv_nonneg : ∀ k, 0 ≤ v k := fun k ↦ (hu_pos (N + k)).le
    have hv_sum : Summable v := by
      have h := (_root_.summable_nat_add_iff N).mpr hu_sum
      simpa only [Nat.add_comm] using h
    have hv_le : ∀ k, v k ≤ seriesTail v k := by
      intro k
      rw [seriesTail_add]
      exact hN (N + k) (Nat.le_add_right N k)
    have hv_Icc : achievementSet v = Set.Icc 0 (∑' k, v k) :=
      achievementSet_eq_Icc_of_forall_le_seriesTail hv_nonneg hv_sum hv_le
    have hv_fin : IsFiniteUnionClosedIntervals (achievementSet v) := by
      rw [hv_Icc]
      exact isFiniteUnionClosedIntervals_Icc (tsum_nonneg hv_nonneg)
    rw [achievementSet_eq_biUnion_shift hu_sum N]
    exact IsFiniteUnionClosedIntervals.iUnion_fintype fun w ↦
      hv_fin.image_add_left (∑ i : Fin N, if w i then u i else 0)

/-! ### Theorem A (2): Empty interior and Cantor achievement sets -/

/-- In any topological space, if `B` is closed and `interior A = ∅` and `interior B = ∅`, then
`interior (A ∪ B) = ∅`. -/
theorem interior_union_eq_empty_of_isClosed {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hB : IsClosed B) (hAi : interior A = ∅) (hBi : interior B = ∅) :
    interior (A ∪ B) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hnot_sub : ¬ interior (A ∪ B) ⊆ B := by
    intro hsub
    have hxB : x ∈ interior B := interior_maximal hsub isOpen_interior hx
    rw [hBi] at hxB
    exact hxB
  obtain ⟨y, hyU, hyB⟩ := Set.not_subset.mp hnot_sub
  let V : Set X := interior (A ∪ B) ∩ Bᶜ
  have hVo : IsOpen V := isOpen_interior.inter hB.isOpen_compl
  have hVA : V ⊆ A := fun z ⟨hzU, hzB⟩ ↦ (interior_subset hzU).resolve_right hzB
  have hyA : y ∈ interior A := interior_maximal hVA hVo ⟨hyU, hyB⟩
  rw [hAi] at hyA
  exact hyA

/-- In any topological space, a finite union over a `Finset` of closed sets with empty interior
has empty interior. -/
theorem interior_biUnion_finset_eq_empty_of_isClosed {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → Set X}
    (hcl : ∀ i ∈ s, IsClosed (f i)) (hemp : ∀ i ∈ s, interior (f i) = ∅) :
    interior (⋃ i ∈ s, f i) = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ha ih =>
    rw [Finset.set_biUnion_insert]
    exact interior_union_eq_empty_of_isClosed
      (isClosed_biUnion_finset fun i hi ↦ hcl i (Finset.mem_insert_of_mem hi))
      (hemp a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hcl i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hemp i (Finset.mem_insert_of_mem hi)))

/-- Every subset `S ⊆ ℝ` with empty interior in `ℝ` is totally disconnected in the subspace
topology. -/
theorem totallyDisconnectedSpace_of_interior_eq_empty {S : Set ℝ} (hS : interior S = ∅) :
    TotallyDisconnectedSpace ↥S where
  isTotallyDisconnected_univ := by
    intro T _ hT x hx y hy
    by_contra hxy
    have hval_ne : (x : ℝ) ≠ (y : ℝ) := fun h ↦ hxy (Subtype.ext h)
    have himg_pre : IsPreconnected ((Subtype.val : ↥S → ℝ) '' T) :=
      hT.image Subtype.val continuous_subtypeVal.continuousOn
    have hord : Set.OrdConnected ((Subtype.val : ↥S → ℝ) '' T) :=
      isPreconnected_iff_ordConnected.mp himg_pre
    have hsub : (Subtype.val : ↥S → ℝ) '' T ⊆ S := by
      rintro _ ⟨z, _, rfl⟩
      exact z.property
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hoo : Set.Ioo (x : ℝ) (y : ℝ) ⊆ S :=
        Set.Ioo_subset_Icc_self.trans
          ((hord.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).trans hsub)
      have hmid : ((x : ℝ) + (y : ℝ)) / 2 ∈ interior S :=
        interior_maximal hoo isOpen_Ioo ⟨by linarith, by linarith⟩
      rw [hS] at hmid
      exact hmid
    · have hoo : Set.Ioo (y : ℝ) (x : ℝ) ⊆ S :=
        Set.Ioo_subset_Icc_self.trans
          ((hord.out (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)).trans hsub)
      have hmid : ((y : ℝ) + (x : ℝ)) / 2 ∈ interior S :=
        interior_maximal hoo isOpen_Ioo ⟨by linarith, by linarith⟩
      rw [hS] at hmid
      exact hmid

/-- Any positive summable real sequence `u` whose achievement set has empty interior has
achievement set homeomorphic to `cantorSet`. -/
theorem nonempty_homeomorph_cantorSet_of_interior_achievementSet_eq_empty {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_sum : Summable u) (hint : interior (achievementSet u) = ∅) :
    Nonempty (↥(achievementSet u) ≃ₜ cantorSet) := by
  have : CompactSpace ↥(achievementSet u) :=
    isCompact_iff_compactSpace.mp (isCompact_achievementSet hu_sum)
  have : TotallyDisconnectedSpace ↥(achievementSet u) :=
    totallyDisconnectedSpace_of_interior_eq_empty hint
  have : Nonempty ↥(achievementSet u) := (nonempty_achievementSet u).to_subtype
  exact TopologicalSpace.nonempty_homeomorph_cantorSet_of_metrizable_no_isolated
    ↥(achievementSet u) (not_isOpen_singleton_achievementSet hu_pos hu_sum)

private lemma disjoint_shifted_gap_of_forall_seriesTail_lt :
    ∀ (m : ℕ) {v : ℕ → ℝ}, (∀ k, 0 < v k) → Antitone v → Summable v →
      (∀ k, seriesTail v k < v k) → ∀ δ : ℕ → Bool,
        Disjoint (achievementSet v)
          (Set.Ioo ((∑ i : Fin m, if δ i then v i else 0) + seriesTail v m)
            ((∑ i : Fin m, if δ i then v i else 0) + v m))
  | 0, v, hv_pos, hv_anti, hv_sum, _, _ => by
      simpa using disjoint_achievementSet_Ioo (fun k ↦ (hv_pos k).le) hv_anti hv_sum 0
  | m + 1, v, hv_pos, hv_anti, hv_sum, hv_lt, δ => by
      let v' : ℕ → ℝ := fun k ↦ v (k + 1)
      have hv'_pos : ∀ k, 0 < v' k := fun k ↦ hv_pos (k + 1)
      have hv'_anti : Antitone v' := fun a b hab ↦ hv_anti (Nat.add_le_add_right hab 1)
      have hv'_sum : Summable v' := (_root_.summable_nat_add_iff 1).mpr hv_sum
      have htail_v' (k : ℕ) : seriesTail v' k = seriesTail v (k + 1) := by
        have hEq : v' = fun j ↦ v (1 + j) := by ext j; simp [v', Nat.add_comm]
        rw [hEq, seriesTail_add, Nat.add_comm 1 k]
      have hv'_lt : ∀ k, seriesTail v' k < v' k := by
        intro k
        rw [htail_v' k]
        exact hv_lt (k + 1)
      have hih := disjoint_shifted_gap_of_forall_seriesTail_lt m hv'_pos hv'_anti hv'_sum hv'_lt
        (fun k ↦ δ (k + 1))
      rw [Fin.sum_univ_succ, achievementSet_eq_union_shift_one hv_sum, Set.disjoint_union_left]
      have hv0_gap : seriesTail v 0 < v 0 := hv_lt 0
      have hv'_sub : achievementSet v' ⊆ Set.Icc 0 (seriesTail v 0) := by
        have htsum : ∑' k, v' k = seriesTail v 0 := by
          rw [seriesTail_def]
          congr 1 with k
          exact congrArg v (by omega)
        simpa [htsum] using achievementSet_subset_Icc (fun k ↦ (hv'_pos k).le) hv'_sum
      by_cases hδ0 : δ 0 = true
      · constructor
        · rw [Set.disjoint_left]
          intro x hx ⟨hgt, _⟩
          have hx_le : x ≤ seriesTail v 0 := (hv'_sub hx).2
          have hrest_nn : 0 ≤ (∑ i : Fin m, if δ (i + 1) then v (i + 1) else 0) +
              seriesTail v (m + 1) := by
            have h1 : 0 ≤ ∑ i : Fin m, if δ (i + 1) then v (i + 1) else 0 :=
              Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact (hv_pos (i + 1)).le; exact le_rfl]
            linarith [seriesTail_pos hv_pos hv_sum (m + 1)]
          simp only [Fin.val_zero, hδ0, ↓reduceIte, Fin.val_succ] at hgt
          linarith
        · rw [Set.disjoint_left]
          rintro _ ⟨y, hy, rfl⟩ ⟨hgt, hlt⟩
          simp only [Fin.val_zero, hδ0, ↓reduceIte, Fin.val_succ] at hgt hlt
          rw [← htail_v' m] at hgt
          exact Set.disjoint_left.mp hih hy ⟨by linarith, by linarith⟩
      · have hδ0f : δ 0 = false := Bool.eq_false_iff.mpr hδ0
        constructor
        · simp only [Fin.val_zero, hδ0f, Bool.false_eq_true, ↓reduceIte, zero_add, Fin.val_succ]
          rw [← htail_v' m]
          exact hih
        · rw [Set.disjoint_left]
          rintro _ ⟨y, hy, rfl⟩ ⟨_, hlt⟩
          simp only [Fin.val_zero, hδ0f, Bool.false_eq_true, ↓reduceIte, zero_add,
            Fin.val_succ] at hlt
          have hy_nn : 0 ≤ y := (hv'_sub hy).1
          have hpref_le : (∑ i : Fin m, if δ (i + 1) then v (i + 1) else 0) + v (m + 1) ≤
              seriesTail v 0 := by
            have hsum_le : (∑ i : Fin m, if δ (i + 1) then v' i else 0) + v' m ≤
                ∑ i ∈ Finset.range (m + 1), v' i := by
              rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
              have hle : (∑ i : Fin m, if δ (i + 1) then v' i else 0) ≤ ∑ i : Fin m, v' i :=
                Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact (hv'_pos i).le]
              linarith
            have hpart_le : ∑ i ∈ Finset.range (m + 1), v' i ≤ seriesTail v 0 := by
              have htot := sum_range_add_seriesTail hv'_sum m
              have htsum : ∑' k, v' k = seriesTail v 0 := by
                rw [seriesTail_def]
                congr 1 with k
                exact congrArg v (by omega)
              linarith [seriesTail_nonneg (fun k ↦ (hv'_pos k).le) m]
            exact hsum_le.trans hpart_le
          linarith

/-- **Kakeya–Hornich–Menon Empty-Interior Theorem**: if `u` is a positive non-increasing summable
sequence satisfying `seriesTail u n < u n` eventually along `atTop`, then
`interior (achievementSet u) = ∅`. -/
theorem interior_achievementSet_eq_empty_of_eventually_seriesTail_lt {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    (h : ∀ᶠ n in Filter.atTop, seriesTail u n < u n) :
    interior (achievementSet u) = ∅ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let v : ℕ → ℝ := fun k ↦ u (N + k)
  have hv_pos : ∀ k, 0 < v k := fun k ↦ hu_pos (N + k)
  have hv_anti : Antitone v := fun a b hab ↦ hu_anti (Nat.add_le_add_left hab N)
  have hv_sum : Summable v := by
    have hs := (_root_.summable_nat_add_iff N).mpr hu_sum
    simpa only [Nat.add_comm] using hs
  have hv_lt : ∀ k, seriesTail v k < v k := by
    intro k
    rw [seriesTail_add]
    exact hN (N + k) (Nat.le_add_right N k)
  have hv_int : interior (achievementSet v) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨δ, rfl⟩ := mem_achievementSet_iff.mp (interior_subset hx)
    obtain ⟨m, hm⟩ := (hv_sum.tendsto_atTop_zero.eventually (Iio_mem_nhds hr)).exists
    set P : ℝ := ∑ i : Fin m, if δ i then v i else 0
    have hsplit : achievementMap v δ =
        P + achievementMap (fun k ↦ v (m + k)) (fun k ↦ δ (m + k)) :=
      achievementMap_eq_sum_add_shift hv_sum m δ
    have hrem_mem : achievementMap (fun k ↦ v (m + k)) (fun k ↦ δ (m + k)) ∈
        Set.Icc 0 (v m + seriesTail v m) := by
      have hm_sum : Summable (fun k ↦ v (m + k)) := by
        have hs := (_root_.summable_nat_add_iff m).mpr hv_sum
        simpa only [Nat.add_comm] using hs
      have htsum : (∑' k, v (m + k)) = v m + seriesTail v m := by
        have h0 := add_seriesTail_zero hm_sum
        simpa [seriesTail_add] using h0.symm
      rw [← htsum]
      exact achievementSet_subset_Icc (fun k ↦ (hv_pos (m + k)).le) hm_sum
        (achievementMap_mem_achievementSet _ _)
    have hg_ball : P + (seriesTail v m + v m) / 2 ∈ Metric.ball (achievementMap v δ) r := by
      rw [Metric.mem_ball, Real.dist_eq, hsplit, abs_lt]
      have hvm_lt : seriesTail v m < v m := hv_lt m
      constructor <;> linarith [hrem_mem.1, hrem_mem.2]
    have hg_oo : P + (seriesTail v m + v m) / 2 ∈ Set.Ioo (P + seriesTail v m) (P + v m) := by
      have hvm_lt : seriesTail v m < v m := hv_lt m
      exact ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp
      (disjoint_shifted_gap_of_forall_seriesTail_lt m hv_pos hv_anti hv_sum hv_lt δ)
      (hball hg_ball) hg_oo
  rw [achievementSet_eq_biUnion_shift hu_sum N]
  have hfin : (⋃ w : Fin N → Bool,
      (fun y ↦ (∑ i : Fin N, if w i then u i else 0) + y) '' achievementSet v) =
      ⋃ w ∈ (Finset.univ : Finset (Fin N → Bool)),
        (fun y ↦ (∑ i : Fin N, if w i then u i else 0) + y) '' achievementSet v := by
    simp
  rw [hfin]
  refine interior_biUnion_finset_eq_empty_of_isClosed Finset.univ (fun w _ ↦ ?_) (fun w _ ↦ ?_)
  · exact (Homeomorph.addLeft _).isClosedMap _ (isClosed_achievementSet hv_sum)
  · change interior (⇑(Homeomorph.addLeft (∑ i : Fin N, if w i then u i else 0)) ''
        achievementSet v) = ∅
    rw [← Homeomorph.image_interior, hv_int, image_empty]

/-- **Kakeya–Hornich–Menon Cantor Theorem**: if `u` is a positive non-increasing summable sequence
satisfying `seriesTail u n < u n` eventually along `atTop`, then `achievementSet u` is
homeomorphic to the ternary Cantor set `cantorSet`. -/
theorem nonempty_homeomorph_cantorSet_of_eventually_seriesTail_lt {u : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    (h : ∀ᶠ n in Filter.atTop, seriesTail u n < u n) :
    Nonempty (↥(achievementSet u) ≃ₜ cantorSet) :=
  nonempty_homeomorph_cantorSet_of_interior_achievementSet_eq_empty hu_pos hu_sum
    (interior_achievementSet_eq_empty_of_eventually_seriesTail_lt hu_pos hu_anti hu_sum h)

/-- Combined **Kakeya–Hornich–Menon Dichotomy** under `SatisfiesKakeyaCondition`: if `u` is a
positive non-increasing summable sequence satisfying Kakeya's condition, then `achievementSet u`
is either a finite union of bounded closed intervals or homeomorphic to `cantorSet`. -/
theorem isFiniteUnionClosedIntervals_or_homeomorph_cantorSet_of_satisfiesKakeyaCondition
    {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u) (hu_sum : Summable u)
    (hK : SatisfiesKakeyaCondition u) :
    IsFiniteUnionClosedIntervals (achievementSet u) ∨
      Nonempty (↥(achievementSet u) ≃ₜ cantorSet) := by
  rcases satisfiesKakeyaCondition_iff.mp hK with hev_le | hev_lt
  · exact Or.inl
      ((isFiniteUnionClosedIntervals_achievementSet_iff hu_pos hu_anti hu_sum).mpr hev_le)
  · exact Or.inr (nonempty_homeomorph_cantorSet_of_eventually_seriesTail_lt
      hu_pos hu_anti hu_sum hev_lt)

/-! ### Concrete benchmark series: dyadic interval and ternary Cantor set -/

private lemma tsum_half_pow_shift (m : ℕ) :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (m + k)) = (1 / 2 : ℝ) ^ m * 2 := by
  have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (m + k)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [pow_add]
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-- The dyadic geometric series `u n = (1 / 2) ^ (n + 1)` has achievement set `Set.Icc 0 1`. -/
theorem achievementSet_half_pow :
    achievementSet (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = Set.Icc 0 1 := by
  let u : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦ by positivity
  have hu_sum : Summable u := by
    have h : u = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by ext n; simp [u, pow_succ']
    rw [h]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum : ∑' n, u n = 1 := by
    have h := tsum_half_pow_shift 1
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (1 + k)) = u := by
      ext k
      simp [u, Nat.add_comm]
    rw [heq] at h
    linarith
  have htail (n : ℕ) : u n ≤ seriesTail u n := by
    rw [seriesTail_def]
    have heq : (fun k : ℕ ↦ u (n + 1 + k)) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ ((n + 2) + k) := by
      ext k
      change (1 / 2 : ℝ) ^ (n + 1 + k + 1) = (1 / 2 : ℝ) ^ (n + 2 + k)
      exact congrArg ((1 / 2 : ℝ) ^ ·) (by omega)
    rw [heq, tsum_half_pow_shift (n + 2)]
    change (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 2) * 2
    ring_nf
    exact le_rfl
  change achievementSet u = Set.Icc 0 1
  rw [← htsum]
  exact achievementSet_eq_Icc_of_forall_le_seriesTail hu_nonneg hu_sum htail

/-- The scaled ternary series `u n = 2 * (1 / 3) ^ (n + 1)` has achievement set equal to the
middle-third Cantor set `cantorSet`. -/
theorem achievementSet_two_mul_third_pow :
    achievementSet (fun n : ℕ ↦ 2 * (1 / 3 : ℝ) ^ (n + 1)) = cantorSet := by
  rw [cantorSet_eq_zero_two_ofDigits]
  ext x
  simp only [mem_achievementSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ε, rfl⟩
    let a : ℕ → Fin 3 := fun i ↦ if ε i then 2 else 0
    refine ⟨a, fun i ↦ ?_, ?_⟩
    · simp only [a]
      split_ifs <;> decide
    · rw [Real.ofDigits, achievementMap_def]
      congr 1 with i
      simp only [Real.ofDigitsTerm, a]
      cases ε i <;> simp [one_div, inv_pow]
  · rintro ⟨a, ha, rfl⟩
    let ε : ℕ → Bool := fun i ↦ decide (a i = 2)
    refine ⟨ε, ?_⟩
    rw [achievementMap_def, Real.ofDigits]
    congr 1 with i
    simp only [ε, Real.ofDigitsTerm]
    by_cases h0 : a i = 0
    · simp [h0]
    · have h2 : a i = 2 := by
        have h1 : a i ≠ 1 := ha i
        omega
      simp [h2, one_div, inv_pow]

end PaperLib.Real
