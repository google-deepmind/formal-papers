module

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.SymbolicDynamics.Sturmian
public import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Sequences

/-!
# Sturmian Complexity, Unique Ergodicity, Zero Entropy, and Durand's Expansive Factor Theorem

This module completes the dynamical and factor theory of mechanical Sturmian subshifts on top of
`PaperLib.Dynamics.SymbolicDynamics.Sturmian`:

1. **Factor complexity `n + 1`**: for irrational `α ∈ Set.Ioo 0 1` and every `n : ℕ`,
   `(sturmianSubshift α).biComplexity n = n + 1` (`Dynamics.biComplexity_sturmianSubshift`).
2. **Zero topological entropy**: `Dynamics.coverEntropy_sturmianSubshift_eq_zero` proves that
   every Sturmian subshift of irrational slope `α ∈ (0, 1)` has zero Bowen–Dinaburg cover entropy.
3. **Unique and strict ergodicity**: `Dynamics.isUniquelyErgodic_sturmianSubshift` and
   `Dynamics.isStrictlyErgodic_sturmianSubshift` establish unique and strict ergodicity of
   `sturmianSubshift α` by lifting the normalized Haar measure `AddCircle.haarAddCircle` along a
   measurable section of `sturmianPhaseMap α` outside the countable split orbit.
4. **Durand's expansive factor rigidity theorem (Proposition 11)**:
   `Dynamics.bijective_of_factor_sturmianSubshift` and
   `Dynamics.homeomorphOfFactorSturmianSubshift` prove that if `(Y, f)` is an infinite compact
   metric two-sided expansive homeomorphism and `π : sturmianSubshift α → Y` is a continuous
   surjective factor map (`Semiconj π ((sturmianSubshift α).restrictShift 1) f`), then `π` itself
   is bijective, yielding a topological conjugacy `sturmianSubshift α ≃ₜ Y`.

## Main declarations

- `Dynamics.biComplexity_sturmianSubshift`: `(sturmianSubshift α).biComplexity n = n + 1`.
- `Dynamics.coverEntropy_sturmianSubshift_eq_zero`: zero topological cover entropy of Sturmian
  subshifts.
- `Dynamics.isUniquelyErgodic_sturmianSubshift`, `Dynamics.isStrictlyErgodic_sturmianSubshift`:
  unique and strict ergodicity of Sturmian subshifts.
- `Dynamics.not_isTwoSidedExpansive_addLeft_addCircle`: left rotations on `AddCircle (1 : ℝ)` are
  never two-sided expansive.
- `Dynamics.bijective_of_factor_sturmianSubshift`,
  `Dynamics.homeomorphOfFactorSturmianSubshift`: Durand's Proposition 11 (coalescence /
  self-conjugacy of infinite expansive factors of Sturmian subshifts).
- `Dynamics.exists_factor_sturmianSubshift_not_injective_nonexpansive`: hypothesis-sharpness
  witness (`sturmianPhaseMap α` onto the infinite compact metric non-expansive irrational rotation
  on `AddCircle (1 : ℝ)` is surjective and non-injective).

## References

* Mélodie Andrieu, *Infinite Words with very Low Factor Complexity: an introduction to
  Combinatorics on Words*, arXiv:2603.07816 (2026) (source licensed under CC BY 4.0).
-/

public section

open ExpGrowth Filter Function MeasureTheory Set SymbolicDynamics.FullShift Topology
open scoped ENNReal

namespace Dynamics

/-! ### 1. Factor Complexity `biComplexity n = n + 1` -/

section Complexity

private lemma fract_add_eq_of_no_int_between {u δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hno : Int.fract u + δ < 1) :
    Int.fract (u + δ) = Int.fract u + δ := by
  refine Int.fract_eq_iff.mpr ⟨by linarith [Int.fract_nonneg u], hno, ⟨⌊u⌋, ?_⟩⟩
  have hf := Int.fract_add_floor u
  linarith

private lemma sturmianSeq_eq_of_same_interval (α : ℝ) (n : ℕ)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ico (0 : ℝ) 1) (hx₂ : x₂ ∈ Ico (0 : ℝ) 1) (hle : x₁ ≤ x₂)
    (hno_endpoint : ∀ k ≤ n, ¬ (x₁ < Int.fract (((1 : ℝ) - (k : ℝ)) * α) ∧
      Int.fract (((1 : ℝ) - (k : ℝ)) * α) ≤ x₂)) :
    InfiniteWord.biSlice (sturmianSeq α x₁) 0 n =
      InfiniteWord.biSlice (sturmianSeq α x₂) 0 n := by
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [InfiniteWord.length_biSlice] at hj
  rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice, zero_add]
  simp only [sturmianSeq_apply, Int.cast_natCast]
  set δ : ℝ := x₂ - x₁
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; linarith
  have hsum_lt1 : Int.fract (x₁ + (j : ℝ) * α) + δ < 1 := by
    by_contra hge1
    push Not at hge1
    set r : ℝ := 1 - Int.fract ((j : ℝ) * α)
    have hr_eq : r = Int.fract (((1 : ℝ) - ((j + 1 : ℕ) : ℝ)) * α) := by
      have hsub : ((1 : ℝ) - ((j + 1 : ℕ) : ℝ)) * α = -((j : ℝ) * α) := by push_cast; ring_nf
      rw [hsub]
      by_cases h0 : Int.fract ((j : ℝ) * α) = 0
      · exfalso
        have hfr1 : Int.fract (x₁ + (j : ℝ) * α) = x₁ := by
          have : (j : ℝ) * α = (⌊(j : ℝ) * α⌋ : ℝ) := by
            linarith [Int.fract_add_floor ((j : ℝ) * α), h0]
          rw [this, Int.fract_add_intCast, Int.fract_eq_iff.mpr ⟨hx₁.1, hx₁.2, ⟨0, by simp⟩⟩]
        dsimp [δ] at hge1
        linarith [hx₂.2]
      · have hpos : 0 < Int.fract ((j : ℝ) * α) :=
          lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
        refine (Int.fract_eq_iff.mpr ⟨by dsimp [r]; linarith [Int.fract_lt_one ((j : ℝ) * α)],
          by dsimp [r]; linarith, ⟨-⌊(j : ℝ) * α⌋ - 1, ?_⟩⟩).symm
        dsimp [r]
        have hf := Int.fract_add_floor ((j : ℝ) * α)
        push_cast
        linarith
    have hx1_lt_r : x₁ < r := by
      by_contra hge_r
      push Not at hge_r
      have hfr1 : Int.fract (x₁ + (j : ℝ) * α) = x₁ + Int.fract ((j : ℝ) * α) - 1 := by
        refine Int.fract_eq_iff.mpr ⟨by dsimp [r] at hge_r; linarith,
          by linarith [hx₁.2, Int.fract_lt_one ((j : ℝ) * α)], ⟨⌊(j : ℝ) * α⌋ + 1, ?_⟩⟩
        have hf := Int.fract_add_floor ((j : ℝ) * α)
        push_cast; linarith
      dsimp [δ] at hge1
      linarith [hx₂.2, Int.fract_lt_one ((j : ℝ) * α)]
    have hr_le_x2 : r ≤ x₂ := by
      have hfr1 : Int.fract (x₁ + (j : ℝ) * α) = x₁ + Int.fract ((j : ℝ) * α) := by
        refine Int.fract_eq_iff.mpr ⟨by linarith [hx₁.1, Int.fract_nonneg ((j : ℝ) * α)],
          by dsimp [r] at hx1_lt_r; linarith, ⟨⌊(j : ℝ) * α⌋, ?_⟩⟩
        have hf := Int.fract_add_floor ((j : ℝ) * α)
        linarith
      dsimp [r]
      dsimp [δ] at hge1
      linarith
    rw [hr_eq] at hx1_lt_r hr_le_x2
    exact hno_endpoint (j + 1) (by omega) ⟨hx1_lt_r, hr_le_x2⟩
  have hfr2 : Int.fract (x₂ + (j : ℝ) * α) = Int.fract (x₁ + (j : ℝ) * α) + δ := by
    rw [show x₂ + (j : ℝ) * α = (x₁ + (j : ℝ) * α) + δ by dsimp [δ]; ring_nf]
    exact fract_add_eq_of_no_int_between hδ_nn hsum_lt1
  rw [hfr2]
  by_cases hlt1 : Int.fract (x₁ + (j : ℝ) * α) < α
  · have hlt2 : Int.fract (x₁ + (j : ℝ) * α) + δ < α := by
      by_contra hge_a
      push Not at hge_a
      set s : ℝ := Int.fract (((1 : ℝ) - (j : ℝ)) * α)
      set w : ℝ := x₁ + (α - Int.fract (x₁ + (j : ℝ) * α))
      have hs_diff : (s : AddCircle (1 : ℝ)) = (w : AddCircle (1 : ℝ)) := by
        dsimp only [s]
        rw [AddCircle.coe_fract]
        apply sub_eq_zero.mp
        rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
        refine ⟨-⌊x₁ + (j : ℝ) * α⌋, ?_⟩
        rw [zsmul_one, Int.cast_neg]
        dsimp only [w]
        linarith [Int.fract_add_floor (x₁ + (j : ℝ) * α)]
      have hw_gt : x₁ < w := by dsimp [w]; linarith
      have hw_le : w ≤ x₂ := by dsimp [w]; dsimp [δ] at hge_a; linarith
      have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx₁.1], by linarith [hx₂.2]⟩
      have hs_eq_w : s = w := by
        have hsub : ((s - w : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [AddCircle.coe_sub, hs_diff]
          exact _root_.sub_self _
        rw [AddCircle.coe_eq_zero_iff] at hsub
        rcases hsub with ⟨m, hm⟩
        rw [zsmul_one] at hm
        have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        have hm0 : m = 0 := by
          by_contra hm_ne
          rcases lt_or_gt_of_ne hm_ne with hlt_m | hgt_m
          · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt_m
            linarith [hs_Ico.1, hw_Ico.2]
          · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt_m
            linarith [hs_Ico.2, hw_Ico.1]
        subst hm0
        simp only [Int.cast_zero] at hm
        linarith
      exact hno_endpoint j (by omega)
        ⟨by simpa only [s, hs_eq_w] using hw_gt, by simpa only [s, hs_eq_w] using hw_le⟩
    simp [hlt1, hlt2]
  · have hlt2 : ¬ (Int.fract (x₁ + (j : ℝ) * α) + δ < α) := by
      have hge : α ≤ Int.fract (x₁ + (j : ℝ) * α) := not_lt.mp hlt1
      linarith
    simp [hlt1, hlt2]

/-- Every mechanical Sturmian subshift of arbitrary real slope `α` has factor complexity at most
`n + 1`. -/
theorem biComplexity_sturmianSubshift_le (α : ℝ) (n : ℕ) :
    (sturmianSubshift α).biComplexity n ≤ n + 1 := by
  classical
  rw [sturmianSubshift_def, Subshift.biComplexity_hull_singleton, InfiniteWord.biComplexity_def]
  rcases n with _ | m
  · have hsub : InfiniteWord.biLanguageOfLength (sturmianSeq α 0) 0 ⊆ {[]} := by
      rintro u ⟨a, rfl⟩
      exact mem_singleton_iff.mpr
        (List.eq_nil_iff_length_eq_zero.mpr (InfiniteWord.length_biSlice _ _ _))
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
  let E : Finset ℝ := (Finset.range (m + 2)).image fun k : ℕ ↦
    Int.fract (((1 : ℝ) - (k : ℝ)) * α)
  have h0_mem : (0 : ℝ) ∈ E := by
    refine Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    simp
  have hE_card : E.card ≤ m + 2 :=
    Finset.card_image_le.trans_eq (Finset.card_range (m + 2))
  let tag : ℤ → E := fun a ↦
    let x : ℝ := Int.fract ((a : ℝ) * α)
    let S : Finset ℝ := E.filter (· ≤ x)
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0_mem, Int.fract_nonneg _⟩⟩
    ⟨S.max' hSne, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1⟩
  have hslice_eq : ∀ a : ℤ,
      InfiniteWord.biSlice (sturmianSeq α 0) a (m + 1) =
        InfiniteWord.biSlice (sturmianSeq α (Int.fract ((a : ℝ) * α))) 0 (m + 1) := by
    intro a
    have hsh := biSlice_shift_int (sturmianSeq α 0) a 0 (m + 1)
    rw [zero_add, shift_sturmianSeq, zero_add] at hsh
    rw [← hsh]
    have hper := sturmianSeq_add_int α (Int.fract ((a : ℝ) * α)) ⌊(a : ℝ) * α⌋
    rw [Int.fract_add_floor] at hper
    rw [hper]
  have htag_eq : ∀ a₁ a₂ : ℤ, tag a₁ = tag a₂ →
      InfiniteWord.biSlice (sturmianSeq α 0) a₁ (m + 1) =
        InfiniteWord.biSlice (sturmianSeq α 0) a₂ (m + 1) := by
    intro a₁ a₂ hEq
    rw [hslice_eq a₁, hslice_eq a₂]
    set x₁ : ℝ := Int.fract ((a₁ : ℝ) * α)
    set x₂ : ℝ := Int.fract ((a₂ : ℝ) * α)
    have hx₁ : x₁ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hx₂ : x₂ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    wlog hle : x₁ ≤ x₂ generalizing a₁ a₂ x₁ x₂
    · exact (this a₂ a₁ hEq.symm hx₂ hx₁ (le_of_not_ge hle)).symm
    refine sturmianSeq_eq_of_same_interval α (m + 1) hx₁ hx₂ hle fun k hk ⟨hgt, hle_k⟩ ↦ ?_
    set e : ℝ := Int.fract (((1 : ℝ) - (k : ℝ)) * α)
    have he_mem : e ∈ E := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    have he_filt2 : e ∈ E.filter (· ≤ x₂) := Finset.mem_filter.mpr ⟨he_mem, hle_k⟩
    have hmax_eq : (tag a₁ : ℝ) = (tag a₂ : ℝ) := congrArg Subtype.val hEq
    have hle_max2 : e ≤ (tag a₂ : ℝ) := Finset.le_max' _ e he_filt2
    have hmax1_le_x1 : (tag a₁ : ℝ) ≤ x₁ :=
      (Finset.mem_filter.mp (Finset.max'_mem (E.filter (· ≤ x₁))
        ⟨0, Finset.mem_filter.mpr ⟨h0_mem, hx₁.1⟩⟩)).2
    linarith
  let φ : Set.range tag → List Bool := fun y ↦
    InfiniteWord.biSlice (sturmianSeq α 0) y.property.choose (m + 1)
  have hcov : InfiniteWord.biLanguageOfLength (sturmianSeq α 0) (m + 1) ⊆ Set.range φ := by
    rintro u ⟨a, rfl⟩
    exact ⟨⟨tag a, a, rfl⟩,
      htag_eq _ a (Classical.choose_spec (⟨a, rfl⟩ : ∃ b, tag b = tag a))⟩
  calc
    (InfiniteWord.biLanguageOfLength (sturmianSeq α 0) (m + 1)).ncard
        ≤ (Set.range φ).ncard := Set.ncard_le_ncard hcov (Set.finite_range φ)
    _ ≤ Nat.card (Set.range tag) := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ _)
    _ = (Set.range tag).ncard := (Set.ncard_def (Set.range tag)).symm
    _ ≤ (Set.univ : Set E).ncard := Set.ncard_le_ncard (subset_univ _) Set.finite_univ
    _ = E.card := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ m + 1 + 1 := hE_card

/-- For irrational `α ∈ (0, 1)` and every `n : ℕ`, the factor complexity of
`Dynamics.sturmianSubshift α` is `n + 1`. -/
theorem biComplexity_sturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hα_irr : Irrational α)
    (n : ℕ) :
    (sturmianSubshift α).biComplexity n = n + 1 := by
  have hle : (sturmianSubshift α).biComplexity n ≤ n + 1 := biComplexity_sturmianSubshift_le α n
  have hge : n + 1 ≤ (sturmianSubshift α).biComplexity n := by
    by_contra hlt
    push Not at hlt
    have hne : ((sturmianSubshift α : Subshift Bool ℤ) : Set (ℤ → Bool)).Nonempty :=
      ⟨sturmianSeq α 0, sturmianSeq_zero_mem_sturmianSubshift α⟩
    have hfin : ((sturmianSubshift α : Subshift Bool ℤ) : Set (ℤ → Bool)).Finite :=
      Subshift.finite_of_biComplexity_le hne (Nat.le_of_lt_succ hlt)
    have : Finite (sturmianSubshift α) := hfin.to_subtype
    have : Infinite (sturmianSubshift α) := infinite_sturmianSubshift hα hα_irr
    exact not_finite (sturmianSubshift α)
  exact le_antisymm hle hge

end Complexity

/-! ### 2. Zero Topological Entropy -/

section Entropy

private lemma ncard_twoSidedWordSet_eq_biComplexity_sturmian {A : Type*} [TopologicalSpace A]
    (X : Subshift A ℤ) (n : ℕ) :
    (twoSidedWordSet (X : Set (ℤ → A)) n).ncard = X.biComplexity n := by
  rw [Subshift.biComplexity_def]
  have himg : List.ofFn '' twoSidedWordSet (X : Set (ℤ → A)) n = X.biLanguageOfLength n := by
    ext u
    simp only [mem_image, mem_twoSidedWordSet_iff, Subshift.mem_biLanguageOfLength_iff_zero]
    constructor
    · rintro ⟨w, ⟨x, hx, hxw⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      apply List.ext_getElem (by simp)
      intro k hk _
      rw [InfiniteWord.length_biSlice] at hk
      rw [InfiniteWord.getElem_biSlice, List.getElem_ofFn, zero_add]
      exact hxw ⟨k, hk⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun k : Fin n ↦ x (k.val : ℤ), ⟨x, hx, fun _ ↦ rfl⟩,
        List.ext_getElem (by simp) fun k hk _ ↦ by
          rw [List.length_ofFn] at hk
          rw [List.getElem_ofFn, InfiniteWord.getElem_biSlice, zero_add]⟩
  rw [← himg, Set.ncard_image_of_injective _ List.ofFn_injective]

/-- Every Sturmian subshift of irrational slope `α ∈ (0, 1)` has zero topological cover entropy. -/
theorem coverEntropy_sturmianSubshift_eq_zero {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    coverEntropy ⇑(twoSidedShift Bool) ((sturmianSubshift α : Subshift Bool ℤ) : Set (ℤ → Bool)) =
      0 := by
  set X : Subshift Bool ℤ := sturmianSubshift α
  have hX_ne : (X : Set (ℤ → Bool)).Nonempty :=
    ⟨sturmianSeq α 0, sturmianSeq_zero_mem_sturmianSubshift α⟩
  have hbiinv : ⇑(twoSidedShift Bool) '' (X : Set (ℤ → Bool)) = (X : Set (ℤ → Bool)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact coe_twoSidedShift_eq_fullShift Bool ▸ X.mapsTo (1 : ℤ) hz
    · intro hy
      refine ⟨shift (-1 : ℤ) y, X.mapsTo (-1 : ℤ) hy, ?_⟩
      rw [coe_twoSidedShift_eq_fullShift, ← shift_add, neg_add_cancel, shift_zero]
  rw [coverEntropy_twoSidedShift_eq_expGrowthSup hbiinv]
  have h0_le : (0 : EReal) ≤
      expGrowthSup fun n ↦ ((twoSidedWordSet (X : Set (ℤ → Bool)) n).ncard : ℝ≥0∞) := by
    rw [← expGrowthSup_const one_ne_zero ENNReal.one_ne_top]
    refine expGrowthSup_monotone fun n ↦ ?_
    rw [ncard_twoSidedWordSet_eq_biComplexity_sturmian]
    exact_mod_cast X.biComplexity_pos hX_ne n
  refine le_antisymm ?_ h0_le
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      expGrowthSup (fun n ↦ ((twoSidedWordSet (X : Set (ℤ → Bool)) n).ncard : ℝ≥0∞)) ≤
        (ε : EReal) := by
    intro ε hε
    set b : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
    have hbound : ∀ᶠ n in atTop,
        ((twoSidedWordSet (X : Set (ℤ → Bool)) n).ncard : ℝ≥0∞) ≤ (1 : ℝ≥0∞) * b ^ n := by
      have hreal : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) ≤ (Real.exp ε) ^ n := by
        have hexp :
            ∀ n : ℕ, 1 + (n : ℝ) * ε + ((n : ℝ) * ε) ^ 2 / 2 ≤ Real.exp ((n : ℝ) * ε) := by
          intro n
          have hnn : 0 ≤ (n : ℝ) * ε := by positivity
          have hsum := Real.sum_le_exp_of_nonneg hnn 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
            Nat.factorial, Nat.cast_one, div_one, pow_one] at hsum
          linarith
        obtain ⟨N, hN⟩ := exists_nat_gt ((4 / (ε ^ 2)) + 2)
        rw [Filter.eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        have hpos_div : 0 < 4 / (ε ^ 2) := by positivity
        have hn_gt : 4 / (ε ^ 2) + 2 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have hn_gt2 : (2 : ℝ) < (n : ℝ) := by linarith
        have h1 : 4 < (n : ℝ) * (ε ^ 2) := (div_lt_iff₀ (by positivity)).mp (by linarith)
        have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) * ε) ^ 2 / 2 := by push_cast; nlinarith
        have h3 := hexp n
        rw [Real.exp_natCast_mul] at h3
        have hnn : 0 ≤ (n : ℝ) * ε := by positivity
        linarith
      filter_upwards [hreal] with n hn
      rw [one_mul, ncard_twoSidedWordSet_eq_biComplexity_sturmian,
        biComplexity_sturmianSubshift hα hα_irr n]
      dsimp [b]
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg ε), ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hn
    calc
      expGrowthSup (fun n ↦ ((twoSidedWordSet (X : Set (ℤ → Bool)) n).ncard : ℝ≥0∞))
          ≤ expGrowthSup (fun n ↦ b ^ n) :=
            expGrowthSup_le_of_eventually_le ENNReal.one_ne_top hbound
      _ = ENNReal.log b := expGrowthSup_pow
      _ = (ε : EReal) := by
          dsimp [b]
          rw [ENNReal.log_ofReal_of_pos (Real.exp_pos ε), Real.log_exp]
  by_contra hgt
  push Not at hgt
  set h := expGrowthSup fun n ↦ ((twoSidedWordSet (X : Set (ℤ → Bool)) n).ncard : ℝ≥0∞)
  rcases eq_or_ne h ⊤ with htop | hne_top
  · have h1 := hle_eps 1 one_pos
    rw [htop] at h1
    exact EReal.coe_ne_top (1 : ℝ) (top_le_iff.mp h1)
  · have hne_bot : h ≠ ⊥ := ne_of_gt (lt_of_le_of_lt (by simp : (⊥ : EReal) ≤ 0) hgt)
    have hreal_pos : 0 < h.toReal := by
      have := EReal.coe_toReal hne_top hne_bot
      rw [← this] at hgt
      exact EReal.coe_pos.mp hgt
    have hle := hle_eps (h.toReal / 2) (half_pos hreal_pos)
    have hle' : ((h.toReal : ℝ) : EReal) ≤ ((h.toReal / 2 : ℝ) : EReal) := by
      rwa [EReal.coe_toReal hne_top hne_bot]
    rw [EReal.coe_le_coe_iff] at hle'
    linarith

end Entropy

/-! ### 3. Unique and Strict Ergodicity of Sturmian Subshifts -/

section UniqueErgodicity

private lemma haarAddCircle_singleton_eq_zero (t : AddCircle (1 : ℝ)) :
    (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) {t} = 0 := by
  let lam : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 ⟨one_pos⟩
  change lam {t} = 0
  have hle : ∀ k : ℕ, 0 < k → (k : ℝ≥0∞) * lam {t} ≤ 1 := by
    intro k hk
    let pts : Fin k → AddCircle (1 : ℝ) := fun j ↦
      t + (((j.val : ℝ) / (k : ℝ) : ℝ) : AddCircle (1 : ℝ))
    have hinj : Injective pts := by
      intro i j hij
      dsimp [pts] at hij
      have hsub : ((((i.val : ℝ) / (k : ℝ) - (j.val : ℝ) / (k : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
          0 := by
        rw [AddCircle.coe_sub]
        exact sub_eq_zero.mpr (add_left_cancel hij)
      rw [AddCircle.coe_eq_zero_iff] at hsub
      rcases hsub with ⟨m, hm⟩
      rw [zsmul_one] at hm
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hi_lt : (i.val : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast i.isLt)
      have hj_lt : (j.val : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast j.isLt)
      have hi_nn : 0 ≤ (i.val : ℝ) / (k : ℝ) := by positivity
      have hj_nn : 0 ≤ (j.val : ℝ) / (k : ℝ) := by positivity
      have hm0 : m = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
          linarith
      subst hm0
      have hijR : (i.val : ℝ) / (k : ℝ) = (j.val : ℝ) / (k : ℝ) := by linarith
      have hij_mul : (i.val : ℝ) = (j.val : ℝ) := by
        calc
          (i.val : ℝ) = ((i.val : ℝ) / (k : ℝ)) * (k : ℝ) := (div_mul_cancel₀ _ hk_pos.ne').symm
          _ = ((j.val : ℝ) / (k : ℝ)) * (k : ℝ) := by rw [hijR]
          _ = (j.val : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
      exact Fin.ext (by exact_mod_cast hij_mul)
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k))
        fun j ↦ ({pts j} : Set (AddCircle (1 : ℝ))) := by
      intro i _ j _ hij
      exact Set.disjoint_singleton.mpr fun hEq ↦ hij (hinj hEq)
    have hmeas_eq : ∀ j : Fin k, lam {pts j} = lam {t} := fun j ↦ by
      have hmp := MeasureTheory.measurePreserving_add_left lam
        ((((j.val : ℝ) / (k : ℝ) : ℝ) : AddCircle (1 : ℝ)))
      have hpre : ((((j.val : ℝ) / (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) + ·) ⁻¹' {pts j} = {t} := by
        ext u
        simp only [mem_preimage, mem_singleton_iff, pts, add_comm t]
        exact ⟨add_left_cancel, fun h ↦ h ▸ rfl⟩
      rw [← hpre, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    have hunion : lam (⋃ j ∈ (Finset.univ : Finset (Fin k)), ({pts j} : Set _)) =
        ∑ j : Fin k, lam {pts j} :=
      measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _
    calc
      (k : ℝ≥0∞) * lam {t}
          = ∑ j : Fin k, lam {pts j} := by simp [hmeas_eq]
      _ = lam (⋃ j ∈ (Finset.univ : Finset (Fin k)), ({pts j} : Set _)) := hunion.symm
      _ ≤ lam Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  by_contra hpos
  have htop_ne : lam {t} ≠ ⊤ := measure_ne_top lam {t}
  have hr_pos : 0 < (lam {t}).toReal := ENNReal.toReal_pos hpos htop_ne
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (lam {t}).toReal)
  have hk_pos : 0 < k := by
    have : 0 < 1 / (lam {t}).toReal := by positivity
    exact Nat.cast_pos.mp (lt_trans this hk)
  have h1 := hle k hk_pos
  have h2 : ((k : ℝ) * (lam {t}).toReal) ≤ 1 := by
    have hto := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rwa [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
  have h3 : 1 < (k : ℝ) * (lam {t}).toReal := (div_lt_iff₀ hr_pos).mp hk
  linarith

private lemma haarAddCircle_countable_eq_zero {S : Set (AddCircle (1 : ℝ))} (hS : S.Countable) :
    (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) S = 0 := by
  have : NullSingletonClass (@AddCircle.haarAddCircle 1 ⟨one_pos⟩) :=
    ⟨fun x ↦ haarAddCircle_singleton_eq_zero x⟩
  exact Set.Countable.measure_zero hS _

private lemma measurable_sturmianCircleLower (α : ℝ) :
    Measurable (sturmianCircleLower α) := by
  rw [measurable_pi_iff]
  intro n
  have hrot : Measurable (fun t : AddCircle (1 : ℝ) ↦ t + n • (α : AddCircle (1 : ℝ))) :=
    measurable_id.add_const _
  have hbase : Measurable (fun t : AddCircle (1 : ℝ) ↦ sturmianCircleLower α t 0) := by
    refine measurable_to_countable' fun b ↦ ?_
    let Ttrue : Set (AddCircle (1 : ℝ)) :=
      (fun t : AddCircle (1 : ℝ) ↦ sturmianCircleLower α t 0) ⁻¹' {true}
    have hTtrue_iff : ∀ t : AddCircle (1 : ℝ),
        t ∈ Ttrue ↔ (AddCircle.equivIco (1 : ℝ) 0 t : ℝ) < α := fun t ↦ by
      change sturmianCircleLower α t 0 = true ↔ _
      conv_lhs => rw [← AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := t)]
      rw [sturmianCircleLower_coe, sturmianSeq_apply, Int.cast_zero, zero_mul, add_zero]
      have hx := (AddCircle.equivIco (1 : ℝ) 0 t).property
      have hx1 : (AddCircle.equivIco (1 : ℝ) 0 t : ℝ) < 1 := by linarith [hx.2]
      rw [Int.fract_eq_iff.mpr ⟨hx.1, hx1, ⟨0, by simp⟩⟩, decide_eq_true_eq]
    have hTtrue_meas : MeasurableSet Ttrue := by
      by_cases hα0 : α ≤ 0
      · have hemp : Ttrue = ∅ := by
          ext t
          rw [hTtrue_iff t]
          simp [not_lt.mpr (hα0.trans (AddCircle.equivIco (1 : ℝ) 0 t).property.1)]
        rw [hemp]; exact MeasurableSet.empty
      · push Not at hα0
        by_cases hα1 : 1 ≤ α
        · have huniv : Ttrue = Set.univ := by
            ext t
            rw [hTtrue_iff t]
            have hx1 : (AddCircle.equivIco (1 : ℝ) 0 t : ℝ) < 1 := by
              linarith [(AddCircle.equivIco (1 : ℝ) 0 t).property.2]
            simp [lt_of_lt_of_le hx1 hα1]
          rw [huniv]; exact MeasurableSet.univ
        · push Not at hα1
          have hdecomp : Ttrue = {(0 : AddCircle (1 : ℝ))} ∪
              (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) '' Ioo (0 : ℝ) α := by
            ext t
            rw [hTtrue_iff t]
            simp only [mem_union, mem_singleton_iff, QuotientAddGroup.coe_mk', mem_image, mem_Ioo]
            have hx := (AddCircle.equivIco (1 : ℝ) 0 t).property
            constructor
            · intro hlt
              rcases eq_or_lt_of_le hx.1 with hx0 | hxpos
              · left
                rw [← AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := t), ← hx0,
                  AddCircle.coe_zero]
              · right
                exact ⟨(AddCircle.equivIco (1 : ℝ) 0 t : ℝ), ⟨hxpos, hlt⟩, AddCircle.coe_equivIco⟩
            · rintro (rfl | ⟨x, ⟨hx0, hxa⟩, rfl⟩)
              · rw [← AddCircle.coe_zero (1 : ℝ), AddCircle.coe_equivIco_mk_apply]
                simpa using hα0
              · rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one,
                  Int.fract_eq_iff.mpr ⟨hx0.le, lt_trans hxa hα1, ⟨0, by simp⟩⟩]
                exact hxa
          rw [hdecomp]
          exact (measurableSet_singleton _).union
            (QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo).measurableSet
    cases b
    · have hcompl : (fun t : AddCircle (1 : ℝ) ↦ sturmianCircleLower α t 0) ⁻¹' {false} =
          Ttrueᶜ := by
        ext t; simp [Ttrue]
      rw [hcompl]; exact hTtrue_meas.compl
    · exact hTtrue_meas
  have hcomp : (fun t : AddCircle (1 : ℝ) ↦ sturmianCircleLower α t n) =
      (fun t : AddCircle (1 : ℝ) ↦ sturmianCircleLower α t 0) ∘
        (fun t : AddCircle (1 : ℝ) ↦ t + n • (α : AddCircle (1 : ℝ))) := by
    funext t
    simp only [Function.comp_apply, ← sturmianCircleLower_shift]
    change sturmianCircleLower α t n = sturmianCircleLower α t (n + 0)
    rw [add_zero]
  rw [hcomp]
  exact hbase.comp hrot

/-- Every Sturmian subshift of irrational slope `α ∈ (0, 1)` is uniquely ergodic. -/
theorem isUniquelyErgodic_sturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    IsUniquelyErgodic ((sturmianSubshift α).restrictShift (1 : ℤ)) := by
  let a : AddCircle (1 : ℝ) := (α : AddCircle (1 : ℝ))
  have ha_ord : addOrderOf a = 0 := by
    rw [← @AddCircle.denseRange_zsmul_iff 1 ⟨one_pos⟩ a,
      AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact hα_irr
  have hue_rot : IsUniquelyErgodic (a + ·) :=
    (@AddCircle.isUniquelyErgodic_add_left_iff 1 ⟨one_pos⟩ a).mpr ha_ord
  let lam : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 ⟨one_pos⟩
  have hlam_eq : hue_rot.uniqueErgodicMeasure = lam :=
    @AddCircle.uniqueErgodicMeasure_add_left 1 ⟨one_pos⟩ a hue_rot
  let sec : AddCircle (1 : ℝ) → sturmianSubshift α := fun t ↦
    ⟨sturmianCircleLower α t, sturmianCircleLower_mem_sturmianSubshift hα_irr t⟩
  have hsec_meas : Measurable sec := (measurable_sturmianCircleLower α).subtype_mk
  have hρ_meas : Measurable (sturmianPhaseMap α) :=
    (continuous_sturmianPhaseMap hα hα_irr).measurable
  let μ₀ : Measure (sturmianSubshift α) := lam.map sec
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hsec_meas.aemeasurable).mpr inferInstance
  have hsec_semi : Semiconj sec (a + ·) ((sturmianSubshift α).restrictShift (1 : ℤ)) := by
    intro t
    apply Subtype.ext
    change sturmianCircleLower α (a + t) = shift 1 (sturmianCircleLower α t)
    rw [sturmianCircleLower_shift, one_zsmul, add_comm]
  have hlam_mp : MeasurePreserving (a + ·) lam lam :=
    MeasureTheory.measurePreserving_add_left lam a
  have hμ₀_mp : MeasurePreserving ((sturmianSubshift α).restrictShift (1 : ℤ)) μ₀ μ₀ := by
    refine ⟨((sturmianSubshift α).continuous_restrictShift 1).measurable, ?_⟩
    dsimp [μ₀]
    rw [Measure.map_map ((sturmianSubshift α).continuous_restrictShift 1).measurable hsec_meas,
      show ((sturmianSubshift α).restrictShift (1 : ℤ)) ∘ sec = sec ∘ (a + ·) from
        funext fun t ↦ (hsec_semi t).symm,
      ← Measure.map_map hsec_meas (continuous_const_add a).measurable, hlam_mp.map_eq]
  refine ⟨μ₀, ⟨hμ₀_mp, hμ₀_prob⟩, ?_⟩
  rintro ν ⟨hν_mp, hν_prob⟩
  have : IsProbabilityMeasure ν := hν_prob
  have hmap_mp : MeasurePreserving (a + ·) (ν.map (sturmianPhaseMap α))
      (ν.map (sturmianPhaseMap α)) := by
    refine ⟨(continuous_const_add a).measurable, ?_⟩
    rw [Measure.map_map (continuous_const_add a).measurable hρ_meas,
      show (a + ·) ∘ sturmianPhaseMap α =
        sturmianPhaseMap α ∘ (sturmianSubshift α).restrictShift (1 : ℤ) from
        funext fun z ↦ (semiconj_sturmianPhaseMap hα hα_irr z).symm,
      ← Measure.map_map hρ_meas ((sturmianSubshift α).continuous_restrictShift 1).measurable,
      hν_mp.map_eq]
  have hmap_prob : IsProbabilityMeasure (ν.map (sturmianPhaseMap α)) :=
    (Measure.isProbabilityMeasure_map_iff hρ_meas.aemeasurable).mpr hν_prob
  have hmap_eq_lam : ν.map (sturmianPhaseMap α) = lam :=
    (hue_rot.eq_uniqueErgodicMeasure hmap_mp hmap_prob).trans hlam_eq
  let Z : Set (AddCircle (1 : ℝ)) := (AddSubgroup.zmultiples a : Set (AddCircle (1 : ℝ)))
  have hZ_cnt : Z.Countable := by
    dsimp [Z]; rw [AddSubgroup.coe_zmultiples]; exact Set.countable_range _
  have hν_preZ : ν (sturmianPhaseMap α ⁻¹' Z) = 0 := by
    rw [← Measure.map_apply hρ_meas hZ_cnt.measurableSet, hmap_eq_lam]
    exact haarAddCircle_countable_eq_zero hZ_cnt
  have hae_eq : sec ∘ sturmianPhaseMap α =ᵐ[ν] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) hν_preZ
    by_contra hnotZ
    apply hz
    have hsub := subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples hα hα_irr hnotZ
    exact hsub (sturmianPhaseMap_lower hα hα_irr (sturmianPhaseMap α z)) rfl
  calc
    ν = ν.map id := Measure.map_id.symm
    _ = ν.map (sec ∘ sturmianPhaseMap α) := (Measure.map_congr hae_eq).symm
    _ = (ν.map (sturmianPhaseMap α)).map sec := (Measure.map_map hsec_meas hρ_meas).symm
    _ = μ₀ := by rw [hmap_eq_lam]

/-- Every Sturmian subshift of irrational slope `α ∈ (0, 1)` is strictly ergodic. -/
theorem isStrictlyErgodic_sturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    IsStrictlyErgodic ((sturmianSubshift α).restrictShift (1 : ℤ)) :=
  ⟨(sturmianSubshift α).continuous_restrictShift 1,
    isMinimalSubset_sturmianSubshift hα hα_irr,
    isUniquelyErgodic_sturmianSubshift hα hα_irr⟩

end UniqueErgodicity

/-! ### 4. Durand's Proposition 11: Expansive Factor Rigidity of Sturmian Subshifts -/

section DurandFactorRigidity

/-- Left rotation `Homeomorph.addLeft β` on `AddCircle (1 : ℝ)` is never two-sided expansive. -/
theorem not_isTwoSidedExpansive_addLeft_addCircle (β : AddCircle (1 : ℝ)) :
    ¬ IsTwoSidedExpansive (Homeomorph.addLeft β) := by
  rintro ⟨c, hc_pos, hexp⟩
  set δ : ℝ := min (c / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hc_pos) (by norm_num)
  have hδ_le_half : |δ| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_of_pos hδ_pos, abs_one]
    dsimp [δ]; linarith [min_le_right (c / 2) (1 / 4)]
  let y : AddCircle (1 : ℝ) := (δ : AddCircle (1 : ℝ))
  have hxy_ne : (0 : AddCircle (1 : ℝ)) ≠ y := by
    intro hEq
    have hnorm : ‖y‖ = |δ| := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hδ_le_half
    rw [← hEq, norm_zero, abs_of_pos hδ_pos] at hnorm
    linarith
  have hpow : ∀ (n : ℤ) (u : AddCircle (1 : ℝ)),
      (Homeomorph.addLeft β ^ n) u = n • β + u := by
    intro n u
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate, natCast_zsmul]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, Homeomorph.coe_addLeft, succ_nsmul', add_assoc]
    | negSucc m =>
      have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      rw [hneg, ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate, neg_zsmul,
        natCast_zsmul]
      have hsymm : (Homeomorph.addLeft β).symm = Homeomorph.addLeft (-β) := by
        ext v
        exact (Homeomorph.addLeft β).injective (by simp)
      rw [hsymm]
      induction (m + 1) with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Homeomorph.coe_addLeft, succ_nsmul', neg_add,
          add_assoc]
  apply hxy_ne
  refine hexp fun n ↦ ?_
  rw [hpow n 0, hpow n y, dist_eq_norm, add_sub_add_left_eq_sub, zero_sub, norm_neg]
  have hnorm : ‖y‖ = δ := by
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hδ_le_half, abs_of_pos hδ_pos]
  rw [hnorm]
  dsimp [δ]
  linarith [min_le_left (c / 2) (1 / 4)]

private lemma sturmianCircle_shift_orbit_eq_pair {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (k : ℤ) :
    let z_pos : sturmianSubshift α :=
      ⟨sturmianCircleLower α 0, sturmianCircleLower_mem_sturmianSubshift hα_irr 0⟩
    let z_neg : sturmianSubshift α :=
      ⟨sturmianCircleUpper α 0, sturmianCircleUpper_mem_sturmianSubshift hα hα_irr 0⟩
    sturmianPhaseMap α ⁻¹' {k • (α : AddCircle (1 : ℝ))} =
      {(sturmianSubshift α).restrictShift k z_pos,
        (sturmianSubshift α).restrictShift k z_neg} := by
  intro z_pos z_neg
  let a : AddCircle (1 : ℝ) := (α : AddCircle (1 : ℝ))
  ext z
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  constructor
  · intro hz
    have hshift_phase : sturmianPhaseMap α ((sturmianSubshift α).restrictShift (-k) z) = 0 := by
      set w := (sturmianSubshift α).restrictShift (-k) z
      rcases sturmianPhaseMap_spec hα hα_irr z with h | h
      · have hw : w = ⟨sturmianCircleLower α (sturmianPhaseMap α z + (-k) • a),
            sturmianCircleLower_mem_sturmianSubshift hα_irr _⟩ := by
          apply Subtype.ext; change shift (-k) z.val = _; rw [h, sturmianCircleLower_shift]
        rw [hw, sturmianPhaseMap_lower hα hα_irr, hz, neg_zsmul, add_neg_cancel]
      · have hw : w = ⟨sturmianCircleUpper α (sturmianPhaseMap α z + (-k) • a),
            sturmianCircleUpper_mem_sturmianSubshift hα hα_irr _⟩ := by
          apply Subtype.ext; change shift (-k) z.val = _; rw [h, sturmianCircleUpper_shift]
        rw [hw, sturmianPhaseMap_upper hα hα_irr, hz, neg_zsmul, add_neg_cancel]
    have hmem0 : (sturmianSubshift α).restrictShift (-k) z ∈ sturmianPhaseMap α ⁻¹' {0} :=
      hshift_phase
    rw [(preimage_sturmianPhaseMap_zero_eq_pair hα hα_irr).2] at hmem0
    have hinv : ∀ u : sturmianSubshift α,
        (sturmianSubshift α).restrictShift k ((sturmianSubshift α).restrictShift (-k) u) = u := by
      intro u
      rw [← Subshift.restrictShift_add, neg_add_cancel, Subshift.restrictShift_zero]
    rcases hmem0 with h1 | h2
    · left; rw [← hinv z, h1]
    · right; rw [← hinv z, h2]
  · have hpos_k : (sturmianSubshift α).restrictShift k z_pos =
        ⟨sturmianCircleLower α (k • a), sturmianCircleLower_mem_sturmianSubshift hα_irr _⟩ := by
      apply Subtype.ext; change shift k (sturmianCircleLower α 0) = _
      rw [sturmianCircleLower_shift, zero_add]
    have hneg_k : (sturmianSubshift α).restrictShift k z_neg =
        ⟨sturmianCircleUpper α (k • a), sturmianCircleUpper_mem_sturmianSubshift hα hα_irr _⟩ := by
      apply Subtype.ext; change shift k (sturmianCircleUpper α 0) = _
      rw [sturmianCircleUpper_shift, zero_add]
    rintro (rfl | rfl)
    · rw [hpos_k, sturmianPhaseMap_lower hα hα_irr]
    · rw [hneg_k, sturmianPhaseMap_upper hα hα_irr]

private lemma semiconj_restrictShift_int {Y : Type*} [TopologicalSpace Y] {α : ℝ}
    {f : Y ≃ₜ Y} {π : sturmianSubshift α → Y}
    (hsemi : Semiconj π ((sturmianSubshift α).restrictShift (1 : ℤ)) ⇑f) (k : ℤ) :
    Semiconj π ((sturmianSubshift α).restrictShift k) ⇑(f ^ k) := by
  intro z
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      ← Subshift.restrictShift_iterate]
    exact hsemi.iterate_right m z
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate]
    have hsymm : ∀ (n : ℕ) (u : sturmianSubshift α),
        π ((sturmianSubshift α).restrictShift (-(n : ℤ)) u) = (⇑f.symm)^[n] (π u) := by
      intro n
      induction n with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        have hstep : (sturmianSubshift α).restrictShift (-((n + 1 : ℕ) : ℤ)) u =
            (sturmianSubshift α).restrictShift (-1 : ℤ)
              ((sturmianSubshift α).restrictShift (-(n : ℤ)) u) := by
          rw [← Subshift.restrictShift_add, show -(n : ℤ) + (-1 : ℤ) = -((n + 1 : ℕ) : ℤ) by omega]
        rw [hstep, Function.iterate_succ_apply', ← ih u]
        set v := (sturmianSubshift α).restrictShift (-1 : ℤ)
          ((sturmianSubshift α).restrictShift (-(n : ℤ)) u)
        have hv : (sturmianSubshift α).restrictShift (1 : ℤ) v =
            (sturmianSubshift α).restrictShift (-(n : ℤ)) u := by
          dsimp [v]
          rw [← Subshift.restrictShift_add, neg_add_cancel, Subshift.restrictShift_zero]
        exact f.injective (by rw [f.apply_symm_apply, ← hsemi v, hv])
    exact hsymm (m + 1) z

private lemma rational_not_mem_zmultiples_irrational {α : ℝ} (hα_irr : Irrational α)
    (q : ℚ) (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ((q : ℝ) : AddCircle (1 : ℝ)) ∉ AddSubgroup.zmultiples (α : AddCircle (1 : ℝ)) := by
  intro hmem
  rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨n, hn⟩
  have hsub : (((n : ℝ) * α - (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, hn, _root_.sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  rcases hsub with ⟨m, hm⟩
  rw [zsmul_one] at hm
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Int.cast_zero, zero_mul, zero_sub] at hm
    have hq_eq : (q : ℝ) = ((-m : ℤ) : ℝ) := by push_cast; linarith
    rcases lt_or_ge (-m) 1 with hlt1 | hge1
    · have hle0 : ((-m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one hlt1
      linarith [hq.1]
    · have hge1' : (1 : ℝ) ≤ ((-m : ℤ) : ℝ) := by exact_mod_cast hge1
      linarith [hq.2]
  · have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
    have hrat_a : α = ((q + (m : ℚ)) / (n : ℚ) : ℚ) := by
      push_cast; rw [eq_div_iff hn_ne]; linarith
    exact hα_irr ⟨_, hrat_a.symm⟩

private lemma tendsto_sturmian_zero_pos_neg {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    let z_pos : sturmianSubshift α :=
      ⟨sturmianCircleLower α 0, sturmianCircleLower_mem_sturmianSubshift hα_irr 0⟩
    let z_neg : sturmianSubshift α :=
      ⟨sturmianCircleUpper α 0, sturmianCircleUpper_mem_sturmianSubshift hα hα_irr 0⟩
    let q : ℕ → ℚ := fun m ↦ 1 / ((m : ℚ) + 2)
    let r : ℕ → ℚ := fun m ↦ 1 - 1 / ((m : ℚ) + 2)
    Tendsto (fun m : ℕ ↦ (⟨sturmianCircleLower α ((q m : ℝ) : AddCircle (1 : ℝ)),
        sturmianCircleLower_mem_sturmianSubshift hα_irr _⟩ : sturmianSubshift α))
      atTop (𝓝 z_pos) ∧
    Tendsto (fun m : ℕ ↦ (⟨sturmianCircleUpper α ((r m : ℝ) : AddCircle (1 : ℝ)),
        sturmianCircleUpper_mem_sturmianSubshift hα hα_irr _⟩ : sturmianSubshift α))
      atTop (𝓝 z_neg) := by
  intro z_pos z_neg q r
  have hqm_lim : Tendsto (fun m : ℕ ↦ (q m : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_inv_atTop_zero.comp h1).congr fun m ↦ by
      dsimp [q]; push_cast; exact (one_div _).symm
  have hq_Ioo : ∀ m : ℕ, (q m : ℝ) ∈ Ioo (0 : ℝ) 1 := fun m ↦ by
    dsimp [q]; push_cast
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  have hr_Ioo : ∀ m : ℕ, (r m : ℝ) ∈ Ioo (0 : ℝ) 1 := fun m ↦ by
    dsimp [r]; push_cast
    have hlt1 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hpos : 0 < 1 / ((m : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have h1mr_lim : Tendsto (fun m : ℕ ↦ 1 - (r m : ℝ)) atTop (𝓝 0) := by
    refine hqm_lim.congr fun m ↦ ?_
    dsimp [q, r]; push_cast; ring_nf
  refine ⟨?_, ?_⟩
  · rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff, tendsto_pi_nhds]
    intro n
    set fn : ℝ := Int.fract ((n : ℝ) * α)
    set δn : ℝ := if fn < α then min (1 - fn) (α - fn) else 1 - fn
    have hδn_pos : 0 < δn := by
      dsimp [δn]; split_ifs with hlt
      · exact lt_min (by linarith [Int.fract_lt_one ((n : ℝ) * α)]) (by linarith)
      · linarith [Int.fract_lt_one ((n : ℝ) * α)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hqm_lim.eventually (gt_mem_nhds hδn_pos)] with m hm_lt
    symm
    change sturmianCircleLower α ((q m : ℝ) : AddCircle (1 : ℝ)) n =
      sturmianCircleLower α ((0 : ℝ) : AddCircle (1 : ℝ)) n
    rw [sturmianCircleLower_coe, sturmianCircleLower_coe, sturmianSeq_apply,
      sturmianSeq_apply, zero_add]
    have hqm_pos : 0 < (q m : ℝ) := (hq_Ioo m).1
    have hlt1 : (q m : ℝ) < 1 - fn := by
      dsimp [δn] at hm_lt; split_ifs at hm_lt with hlt
      · exact lt_of_lt_of_le hm_lt (min_le_left _ _)
      · exact hm_lt
    have hfr_eq : Int.fract ((q m : ℝ) + (n : ℝ) * α) = (q m : ℝ) + fn := by
      refine Int.fract_eq_iff.mpr ⟨by linarith [Int.fract_nonneg ((n : ℝ) * α)],
        by linarith, ⟨⌊(n : ℝ) * α⌋, ?_⟩⟩
      dsimp [fn]; linarith [Int.fract_add_floor ((n : ℝ) * α)]
    rw [hfr_eq]
    by_cases hlt : fn < α
    · have hlt_a : (q m : ℝ) < α - fn := by
        dsimp [δn] at hm_lt; rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim] at hm_lt
        exact lt_of_lt_of_le hm_lt (min_le_right _ _)
      simp [fn, hlt, show (q m : ℝ) + fn < α by linarith]
    · have hge : α ≤ fn := not_lt.mp hlt
      simp [fn, hlt, show ¬ ((q m : ℝ) + fn < α) by linarith]
  · rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff, tendsto_pi_nhds]
    intro n
    set fn : ℝ := Int.fract ((n : ℝ) * α)
    set δn : ℝ := if h0 : fn = 0 then 1 - α else if fn ≤ α then fn / 2 else (fn - α) / 2
    have hδn_pos : 0 < δn := by
      dsimp [δn]; split_ifs with h0 hle
      · linarith [hα.2]
      · have hpos : 0 < fn := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
        linarith
      · push Not at hle; linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1mr_lim.eventually (gt_mem_nhds hδn_pos)] with m hm_lt
    symm
    change sturmianCircleUpper α ((r m : ℝ) : AddCircle (1 : ℝ)) n =
      sturmianCircleUpper α ((0 : ℝ) : AddCircle (1 : ℝ)) n
    rw [sturmianCircleUpper_coe, sturmianCircleUpper_coe, sturmianUpperSeq_apply,
      sturmianUpperSeq_apply, zero_add]
    set εm : ℝ := 1 - (r m : ℝ)
    have hεm_pos : 0 < εm := by dsimp [εm]; linarith [(hr_Ioo m).2]
    by_cases h0 : fn = 0
    · have hε_lt : εm < 1 - α := by simpa [δn, h0] using hm_lt
      have hfr : Int.fract ((r m : ℝ) + (n : ℝ) * α) = 1 - εm := by
        have hfl : (n : ℝ) * α = (⌊(n : ℝ) * α⌋ : ℝ) := by
          linarith [Int.fract_add_floor ((n : ℝ) * α), h0]
        rw [hfl, Int.fract_add_intCast]
        refine Int.fract_eq_iff.mpr ⟨by dsimp [εm]; linarith [(hr_Ioo m).1],
          by linarith, ⟨0, by dsimp [εm]; ring⟩⟩
      simp [fn, h0, hfr, not_le.mpr (show α < 1 - εm by linarith)]
    · by_cases hle : fn ≤ α
      · have hε_lt : εm < fn / 2 := by simpa [δn, h0, hle] using hm_lt
        have hfn_pos : 0 < fn := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
        have hfr : Int.fract ((r m : ℝ) + (n : ℝ) * α) = fn - εm := by
          refine Int.fract_eq_iff.mpr ⟨by linarith,
            by linarith [Int.fract_lt_one ((n : ℝ) * α)], ⟨⌊(n : ℝ) * α⌋ + 1, ?_⟩⟩
          dsimp [fn, εm]; have hf := Int.fract_add_floor ((n : ℝ) * α); push_cast; linarith
        simp [fn, hfr, hfn_pos, hle, show 0 < fn - εm by linarith, show fn - εm ≤ α by linarith]
      · have hε_lt : εm < (fn - α) / 2 := by simpa [δn, h0, hle] using hm_lt
        push Not at hle
        have hfr : Int.fract ((r m : ℝ) + (n : ℝ) * α) = fn - εm := by
          refine Int.fract_eq_iff.mpr ⟨by linarith [hα.1],
            by linarith [Int.fract_lt_one ((n : ℝ) * α)], ⟨⌊(n : ℝ) * α⌋ + 1, ?_⟩⟩
          dsimp [fn, εm]; have hf := Int.fract_add_floor ((n : ℝ) * α); push_cast; linarith
        simp [fn, hfr, not_le.mpr hle, not_le.mpr (show α < fn - εm by linarith)]

/-- **Expansive Factor Rigidity of Sturmian Subshifts**:
if `α ∈ (0, 1)` is irrational, `(Y, f)` is an infinite compact metric two-sided expansive
homeomorphism, and `π : sturmianSubshift α → Y` is a continuous surjective factor map intertwining
the unit left shift with `f`, then `π` itself is bijective. -/
theorem bijective_of_factor_sturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Infinite Y]
    {f : Y ≃ₜ Y} (hexp : IsTwoSidedExpansive f) {π : sturmianSubshift α → Y}
    (hπ_cont : Continuous π) (hπ_surj : Surjective π)
    (hπ_semi : Semiconj π ((sturmianSubshift α).restrictShift (1 : ℤ)) ⇑f) :
    Bijective π := by
  refine ⟨?_, hπ_surj⟩
  let G := AddCircle (1 : ℝ)
  let ρ : sturmianSubshift α → G := sturmianPhaseMap α
  have hρ_cont : Continuous ρ := continuous_sturmianPhaseMap hα hα_irr
  have hρ_surj : Surjective ρ := surjective_sturmianPhaseMap hα hα_irr
  have hρ_semi : Semiconj ρ ((sturmianSubshift α).restrictShift (1 : ℤ)) ((α : G) + ·) :=
    semiconj_sturmianPhaseMap hα hα_irr
  have ha_dense : DenseRange (fun k : ℤ ↦ k • (α : G)) := by
    rw [AddCircle.denseRange_zsmul_coe_iff, div_one]; exact hα_irr
  let K : Set (sturmianSubshift α × sturmianSubshift α) := {q | π q.1 = π q.2}
  have hK_closed : IsClosed K :=
    isClosed_eq (hπ_cont.comp continuous_fst) (hπ_cont.comp continuous_snd)
  let Φ : sturmianSubshift α × sturmianSubshift α → G × G := Prod.map ρ ρ
  let R : Set (G × G) := Φ '' K
  have hR_closed : IsClosed R := (hK_closed.isCompact.image (hρ_cont.prodMap hρ_cont)).isClosed
  have hR_refl : ∀ t : G, (t, t) ∈ R := fun t ↦ by
    obtain ⟨z, rfl⟩ := hρ_surj t; exact ⟨(z, z), rfl, rfl⟩
  have hR_symm : ∀ {t₁ t₂ : G}, (t₁, t₂) ∈ R → (t₂, t₁) ∈ R := by
    rintro t₁ t₂ ⟨⟨z₁, z₂⟩, hπeq, hΦeq⟩
    exact ⟨(z₂, z₁), hπeq.symm,
      Prod.ext (congrArg Prod.snd hΦeq) (congrArg Prod.fst hΦeq)⟩
  have hR_shift_int : ∀ (k : ℤ) {t₁ t₂ : G}, (t₁, t₂) ∈ R →
      (t₁ + k • (α : G), t₂ + k • (α : G)) ∈ R := by
    intro k t₁ t₂ ⟨⟨z₁, z₂⟩, hπeq, hΦeq⟩
    have hz₁_ρ : ρ z₁ = t₁ := congrArg Prod.fst hΦeq
    have hz₂_ρ : ρ z₂ = t₂ := congrArg Prod.snd hΦeq
    refine ⟨((sturmianSubshift α).restrictShift k z₁,
      (sturmianSubshift α).restrictShift k z₂), ?_, ?_⟩
    · dsimp [K]
      rw [semiconj_restrictShift_int hπ_semi k z₁, semiconj_restrictShift_int hπ_semi k z₂]
      exact congrArg ⇑(f ^ k) hπeq
    · have hρ_k : ∀ z : sturmianSubshift α,
          ρ ((sturmianSubshift α).restrictShift k z) = ρ z + k • (α : G) := by
        intro z
        rcases sturmianPhaseMap_spec hα hα_irr z with h | h
        · have hz' : (sturmianSubshift α).restrictShift k z =
              ⟨sturmianCircleLower α (ρ z + k • (α : G)),
                sturmianCircleLower_mem_sturmianSubshift hα_irr _⟩ := by
            apply Subtype.ext; change shift k z.val = _; rw [h, sturmianCircleLower_shift]
          rw [hz']; exact sturmianPhaseMap_lower hα hα_irr _
        · have hz' : (sturmianSubshift α).restrictShift k z =
              ⟨sturmianCircleUpper α (ρ z + k • (α : G)),
                sturmianCircleUpper_mem_sturmianSubshift hα hα_irr _⟩ := by
            apply Subtype.ext; change shift k z.val = _; rw [h, sturmianCircleUpper_shift]
          rw [hz']; exact sturmianPhaseMap_upper hα hα_irr _
      exact Prod.ext ((hρ_k z₁).trans (by rw [hz₁_ρ])) ((hρ_k z₂).trans (by rw [hz₂_ρ]))
  have hR_shift : ∀ (g : G) {t₁ t₂ : G}, (t₁, t₂) ∈ R → (t₁ + g, t₂ + g) ∈ R := by
    intro g t₁ t₂ hmem
    have hcl : g ∈ closure (Set.range fun k : ℤ ↦ k • (α : G)) := ha_dense.closure_eq ▸ mem_univ g
    let ψ : G → G × G := fun u ↦ (t₁ + u, t₂ + u)
    have hψ_cont : Continuous ψ :=
      (continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id)
    have hsub : Set.range (fun k : ℤ ↦ k • (α : G)) ⊆ ψ ⁻¹' R := by
      rintro _ ⟨k, rfl⟩; exact hR_shift_int k hmem
    exact closure_minimal hsub (hR_closed.preimage hψ_cont) hcl
  have hR_trans_off_orbit : ∀ {t₁ u t₂ : G}, u ∉ AddSubgroup.zmultiples (α : G) →
      (t₁, u) ∈ R → (u, t₂) ∈ R → (t₁, t₂) ∈ R := by
    rintro t₁ u t₂ hu ⟨⟨z₁, w₁⟩, hπ1, hΦ1⟩ ⟨⟨w₂, z₂⟩, hπ2, hΦ2⟩
    have hz₁_ρ : ρ z₁ = t₁ := congrArg Prod.fst hΦ1
    have hw₁_ρ : ρ w₁ = u := congrArg Prod.snd hΦ1
    have hw₂_ρ : ρ w₂ = u := congrArg Prod.fst hΦ2
    have hz₂_ρ : ρ z₂ = t₂ := congrArg Prod.snd hΦ2
    have hw_eq : w₁ = w₂ :=
      subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples hα hα_irr hu hw₁_ρ hw₂_ρ
    subst hw_eq
    exact ⟨(z₁, z₂), hπ1.trans hπ2, Prod.ext hz₁_ρ hz₂_ρ⟩
  have hH_trans : ∀ {h₁ h₂ : G}, (0, h₁) ∈ R → (0, h₂) ∈ R → (0, h₁ + h₂) ∈ R := by
    intro h₁ h₂ hh₁ hh₂
    have hex_s : ∃ s : G, s + h₁ ∉ AddSubgroup.zmultiples (α : G) := by
      by_contra hall; push Not at hall
      have hG_cnt : (Set.univ : Set G).Countable := by
        have hcnt_orb : (AddSubgroup.zmultiples (α : G) : Set G).Countable := by
          rw [AddSubgroup.coe_zmultiples]; exact Set.countable_range _
        have hsub : (Set.univ : Set G) ⊆ (fun x : G ↦ x - h₁) ''
            (AddSubgroup.zmultiples (α : G) : Set G) := fun s _ ↦
          ⟨s + h₁, hall s, add_sub_cancel_right s h₁⟩
        exact (hcnt_orb.image _).mono hsub
      have hzero := haarAddCircle_countable_eq_zero hG_cnt
      rw [measure_univ] at hzero
      exact one_ne_zero hzero
    obtain ⟨s, hs_not⟩ := hex_s
    have h1 : (s, s + h₁) ∈ R := by
      have h := hR_shift s hh₁; rwa [zero_add, add_comm h₁ s] at h
    have h2 : (s + h₁, s + (h₁ + h₂)) ∈ R := by
      have h := hR_shift (s + h₁) hh₂; rwa [zero_add, add_comm h₂ (s + h₁), add_assoc] at h
    have h3 : (s, s + (h₁ + h₂)) ∈ R := hR_trans_off_orbit hs_not h1 h2
    have h4 := hR_shift (-s) h3
    rwa [add_neg_cancel, show s + (h₁ + h₂) + -s = h₁ + h₂ by abel] at h4
  let H : AddSubgroup G :=
    { carrier := {h : G | (0, h) ∈ R}
      zero_mem' := hR_refl 0
      add_mem' := fun hh₁ hh₂ ↦ hH_trans hh₁ hh₂
      neg_mem' := fun {h} hh ↦ by
        have h1 := hR_shift (-h) hh
        rw [zero_add, add_neg_cancel] at h1
        exact hR_symm h1 }
  have hH_closed : IsClosed (H : Set G) :=
    hR_closed.preimage (continuous_const.prodMk continuous_id)
  let z_pos : sturmianSubshift α :=
    ⟨sturmianCircleLower α 0, sturmianCircleLower_mem_sturmianSubshift hα_irr 0⟩
  let z_neg : sturmianSubshift α :=
    ⟨sturmianCircleUpper α 0, sturmianCircleUpper_mem_sturmianSubshift hα hα_irr 0⟩
  have hcollapse_implies_factors : π z_pos = π z_neg →
      ∃ ψ : G → Y, Continuous ψ ∧ ψ ∘ ρ = π := by
    intro hcoll
    have hconst_fib : ∀ z₁ z₂ : sturmianSubshift α, ρ z₁ = ρ z₂ → π z₁ = π z₂ := by
      intro z₁ z₂ hρeq
      by_cases horb : ρ z₁ ∈ AddSubgroup.zmultiples (α : G)
      · rcases AddSubgroup.mem_zmultiples_iff.mp horb with ⟨k, hk⟩
        have hpair := sturmianCircle_shift_orbit_eq_pair hα hα_irr k
        have hz₁_mem : z₁ ∈ ρ ⁻¹' {k • (α : G)} := by simp [ρ, ← hk]
        have hz₂_mem : z₂ ∈ ρ ⁻¹' {k • (α : G)} := by simp [ρ, ← hρeq, ← hk]
        rw [hpair] at hz₁_mem hz₂_mem
        have hπ_k_eq : π ((sturmianSubshift α).restrictShift k z_pos) =
            π ((sturmianSubshift α).restrictShift k z_neg) := by
          rw [semiconj_restrictShift_int hπ_semi k z_pos,
            semiconj_restrictShift_int hπ_semi k z_neg, hcoll]
        rcases hz₁_mem with rfl | rfl <;> rcases hz₂_mem with rfl | rfl
        · rfl
        · exact hπ_k_eq
        · exact hπ_k_eq.symm
        · rfl
      · exact congrArg π (subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples
          hα hα_irr horb rfl hρeq.symm)
    have hρ_quot : Topology.IsQuotientMap ρ := hρ_cont.isClosedMap.isQuotientMap hρ_cont hρ_surj
    let ψ : G → Y := fun t ↦ π (Classical.choose (hρ_surj t))
    have hψ_comp : ψ ∘ ρ = π := funext fun z ↦
      hconst_fib _ z (Classical.choose_spec (hρ_surj (ρ z)))
    exact ⟨ψ, hρ_quot.continuous_iff.mpr (hψ_comp ▸ hπ_cont), hψ_comp⟩
  have hH_not_dense : ¬ Dense (H : Set G) := by
    intro hd
    have hH_univ : ∀ h : G, (0, h) ∈ R := fun h ↦ by
      have hmem : h ∈ (H : Set G) := (hH_closed.closure_eq ▸ hd.closure_eq) ▸ mem_univ h
      exact hmem
    have hhalf_not : (((1 / 2 : ℚ) : ℝ) : G) ∉ AddSubgroup.zmultiples (α : G) :=
      rational_not_mem_zmultiples_irrational hα_irr (1 / 2) ⟨by norm_num, by norm_num⟩
    set th : G := (((1 / 2 : ℚ) : ℝ) : G)
    obtain ⟨w, hw_ρ⟩ := hρ_surj th
    have htha_not : th + (α : G) ∉ AddSubgroup.zmultiples (α : G) := fun hmem ↦
      hhalf_not (by
        have hs := AddSubgroup.sub_mem _ hmem (AddSubgroup.mem_zmultiples (α : G))
        rwa [add_sub_cancel_right] at hs)
    have h12_shift : (th, th + (α : G)) ∈ R := by
      have h0a := hR_shift th (hH_univ (α : G))
      rwa [zero_add, add_comm (α : G) th] at h0a
    rcases h12_shift with ⟨⟨u₁, u₂⟩, hπ_u, hΦ_u⟩
    have hu1_eq : u₁ = w :=
      subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples hα hα_irr hhalf_not
        (congrArg Prod.fst hΦ_u) hw_ρ
    have hu2_eq : u₂ = (sturmianSubshift α).restrictShift (1 : ℤ) w :=
      subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples hα hα_irr htha_not
        (congrArg Prod.snd hΦ_u) ((hρ_semi w).trans (by rw [hw_ρ, add_comm]))
    have hfw : f (π w) = π w := by rw [← hπ_semi w, ← hu2_eq, ← hπ_u, hu1_eq]
    let M : Set (sturmianSubshift α) := π ⁻¹' {π w}
    have hM_univ : M = Set.univ :=
      (isMinimalSubset_sturmianSubshift hα hα_irr).eq_of_subset
        (subset_univ M) ⟨w, rfl⟩ (isClosed_singleton.preimage hπ_cont)
        (fun u hu ↦ by
          change π ((sturmianSubshift α).restrictShift 1 u) = π w
          rw [hπ_semi u, show π u = π w from hu, hfw])
    have hsub_Y : Subsingleton Y := ⟨fun y₁ y₂ ↦ by
      obtain ⟨z₁, rfl⟩ := hπ_surj y₁; obtain ⟨z₂, rfl⟩ := hπ_surj y₂
      have h1 : z₁ ∈ M := hM_univ.symm ▸ mem_univ z₁
      have h2 : z₂ ∈ M := hM_univ.symm ▸ mem_univ z₂
      exact (show π z₁ = π w from h1).trans (show π z₂ = π w from h2).symm⟩
    exact not_subsingleton Y hsub_Y
  have hex_cyc : ∃ k : ℕ, 0 < k ∧ H = AddSubgroup.zmultiples (((1 / (k : ℝ) : ℝ) : G)) := by
    have hnot := (@AddCircle.dense_addSubgroup_iff_ne_zmultiples 1 ⟨one_pos⟩ H).not.mp hH_not_dense
    push Not at hnot
    rcases hnot with ⟨a₀, ha₀_ord_ne, hH_eq⟩
    by_cases ha₀_zero : a₀ = 0
    · refine ⟨1, one_pos, ?_⟩; rw [hH_eq, ha₀_zero]; simp [AddCircle.coe_period (1 : ℝ)]
    · set k : ℕ := addOrderOf a₀
      have hk_pos : 0 < k := Nat.pos_of_ne_zero ha₀_ord_ne
      obtain ⟨m, hcop, _, hm_eq⟩ :=
        AddCircle.exists_gcd_eq_one_of_isOfFinAddOrder (addOrderOf_pos_iff.mp hk_pos)
      rw [mul_one] at hm_eq
      refine ⟨k, hk_pos, ?_⟩
      rw [hH_eq]
      apply le_antisymm
      · rw [AddSubgroup.zmultiples_le]
        have ha₀_smul : a₀ = m • (((1 / (k : ℝ) : ℝ) : G)) := by
          rw [← hm_eq, ← AddCircle.coe_nsmul, _root_.nsmul_eq_mul]; congr 1; ring
        rw [ha₀_smul]
        exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) m
      · rw [AddSubgroup.zmultiples_le]
        have hbez : ((m : ℤ).gcd (k : ℤ) : ℤ) = 1 := by
          rw [Int.gcd_natCast_natCast, hcop, Nat.cast_one]
        have hg := Int.gcd_eq_gcd_ab (m : ℤ) (k : ℤ)
        rw [hbez] at hg
        set u : ℤ := Int.gcdA (m : ℤ) (k : ℤ)
        set v : ℤ := Int.gcdB (m : ℤ) (k : ℤ)
        have huv : (m : ℝ) * (u : ℝ) + (k : ℝ) * (v : ℝ) = 1 := by exact_mod_cast hg.symm
        have h1k_eq : (((1 / (k : ℝ) : ℝ) : G)) = u • a₀ := by
          rw [← hm_eq, ← AddCircle.coe_zsmul, zsmul_eq_mul]
          have hsub : ((1 / (k : ℝ) - (u : ℝ) * ((m : ℝ) / (k : ℝ)) : ℝ) : G) = 0 := by
            rw [AddCircle.coe_eq_zero_iff]
            refine ⟨v, ?_⟩
            rw [zsmul_one]
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
            field_simp [hk_ne]; linarith
          exact sub_eq_zero.mp (by rwa [← AddCircle.coe_sub])
        rw [h1k_eq]
        exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) u
  obtain ⟨k, hk_pos, hH_eq⟩ := hex_cyc
  have hk_eq_one_and_sep : k = 1 ∧ π z_pos ≠ π z_neg := by
    by_contra hbad
    have hcoll : π z_pos = π z_neg := by
      by_cases hk1 : k = 1
      · exact not_ne_iff.mp (fun hne ↦ hbad ⟨hk1, hne⟩)
      · have hk_ge2 : 2 ≤ k := by omega
        have h1k_Ioo : ((1 / (k : ℚ) : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
          push_cast
          exact ⟨by positivity, by rw [div_lt_one (by positivity)]; exact_mod_cast hk_ge2⟩
        have h1k_not : (((1 / (k : ℝ) : ℝ) : G)) ∉ AddSubgroup.zmultiples (α : G) := by
          have h := rational_not_mem_zmultiples_irrational hα_irr (1 / (k : ℚ)) h1k_Ioo
          simpa using h
        have h1k_memH : ((0 : G), (((1 / (k : ℝ) : ℝ) : G))) ∈ R := by
          change (((1 / (k : ℝ) : ℝ) : G)) ∈ H
          rw [hH_eq]; exact AddSubgroup.mem_zmultiples _
        obtain ⟨w, hw_ρ⟩ := hρ_surj (((1 / (k : ℝ) : ℝ) : G))
        obtain ⟨hlim_q, hlim_r⟩ := tendsto_sturmian_zero_pos_neg hα hα_irr
        let q : ℕ → ℚ := fun m ↦ 1 / ((m : ℚ) + 2)
        let r : ℕ → ℚ := fun m ↦ 1 - 1 / ((m : ℚ) + 2)
        have hq_Ioo : ∀ m : ℕ, (q m : ℝ) ∈ Ioo (0 : ℝ) 1 := fun m ↦ by
          dsimp [q]; push_cast
          exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
        have hr_Ioo : ∀ m : ℕ, (r m : ℝ) ∈ Ioo (0 : ℝ) 1 := fun m ↦ by
          dsimp [r]; push_cast
          have hlt1 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
          have hpos : 0 < 1 / ((m : ℝ) + 2) := by positivity
          exact ⟨by linarith, by linarith⟩
        have hqm_lim : Tendsto (fun m : ℕ ↦ (q m : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          exact (tendsto_inv_atTop_zero.comp h1).congr fun m ↦ by
            dsimp [q]; push_cast; exact (one_div _).symm
        have hpos_eq : π z_pos = π w := by
          have hR_m : ∀ m : ℕ,
              (((q m : ℝ) : G), ((q m : ℝ) : G) + ((1 / (k : ℝ) : ℝ) : G)) ∈ R :=
            fun m ↦ by
              have h := hR_shift ((q m : ℝ) : G) h1k_memH
              rwa [zero_add, add_comm (((1 / (k : ℝ) : ℝ) : G))] at h
          choose uv huv_K huv_Φ using hR_m
          have hu_eq : ∀ m : ℕ, (uv m).1 =
              ⟨sturmianCircleLower α ((q m : ℝ) : G),
                sturmianCircleLower_mem_sturmianSubshift hα_irr _⟩ := fun m ↦
            subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples hα hα_irr
              (rational_not_mem_zmultiples_irrational hα_irr (q m) (hq_Ioo m))
              (congrArg Prod.fst (huv_Φ m)) (sturmianPhaseMap_lower hα hα_irr _)
          obtain ⟨v_lim, _, φ, hφ_mono, hv_lim⟩ :=
            isCompact_univ.tendsto_subseq fun m ↦ mem_univ (uv m).2
          have hρv_lim : Tendsto (fun m ↦ ρ ((uv (φ m)).2)) atTop (𝓝 (ρ v_lim)) :=
            (hρ_cont.tendsto v_lim).comp hv_lim
          have hρv_target : Tendsto (fun m ↦ ρ ((uv (φ m)).2)) atTop
              (𝓝 (((1 / (k : ℝ) : ℝ) : G))) := by
            rw [show (fun m ↦ ρ ((uv (φ m)).2)) =
                fun m ↦ ((q (φ m) : ℝ) : G) + ((1 / (k : ℝ) : ℝ) : G) from
                funext fun m ↦ congrArg Prod.snd (huv_Φ (φ m))]
            have hcoe0 : Tendsto (fun m ↦ ((q (φ m) : ℝ) : G)) atTop (𝓝 (0 : G)) := by
              rw [← AddCircle.coe_zero (1 : ℝ)]
              exact (QuotientAddGroup.continuous_mk.tendsto 0).comp
                (hqm_lim.comp hφ_mono.tendsto_atTop)
            simpa only [zero_add] using hcoe0.add tendsto_const_nhds
          have hv_eq_w : v_lim = w :=
            subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples hα hα_irr h1k_not
              (tendsto_nhds_unique hρv_lim hρv_target) hw_ρ
          subst hv_eq_w
          have hu_lim : Tendsto (fun m ↦ (uv m).1) atTop (𝓝 z_pos) :=
            hlim_q.congr fun m ↦ (hu_eq m).symm
          have hπu := (hπ_cont.tendsto z_pos).comp (hu_lim.comp hφ_mono.tendsto_atTop)
          have hπv := ((hπ_cont.tendsto v_lim).comp hv_lim).congr fun m ↦
            ((huv_K (φ m)) : π (uv (φ m)).1 = π (uv (φ m)).2).symm
          exact tendsto_nhds_unique hπu hπv
        have hneg_eq : π z_neg = π w := by
          have hR_m : ∀ m : ℕ,
              (((r m : ℝ) : G), ((r m : ℝ) : G) + ((1 / (k : ℝ) : ℝ) : G)) ∈ R :=
            fun m ↦ by
              have h := hR_shift ((r m : ℝ) : G) h1k_memH
              rwa [zero_add, add_comm (((1 / (k : ℝ) : ℝ) : G))] at h
          choose uv huv_K huv_Φ using hR_m
          have hu_eq : ∀ m : ℕ, (uv m).1 =
              ⟨sturmianCircleUpper α ((r m : ℝ) : G),
                sturmianCircleUpper_mem_sturmianSubshift hα hα_irr _⟩ := fun m ↦
            subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples hα hα_irr
              (rational_not_mem_zmultiples_irrational hα_irr (r m) (hr_Ioo m))
              (congrArg Prod.fst (huv_Φ m)) (sturmianPhaseMap_upper hα hα_irr _)
          obtain ⟨v_lim, _, φ, hφ_mono, hv_lim⟩ :=
            isCompact_univ.tendsto_subseq fun m ↦ mem_univ (uv m).2
          have hρv_lim : Tendsto (fun m ↦ ρ ((uv (φ m)).2)) atTop (𝓝 (ρ v_lim)) :=
            (hρ_cont.tendsto v_lim).comp hv_lim
          have hρv_target : Tendsto (fun m ↦ ρ ((uv (φ m)).2)) atTop
              (𝓝 (((1 / (k : ℝ) : ℝ) : G))) := by
            rw [show (fun m ↦ ρ ((uv (φ m)).2)) =
                fun m ↦ ((r (φ m) : ℝ) : G) + ((1 / (k : ℝ) : ℝ) : G) from
                funext fun m ↦ congrArg Prod.snd (huv_Φ (φ m))]
            have hcoe0 : Tendsto (fun m ↦ ((r (φ m) : ℝ) : G)) atTop (𝓝 (0 : G)) := by
              have hrm_lim : Tendsto (fun m : ℕ ↦ (r (φ m) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
                have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
                  (hqm_lim.comp hφ_mono.tendsto_atTop)
                exact (by simpa using h : Tendsto _ atTop (𝓝 (1 : ℝ))).congr fun m ↦ by
                  dsimp [r, q]; push_cast; rfl
              rw [← AddCircle.coe_period (1 : ℝ)]
              exact (QuotientAddGroup.continuous_mk.tendsto 1).comp hrm_lim
            simpa only [zero_add] using hcoe0.add tendsto_const_nhds
          have hv_eq_w : v_lim = w :=
            subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples hα hα_irr h1k_not
              (tendsto_nhds_unique hρv_lim hρv_target) hw_ρ
          subst hv_eq_w
          have hu_lim : Tendsto (fun m ↦ (uv m).1) atTop (𝓝 z_neg) :=
            hlim_r.congr fun m ↦ (hu_eq m).symm
          have hπu := (hπ_cont.tendsto z_neg).comp (hu_lim.comp hφ_mono.tendsto_atTop)
          have hπv := ((hπ_cont.tendsto v_lim).comp hv_lim).congr fun m ↦
            ((huv_K (φ m)) : π (uv (φ m)).1 = π (uv (φ m)).2).symm
          exact tendsto_nhds_unique hπu hπv
        exact hpos_eq.trans hneg_eq.symm
    obtain ⟨ψ, hψ_cont, hψ_comp⟩ := hcollapse_implies_factors hcoll
    have hψ_surj : Surjective ψ := fun y ↦ by
      obtain ⟨z, rfl⟩ := hπ_surj y; exact ⟨ρ z, congrFun hψ_comp z⟩
    have hψ_iff : ∀ t₁ t₂ : G, ψ t₁ = ψ t₂ ↔ t₂ - t₁ ∈ H := by
      intro t₁ t₂
      constructor
      · intro hEq
        obtain ⟨z₁, rfl⟩ := hρ_surj t₁; obtain ⟨z₂, rfl⟩ := hρ_surj t₂
        have hπ_eq : π z₁ = π z₂ :=
          (congrFun hψ_comp z₁).symm.trans (hEq.trans (congrFun hψ_comp z₂))
        have hmemR : (ρ z₁, ρ z₂) ∈ R := ⟨(z₁, z₂), hπ_eq, rfl⟩
        change (0, ρ z₂ - ρ z₁) ∈ R
        have h1 := hR_shift (-ρ z₁) hmemR
        rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
      · intro hmemH
        have hmemR : (t₁, t₂) ∈ R := by
          have h1 := hR_shift t₁ hmemH
          rwa [zero_add, show t₂ - t₁ + t₁ = t₂ by abel] at h1
        rcases hmemR with ⟨⟨z₁, z₂⟩, hπ_eq, hΦeq⟩
        have hz₁_ρ : ρ z₁ = t₁ := congrArg Prod.fst hΦeq
        have hz₂_ρ : ρ z₂ = t₂ := congrArg Prod.snd hΦeq
        rw [← hz₁_ρ, ← hz₂_ρ]
        exact (congrFun hψ_comp z₁).trans (hπ_eq.trans (congrFun hψ_comp z₂).symm)
    let mk_hom : G →+ G := nsmulAddMonoidHom k
    have hmk_cont : Continuous mk_hom := continuous_nsmul k
    have hmk_surj : Surjective mk_hom := fun t ↦ by
      rcases QuotientAddGroup.mk_surjective t with ⟨x, rfl⟩
      refine ⟨((x / (k : ℝ) : ℝ) : G), ?_⟩
      change k • ((x / (k : ℝ) : ℝ) : G) = (x : G)
      rw [← AddCircle.coe_nsmul, _root_.nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk_pos.ne')]
    have hmk_ker : ∀ t : G, mk_hom t = 0 ↔ t ∈ H := by
      intro t
      rw [hH_eq]
      change k • t = 0 ↔ t ∈ AddSubgroup.zmultiples (((1 / (k : ℝ) : ℝ) : G))
      rw [AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) hk_pos]
      constructor
      · rintro ⟨m, _, rfl⟩
        rw [mul_one, show (m : ℝ) / (k : ℝ) = (m : ℤ) • (1 / (k : ℝ)) by
          rw [zsmul_eq_mul, Int.cast_natCast]; ring, AddCircle.coe_zsmul]
        exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) (m : ℤ)
      · intro hmem
        rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨n, rfl⟩
        rw [← AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) hk_pos,
          ← AddCircle.coe_zsmul, ← AddCircle.coe_nsmul, zsmul_eq_mul, _root_.nsmul_eq_mul,
          AddCircle.coe_eq_zero_iff]
        refine ⟨n, ?_⟩
        rw [zsmul_one]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        field_simp [hk_ne]
    have hmk_iff : ∀ t₁ t₂ : G, mk_hom t₁ = mk_hom t₂ ↔ t₂ - t₁ ∈ H := by
      intro t₁ t₂
      rw [eq_comm, ← sub_eq_zero, ← map_sub, hmk_ker]
    have hmk_quot : Topology.IsQuotientMap mk_hom :=
      hmk_cont.isClosedMap.isQuotientMap hmk_cont hmk_surj
    let φ : G → Y := fun u ↦ ψ (Classical.choose (hmk_surj u))
    have hφ_comp : φ ∘ mk_hom = ψ := funext fun t ↦
      (hψ_iff _ t).mpr ((hmk_iff _ t).mp (Classical.choose_spec (hmk_surj (mk_hom t))))
    have hφ_cont : Continuous φ := hmk_quot.continuous_iff.mpr (hφ_comp ▸ hψ_cont)
    have hφ_surj : Surjective φ := fun y ↦ by
      obtain ⟨t, rfl⟩ := hψ_surj y; exact ⟨mk_hom t, congrFun hφ_comp t⟩
    have hφ_inj : Injective φ := by
      intro u₁ u₂ hEq
      set t₁ := Classical.choose (hmk_surj u₁)
      set t₂ := Classical.choose (hmk_surj u₂)
      rw [← Classical.choose_spec (hmk_surj u₁), ← Classical.choose_spec (hmk_surj u₂)]
      exact (hmk_iff t₁ t₂).mpr ((hψ_iff t₁ t₂).mp hEq)
    let e_GY : G ≃ₜ Y :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩) hφ_cont
    let β : G := mk_hom (α : G)
    have he_semi : Semiconj e_GY (Homeomorph.addLeft β) f := by
      intro u
      obtain ⟨t, rfl⟩ := hmk_surj u
      obtain ⟨z, rfl⟩ := hρ_surj t
      have he_apply : ∀ w : sturmianSubshift α, e_GY (mk_hom (ρ w)) = π w := fun w ↦ by
        change (φ ∘ mk_hom) (ρ w) = π w
        rw [hφ_comp]; exact congrFun hψ_comp w
      have hstep : (Homeomorph.addLeft β) (mk_hom (ρ z)) =
          mk_hom (ρ ((sturmianSubshift α).restrictShift (1 : ℤ) z)) := by
        change β + mk_hom (ρ z) = mk_hom (ρ ((sturmianSubshift α).restrictShift (1 : ℤ) z))
        rw [hρ_semi z, map_add]
      rw [hstep, he_apply, he_apply, hπ_semi z]
    exact not_isTwoSidedExpansive_addLeft_addCircle β
      ((isTwoSidedExpansive_iff_of_homeomorph_compactSpace he_semi).mpr hexp)
  obtain ⟨hk1, hsep0⟩ := hk_eq_one_and_sep
  have hH_bot : (H : Set G) = {0} := by
    rw [hH_eq, hk1]; simp [AddCircle.coe_period (1 : ℝ)]
  intro z₁ z₂ hπ_eq
  have hρ_eq : ρ z₁ = ρ z₂ := by
    have hmemR : (ρ z₁, ρ z₂) ∈ R := ⟨(z₁, z₂), hπ_eq, rfl⟩
    have hmemH : ρ z₂ - ρ z₁ ∈ (H : Set G) := by
      change (0, ρ z₂ - ρ z₁) ∈ R
      have h1 := hR_shift (-ρ z₁) hmemR
      rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
    rw [hH_bot, mem_singleton_iff, sub_eq_zero] at hmemH
    exact hmemH.symm
  by_cases horb : ρ z₁ ∈ AddSubgroup.zmultiples (α : G)
  · rcases AddSubgroup.mem_zmultiples_iff.mp horb with ⟨m, hm⟩
    have hpair := sturmianCircle_shift_orbit_eq_pair hα hα_irr m
    have hz₁_mem : z₁ ∈ ρ ⁻¹' {m • (α : G)} := by simp [ρ, ← hm]
    have hz₂_mem : z₂ ∈ ρ ⁻¹' {m • (α : G)} := by simp [ρ, ← hρ_eq, ← hm]
    rw [hpair] at hz₁_mem hz₂_mem
    have hsep_m : π ((sturmianSubshift α).restrictShift m z_pos) ≠
        π ((sturmianSubshift α).restrictShift m z_neg) := by
      rw [semiconj_restrictShift_int hπ_semi m z_pos,
        semiconj_restrictShift_int hπ_semi m z_neg]
      exact fun hEq ↦ hsep0 ((f ^ m).injective hEq)
    rcases hz₁_mem with rfl | rfl <;> rcases hz₂_mem with rfl | rfl
    · rfl
    · exact False.elim (hsep_m hπ_eq)
    · exact False.elim (hsep_m hπ_eq.symm)
    · rfl
  · exact subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples hα hα_irr horb rfl hρ_eq.symm

/-- **Expansive Factor Rigidity of Sturmian Subshifts (Topological Conjugacy Form)**:
every continuous surjective factor map from a Sturmian subshift `sturmianSubshift α`
(with irrational `α ∈ (0, 1)`) onto an infinite compact metric two-sided expansive system `(Y, f)`
upgrades directly to a topological conjugacy `sturmianSubshift α ≃ₜ Y`. -/
noncomputable def homeomorphOfFactorSturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Infinite Y]
    {f : Y ≃ₜ Y} (hexp : IsTwoSidedExpansive f) {π : sturmianSubshift α → Y}
    (hπ_cont : Continuous π) (hπ_surj : Surjective π)
    (hπ_semi : Semiconj π ((sturmianSubshift α).restrictShift (1 : ℤ)) ⇑f) :
    sturmianSubshift α ≃ₜ Y :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective π (bijective_of_factor_sturmianSubshift hα hα_irr hexp hπ_cont hπ_surj
      hπ_semi))
    hπ_cont

@[simp]
theorem coe_homeomorphOfFactorSturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Infinite Y]
    {f : Y ≃ₜ Y} (hexp : IsTwoSidedExpansive f) {π : sturmianSubshift α → Y}
    (hπ_cont : Continuous π) (hπ_surj : Surjective π)
    (hπ_semi : Semiconj π ((sturmianSubshift α).restrictShift (1 : ℤ)) ⇑f) :
    ⇑(homeomorphOfFactorSturmianSubshift hα hα_irr hexp hπ_cont hπ_surj hπ_semi) = π := by
  ext z
  rfl

/-- Hypothesis-sharpness witness for expansive factor rigidity of Sturmian subshifts: dropping
two-sided expansivity of `(Y, f)` allows the continuous surjective factor map `sturmianPhaseMap α`
onto the infinite compact metric space `AddCircle (1 : ℝ)` (with irrational rotation
`Homeomorph.addLeft α`) to fail injectivity over `0`. -/
theorem exists_factor_sturmianSubshift_not_injective_nonexpansive {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hα_irr : Irrational α) :
    Infinite (AddCircle (1 : ℝ)) ∧
      ¬ IsTwoSidedExpansive (Homeomorph.addLeft (α : AddCircle (1 : ℝ))) ∧
      Continuous (sturmianPhaseMap α) ∧
      Surjective (sturmianPhaseMap α) ∧
      Semiconj (sturmianPhaseMap α) ((sturmianSubshift α).restrictShift (1 : ℤ))
        ⇑(Homeomorph.addLeft (α : AddCircle (1 : ℝ))) ∧
      ¬ Injective (sturmianPhaseMap α) := by
  have hinf : Infinite (AddCircle (1 : ℝ)) := by
    refine Infinite.of_injective (fun n : ℕ ↦ n • (α : AddCircle (1 : ℝ))) ?_
    intro n₁ n₂ hEq
    dsimp only at hEq
    by_contra hne
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this hEq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hsub : (n₂ - n₁) • (α : AddCircle (1 : ℝ)) = 0 := by
      have h1 : ((n₂ - n₁) + n₁) • (α : AddCircle (1 : ℝ)) = n₁ • (α : AddCircle (1 : ℝ)) := by
        rw [Nat.sub_add_cancel hlt.le]; exact hEq.symm
      rw [add_nsmul] at h1
      exact add_right_cancel (h1.trans (zero_add _).symm)
    rw [← AddCircle.coe_nsmul, _root_.nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hsub
    rcases hsub with ⟨m, hm⟩
    rw [zsmul_one] at hm
    have hpos : (0 : ℝ) < ((n₂ - n₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    have hrat : α = ((m : ℚ) / ((n₂ - n₁ : ℕ) : ℚ) : ℚ) := by
      push_cast; rw [eq_div_iff hpos.ne']; linarith
    exact hα_irr ⟨_, hrat.symm⟩
  refine ⟨hinf, not_isTwoSidedExpansive_addLeft_addCircle _,
    continuous_sturmianPhaseMap hα hα_irr,
    surjective_sturmianPhaseMap hα hα_irr,
    semiconj_sturmianPhaseMap hα hα_irr, ?_⟩
  intro hinj
  obtain ⟨hne, _⟩ := preimage_sturmianPhaseMap_zero_eq_pair hα hα_irr
  apply hne
  apply hinj
  rw [sturmianPhaseMap_lower hα hα_irr, sturmianPhaseMap_upper hα hα_irr]

end DurandFactorRigidity

end Dynamics
