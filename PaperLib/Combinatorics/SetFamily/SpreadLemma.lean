/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SetFamily.SpreadApproximation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset

import PaperLib.Combinatorics.SetFamily.SpreadSatisfaction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Spread Lemma (Robust Sunflower Lemma)

This module proves the spread lemma (also known as the robust sunflower lemma) due to Alweiss,
Lovett, Wu, and Zhang (2020), Rao (2020), Tao (2020), and Bell, Chueluecha, and Warnke (2021),
under standard Lean axioms, factoring the product Bernoulli measure onto
`BooleanFunction.ProductMeasure`, spreadness onto `Finset.starAt` / `Finset.IsRSpread`
(`SpreadApproximation`), and the core spread-satisfaction bound onto
`BooleanFunction.rao_spread_family_satisfaction` (`SpreadSatisfaction`).

Given a finite universe `A` and a nonempty `r`-spread family `ℱ` of subsets of `A`, each of size
at most `s ≥ 2`, a `p`-random subset `W ⊆ A` fails to contain any member of `ℱ` with probability
at most `ε`, provided `r ≥ K · (1 / p) · log (s / ε)` for an absolute constant `K`.

## Main definitions

* `PaperLib.SetFamily.bernoulliWeight`: product Bernoulli weight `p ^ |W| * (1 - p) ^ (|A| - |W|)`
  of a subset `W ⊆ A`.
* `PaperLib.SetFamily.bernoulliMissProb`: the probability under the `p`-random subset distribution
  on `A` that no member of a family `ℱ` is contained in `W`, factored onto
  `BooleanFunction.pBiasedMeasure`.
* `PaperLib.SetFamily.IsSpread`: `r`-spreadness of a finite set family `ℱ`, defined via
  `Finset.starAt`.
* `PaperLib.SetFamily.IsIndexedSpread`: `r`-spreadness of a finite indexed family `(I, φ)`.

## Main results

* `PaperLib.SetFamily.bernoulliWeight_eq_pBiasedWeight`,
  `PaperLib.SetFamily.bernoulliMissProb_def`: bridges between subset-of-`A` Bernoulli weights and
  `BooleanFunction.pBiasedWeight` / `BooleanFunction.pBiasedMeasure` on `↥A`.
* `PaperLib.SetFamily.sum_bernoulliWeight`: the Bernoulli weights on `A.powerset` sum to `1`.
* `PaperLib.SetFamily.bernoulli_sum_antitone`: monotone coupling of `p`-random subsets for antitone
  events.
* `PaperLib.SetFamily.isSpread_iff_isRSpread`, `PaperLib.SetFamily.isSpread_iff_isSpreadFamily`:
  equivalences with `Finset.IsRSpread` and `BooleanFunction.IsSpreadFamily`.
* `PaperLib.SetFamily.spread_lemma`: the spread lemma (robust sunflower lemma) with an explicit
  universal constant `K`.

## References

* R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*,
  Annals of Mathematics **194** (2021), 795–815, `doi:10.4007/annals.2021.194.3.5`.
* A. Rao, *Coding for sunflowers*, Discrete Analysis **2020**:2, 8 pp.,
  `doi:10.19086/da.11887`.
* T. Tao, *The sunflower lemma via Shannon entropy*, What's new (2020).
* T. Bell, S. Chueluecha, and L. Warnke, *Note on sunflowers*, Discrete Mathematics **344**
  (2021), 112367, `doi:10.1016/j.disc.2021.112367`.
-/

public section

namespace PaperLib.SetFamily

variable {α : Type*}

/-! ### 1. Product Bernoulli Measure on Subsets of a Finite Universe -/

/-- The weight `p ^ |W| * (1 - p) ^ (|A| - |W|)` of a subset `W` under the `p`-random subset
distribution on a finite universe `A`. -/
@[expose] def bernoulliWeight (A : Finset α) (p : ℝ) (W : Finset α) : ℝ :=
  p ^ W.card * (1 - p) ^ (A.card - W.card)

/-- `bernoulliWeight` is nonnegative for `p ∈ [0, 1]`. -/
theorem bernoulliWeight_nonneg (A : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W : Finset α) : 0 ≤ bernoulliWeight A p W := by
  unfold bernoulliWeight
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- The Bernoulli weight of the empty subset `∅ ⊆ A` is `(1 - p) ^ |A|`. -/
@[simp] theorem bernoulliWeight_empty (A : Finset α) (p : ℝ) :
    bernoulliWeight A p ∅ = (1 - p) ^ A.card := by
  simp [bernoulliWeight]

/-- The Bernoulli weight of the full universe `A ⊆ A` is `p ^ |A|`. -/
@[simp] theorem bernoulliWeight_self (A : Finset α) (p : ℝ) :
    bernoulliWeight A p A = p ^ A.card := by
  simp [bernoulliWeight]

/-- Scaling the `(1 / k)`-Bernoulli weight of `W ⊆ A` by `k ^ |A|` yields
`(k - 1) ^ (|A| - |W|)`. -/
theorem mul_bernoulliWeight_one_div (A : Finset α) {k : ℝ} (hk : k ≠ 0) {W : Finset α}
    (hW : W ⊆ A) :
    k ^ A.card * bernoulliWeight A (1 / k) W = (k - 1) ^ (A.card - W.card) := by
  have hle : W.card ≤ A.card := Finset.card_le_card hW
  have hpow : k ^ A.card = k ^ W.card * k ^ (A.card - W.card) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have h1sub : 1 - 1 / k = (k - 1) / k := by field_simp [hk]
  rw [bernoulliWeight, h1sub, one_div_pow, div_pow, hpow]
  field_simp [hk]

private lemma card_subtype_eq_of_subset [DecidableEq α] {A W : Finset α} (hW : W ⊆ A) :
    (W.subtype (· ∈ A)).card = W.card := by
  refine Finset.card_nbij (fun x ↦ x.val) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_subtype.mp (Finset.mem_coe.mp hx))
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro x hx
    have hxW := Finset.mem_coe.mp hx
    exact ⟨⟨x, hW hxW⟩, Finset.mem_coe.mpr (Finset.mem_subtype.mpr hxW), rfl⟩

/-- Bridge between `bernoulliWeight A p W` (for `W ⊆ A`) and
`BooleanFunction.pBiasedWeight p (W.subtype (· ∈ A))` on the finite ground type `↥A`. -/
theorem bernoulliWeight_eq_pBiasedWeight [DecidableEq α] (A : Finset α) (p : ℝ)
    {W : Finset α} (hW : W ⊆ A) :
    bernoulliWeight A p W = BooleanFunction.pBiasedWeight p (W.subtype (· ∈ A)) := by
  rw [bernoulliWeight, BooleanFunction.pBiasedWeight_def, card_subtype_eq_of_subset hW,
    Fintype.card_coe]

/-- The probability under the `p`-random subset distribution on `A` that a random subset `W ⊆ A`
contains no member of the set family `ℱ`, factored onto `BooleanFunction.pBiasedMeasure` on `↥A`. -/
@[expose] noncomputable def bernoulliMissProb [DecidableEq α] (A : Finset α) (p : ℝ)
    (ℱ : Finset (Finset α)) : ℝ :=
  1 - BooleanFunction.pBiasedMeasure p
    (BooleanFunction.upperClosureFamily ((ℱ.filter (· ⊆ A)).image (Finset.subtype (· ∈ A))))

private lemma powerset_insert_sum [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (f : Finset α → ℝ) :
    ∑ W ∈ (insert a s).powerset, f W =
      ∑ W ∈ s.powerset, f W + ∑ W ∈ s.powerset, f (insert a W) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    intro W₁ hW₁ W₂ hW₂ hEq
    have h1 : a ∉ W₁ := fun h ↦ ha (Finset.mem_powerset.mp hW₁ h)
    have h2 : a ∉ W₂ := fun h ↦ ha (Finset.mem_powerset.mp hW₂ h)
    have := congrArg (fun t ↦ t.erase a) hEq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro W hWs hWimg
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hWimg
    exact ha (Finset.mem_powerset.mp hWs (Finset.mem_insert_self a V))

private lemma bernoulliWeight_insert_of_notMem [DecidableEq α] {a : α} {s W : Finset α}
    (ha : a ∉ s) (hW : W ⊆ s) (p : ℝ) :
    bernoulliWeight (insert a s) p W = (1 - p) * bernoulliWeight s p W := by
  unfold bernoulliWeight
  have hle : W.card ≤ s.card := Finset.card_le_card hW
  rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
  ring

private lemma bernoulliWeight_insert_insert [DecidableEq α] {a : α} {s W : Finset α}
    (ha : a ∉ s) (hW : W ⊆ s) (p : ℝ) :
    bernoulliWeight (insert a s) p (insert a W) = p * bernoulliWeight s p W := by
  unfold bernoulliWeight
  have haW : a ∉ W := fun h ↦ ha (hW h)
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haW,
    Nat.succ_sub_succ_eq_sub, pow_succ]
  ring

/-- The Bernoulli subset weights on `A.powerset` sum to `1`. -/
@[simp] theorem sum_bernoulliWeight (A : Finset α) (p : ℝ) :
    ∑ W ∈ A.powerset, bernoulliWeight A p W = 1 := by
  classical
  have hbij : ∑ W ∈ A.powerset, bernoulliWeight A p W =
      ∑ W' : Finset ↥A, BooleanFunction.pBiasedWeight p W' := by
    refine Finset.sum_nbij (fun W ↦ W.subtype (· ∈ A))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro W₁ hW₁ W₂ hW₂ hEq
      ext x
      have hx : ∀ {W : Finset α}, W ⊆ A →
          (x ∈ W ↔ ∃ hx : x ∈ A, ⟨x, hx⟩ ∈ W.subtype (· ∈ A)) :=
        fun hW ↦ ⟨fun h ↦ ⟨hW h, Finset.mem_subtype.mpr h⟩,
          fun ⟨_, h⟩ ↦ Finset.mem_subtype.mp h⟩
      rw [hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hW₁)),
        hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hW₂))]
      simp only [hEq]
    · intro W' _
      refine ⟨W'.map (Function.Embedding.subtype _),
        Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun x hx ↦ ?_), ?_⟩
      · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
        exact y.property
      · ext y
        simp [Finset.mem_subtype]
    · intro W hW
      exact bernoulliWeight_eq_pBiasedWeight A p (Finset.mem_powerset.mp (Finset.mem_coe.mp hW))
  rw [hbij, BooleanFunction.sum_pBiasedWeight_eq_one]

/-- Explicit finite-sum formula for `bernoulliMissProb` over `A.powerset`. -/
theorem bernoulliMissProb_def [DecidableEq α] (A : Finset α) (p : ℝ)
    (ℱ : Finset (Finset α)) :
    bernoulliMissProb A p ℱ =
      ∑ W ∈ A.powerset, if ∀ S ∈ ℱ, ¬ S ⊆ W then bernoulliWeight A p W else 0 := by
  classical
  let ℱ' : Finset (Finset ↥A) := (ℱ.filter (· ⊆ A)).image (Finset.subtype (· ∈ A))
  rw [bernoulliMissProb, ← BooleanFunction.pBiasedMeasure_compl, BooleanFunction.pBiasedMeasure_def]
  refine (Finset.sum_nbij (fun W ↦ W.subtype (· ∈ A))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_).symm
  · intro W₁ hW₁ W₂ hW₂ hEq
    ext x
    have hx : ∀ {W : Finset α}, W ⊆ A →
        (x ∈ W ↔ ∃ hx : x ∈ A, ⟨x, hx⟩ ∈ W.subtype (· ∈ A)) :=
      fun hW ↦ ⟨fun h ↦ ⟨hW h, Finset.mem_subtype.mpr h⟩,
        fun ⟨_, h⟩ ↦ Finset.mem_subtype.mp h⟩
    rw [hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hW₁)),
      hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hW₂))]
    simp only [hEq]
  · intro W' _
    refine ⟨W'.map (Function.Embedding.subtype _),
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun x hx ↦ ?_), ?_⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.property
    · ext y
      simp [Finset.mem_subtype]
  · intro W hW
    have hWA : W ⊆ A := Finset.mem_powerset.mp (Finset.mem_coe.mp hW)
    have hcond : (∀ S ∈ ℱ, ¬ S ⊆ W) ↔
        W.subtype (· ∈ A) ∈ (BooleanFunction.upperClosureFamily ℱ')ᶜ := by
      rw [Set.mem_compl_iff, BooleanFunction.mem_upperClosureFamily_iff]
      simp only [ℱ', Finset.mem_image, Finset.mem_filter]
      rw [show (∀ S ∈ ℱ, ¬ S ⊆ W) ↔ ¬ ∃ S ∈ ℱ, S ⊆ W by simp]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨S, hS, hSW⟩
        exact ⟨S.subtype (· ∈ A), ⟨S, ⟨hS, hSW.trans hWA⟩, rfl⟩,
          fun _ hy ↦ Finset.mem_subtype.mpr (hSW (Finset.mem_subtype.mp hy))⟩
      · rintro ⟨_, ⟨S, ⟨hS, hSA⟩, rfl⟩, hsub⟩
        refine ⟨S, hS, fun x hxS ↦ ?_⟩
        have hmem : (⟨x, hSA hxS⟩ : ↥A) ∈ S.subtype (· ∈ A) := Finset.mem_subtype.mpr hxS
        exact Finset.mem_subtype.mp (hsub hmem)
    rw [bernoulliWeight_eq_pBiasedWeight A p hWA]
    exact if_congr hcond rfl rfl

/-- The empty family is missed with probability `1`. -/
@[simp] theorem bernoulliMissProb_empty [DecidableEq α] (A : Finset α) (p : ℝ) :
    bernoulliMissProb A p ∅ = 1 := by
  have hEmp : BooleanFunction.upperClosureFamily (∅ : Finset (Finset ↥A)) = ∅ := by
    ext; simp
  simp [bernoulliMissProb, hEmp]

/-- Scalar multiplication distributes inside `bernoulliMissProb`. -/
theorem mul_bernoulliMissProb [DecidableEq α] (A : Finset α) (p c : ℝ)
    (ℱ : Finset (Finset α)) :
    c * bernoulliMissProb A p ℱ =
      ∑ W ∈ A.powerset, if ∀ S ∈ ℱ, ¬ S ⊆ W then c * bernoulliWeight A p W else 0 := by
  rw [bernoulliMissProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ by split_ifs <;> simp

/-- Monotone coupling: for any antitone real-valued function on `A.powerset`, the expectation
under the `p`-random subset distribution decreases as `p` increases in `[0, 1]`. -/
theorem bernoulli_sum_antitone (A : Finset α) {f : Finset α → ℝ}
    (hf : ∀ W₁ W₂, W₁ ⊆ W₂ → W₂ ⊆ A → f W₂ ≤ f W₁) {q p : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p)
    (hp1 : p ≤ 1) :
    ∑ W ∈ A.powerset, bernoulliWeight A p W * f W ≤
      ∑ W ∈ A.powerset, bernoulliWeight A q W * f W := by
  classical
  induction A using Finset.induction_on generalizing f with
  | empty => simp [bernoulliWeight]
  | insert a s ha ih =>
    have hp0 : 0 ≤ p := hq0.trans hqp
    have hq1 : q ≤ 1 := hqp.trans hp1
    have hsplit : ∀ r : ℝ,
        ∑ W ∈ (insert a s).powerset, bernoulliWeight (insert a s) r W * f W =
          (1 - r) * (∑ W ∈ s.powerset, bernoulliWeight s r W * f W) +
          r * (∑ W ∈ s.powerset, bernoulliWeight s r W * f (insert a W)) := by
      intro r
      rw [powerset_insert_sum ha, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun W hW ↦ ?_
        rw [bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW) r]; ring
      · refine Finset.sum_congr rfl fun W hW ↦ ?_
        rw [bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW) r]; ring
    rw [hsplit p, hsplit q]
    have hS0 : ∑ W ∈ s.powerset, bernoulliWeight s p W * f W ≤
        ∑ W ∈ s.powerset, bernoulliWeight s q W * f W :=
      ih (fun W₁ W₂ h12 h2s ↦ hf W₁ W₂ h12 (h2s.trans (Finset.subset_insert a s)))
    have hS1 : ∑ W ∈ s.powerset, bernoulliWeight s p W * f (insert a W) ≤
        ∑ W ∈ s.powerset, bernoulliWeight s q W * f (insert a W) :=
      ih (fun W₁ W₂ h12 h2s ↦
        hf (insert a W₁) (insert a W₂) (Finset.insert_subset_insert a h12)
          (Finset.insert_subset_insert a h2s))
    have h10 : ∑ W ∈ s.powerset, bernoulliWeight s q W * f (insert a W) ≤
        ∑ W ∈ s.powerset, bernoulliWeight s q W * f W := by
      refine Finset.sum_le_sum fun W hW ↦ mul_le_mul_of_nonneg_left ?_
        (bernoulliWeight_nonneg s hq0 hq1 W)
      exact hf W (insert a W) (Finset.subset_insert a W)
        (Finset.insert_subset_insert a (Finset.mem_powerset.mp hW))
    nlinarith

/-- Union law for independent product Bernoulli subsets: if `W₁ ~ U(A, p₁)` and `W₂ ~ U(A, p₂)`
independently, then `W₁ ∪ W₂ ~ U(A, p₁ + p₂ - p₁ * p₂)`. -/
theorem sum_bernoulliWeight_union [DecidableEq α] (A : Finset α) (p₁ p₂ : ℝ) (f : Finset α → ℝ) :
    ∑ W₁ ∈ A.powerset, ∑ W₂ ∈ A.powerset,
        bernoulliWeight A p₁ W₁ * bernoulliWeight A p₂ W₂ * f (W₁ ∪ W₂) =
      ∑ W ∈ A.powerset, bernoulliWeight A (p₁ + p₂ - p₁ * p₂) W * f W := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [bernoulliWeight]
  | insert a s ha ih =>
    rw [powerset_insert_sum ha]
    have hL1 : ∑ W₁ ∈ s.powerset, ∑ W₂ ∈ (insert a s).powerset,
          bernoulliWeight (insert a s) p₁ W₁ * bernoulliWeight (insert a s) p₂ W₂ * f (W₁ ∪ W₂) =
        (1 - p₁) * (1 - p₂) * (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
          bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (W₁ ∪ W₂)) +
        (1 - p₁) * p₂ * (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
          bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))) := by
      trans ∑ W₁ ∈ s.powerset,
          ((1 - p₁) * (1 - p₂) * (∑ W₂ ∈ s.powerset,
            bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (W₁ ∪ W₂)) +
          (1 - p₁) * p₂ * (∑ W₂ ∈ s.powerset,
            bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))))
      · refine Finset.sum_congr rfl fun W₁ hW₁ ↦ ?_
        rw [powerset_insert_sum ha, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun W₂ hW₂ ↦ ?_
          rw [bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW₁) p₁,
            bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW₂) p₂]
          ring
        · refine Finset.sum_congr rfl fun W₂ hW₂ ↦ ?_
          rw [bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW₁) p₁,
            bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW₂) p₂,
            Finset.union_insert]
          ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hL2 : ∑ W₁ ∈ s.powerset, ∑ W₂ ∈ (insert a s).powerset,
          bernoulliWeight (insert a s) p₁ (insert a W₁) *
            bernoulliWeight (insert a s) p₂ W₂ * f (insert a W₁ ∪ W₂) =
        p₁ * (1 - p₂) * (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
          bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))) +
        p₁ * p₂ * (∑ W₁ ∈ s.powerset, ∑ W₂ ∈ s.powerset,
          bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))) := by
      trans ∑ W₁ ∈ s.powerset,
          (p₁ * (1 - p₂) * (∑ W₂ ∈ s.powerset,
            bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))) +
          p₁ * p₂ * (∑ W₂ ∈ s.powerset,
            bernoulliWeight s p₁ W₁ * bernoulliWeight s p₂ W₂ * f (insert a (W₁ ∪ W₂))))
      · refine Finset.sum_congr rfl fun W₁ hW₁ ↦ ?_
        rw [powerset_insert_sum ha, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun W₂ hW₂ ↦ ?_
          rw [bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW₁) p₁,
            bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW₂) p₂,
            Finset.insert_union]
          ring
        · refine Finset.sum_congr rfl fun W₂ hW₂ ↦ ?_
          rw [bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW₁) p₁,
            bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW₂) p₂,
            Finset.insert_union, Finset.union_insert, Finset.insert_idem]
          ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hL1, hL2, ih f, ih (fun W ↦ f (insert a W)), powerset_insert_sum ha]
    have hR1 : ∑ W ∈ s.powerset, bernoulliWeight (insert a s) (p₁ + p₂ - p₁ * p₂) W * f W =
        (1 - (p₁ + p₂ - p₁ * p₂)) *
          ∑ W ∈ s.powerset, bernoulliWeight s (p₁ + p₂ - p₁ * p₂) W * f W := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      rw [bernoulliWeight_insert_of_notMem ha (Finset.mem_powerset.mp hW)]; ring
    have hR2 : ∑ W ∈ s.powerset,
          bernoulliWeight (insert a s) (p₁ + p₂ - p₁ * p₂) (insert a W) * f (insert a W) =
        (p₁ + p₂ - p₁ * p₂) *
          ∑ W ∈ s.powerset, bernoulliWeight s (p₁ + p₂ - p₁ * p₂) W * f (insert a W) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      rw [bernoulliWeight_insert_insert ha (Finset.mem_powerset.mp hW)]; ring
    rw [hR1, hR2]
    ring

/-! ### 2. Spread Set Families and Indexed Spread Families -/

/-- A finite set family `ℱ` is `r`-spread if for every set `Z`, at most `r ^ (-|Z|) * |ℱ|` sets in
`ℱ` contain `Z`, stated without division as `|ℱ.starAt Z| * r ^ |Z| ≤ |ℱ|`. -/
@[expose] def IsSpread [DecidableEq α] (r : ℝ) (ℱ : Finset (Finset α)) : Prop :=
  ∀ Z : Finset α, ((ℱ.starAt Z).card : ℝ) * r ^ Z.card ≤ ℱ.card

/-- The empty set family is trivially `r`-spread for every `r`. -/
@[simp] theorem isSpread_empty [DecidableEq α] (r : ℝ) :
    IsSpread r (∅ : Finset (Finset α)) := by
  intro Z; simp [Finset.starAt_def]

/-- Bridge between `IsSpread r ℱ` and `Finset.IsRSpread r ℱ` for `r > 0` and nonempty `ℱ`. -/
theorem isSpread_iff_isRSpread [DecidableEq α] {r : ℝ} (hr : 0 < r) {ℱ : Finset (Finset α)}
    (hℱ : ℱ.Nonempty) : IsSpread r ℱ ↔ ℱ.IsRSpread r := by
  rw [Finset.isRSpread_iff]
  refine ⟨fun h ↦ ⟨hr, hℱ, fun Z ↦ ?_⟩, fun h Z ↦ ?_⟩
  · have hrpow : (0 : ℝ) < r ^ Z.card := pow_pos hr Z.card
    have hZ := h Z
    rw [inv_pow]
    exact (le_inv_mul_iff₀ hrpow).mpr (by simpa [mul_comm] using hZ)
  · have hrpow : (0 : ℝ) < r ^ Z.card := pow_pos hr Z.card
    have hZ := h.2.2 Z
    rw [inv_pow] at hZ
    simpa [mul_comm] using (le_inv_mul_iff₀ hrpow).mp hZ

/-- Bridge between `IsSpread r ℱ` and `BooleanFunction.IsSpreadFamily r⁻¹ ℱ` for `r > 0` and
nonempty `ℱ`. -/
theorem isSpread_iff_isSpreadFamily [DecidableEq α] {r : ℝ} (hr : 0 < r)
    {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) :
    IsSpread r ℱ ↔ BooleanFunction.IsSpreadFamily r⁻¹ ℱ := by
  rw [isSpread_iff_isRSpread hr hℱ, Finset.isRSpread_iff_isSpreadFamily hr]

/-- For positive `r` and nonempty `ℱ`, `IsSpread r ℱ` is equivalent to the probability bound
`Pr_{S ~ U(ℱ)}[Z ⊆ S] ≤ r ^ (-|Z|)`. -/
theorem isSpread_iff_div [DecidableEq α] {r : ℝ} (hr : 0 < r) {ℱ : Finset (Finset α)}
    (hℱ : ℱ.Nonempty) :
    IsSpread r ℱ ↔ ∀ Z : Finset α,
      ((ℱ.filter fun S ↦ Z ⊆ S).card : ℝ) / ℱ.card ≤ r ^ (-(Z.card : ℤ)) := by
  have hpos : (0 : ℝ) < ℱ.card := Nat.cast_pos.mpr hℱ.card_pos
  constructor
  · intro h Z
    rw [zpow_neg, zpow_natCast, div_le_iff₀ hpos]
    have hrpow : (0 : ℝ) < r ^ Z.card := pow_pos hr Z.card
    rw [← mul_le_mul_iff_right₀ hrpow, mul_inv_cancel_left₀ hrpow.ne', mul_comm]
    exact h Z
  · intro h Z
    have hZ := h Z
    rw [zpow_neg, zpow_natCast, div_le_iff₀ hpos] at hZ
    have hrpow : (0 : ℝ) < r ^ Z.card := pow_pos hr Z.card
    have hmul := (mul_le_mul_iff_right₀ hrpow).mpr hZ
    rw [mul_inv_cancel_left₀ hrpow.ne', mul_comm] at hmul
    exact hmul

/-- An indexed finite family `(I, φ)` is `r`-spread if for every set `Z`,
`|{i ∈ I | Z ⊆ φ i}| * r ^ |Z| ≤ |I|`. -/
@[expose] def IsIndexedSpread {ι : Type*} [DecidableEq α] (r : ℝ) (I : Finset ι)
    (φ : ι → Finset α) : Prop :=
  ∀ Z : Finset α, ((I.filter fun i ↦ Z ⊆ φ i).card : ℝ) * r ^ Z.card ≤ I.card

/-- Definitional unfolding of `IsIndexedSpread`. -/
theorem isIndexedSpread_def {ι : Type*} [DecidableEq α] (r : ℝ) (I : Finset ι)
    (φ : ι → Finset α) :
    IsIndexedSpread r I φ ↔
      ∀ Z : Finset α, ((I.filter fun i ↦ Z ⊆ φ i).card : ℝ) * r ^ Z.card ≤ I.card :=
  Iff.rfl

/-- A set family `ℱ` is `r`-spread if and only if it is `r`-spread as an identity-indexed family. -/
theorem isSpread_iff_isIndexedSpread [DecidableEq α] (r : ℝ) (ℱ : Finset (Finset α)) :
    IsSpread r ℱ ↔ IsIndexedSpread r ℱ id :=
  Iff.rfl

/-- Passing to a subset `I' ⊆ I` of relative size `≥ c` and shrinking each `φ i` to a subset
`ψ i ⊆ φ i` preserves spreadness with parameter `c * r`. -/
theorem isIndexedSpread_shrink {ι : Type*} [DecidableEq α] {r c : ℝ}
    (hr : 0 ≤ r) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {I I' : Finset ι} {φ ψ : ι → Finset α} (hsp : IsIndexedSpread r I φ) (hsub : I' ⊆ I)
    (hψ : ∀ i ∈ I', ψ i ⊆ φ i) (hcard : c * I.card ≤ I'.card) :
    IsIndexedSpread (c * r) I' ψ := by
  intro Z
  by_cases hZ : Z.card = 0
  · rw [hZ, pow_zero, mul_one]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  · have hZpos : 1 ≤ Z.card := Nat.one_le_iff_ne_zero.mpr hZ
    have hflt : (I'.filter fun i ↦ Z ⊆ ψ i).card ≤ (I.filter fun i ↦ Z ⊆ φ i).card := by
      refine Finset.card_le_card fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hsub hi.1, hi.2.trans (hψ i hi.1)⟩
    have hc_pow : c ^ Z.card ≤ c := by
      calc c ^ Z.card = c * c ^ (Z.card - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hZpos]
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hc0 hc1) hc0
        _ = c := mul_one c
    calc ((I'.filter fun i ↦ Z ⊆ ψ i).card : ℝ) * (c * r) ^ Z.card
        = ((I'.filter fun i ↦ Z ⊆ ψ i).card : ℝ) * (c ^ Z.card * r ^ Z.card) := by
          rw [mul_pow]
      _ ≤ ((I.filter fun i ↦ Z ⊆ φ i).card : ℝ) * (c * r ^ Z.card) :=
          mul_le_mul (Nat.cast_le.mpr hflt)
            (mul_le_mul_of_nonneg_right hc_pow (pow_nonneg hr _))
            (mul_nonneg (pow_nonneg hc0 _) (pow_nonneg hr _)) (Nat.cast_nonneg _)
      _ = c * (((I.filter fun i ↦ Z ⊆ φ i).card : ℝ) * r ^ Z.card) := by ring
      _ ≤ c * I.card := mul_le_mul_of_nonneg_left (hsp Z) hc0
      _ ≤ I'.card := hcard

/-! ### 3. The Spread Lemma via `BooleanFunction.rao_spread_family_satisfaction` -/

/-- **The Spread Lemma (Robust Sunflower Lemma)** (Alweiss–Lovett–Wu–Zhang 2020, Rao 2020,
Tao 2020, Bell–Chueluecha–Warnke 2021).

There exists a universal constant `K > 0` such that for any finite universe `A`, any nonempty
`r`-spread family `ℱ` of subsets of `A` of cardinality at most `s ≥ 2`, and any `0 < p, ε ≤ 1 / 2`
satisfying `r ≥ K * (1 / p) * Real.log (s / ε)`, the probability that a `p`-random subset `W ⊆ A`
contains no member of `ℱ` is at most `ε`. -/
theorem spread_lemma :
    ∃ K : ℝ, 0 < K ∧
      ∀ {α : Type*} [DecidableEq α] (A : Finset α) (ℱ : Finset (Finset α)) (s : ℕ)
        {p ε r : ℝ},
        ℱ.Nonempty →
        (∀ S ∈ ℱ, S ⊆ A) →
        (∀ S ∈ ℱ, S.card ≤ s) →
        2 ≤ s →
        0 < p → p ≤ 1 / 2 →
        0 < ε → ε ≤ 1 / 2 →
        K * (1 / p) * Real.log ((s : ℝ) / ε) ≤ r →
        IsSpread r ℱ →
        bernoulliMissProb A p ℱ ≤ ε := by
  obtain ⟨C, hC, hRao⟩ := BooleanFunction.rao_spread_family_satisfaction
  refine ⟨4 * C, by linarith, ?_⟩
  intro α _ A ℱ s p ε r hℱ hsub hcard hs hp0 hp1 hε0 hε1 hr hsp
  let ℱ' : Finset (Finset ↥A) := ℱ.image (Finset.subtype (· ∈ A))
  have hℱ'Eq : (ℱ.filter (· ⊆ A)).image (Finset.subtype (· ∈ A)) = ℱ' := by
    rw [Finset.filter_true_of_mem hsub]
  have hInjOn : Set.InjOn (Finset.subtype (· ∈ A)) (ℱ : Set (Finset α)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    ext x
    have h₁ : x ∈ S₁ ↔ ∃ hx : x ∈ A, ⟨x, hx⟩ ∈ S₁.subtype (· ∈ A) :=
      ⟨fun h ↦ ⟨hsub S₁ hS₁ h, Finset.mem_subtype.mpr h⟩, fun ⟨_, h⟩ ↦ Finset.mem_subtype.mp h⟩
    have h₂ : x ∈ S₂ ↔ ∃ hx : x ∈ A, ⟨x, hx⟩ ∈ S₂.subtype (· ∈ A) :=
      ⟨fun h ↦ ⟨hsub S₂ hS₂ h, Finset.mem_subtype.mpr h⟩, fun ⟨_, h⟩ ↦ Finset.mem_subtype.mp h⟩
    rw [h₁, h₂, hEq]
  have hℱ'Card : ℱ'.card = ℱ.card := Finset.card_image_of_injOn hInjOn
  have hℱ'Ne : ℱ'.Nonempty := hℱ.image _
  have hℱ'Size : ∀ S' ∈ ℱ', S'.card ≤ s := by
    intro S' hS'
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'
    rw [card_subtype_eq_of_subset (hsub S hS)]
    exact hcard S hS
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hRatioGt2 : (2 : ℝ) < (s : ℝ) / ε := by
    rw [lt_div_iff₀ hε0]
    linarith
  have hLogPos : 0 < Real.log ((s : ℝ) / ε) := Real.log_pos (by linarith)
  have hLog2Le : Real.log 2 ≤ Real.log ((s : ℝ) / ε) :=
    Real.log_le_log (by norm_num) hRatioGt2.le
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hSpreadFamInv : BooleanFunction.IsSpreadFamily r⁻¹ ℱ' := by
    rw [BooleanFunction.isSpreadFamily_iff]
    refine ⟨inv_nonneg.mpr hr_pos.le, hℱ'Ne, fun Z' ↦ ?_⟩
    let Z : Finset α := Z'.map (Function.Embedding.subtype _)
    have hZCard : Z.card = Z'.card := Finset.card_map _
    have hFiltCard : (ℱ'.filter (Z' ⊆ ·)).card = (ℱ.filter (Z ⊆ ·)).card := by
      rw [Finset.filter_image]
      refine Finset.card_image_of_injOn (fun S₁ hS₁ S₂ hS₂ hEq ↦
        hInjOn (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hEq) |>.trans ?_
      congr 1
      ext S
      simp only [Finset.mem_filter]
      refine and_congr_right fun hS ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_subtype.mp (h hy)
      · exact Finset.mem_subtype.mpr (h (Finset.mem_map.mpr ⟨y, hy, rfl⟩))
    have hR := (isSpread_iff_isSpreadFamily hr_pos hℱ).mp hsp
    rw [BooleanFunction.isSpreadFamily_iff] at hR
    simpa [hFiltCard, hℱ'Card, hZCard] using hR.2.2 Z
  let α' : ℝ := p / 2
  let β' : ℝ := ε / 2
  have hα'0 : 0 < α' := half_pos hp0
  have hα'Half : α' < 1 / 2 := by dsimp only [α']; linarith
  have hβ'0 : 0 < β' := half_pos hε0
  have hβ'Half : β' < 1 / 2 := by dsimp only [β']; linarith
  have hLogBeta'Pos : 0 < Real.log ((s : ℝ) / β') := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hβ'0]
    dsimp only [β']
    linarith
  have hLogBeta'Le : Real.log ((s : ℝ) / β') ≤ 2 * Real.log ((s : ℝ) / ε) := by
    have hEq : (s : ℝ) / β' = 2 * ((s : ℝ) / ε) := by dsimp only [β']; ring
    rw [hEq, Real.log_mul (by norm_num) (div_pos (by linarith) hε0).ne']
    linarith
  let q' : ℝ := α' / (C * Real.log ((s : ℝ) / β'))
  have hInvLe : r⁻¹ ≤ q' := by
    dsimp only [q']
    rw [inv_eq_one_div, div_le_div_iff₀ hr_pos (mul_pos (by linarith) hLogBeta'Pos), one_mul]
    calc C * Real.log ((s : ℝ) / β')
        ≤ C * (2 * Real.log ((s : ℝ) / ε)) := mul_le_mul_of_nonneg_left hLogBeta'Le (by linarith)
      _ = (4 * C * (1 / p) * Real.log ((s : ℝ) / ε)) * (p / 2) := by
          field_simp [hp0.ne']; ring
      _ ≤ r * α' := mul_le_mul_of_nonneg_right hr hα'0.le
      _ = α' * r := mul_comm r α'
  have hSpreadFamQ' : BooleanFunction.IsSpreadFamily q' ℱ' := by
    rw [BooleanFunction.isSpreadFamily_iff] at hSpreadFamInv ⊢
    refine ⟨div_nonneg hα'0.le (mul_nonneg (by linarith) hLogBeta'Pos.le), hℱ'Ne, fun Z' ↦ ?_⟩
    exact (hSpreadFamInv.2.2 Z').trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hInvLe _)
        (Nat.cast_nonneg _))
  have hSat := hRao (by omega : 1 ≤ s) hα'0 hα'Half hβ'0 hβ'Half hℱ'Size hSpreadFamQ'
  have hMono :
      BooleanFunction.pBiasedMeasure α' (BooleanFunction.upperClosureFamily ℱ') ≤
        BooleanFunction.pBiasedMeasure p (BooleanFunction.upperClosureFamily ℱ') :=
    BooleanFunction.monotoneOn_pBiasedMeasure (BooleanFunction.isUpperSet_upperClosureFamily ℱ')
      ⟨hα'0.le, by linarith⟩ ⟨hp0.le, by linarith⟩ (by dsimp only [α']; linarith)
  rw [bernoulliMissProb, hℱ'Eq]
  have hSubLt : 1 - BooleanFunction.pBiasedMeasure p (BooleanFunction.upperClosureFamily ℱ') < β' :=
    by linarith
  exact hSubLt.le.trans (by dsimp only [β']; linarith)

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

private example : IsSpread (2 : ℝ) ({({0} : Finset ℕ), ({1} : Finset ℕ)} : Finset (Finset ℕ)) := by
  intro Z
  by_cases h0 : Z = ∅
  · subst h0; norm_num
  · by_cases h1 : Z = {0}
    · subst h1; norm_num; decide
    · by_cases h2 : Z = {1}
      · subst h2; norm_num; decide
      · have hfilt : ({({0} : Finset ℕ), {1}} : Finset (Finset ℕ)).filter (fun S ↦ Z ⊆ S) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro S hS hZS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl
          · rcases Finset.subset_singleton_iff.mp hZS with rfl | rfl
            · exact h0 rfl
            · exact h1 rfl
          · rcases Finset.subset_singleton_iff.mp hZS with rfl | rfl
            · exact h0 rfl
            · exact h2 rfl
        rw [Finset.starAt_def, hfilt]; simp

end PaperLib.SetFamily
