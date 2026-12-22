module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.Defs
public import PaperLib.Analysis.Nevanlinna.TruncatedCounting
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Reduced Filtered Divisors, Truncated Counting, Deficiencies, and Weighted Sharing
Foundational tools for reduced multiplicity-filtered divisors, `p`-truncated and shared-value
Nevanlinna counting functions, truncated/ramification deficiencies, and Lahiri-style weighted
value/set sharing on `ℂ`, building on `PaperLib.Analysis.Nevanlinna.TruncatedCounting` and
`PaperLib.Analysis.Nevanlinna.Defs`:

1. Multiplicity disjointness (`ValueDistribution.valueMultiplicity_eq_of_pos_of_pos`) and value
   divisor evaluation (`ValueDistribution.valueDivisor_apply`).
2. Reduced multiplicity-filtered divisors (`ValueDistribution.reducedFilterDivisor`) via
   `Function.locallyFinsuppWithin.mapRange`.
3. Filtered, reduced-filtered, `p`-truncated, and shared-value counting functions
   (`ValueDistribution.filteredLogCounting`, `ValueDistribution.reducedFilteredLogCounting`,
   `ValueDistribution.kTruncatedLogCounting`, `ValueDistribution.sharedSameMultReducedCounting`,
   `ValueDistribution.sharedSimpleCounting`), layer-cake identities, and comparison bounds.
4. Classical, truncated, and ramification deficiencies (`ValueDistribution.classicalDeficiency`,
   `ValueDistribution.truncatedDeficiency`, `ValueDistribution.ramificationDeficiency`),
   unification with `ValueDistribution.nevanlinnaDeficiency`, `[0, 1]` bounds, comparison
   `δ ≤ δ_p ≤ δ_q ≤ δ_1 = Θ`, and asymptotic upper bounds.
5. Weighted preimages (`ValueDistribution.weightedPreimage`,
   `ValueDistribution.weightedSetPreimage`) and weighted sharing predicates
   (`ValueDistribution.ShareValueWithWeight`, `ValueDistribution.ShareSetWithWeight`).

## Main declarations

* `ValueDistribution.valueMultiplicity_eq_of_pos_of_pos`, `ValueDistribution.valueDivisor_apply`
* `ValueDistribution.reducedFilterDivisor`, `ValueDistribution.filterDivisor_valueDivisor_apply`,
  `ValueDistribution.reducedFilterDivisor_valueDivisor_apply`
* `ValueDistribution.filteredLogCounting`, `ValueDistribution.reducedFilteredLogCounting`,
  `ValueDistribution.kTruncatedLogCounting`, `ValueDistribution.sharedSameMultReducedCounting`,
  `ValueDistribution.sharedSimpleCounting`
* `ValueDistribution.kTruncatedLogCounting_eq_sum_reduced`,
  `ValueDistribution.truncatedLogCounting_eq_filtered_le_one_add_reduced_ge_two`
* `ValueDistribution.classicalDeficiency`, `ValueDistribution.truncatedDeficiency`,
  `ValueDistribution.ramificationDeficiency`,
  `ValueDistribution.classicalDeficiency_eq_one_sub_toReal_limsup`,
  `ValueDistribution.nevanlinnaDeficiency_eq_ofReal_classicalDeficiency`,
  `ValueDistribution.classicalDeficiency_eq_toReal_nevanlinnaDeficiency`,
  `ValueDistribution.nevanlinnaDeficiency_le_one`,
  `ValueDistribution.classicalDeficiency_le_truncatedDeficiency`,
  `ValueDistribution.truncatedDeficiency_antitone`,
  `ValueDistribution.kTruncatedLogCounting_le_one_sub_truncatedDeficiency_add`
* `ValueDistribution.weightedPreimage`, `ValueDistribution.weightedSetPreimage`,
  `ValueDistribution.ShareValueWithWeight`, `ValueDistribution.ShareSetWithWeight`,
  `ValueDistribution.shareValueWithWeight_iff`, `ValueDistribution.shareSetWithWeight_finset_iff`,
  `ValueDistribution.truncatedLogCounting_eq_of_shareValueWithWeight`,
  `ValueDistribution.sharedSimpleCounting_eq_filteredLogCounting_of_shareValueWithWeight`

## References

* Molla Basir Ahamed, *On uniqueness of two meromorphic functions sharing three sets with finite
  weights*, arXiv:2005.05780 (2020) (source licensed under CC BY 4.0). -/

public section

open Filter MeromorphicOn Metric Real Set Topology
open scoped ENNReal

namespace ValueDistribution

/-! ### Section 1: Value Multiplicities -/

section ValueMultiplicity

/-- Value multiplicity of `f⁻¹` at `⊤` equals value multiplicity of `f` at `0`. -/
theorem valueMultiplicity_inv (f : ℂ → ℂ) (z : ℂ) :
    valueMultiplicity f⁻¹ ⊤ z = valueMultiplicity f 0 z :=
  valueMultiplicity_inv_top f z

/-- Constant functions have `valueMultiplicity` equal to `0` everywhere. -/
@[simp]
theorem valueMultiplicity_const (c : ℂ) (a : WithTop ℂ) (z : ℂ) :
    valueMultiplicity (fun _ ↦ c) a z = 0 := by
  cases a with
  | top => simp [valueMultiplicity_top, divisor_const]
  | coe a₀ => simp [valueMultiplicity_coe, divisor_const]

private lemma zeroMultiplicity_sub_eq_zero_of_poleMultiplicity_pos {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hp : 0 < poleMultiplicity f z) (a₀ : ℂ) :
    zeroMultiplicity (fun w ↦ f w - a₀) z = 0 := by
  have hneg : (divisor (fun w ↦ f w - a₀) univ)⁻ = (divisor f univ)⁻ := by
    have hfun : (fun w ↦ f w - a₀) = f + fun _ ↦ -a₀ := by ext w; simp [sub_eq_add_neg]
    rw [hfun]
    exact negPart_divisor_add_of_analyticNhdOn_right hf.meromorphicOn analyticOnNhd_const
  have hneg_z : (divisor (fun w ↦ f w - a₀) univ)⁻ z = (divisor f univ)⁻ z :=
    DFunLike.congr_fun hneg z
  rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def,
    Function.locallyFinsuppWithin.negPart_apply, negPart_def] at hneg_z
  rw [poleMultiplicity_def] at hp
  rw [zeroMultiplicity_def]
  omega

private lemma tendsto_nhdsNE_of_zeroMultiplicity_sub_pos {f : ℂ → ℂ} (hf : Meromorphic f)
    {a₀ z : ℂ} (ha : 0 < zeroMultiplicity (fun w ↦ f w - a₀) z) :
    Tendsto f (𝓝[≠] z) (𝓝 a₀) := by
  have hg : Meromorphic (fun w ↦ f w - a₀) := hf.fun_sub (Meromorphic.const a₀)
  rw [zeroMultiplicity_def, divisor_apply hg.meromorphicOn (mem_univ z)] at ha
  have hord_pos : 0 < meromorphicOrderAt (fun w ↦ f w - a₀) z := by
    cases h : meromorphicOrderAt (fun w ↦ f w - a₀) z with
    | top => simp [h] at ha
    | coe n =>
      rw [h] at ha
      have hn : 0 < n := by simpa using ha
      exact_mod_cast hn
  have ht0 : Tendsto (fun w ↦ f w - a₀) (𝓝[≠] z) (𝓝 0) :=
    (tendsto_zero_iff_meromorphicOrderAt_pos (hg z)).mpr hord_pos
  simpa using ht0.add (tendsto_const_nhds (x := a₀))

/-- A meromorphic function cannot take two distinct values `a ≠ b` with positive multiplicity at
the same point `z : ℂ`. -/
theorem valueMultiplicity_eq_of_pos_of_pos {f : ℂ → ℂ} (hf : Meromorphic f)
    {a b : WithTop ℂ} {z : ℂ} (ha : 0 < valueMultiplicity f a z)
    (hb : 0 < valueMultiplicity f b z) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe b₀ =>
      exfalso
      have hp : 0 < poleMultiplicity f z := by
        rw [poleMultiplicity_def, ← valueMultiplicity_top]; exact ha
      have h0 := zeroMultiplicity_sub_eq_zero_of_poleMultiplicity_pos hf hp b₀
      rw [valueMultiplicity_coe] at hb
      rw [zeroMultiplicity_def] at h0
      omega
  | coe a₀ =>
    cases b with
    | top =>
      exfalso
      have hp : 0 < poleMultiplicity f z := by
        rw [poleMultiplicity_def, ← valueMultiplicity_top]; exact hb
      have h0 := zeroMultiplicity_sub_eq_zero_of_poleMultiplicity_pos hf hp a₀
      rw [valueMultiplicity_coe] at ha
      rw [zeroMultiplicity_def] at h0
      omega
    | coe b₀ =>
      congr 1
      exact tendsto_nhds_unique
        (tendsto_nhdsNE_of_zeroMultiplicity_sub_pos hf
          (by rw [zeroMultiplicity_def, ← valueMultiplicity_coe]; exact ha))
        (tendsto_nhdsNE_of_zeroMultiplicity_sub_pos hf
          (by rw [zeroMultiplicity_def, ← valueMultiplicity_coe]; exact hb))

end ValueMultiplicity

/-! ### Section 2: Value Divisors -/

section ValueDivisor

/-- Definitional formula for `ValueDistribution.valueDivisor`. -/
theorem valueDivisor_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    valueDivisor f a =
      a.recTopCoe (divisor f Set.univ)⁻ (fun a₀ ↦ (divisor (fun w ↦ f w - a₀) Set.univ)⁺) := by
  cases a <;> simp

/-- Pointwise value of `valueDivisor f a` at `z : ℂ` is `(valueMultiplicity f a z : ℤ)`. -/
theorem valueDivisor_apply (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    valueDivisor f a z = (valueMultiplicity f a z : ℤ) :=
  (natCast_valueMultiplicity f a z).symm

/-- Constant functions have vanishing `valueDivisor`. -/
@[simp]
theorem valueDivisor_const (c : ℂ) (a : WithTop ℂ) : valueDivisor (fun _ ↦ c) a = 0 := by
  ext z; simp [← natCast_valueMultiplicity]

/-- `valueDivisor f⁻¹ ⊤ = valueDivisor f 0`. -/
theorem valueDivisor_inv (f : ℂ → ℂ) : valueDivisor f⁻¹ ⊤ = valueDivisor f 0 := by
  ext z; simp only [← natCast_valueMultiplicity, valueMultiplicity_inv]

end ValueDivisor

/-! ### Section 3: Reduced Multiplicity-Filtered Divisors -/

section FilteredDivisors

/-- Reduced restriction of `D : Function.locallyFinsupp ℂ ℤ` to points with `0 < D z` and
`P (D z).toNat`, assigning multiplicity `1` there and `0` elsewhere. -/
@[expose] noncomputable def reducedFilterDivisor (D : Function.locallyFinsupp ℂ ℤ) (P : ℕ → Prop) :
    Function.locallyFinsupp ℂ ℤ :=
  D.mapRange
    (fun n ↦ let _ := Classical.propDecidable (P n.toNat); if 0 < n ∧ P n.toNat then 1 else 0)
    (by simp)

/-- Definitional formula for `ValueDistribution.reducedFilterDivisor`. -/
theorem reducedFilterDivisor_def (D : Function.locallyFinsupp ℂ ℤ) (P : ℕ → Prop) :
    reducedFilterDivisor D P =
      D.mapRange
        (fun n ↦ let _ := Classical.propDecidable (P n.toNat); if 0 < n ∧ P n.toNat then 1 else 0)
        (by simp) := rfl

/-- Pointwise evaluation of `reducedFilterDivisor D P`. -/
theorem reducedFilterDivisor_apply (D : Function.locallyFinsupp ℂ ℤ) (P : ℕ → Prop) (z : ℂ) :
    reducedFilterDivisor D P z =
      let _ := Classical.propDecidable (P (D z).toNat)
      if 0 < D z ∧ P (D z).toNat then 1 else 0 := rfl

/-- Pointwise evaluation of `filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ P y.toNat)`. -/
theorem filterDivisor_valueDivisor_apply (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) (z : ℂ) :
    filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ P y.toNat) z =
      let _ := Classical.propDecidable (P (valueMultiplicity f a z))
      if 0 < valueMultiplicity f a z ∧ P (valueMultiplicity f a z) then
        (valueMultiplicity f a z : ℤ) else 0 := by
  classical
  simp only [filterDivisor_apply, ← natCast_valueMultiplicity, Int.toNat_natCast, Nat.cast_pos]

/-- Pointwise evaluation of `reducedFilterDivisor (valueDivisor f a) P`. -/
theorem reducedFilterDivisor_valueDivisor_apply (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    (z : ℂ) :
    reducedFilterDivisor (valueDivisor f a) P z =
      let _ := Classical.propDecidable (P (valueMultiplicity f a z))
      if 0 < valueMultiplicity f a z ∧ P (valueMultiplicity f a z) then 1 else 0 := by
  classical
  simp only [reducedFilterDivisor_apply, ← natCast_valueMultiplicity, Int.toNat_natCast,
    Nat.cast_pos]

/-- Reduced filtering of the zero divisor yields zero. -/
@[simp]
theorem reducedFilterDivisor_zero (P : ℕ → Prop) : reducedFilterDivisor 0 P = 0 := by
  classical
  refine Function.locallyFinsuppWithin.ext fun z ↦ ?_
  simp [reducedFilterDivisor_apply]

/-- `reducedFilterDivisor D P` is always nonnegative. -/
theorem reducedFilterDivisor_nonneg (D : Function.locallyFinsupp ℂ ℤ) (P : ℕ → Prop) :
    0 ≤ reducedFilterDivisor D P := fun z ↦ by
  classical
  rw [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, reducedFilterDivisor_apply]
  split_ifs <;> norm_num

/-- A reduced filtered divisor of a nonnegative divisor is bounded above by the original divisor. -/
theorem reducedFilterDivisor_le {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D) (P : ℕ → Prop) :
    reducedFilterDivisor D P ≤ D := fun z ↦ by
  classical
  rw [reducedFilterDivisor_apply]
  split_ifs with h
  · exact Int.add_one_le_of_lt h.1
  · exact hD z

/-- `reducedFilterDivisor D P` is bounded above by `D.truncate₁` when `0 ≤ D`. -/
theorem reducedFilterDivisor_le_truncate₁ {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D)
    (P : ℕ → Prop) : reducedFilterDivisor D P ≤ D.truncate₁ := fun z ↦ by
  classical
  rw [reducedFilterDivisor_apply, Function.locallyFinsuppWithin.truncate_apply]
  split_ifs with h
  · exact le_min (Int.add_one_le_of_lt h.1) le_rfl
  · exact le_min (hD z) zero_le_one

/-- Monotonicity of `reducedFilterDivisor` in the predicate `P` on positive multiplicities. -/
theorem reducedFilterDivisor_mono_pred (D : Function.locallyFinsupp ℂ ℤ) {P Q : ℕ → Prop}
    (hPQ : ∀ k : ℕ, 0 < k → P k → Q k) :
    reducedFilterDivisor D P ≤ reducedFilterDivisor D Q := fun z ↦ by
  classical
  rw [reducedFilterDivisor_apply, reducedFilterDivisor_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, hPQ _ (by have := h1.1; omega) h1.2⟩ h2
  · norm_num
  · exact le_rfl

/-- Congruence of `reducedFilterDivisor` for predicates equivalent on positive multiplicities. -/
theorem reducedFilterDivisor_congr_pred (D : Function.locallyFinsupp ℂ ℤ) {P Q : ℕ → Prop}
    (hPQ : ∀ k : ℕ, 0 < k → (P k ↔ Q k)) :
    reducedFilterDivisor D P = reducedFilterDivisor D Q :=
  le_antisymm (reducedFilterDivisor_mono_pred D fun k hk h ↦ (hPQ k hk).mp h)
    (reducedFilterDivisor_mono_pred D fun k hk h ↦ (hPQ k hk).mpr h)

/-- Splitting `D.truncate₁` along `P` and `¬ P` for a nonnegative divisor `D`. -/
theorem reducedFilterDivisor_add_compl {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D)
    (P : ℕ → Prop) :
    reducedFilterDivisor D P + reducedFilterDivisor D (fun k ↦ ¬ P k) = D.truncate₁ := by
  ext z
  classical
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, reducedFilterDivisor_apply,
    Function.locallyFinsuppWithin.truncate_apply]
  have hDz : 0 ≤ D z := by simpa using hD z
  by_cases hpos : 0 < D z
  · have hmin : min (D z) 1 = 1 := min_eq_right (by omega)
    by_cases hP : P (D z).toNat <;> simp [hpos, hP, hmin]
  · have h0 : D z = 0 := by omega
    simp [h0]

end FilteredDivisors

/-! ### Section 4: Filtered, Truncated, and Shared-Value Counting Functions -/

section CountingFunctions

private lemma locallyFinsupp_nsmul_apply (D : Function.locallyFinsupp ℂ ℤ) (n : ℕ) (z : ℂ) :
    (n • D) z = (n : ℤ) * D z := by
  rw [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]

/-- Locally finite divisor of points where `f` and `g` both assume `a` with the same multiplicity
at least `k + 1`, counted with multiplicity `1`. -/
@[expose] noncomputable def sharedSameMultDivisor (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) :
    Function.locallyFinsupp ℂ ℤ where
  toFun z :=
    if k + 1 ≤ valueMultiplicity f a z ∧ valueMultiplicity f a z = valueMultiplicity g a z
    then 1 else 0
  supportWithinDomain' _ _ := mem_univ _
  supportLocallyFiniteWithinDomain' z hz := by
    obtain ⟨t, ht_nhds, ht_fin⟩ := (valueDivisor f a).supportLocallyFiniteWithinDomain z hz
    refine ⟨t, ht_nhds, ht_fin.subset fun w hw ↦ ?_⟩
    simp only [mem_inter_iff, Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hw ⊢
    exact ⟨hw.1, by rw [valueDivisor_apply]; omega⟩

/-- Locally finite divisor of common simple `a`-points of `f` and `g`, counted with multiplicity
`1`. -/
@[expose] noncomputable def sharedSimpleDivisor (f g : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ where
  toFun z := if valueMultiplicity f a z = 1 ∧ valueMultiplicity g a z = 1 then 1 else 0
  supportWithinDomain' _ _ := mem_univ _
  supportLocallyFiniteWithinDomain' z hz := by
    obtain ⟨t, ht_nhds, ht_fin⟩ := (valueDivisor f a).supportLocallyFiniteWithinDomain z hz
    refine ⟨t, ht_nhds, ht_fin.subset fun w hw ↦ ?_⟩
    simp only [mem_inter_iff, Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hw ⊢
    exact ⟨hw.1, by rw [valueDivisor_apply, hw.2.1]; decide⟩

/-- Pointwise evaluation of `sharedSameMultDivisor`. -/
theorem sharedSameMultDivisor_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (z : ℂ) :
    sharedSameMultDivisor f g a k z =
      if k + 1 ≤ valueMultiplicity f a z ∧ valueMultiplicity f a z = valueMultiplicity g a z
      then 1 else 0 := rfl

/-- Pointwise evaluation of `sharedSimpleDivisor`. -/
theorem sharedSimpleDivisor_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    sharedSimpleDivisor f g a z =
      if valueMultiplicity f a z = 1 ∧ valueMultiplicity g a z = 1 then 1 else 0 := rfl

/-- Filtered logarithmic counting function `N(r, a, f | P)` counting `a`-points of `f` whose
positive multiplicity satisfies `P`, weighted by multiplicity. -/
@[expose] noncomputable def filteredLogCounting (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    (r : ℝ) : ℝ :=
  (filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ P y.toNat)).logCounting r

/-- Reduced filtered logarithmic counting function `N̄(r, a, f | P)` counting distinct `a`-points
of `f` whose positive multiplicity satisfies `P`, each with multiplicity `1`. -/
@[expose] noncomputable def reducedFilteredLogCounting (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    (r : ℝ) : ℝ :=
  (reducedFilterDivisor (valueDivisor f a) P).logCounting r

/-- `p`-truncated logarithmic counting function `N_p(r, a, f)`, capping each `a`-point's
multiplicity at `p`. -/
@[expose] noncomputable def kTruncatedLogCounting (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    ℝ :=
  ((valueDivisor f a).truncate (p : ℤ) (Int.natCast_nonneg p)).logCounting r

/-- Reduced logarithmic counting function for points where `f` and `g` share `a` with equal
multiplicity at least `k + 1`. -/
@[expose] noncomputable def sharedSameMultReducedCounting (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ)
    (r : ℝ) : ℝ :=
  (sharedSameMultDivisor f g a k).logCounting r

/-- Reduced logarithmic counting function for common simple `a`-points of `f` and `g`. -/
@[expose] noncomputable def sharedSimpleCounting (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  (sharedSimpleDivisor f g a).logCounting r

/-- Definitional formula for `ValueDistribution.filteredLogCounting`. -/
theorem filteredLogCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) (r : ℝ) :
    filteredLogCounting f a P r =
      (filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ P y.toNat)).logCounting r := rfl

/-- Definitional formula for `ValueDistribution.reducedFilteredLogCounting`. -/
theorem reducedFilteredLogCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) (r : ℝ) :
    reducedFilteredLogCounting f a P r =
      (reducedFilterDivisor (valueDivisor f a) P).logCounting r := rfl

/-- Definitional formula for `ValueDistribution.kTruncatedLogCounting`. -/
theorem kTruncatedLogCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    kTruncatedLogCounting f a p r =
      ((valueDivisor f a).truncate (p : ℤ) (Int.natCast_nonneg p)).logCounting r := rfl

/-- Definitional formula for `ValueDistribution.sharedSameMultReducedCounting`. -/
theorem sharedSameMultReducedCounting_def (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (r : ℝ) :
    sharedSameMultReducedCounting f g a k r = (sharedSameMultDivisor f g a k).logCounting r := rfl

/-- Definitional formula for `ValueDistribution.sharedSimpleCounting`. -/
theorem sharedSimpleCounting_def (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    sharedSimpleCounting f g a r = (sharedSimpleDivisor f g a).logCounting r := rfl

@[simp] theorem filteredLogCounting_eval_zero (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    filteredLogCounting f a P 0 = 0 := by simp [filteredLogCounting]

@[simp] theorem reducedFilteredLogCounting_eval_zero (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    reducedFilteredLogCounting f a P 0 = 0 := by simp [reducedFilteredLogCounting]

@[simp] theorem kTruncatedLogCounting_eval_zero (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    kTruncatedLogCounting f a p 0 = 0 := by simp [kTruncatedLogCounting]

@[simp] theorem sharedSameMultReducedCounting_eval_zero (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) :
    sharedSameMultReducedCounting f g a k 0 = 0 := by simp [sharedSameMultReducedCounting]

@[simp] theorem sharedSimpleCounting_eval_zero (f g : ℂ → ℂ) (a : WithTop ℂ) :
    sharedSimpleCounting f g a 0 = 0 := by simp [sharedSimpleCounting]

@[simp] theorem filteredLogCounting_const (c : ℂ) (a : WithTop ℂ) (P : ℕ → Prop) (r : ℝ) :
    filteredLogCounting (fun _ ↦ c) a P r = 0 := by
  have h0 : filterDivisor (valueDivisor (fun _ ↦ c) a) (fun _ y ↦ 0 < y ∧ P y.toNat) = 0 := by
    ext z; rw [filterDivisor_valueDivisor_apply]; simp
  rw [filteredLogCounting_def, h0, map_zero, Pi.zero_apply]

@[simp] theorem reducedFilteredLogCounting_const (c : ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    (r : ℝ) : reducedFilteredLogCounting (fun _ ↦ c) a P r = 0 := by
  simp [reducedFilteredLogCounting]

@[simp] theorem kTruncatedLogCounting_const (c : ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    kTruncatedLogCounting (fun _ ↦ c) a p r = 0 := by simp [kTruncatedLogCounting]

@[simp] theorem sharedSameMultReducedCounting_const_left (c : ℂ) (g : ℂ → ℂ) (a : WithTop ℂ)
    (k : ℕ) (r : ℝ) : sharedSameMultReducedCounting (fun _ ↦ c) g a k r = 0 := by
  simp [sharedSameMultReducedCounting, show sharedSameMultDivisor (fun _ ↦ c) g a k = 0 from by
    ext z; simp [sharedSameMultDivisor]]

@[simp] theorem sharedSameMultReducedCounting_const_right (f : ℂ → ℂ) (c : ℂ) (a : WithTop ℂ)
    (k : ℕ) (r : ℝ) : sharedSameMultReducedCounting f (fun _ ↦ c) a k r = 0 := by
  simp [sharedSameMultReducedCounting, show sharedSameMultDivisor f (fun _ ↦ c) a k = 0 from by
    ext z; simp [sharedSameMultDivisor]; omega]

@[simp] theorem sharedSimpleCounting_const_left (c : ℂ) (g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    sharedSimpleCounting (fun _ ↦ c) g a r = 0 := by
  simp [sharedSimpleCounting, show sharedSimpleDivisor (fun _ ↦ c) g a = 0 from by
    ext z; simp [sharedSimpleDivisor]]

@[simp] theorem sharedSimpleCounting_const_right (f : ℂ → ℂ) (c : ℂ) (a : WithTop ℂ) (r : ℝ) :
    sharedSimpleCounting f (fun _ ↦ c) a r = 0 := by
  simp [sharedSimpleCounting, show sharedSimpleDivisor f (fun _ ↦ c) a = 0 from by
    ext z; simp [sharedSimpleDivisor]]

/-- `filteredLogCounting` is an even function of `r`. -/
theorem filteredLogCounting_even (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    (filteredLogCounting f a P).Even := Function.locallyFinsuppWithin.logCounting_even _

/-- `reducedFilteredLogCounting` is an even function of `r`. -/
theorem reducedFilteredLogCounting_even (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    (reducedFilteredLogCounting f a P).Even := Function.locallyFinsuppWithin.logCounting_even _

/-- `kTruncatedLogCounting` is an even function of `r`. -/
theorem kTruncatedLogCounting_even (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    (kTruncatedLogCounting f a p).Even := Function.locallyFinsuppWithin.logCounting_even _

/-- `sharedSameMultReducedCounting` is an even function of `r`. -/
theorem sharedSameMultReducedCounting_even (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) :
    (sharedSameMultReducedCounting f g a k).Even := Function.locallyFinsuppWithin.logCounting_even _

/-- `sharedSimpleCounting` is an even function of `r`. -/
theorem sharedSimpleCounting_even (f g : ℂ → ℂ) (a : WithTop ℂ) :
    (sharedSimpleCounting f g a).Even := Function.locallyFinsuppWithin.logCounting_even _

private lemma sharedSameMultDivisor_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) :
    0 ≤ sharedSameMultDivisor f g a k := fun z ↦ by
  simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, sharedSameMultDivisor_apply]
  split_ifs <;> norm_num

private lemma sharedSimpleDivisor_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) :
    0 ≤ sharedSimpleDivisor f g a := fun z ↦ by
  simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, sharedSimpleDivisor_apply]
  split_ifs <;> norm_num

/-- For `1 ≤ r`, `filteredLogCounting f a P r` is nonnegative. -/
theorem filteredLogCounting_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) {r : ℝ}
    (hr : 1 ≤ r) : 0 ≤ filteredLogCounting f a P r :=
  Function.locallyFinsuppWithin.logCounting_nonneg
    (filterDivisor_nonneg (valueDivisor_nonneg f a) _) hr

/-- For `1 ≤ r`, `reducedFilteredLogCounting f a P r` is nonnegative. -/
theorem reducedFilteredLogCounting_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) {r : ℝ}
    (hr : 1 ≤ r) : 0 ≤ reducedFilteredLogCounting f a P r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (reducedFilterDivisor_nonneg _ P) hr

/-- For `1 ≤ r`, `kTruncatedLogCounting f a p r` is nonnegative. -/
theorem kTruncatedLogCounting_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ}
    (hr : 1 ≤ r) : 0 ≤ kTruncatedLogCounting f a p r :=
  Function.locallyFinsuppWithin.logCounting_nonneg
    (Function.locallyFinsuppWithin.truncate_nonneg _ _ (valueDivisor_nonneg f a)) hr

/-- For `1 ≤ r`, `sharedSameMultReducedCounting f g a k r` is nonnegative. -/
theorem sharedSameMultReducedCounting_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) {r : ℝ}
    (hr : 1 ≤ r) : 0 ≤ sharedSameMultReducedCounting f g a k r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (sharedSameMultDivisor_nonneg f g a k) hr

/-- For `1 ≤ r`, `sharedSimpleCounting f g a r` is nonnegative. -/
theorem sharedSimpleCounting_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ sharedSimpleCounting f g a r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (sharedSimpleDivisor_nonneg f g a) hr

/-- `filteredLogCounting f a P` is monotone on `(0, ∞)`. -/
theorem filteredLogCounting_monotoneOn (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    MonotoneOn (filteredLogCounting f a P) (Set.Ioi 0) :=
  Function.locallyFinsuppWithin.logCounting_mono
    (filterDivisor_nonneg (valueDivisor_nonneg f a) _)

/-- `reducedFilteredLogCounting f a P` is monotone on `(0, ∞)`. -/
theorem reducedFilteredLogCounting_monotoneOn (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    MonotoneOn (reducedFilteredLogCounting f a P) (Set.Ioi 0) :=
  Function.locallyFinsuppWithin.logCounting_mono (reducedFilterDivisor_nonneg _ P)

/-- `kTruncatedLogCounting f a p` is monotone on `(0, ∞)`. -/
theorem kTruncatedLogCounting_monotoneOn (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    MonotoneOn (kTruncatedLogCounting f a p) (Set.Ioi 0) :=
  Function.locallyFinsuppWithin.logCounting_mono
    (Function.locallyFinsuppWithin.truncate_nonneg _ _ (valueDivisor_nonneg f a))

/-- `sharedSameMultReducedCounting f g a k` is monotone on `(0, ∞)`. -/
theorem sharedSameMultReducedCounting_monotoneOn (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) :
    MonotoneOn (sharedSameMultReducedCounting f g a k) (Set.Ioi 0) :=
  Function.locallyFinsuppWithin.logCounting_mono (sharedSameMultDivisor_nonneg f g a k)

/-- `sharedSimpleCounting f g a` is monotone on `(0, ∞)`. -/
theorem sharedSimpleCounting_monotoneOn (f g : ℂ → ℂ) (a : WithTop ℂ) :
    MonotoneOn (sharedSimpleCounting f g a) (Set.Ioi 0) :=
  Function.locallyFinsuppWithin.logCounting_mono (sharedSimpleDivisor_nonneg f g a)

/-- Codiscrete congruence for `filteredLogCounting`. -/
theorem filteredLogCounting_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (P : ℕ → Prop) : filteredLogCounting f a P = filteredLogCounting g a P := by
  ext r; simp [filteredLogCounting, valueDivisor_congr_codiscrete hfg]

/-- Codiscrete congruence for `reducedFilteredLogCounting`. -/
theorem reducedFilteredLogCounting_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (P : ℕ → Prop) :
    reducedFilteredLogCounting f a P = reducedFilteredLogCounting g a P := by
  ext r; simp [reducedFilteredLogCounting, valueDivisor_congr_codiscrete hfg]

/-- Codiscrete congruence for `kTruncatedLogCounting`. -/
theorem kTruncatedLogCounting_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (p : ℕ) : kTruncatedLogCounting f a p = kTruncatedLogCounting g a p := by
  ext r; simp [kTruncatedLogCounting, valueDivisor_congr_codiscrete hfg]

/-- Congruence of `filteredLogCounting` for predicates equivalent on positive multiplicities. -/
theorem filteredLogCounting_congr_pred (f : ℂ → ℂ) (a : WithTop ℂ) {P Q : ℕ → Prop}
    (hPQ : ∀ k : ℕ, 0 < k → (P k ↔ Q k)) :
    filteredLogCounting f a P = filteredLogCounting f a Q := by
  ext r
  have hdiv : filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ P y.toNat) =
      filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ Q y.toNat) := by
    ext z
    rw [filterDivisor_valueDivisor_apply, filterDivisor_valueDivisor_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨h1.1, (hPQ _ h1.1).mp h1.2⟩ h2
    · exact absurd ⟨h2.1, (hPQ _ h2.1).mpr h2.2⟩ h1
    · rfl
  rw [filteredLogCounting_def, filteredLogCounting_def, hdiv]

/-- Codiscrete congruence for `sharedSameMultReducedCounting` in both function arguments. -/
theorem sharedSameMultReducedCounting_congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (a : WithTop ℂ) (k : ℕ) :
    sharedSameMultReducedCounting f₁ g₁ a k = sharedSameMultReducedCounting f₂ g₂ a k := by
  have hdiv : sharedSameMultDivisor f₁ g₁ a k = sharedSameMultDivisor f₂ g₂ a k := by
    ext z; simp [sharedSameMultDivisor_apply, valueMultiplicity_congr_codiscrete hf,
      valueMultiplicity_congr_codiscrete hg]
  ext r; simp [sharedSameMultReducedCounting, hdiv]

/-- Codiscrete congruence for `sharedSimpleCounting` in both function arguments. -/
theorem sharedSimpleCounting_congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (a : WithTop ℂ) :
    sharedSimpleCounting f₁ g₁ a = sharedSimpleCounting f₂ g₂ a := by
  have hdiv : sharedSimpleDivisor f₁ g₁ a = sharedSimpleDivisor f₂ g₂ a := by
    ext z; simp [sharedSimpleDivisor_apply, valueMultiplicity_congr_codiscrete hf,
      valueMultiplicity_congr_codiscrete hg]
  ext r; simp [sharedSimpleCounting, hdiv]

/-- Symmetry of `sharedSameMultReducedCounting` in `f` and `g`. -/
theorem sharedSameMultReducedCounting_symm (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (r : ℝ) :
    sharedSameMultReducedCounting f g a k r = sharedSameMultReducedCounting g f a k r := by
  have hdiv : sharedSameMultDivisor f g a k = sharedSameMultDivisor g f a k := by
    ext z; simp only [sharedSameMultDivisor_apply]; grind
  simp [sharedSameMultReducedCounting, hdiv]

/-- Symmetry of `sharedSimpleCounting` in `f` and `g`. -/
theorem sharedSimpleCounting_symm (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    sharedSimpleCounting f g a r = sharedSimpleCounting g f a r := by
  have hdiv : sharedSimpleDivisor f g a = sharedSimpleDivisor g f a := by
    ext z; simp only [sharedSimpleDivisor_apply, and_comm]
  simp [sharedSimpleCounting, hdiv]

/-- `0`-truncated counting function vanishes identically. -/
@[simp] theorem kTruncatedLogCounting_zero (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    kTruncatedLogCounting f a 0 r = 0 := by
  have h0 : (valueDivisor f a).truncate (0 : ℤ) (Int.natCast_nonneg 0) = 0 := by
    ext z
    have hnn : 0 ≤ valueDivisor f a z := by simpa using valueDivisor_nonneg f a z
    simp [min_eq_right hnn]
  simp [kTruncatedLogCounting, h0]

/-- `1`-truncated counting function equals `truncatedLogCounting`. -/
theorem kTruncatedLogCounting_one (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    kTruncatedLogCounting f a 1 r = truncatedLogCounting f a r := by
  rw [kTruncatedLogCounting_def, ← logCounting_valueDivisor_truncate₁]; rfl

/-- Inversion identity `kTruncatedLogCounting f⁻¹ ⊤ p = kTruncatedLogCounting f 0 p`. -/
@[simp] theorem kTruncatedLogCounting_inv (f : ℂ → ℂ) (p : ℕ) (r : ℝ) :
    kTruncatedLogCounting f⁻¹ ⊤ p r = kTruncatedLogCounting f 0 p r := by
  rw [kTruncatedLogCounting_def, kTruncatedLogCounting_def, valueDivisor_inv]

/-- Layer-cake decomposition: `N_p(r, a, f) = ∑ k ∈ Icc 1 p, N̄(r, a, f | k ≤ ·)`. -/
theorem kTruncatedLogCounting_eq_sum_reduced (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) (r : ℝ) :
    kTruncatedLogCounting f a p r =
      ∑ k ∈ Finset.Icc 1 p, reducedFilteredLogCounting f a (k ≤ ·) r := by
  have hdiv : (valueDivisor f a).truncate (p : ℤ) (Int.natCast_nonneg p) =
      ∑ k ∈ Finset.Icc 1 p, reducedFilterDivisor (valueDivisor f a) (k ≤ ·) := by
    ext z
    rw [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply,
      Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    set m := valueMultiplicity f a z
    have hsum : (∑ k ∈ Finset.Icc 1 p, reducedFilterDivisor (valueDivisor f a) (k ≤ ·) z) =
        ∑ k ∈ Finset.Icc 1 p, if k ≤ m then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [reducedFilterDivisor_valueDivisor_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.2 h2
      · exact absurd ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (hk1.trans h2), h2⟩ h1
      · rfl
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have hfilt : (Finset.Icc 1 p).filter (· ≤ m) = Finset.Icc 1 (min m p) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; tauto
    rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]
    exact_mod_cast (Nat.cast_min m p).symm
  rw [kTruncatedLogCounting_def, hdiv, map_sum, Finset.sum_apply]; rfl

/-- Explicit formula for `p = 2`: `N_2 = N(· = 1) + 2 * N̄(2 ≤ ·)`. -/
theorem kTruncatedLogCounting_two (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    kTruncatedLogCounting f a 2 r =
      filteredLogCounting f a (· = 1) r + 2 * reducedFilteredLogCounting f a (2 ≤ ·) r := by
  have hdiv : (valueDivisor f a).truncate ((2 : ℕ) : ℤ) (Int.natCast_nonneg 2) =
      filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ y.toNat = 1) +
        2 • reducedFilterDivisor (valueDivisor f a) (2 ≤ ·) := by
    ext z
    rw [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply,
      Function.locallyFinsuppWithin.coe_add, Pi.add_apply, locallyFinsupp_nsmul_apply,
      filterDivisor_valueDivisor_apply (P := (· = 1)), reducedFilterDivisor_valueDivisor_apply]
    dsimp only
    split_ifs <;> omega
  rw [kTruncatedLogCounting_def, hdiv, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  rfl

/-- For simple points (`· = 1`), filtered and reduced-filtered counting functions coincide. -/
theorem filteredLogCounting_eq_one_eq_reduced (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    filteredLogCounting f a (· = 1) r = reducedFilteredLogCounting f a (· = 1) r := by
  have hdiv : filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ y.toNat = 1) =
      reducedFilterDivisor (valueDivisor f a) (· = 1) := by
    ext z
    rw [filterDivisor_valueDivisor_apply (P := (· = 1)), reducedFilterDivisor_valueDivisor_apply]
    split_ifs with h <;> [simp [h.2]; rfl]
  rw [filteredLogCounting_def, reducedFilteredLogCounting_def, hdiv]

/-- For `1 ≤ r`, `kTruncatedLogCounting f a p r ≤ logCounting f a r`. -/
theorem kTruncatedLogCounting_le_logCounting (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ}
    (hr : 1 ≤ r) : kTruncatedLogCounting f a p r ≤ logCounting f a r := by
  rw [kTruncatedLogCounting_def, ← logCounting_valueDivisor]
  exact Function.locallyFinsuppWithin.logCounting_le
    (Function.locallyFinsuppWithin.truncate_le _ _ _) hr

/-- Monotonicity of `kTruncatedLogCounting` in the truncation order `p` for `1 ≤ r`. -/
theorem kTruncatedLogCounting_mono_p (f : ℂ → ℂ) (a : WithTop ℂ) {p q : ℕ} (hpq : p ≤ q)
    {r : ℝ} (hr : 1 ≤ r) : kTruncatedLogCounting f a p r ≤ kTruncatedLogCounting f a q r := by
  apply Function.locallyFinsuppWithin.logCounting_le _ hr
  intro z
  simp only [Function.locallyFinsuppWithin.truncate_apply]
  exact min_le_min_left _ (Int.ofNat_le.mpr hpq)

/-- For `1 ≤ r`, `kTruncatedLogCounting f a p r ≤ p * truncatedLogCounting f a r`. -/
theorem kTruncatedLogCounting_le_mul_truncated (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) {r : ℝ}
    (hr : 1 ≤ r) : kTruncatedLogCounting f a p r ≤ (p : ℝ) * truncatedLogCounting f a r := by
  rw [kTruncatedLogCounting_def, ← logCounting_valueDivisor_truncate₁]
  have hdiv : (valueDivisor f a).truncate (p : ℤ) (Int.natCast_nonneg p) ≤
      p • (valueDivisor f a).truncate₁ := fun z ↦ by
    rw [Function.locallyFinsuppWithin.truncate_apply, locallyFinsupp_nsmul_apply,
      Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply]
    rcases Nat.eq_zero_or_pos (valueMultiplicity f a z) with hm0 | hmpos
    · simp [hm0]
    · have h1 : min (valueMultiplicity f a z : ℤ) 1 = 1 := min_eq_right (by omega)
      rw [h1, mul_one]
      exact min_le_right _ _
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  simpa [nsmul_eq_mul] using hle

/-- If every positive multiplicity satisfying `P` is at least `m`, then for `1 ≤ r`,
`m * reducedFilteredLogCounting f a P r ≤ filteredLogCounting f a P r`. -/
theorem mul_reducedFilteredLogCounting_le_filteredLogCounting (f : ℂ → ℂ) (a : WithTop ℂ)
    {P : ℕ → Prop} {m : ℕ} (hm : ∀ k : ℕ, 0 < k → P k → m ≤ k) {r : ℝ} (hr : 1 ≤ r) :
    (m : ℝ) * reducedFilteredLogCounting f a P r ≤ filteredLogCounting f a P r := by
  have hdiv : m • reducedFilterDivisor (valueDivisor f a) P ≤
      filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ P y.toNat) :=
    fun z ↦ by
      classical
      rw [locallyFinsupp_nsmul_apply, reducedFilterDivisor_valueDivisor_apply,
        filterDivisor_valueDivisor_apply]
      split_ifs with h
      · rw [mul_one]; exact_mod_cast hm _ h.1 h.2
      · simp
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  simpa [filteredLogCounting, reducedFilteredLogCounting, nsmul_eq_mul] using hle

/-- Monotonicity of `filteredLogCounting` in the predicate `P` for `1 ≤ r`. -/
theorem filteredLogCounting_mono_pred (f : ℂ → ℂ) (a : WithTop ℂ) {P Q : ℕ → Prop}
    (hPQ : ∀ k : ℕ, 0 < k → P k → Q k) {r : ℝ} (hr : 1 ≤ r) :
    filteredLogCounting f a P r ≤ filteredLogCounting f a Q r := by
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  classical
  rw [filterDivisor_valueDivisor_apply, filterDivisor_valueDivisor_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, hPQ _ h1.1 h1.2⟩ h2
  · exact Int.natCast_nonneg _
  · exact le_rfl

/-- Monotonicity of `reducedFilteredLogCounting` in the predicate `P` for `1 ≤ r`. -/
theorem reducedFilteredLogCounting_mono_pred (f : ℂ → ℂ) (a : WithTop ℂ) {P Q : ℕ → Prop}
    (hPQ : ∀ k : ℕ, 0 < k → P k → Q k) {r : ℝ} (hr : 1 ≤ r) :
    reducedFilteredLogCounting f a P r ≤ reducedFilteredLogCounting f a Q r :=
  Function.locallyFinsuppWithin.logCounting_le (reducedFilterDivisor_mono_pred _ hPQ) hr

/-- For `1 ≤ r`, `reducedFilteredLogCounting f a P r ≤ filteredLogCounting f a P r`. -/
theorem reducedFilteredLogCounting_le_filteredLogCounting (f : ℂ → ℂ) (a : WithTop ℂ)
    (P : ℕ → Prop) {r : ℝ} (hr : 1 ≤ r) :
    reducedFilteredLogCounting f a P r ≤ filteredLogCounting f a P r := by
  have hdiv : reducedFilterDivisor (valueDivisor f a) P ≤
      filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ P y.toNat) := fun z ↦ by
    classical
    rw [reducedFilterDivisor_valueDivisor_apply, filterDivisor_valueDivisor_apply]
    split_ifs with h
    · exact Int.add_one_le_of_lt (Nat.cast_pos.mpr h.1)
    · exact le_rfl
  exact Function.locallyFinsuppWithin.logCounting_le hdiv hr

/-- For `1 ≤ r`, `reducedFilteredLogCounting f a P r ≤ truncatedLogCounting f a r`. -/
theorem reducedFilteredLogCounting_le_truncatedLogCounting (f : ℂ → ℂ) (a : WithTop ℂ)
    (P : ℕ → Prop) {r : ℝ} (hr : 1 ≤ r) :
    reducedFilteredLogCounting f a P r ≤ truncatedLogCounting f a r := by
  rw [reducedFilteredLogCounting_def, ← logCounting_valueDivisor_truncate₁]
  exact Function.locallyFinsuppWithin.logCounting_le
    (reducedFilterDivisor_le_truncate₁ (valueDivisor_nonneg f a) P) hr

/-- For `1 ≤ r`, `filteredLogCounting f a P r ≤ logCounting f a r`. -/
theorem filteredLogCounting_le_logCounting (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) {r : ℝ}
    (hr : 1 ≤ r) : filteredLogCounting f a P r ≤ logCounting f a r := by
  rw [filteredLogCounting_def, ← logCounting_valueDivisor]
  exact Function.locallyFinsuppWithin.logCounting_le
    (filterDivisor_le (valueDivisor_nonneg f a) _) hr

/-- For `1 ≤ r`, `reducedFilteredLogCounting f a P r ≤ logCounting f a r`. -/
theorem reducedFilteredLogCounting_le_logCounting (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    {r : ℝ} (hr : 1 ≤ r) :
    reducedFilteredLogCounting f a P r ≤ logCounting f a r :=
  (reducedFilteredLogCounting_le_filteredLogCounting f a P hr).trans
    (filteredLogCounting_le_logCounting f a P hr)

/-- Antitonicity of `sharedSameMultReducedCounting` in `k` for `1 ≤ r`. -/
theorem sharedSameMultReducedCounting_anti_k (f g : ℂ → ℂ) (a : WithTop ℂ) {k l : ℕ}
    (hkl : k ≤ l) {r : ℝ} (hr : 1 ≤ r) :
    sharedSameMultReducedCounting f g a l r ≤ sharedSameMultReducedCounting f g a k r := by
  apply Function.locallyFinsuppWithin.logCounting_le _ hr
  intro z
  simp only [sharedSameMultDivisor_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨(Nat.succ_le_succ hkl).trans h1.1, h1.2⟩ h2
  · norm_num
  · exact le_rfl

/-- For `1 ≤ r`, `sharedSimpleCounting f g a r ≤ filteredLogCounting f a (· = 1) r`. -/
theorem sharedSimpleCounting_le_filteredLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ}
    (hr : 1 ≤ r) : sharedSimpleCounting f g a r ≤ filteredLogCounting f a (· = 1) r := by
  apply Function.locallyFinsuppWithin.logCounting_le _ hr
  intro z
  rw [sharedSimpleDivisor_apply, filterDivisor_valueDivisor_apply (P := (· = 1))]
  split_ifs with h1 h2 h2
  · simp [h1.1]
  · exact absurd ⟨by rw [h1.1]; exact Nat.zero_lt_one, h1.1⟩ h2
  · simp [h2.2]
  · exact le_rfl

/-- For `1 ≤ r`, `sharedSameMultReducedCounting f g a k r` is bounded above by
`reducedFilteredLogCounting f a (k + 1 ≤ ·) r`. -/
theorem sharedSameMultReducedCounting_le_reducedFilteredLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ)
    (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    sharedSameMultReducedCounting f g a k r ≤ reducedFilteredLogCounting f a (k + 1 ≤ ·) r := by
  apply Function.locallyFinsuppWithin.logCounting_le _ hr
  intro z
  simp only [sharedSameMultDivisor_apply, reducedFilterDivisor_valueDivisor_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨Nat.lt_of_lt_of_le (Nat.succ_pos k) h1.1, h1.1⟩ h2
  · norm_num
  · exact le_rfl

/-- Decomposition `N̄(r, a, f) = N(r, a, f | · ≤ 1) + N̄(r, a, f | 2 ≤ ·)`. -/
theorem truncatedLogCounting_eq_filtered_le_one_add_reduced_ge_two (f : ℂ → ℂ) (a : WithTop ℂ)
    (r : ℝ) :
    truncatedLogCounting f a r =
      filteredLogCounting f a (· ≤ 1) r + reducedFilteredLogCounting f a (2 ≤ ·) r := by
  have h1 : filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ y.toNat ≤ 1) =
      reducedFilterDivisor (valueDivisor f a) (· ≤ 1) := by
    ext z
    rw [filterDivisor_valueDivisor_apply (P := (· ≤ 1)), reducedFilterDivisor_valueDivisor_apply]
    split_ifs with h <;> [simp [show valueMultiplicity f a z = 1 by omega]; rfl]
  have h2 : reducedFilterDivisor (valueDivisor f a) (fun k ↦ ¬ k ≤ 1) =
      reducedFilterDivisor (valueDivisor f a) (2 ≤ ·) :=
    reducedFilterDivisor_congr_pred _ fun k _ ↦ by omega
  have hsum := reducedFilterDivisor_add_compl (valueDivisor_nonneg f a) (· ≤ 1)
  rw [← h1, h2] at hsum
  rw [← logCounting_valueDivisor_truncate₁, ← hsum, map_add, Pi.add_apply]
  rfl

end CountingFunctions

/-! ### Section 5: Classical, Truncated, and Ramification Deficiencies -/

section Deficiencies

/-- Classical Nevanlinna deficiency `δ(a, f) = 1 - limsup_{r → ∞} N(r, a, f) / T(r, f)`. -/
@[expose] noncomputable def classicalDeficiency (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ :=
  1 - Filter.limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop

/-- Truncated Nevanlinna deficiency of order `p`:
`δ_p(a, f) = 1 - limsup_{r → ∞} N_p(r, a, f) / T(r, f)`. -/
@[expose] noncomputable def truncatedDeficiency (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) : ℝ :=
  1 - Filter.limsup (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop

/-- Ramification deficiency `Θ(a, f) = 1 - limsup_{r → ∞} N̄(r, a, f) / T(r, f)`. -/
@[expose] noncomputable def ramificationDeficiency (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ :=
  1 - Filter.limsup (fun r ↦ truncatedLogCounting f a r / characteristic f ⊤ r) atTop

/-- Definitional formula for `ValueDistribution.classicalDeficiency`. -/
theorem classicalDeficiency_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    classicalDeficiency f a =
      1 - Filter.limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop :=
  rfl

/-- Definitional formula for `ValueDistribution.truncatedDeficiency`. -/
theorem truncatedDeficiency_def (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    truncatedDeficiency f a p =
      1 - Filter.limsup (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop :=
  rfl

/-- Definitional formula for `ValueDistribution.ramificationDeficiency`. -/
theorem ramificationDeficiency_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    ramificationDeficiency f a =
      1 - Filter.limsup (fun r ↦ truncatedLogCounting f a r / characteristic f ⊤ r) atTop :=
  rfl

/-- `truncatedDeficiency f a 1` equals `ramificationDeficiency f a`. -/
theorem truncatedDeficiency_one_eq_ramificationDeficiency (f : ℂ → ℂ) (a : WithTop ℂ) :
    truncatedDeficiency f a 1 = ramificationDeficiency f a := by
  simp only [truncatedDeficiency_def, ramificationDeficiency_def, kTruncatedLogCounting_one]

private lemma valueDivisor_eq_zero_of_not_meromorphic {f : ℂ → ℂ} (hf : ¬ Meromorphic f)
    (a : WithTop ℂ) : valueDivisor f a = 0 := by
  ext z
  cases a with
  | top =>
    have hno : ¬ MeromorphicOn f univ := fun hm ↦ hf fun w ↦ hm w (mem_univ w)
    rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
      divisor_eq_zero_of_not_meromorphicOn hno]
    simp
  | coe a₀ =>
    have hno : ¬ MeromorphicOn (fun w ↦ f w - a₀) univ := fun hm ↦ by
      apply hf
      have heq : f = fun w ↦ (f w - a₀) + a₀ := by ext w; ring
      rw [heq]
      exact Meromorphic.add (fun w ↦ hm w (mem_univ w)) (Meromorphic.const a₀)
    rw [valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply,
      divisor_eq_zero_of_not_meromorphicOn hno]
    simp

private lemma logCounting_eq_zero_of_not_nonconst {f : ℂ → ℂ}
    (h : ¬ (Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)) (a : WithTop ℂ)
    (r : ℝ) : logCounting f a r = 0 := by
  by_cases hf : Meromorphic f
  · have hc : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := by by_contra hne; exact h ⟨hf, hne⟩
    obtain ⟨w, hw⟩ := hc
    rw [← logCounting_valueDivisor, valueDivisor_congr_codiscrete hw, logCounting_valueDivisor,
      logCounting_const, Pi.zero_apply]
  · rw [← logCounting_valueDivisor, valueDivisor_eq_zero_of_not_meromorphic hf a, map_zero,
      Pi.zero_apply]

private lemma kTruncatedLogCounting_eq_zero_of_not_nonconst {f : ℂ → ℂ}
    (h : ¬ (Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)) (a : WithTop ℂ)
    (p : ℕ) (r : ℝ) : kTruncatedLogCounting f a p r = 0 := by
  by_cases hf : Meromorphic f
  · have hc : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := by by_contra hne; exact h ⟨hf, hne⟩
    obtain ⟨w, hw⟩ := hc
    rw [kTruncatedLogCounting_congr_codiscrete hw a p, kTruncatedLogCounting_const]
  · simp [kTruncatedLogCounting, valueDivisor_eq_zero_of_not_meromorphic hf a]

private lemma exists_abs_proximity_add_logCounting_sub_characteristic_le {f : ℂ → ℂ}
    (hf : Meromorphic f) (a : WithTop ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, |proximity f a r + logCounting f a r - characteristic f ⊤ r| ≤ C := by
  cases a with
  | top =>
    exact ⟨0, le_rfl, fun r ↦ by
      rw [show characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r from rfl,
        sub_self, abs_zero]⟩
  | coe a₀ =>
    let g : ℂ → ℂ := fun z ↦ f z - a₀
    let C₁ : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
    let C₂ : ℝ := Real.posLog ‖a₀‖ + Real.log 2
    refine ⟨C₁ + C₂, add_nonneg ((abs_nonneg _).trans (le_max_left _ _))
      (add_nonneg Real.posLog_nonneg (Real.log_nonneg (by norm_num))), fun r ↦ ?_⟩
    have hinv := characteristic_sub_characteristic_inv_le (hf.fun_sub (Meromorphic.const a₀))
      (R := r)
    have hsh : |characteristic g ⊤ r - characteristic f ⊤ r| ≤ C₂ := by
      simpa only [abs_sub_comm] using
        abs_characteristic_sub_characteristic_shift_le (a₀ := a₀) (r := r) hf
    have hsum : proximity f (a₀ : ℂ) r + logCounting f (a₀ : ℂ) r = characteristic g⁻¹ ⊤ r := by
      rw [proximity_coe_eq_proximity_sub_const_zero, logCounting_coe_eq_logCounting_sub_const_zero]
      change proximity g 0 r + logCounting g 0 r = characteristic g⁻¹ ⊤ r
      rw [← proximity_inv, ← logCounting_inv]; rfl
    rw [hsum]
    calc |characteristic g⁻¹ ⊤ r - characteristic f ⊤ r|
        ≤ |characteristic g⁻¹ ⊤ r - characteristic g ⊤ r| +
            |characteristic g ⊤ r - characteristic f ⊤ r| := abs_sub_le _ _ _
      _ = |characteristic g ⊤ r - characteristic g⁻¹ ⊤ r| +
            |characteristic g ⊤ r - characteristic f ⊤ r| := by
          rw [abs_sub_comm (characteristic g⁻¹ ⊤ r)]
      _ ≤ C₁ + C₂ := add_le_add hinv hsh

private lemma exists_logCounting_le_characteristic_add {f : ℂ → ℂ} (hf : Meromorphic f)
    (a : WithTop ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → logCounting f a r ≤ characteristic f ⊤ r + C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_proximity_add_logCounting_sub_characteristic_le hf a
  refine ⟨C, hC0, fun r _ ↦ ?_⟩
  have hm : 0 ≤ proximity f a r := proximity_nonneg (f := f) (a := a) r
  have hab := (abs_le.mp (hC r)).2
  linarith

private lemma ratio_logCounting_isBoundedUnder (f : ℂ → ℂ) (a : WithTop ℂ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun r ↦ logCounting f a r / characteristic f ⊤ r) := by
  by_cases h : Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨C, _, hC⟩ := exists_logCounting_le_characteristic_add h.1 a
    refine ⟨1 + C, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_characteristic_top_atTop h.1 h.2).eventually_ge_atTop 1] with r hr1 hT1
    have hTpos : 0 < characteristic f ⊤ r := zero_lt_one.trans_le hT1
    have hN := hC r hr1
    rw [div_le_iff₀ hTpos]
    nlinarith
  · refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    simp [logCounting_eq_zero_of_not_nonconst h a r]

private lemma ratio_logCounting_isCoboundedUnder (f : ℂ → ℂ) (a : WithTop ℂ) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun r ↦ logCounting f a r / characteristic f ⊤ r) :=
  IsCoboundedUnder.of_frequently_ge (a := 0) <|
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦
      div_nonneg (logCounting_nonneg hr) (characteristic_nonneg hr)).frequently

private lemma limsup_ratio_logCounting_le_one (f : ℂ → ℂ) (a : WithTop ℂ) :
    Filter.limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop ≤ 1 := by
  rw [Filter.limsup_le_iff (ratio_logCounting_isCoboundedUnder f a)
    (ratio_logCounting_isBoundedUnder f a)]
  intro y hy
  by_cases h : Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨C, _, hC⟩ := exists_logCounting_le_characteristic_add h.1 a
    have hε : 0 < y - 1 := sub_pos.mpr hy
    have hT_atTop := tendsto_characteristic_top_atTop h.1 h.2
    filter_upwards [eventually_ge_atTop (1 : ℝ), hT_atTop.eventually_gt_atTop 0,
      hT_atTop.eventually_gt_atTop (max C 0 / (y - 1))] with r hr1 hTpos hTbig
    have hN := hC r hr1
    have hC_lt : C < (y - 1) * characteristic f ⊤ r := by
      have h1 : C / (y - 1) ≤ max C 0 / (y - 1) :=
        div_le_div_of_nonneg_right (le_max_left C 0) hε.le
      exact (div_lt_iff₀ hε).mp (h1.trans_lt hTbig) |>.trans_eq (mul_comm _ _)
    rw [div_lt_iff₀ hTpos]
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    rw [logCounting_eq_zero_of_not_nonconst h a r, zero_div]
    linarith

private lemma ratio_kTruncated_isBoundedUnder (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) := by
  by_cases h : Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨C, _, hC⟩ := exists_logCounting_le_characteristic_add h.1 a
    refine ⟨1 + C, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_characteristic_top_atTop h.1 h.2).eventually_ge_atTop 1] with r hr1 hT1
    have hTpos : 0 < characteristic f ⊤ r := zero_lt_one.trans_le hT1
    have hN : kTruncatedLogCounting f a p r ≤ characteristic f ⊤ r + C :=
      (kTruncatedLogCounting_le_logCounting f a p hr1).trans (hC r hr1)
    rw [div_le_iff₀ hTpos]
    nlinarith
  · refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    simp [kTruncatedLogCounting_eq_zero_of_not_nonconst h a p r]

private lemma ratio_kTruncated_isCoboundedUnder (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) :=
  IsCoboundedUnder.of_frequently_ge (a := 0) <|
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦
      div_nonneg (kTruncatedLogCounting_nonneg f a p hr) (characteristic_nonneg hr)).frequently

private lemma limsup_ratio_kTruncated_le_one (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    Filter.limsup (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop ≤ 1 := by
  refine (Filter.limsup_le_limsup ?_ (ratio_kTruncated_isCoboundedUnder f a p)
    (ratio_logCounting_isBoundedUnder f a)).trans (limsup_ratio_logCounting_le_one f a)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact div_le_div_of_nonneg_right (kTruncatedLogCounting_le_logCounting f a p hr)
    (characteristic_nonneg hr)

/-- `classicalDeficiency f a` is always nonnegative. -/
theorem classicalDeficiency_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) :
    0 ≤ classicalDeficiency f a := sub_nonneg.mpr (limsup_ratio_logCounting_le_one f a)

/-- `classicalDeficiency f a` is always at most `1`. -/
theorem classicalDeficiency_le_one (f : ℂ → ℂ) (a : WithTop ℂ) :
    classicalDeficiency f a ≤ 1 := by
  have hle : 0 ≤ Filter.limsup
      (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop :=
    Filter.le_limsup_of_frequently_le
      (((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦
        div_nonneg (logCounting_nonneg hr) (characteristic_nonneg hr)).frequently)
      (ratio_logCounting_isBoundedUnder f a)
  linarith [classicalDeficiency_def f a]

/-- `classicalDeficiency f a` is bounded above by `truncatedDeficiency f a p` for every `p : ℕ`. -/
theorem classicalDeficiency_le_truncatedDeficiency (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    classicalDeficiency f a ≤ truncatedDeficiency f a p := by
  have hlim : Filter.limsup (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop ≤
      Filter.limsup (fun r ↦ logCounting f a r / characteristic f ⊤ r) atTop := by
    refine Filter.limsup_le_limsup ?_ (ratio_kTruncated_isCoboundedUnder f a p)
      (ratio_logCounting_isBoundedUnder f a)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact div_le_div_of_nonneg_right (kTruncatedLogCounting_le_logCounting f a p hr)
      (characteristic_nonneg hr)
  simp only [classicalDeficiency_def, truncatedDeficiency_def]
  linarith

/-- `truncatedDeficiency f a p` is always nonnegative. -/
theorem truncatedDeficiency_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    0 ≤ truncatedDeficiency f a p := sub_nonneg.mpr (limsup_ratio_kTruncated_le_one f a p)

/-- `truncatedDeficiency f a p` is always at most `1`. -/
theorem truncatedDeficiency_le_one (f : ℂ → ℂ) (a : WithTop ℂ) (p : ℕ) :
    truncatedDeficiency f a p ≤ 1 := by
  have hle : 0 ≤ Filter.limsup
      (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop :=
    Filter.le_limsup_of_frequently_le
      (((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦
        div_nonneg (kTruncatedLogCounting_nonneg f a p hr)
          (characteristic_nonneg hr)).frequently)
      (ratio_kTruncated_isBoundedUnder f a p)
  linarith [truncatedDeficiency_def f a p]

/-- `ramificationDeficiency f a` is always nonnegative. -/
theorem ramificationDeficiency_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) :
    0 ≤ ramificationDeficiency f a := by
  rw [← truncatedDeficiency_one_eq_ramificationDeficiency]; exact truncatedDeficiency_nonneg f a 1

/-- `ramificationDeficiency f a` is always at most `1`. -/
theorem ramificationDeficiency_le_one (f : ℂ → ℂ) (a : WithTop ℂ) :
    ramificationDeficiency f a ≤ 1 := by
  rw [← truncatedDeficiency_one_eq_ramificationDeficiency]; exact truncatedDeficiency_le_one f a 1

/-- `truncatedDeficiency f a p` is antitone in the truncation order `p`. -/
theorem truncatedDeficiency_antitone (f : ℂ → ℂ) (a : WithTop ℂ) {p q : ℕ} (hpq : p ≤ q) :
    truncatedDeficiency f a q ≤ truncatedDeficiency f a p := by
  have hlim : Filter.limsup (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop ≤
      Filter.limsup (fun r ↦ kTruncatedLogCounting f a q r / characteristic f ⊤ r) atTop := by
    refine Filter.limsup_le_limsup ?_ (ratio_kTruncated_isCoboundedUnder f a p)
      (ratio_kTruncated_isBoundedUnder f a q)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact div_le_div_of_nonneg_right (kTruncatedLogCounting_mono_p f a hpq hr)
      (characteristic_nonneg hr)
  simp only [truncatedDeficiency_def]
  linarith

/-- Asymptotic upper bound `N_p(r, a, f) ≤ (1 - δ_p(a, f) + ε) * T(r, f)` for `ε > 0`. -/
theorem kTruncatedLogCounting_le_one_sub_truncatedDeficiency_add (f : ℂ → ℂ) (a : WithTop ℂ)
    (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop,
      kTruncatedLogCounting f a p r ≤
        (1 - truncatedDeficiency f a p + ε) * characteristic f ⊤ r := by
  by_cases h : Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · have hlt : ∀ᶠ r : ℝ in atTop,
        kTruncatedLogCounting f a p r / characteristic f ⊤ r <
          (1 - truncatedDeficiency f a p) + ε := by
      have heq : 1 - truncatedDeficiency f a p =
          Filter.limsup (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop := by
        rw [truncatedDeficiency_def]; ring
      rw [heq]
      exact Filter.eventually_lt_add_pos_of_limsup_le
        (ratio_kTruncated_isBoundedUnder f a p) le_rfl hε
    filter_upwards [hlt, (tendsto_characteristic_top_atTop h.1 h.2).eventually_gt_atTop 0]
      with r hr hTpos
    exact ((div_lt_iff₀ hTpos).mp hr).le
  · have hlim0 : Filter.limsup
        (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) atTop = 0 := by
      have hev : (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) =ᶠ[atTop]
          fun _ ↦ (0 : ℝ) :=
        Eventually.of_forall fun r ↦ by
          dsimp; rw [kTruncatedLogCounting_eq_zero_of_not_nonconst h a p r, zero_div]
      rw [Filter.limsup_congr hev, Filter.limsup_const]
    have hdef1 : truncatedDeficiency f a p = 1 := by rw [truncatedDeficiency_def, hlim0, sub_zero]
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [kTruncatedLogCounting_eq_zero_of_not_nonconst h a p r, hdef1]
    exact mul_nonneg (by linarith) (characteristic_nonneg hr)

/-- Asymptotic upper bound `N̄(r, a, f) ≤ (1 - Θ(a, f) + ε) * T(r, f)` for `ε > 0`. -/
theorem truncatedLogCounting_le_one_sub_ramificationDeficiency_add (f : ℂ → ℂ) (a : WithTop ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop,
      truncatedLogCounting f a r ≤ (1 - ramificationDeficiency f a + ε) * characteristic f ⊤ r := by
  simpa only [← kTruncatedLogCounting_one, ← truncatedDeficiency_one_eq_ramificationDeficiency]
    using kTruncatedLogCounting_le_one_sub_truncatedDeficiency_add f a 1 hε

/-- If `f` omits `a` everywhere (in the sense that `valueMultiplicity f a z = 0` for all `z`),
then `truncatedDeficiency f a p = 1`. -/
theorem truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero {f : ℂ → ℂ}
    {a : WithTop ℂ} (h : ∀ z : ℂ, valueMultiplicity f a z = 0) (p : ℕ) :
    truncatedDeficiency f a p = 1 := by
  have hdiv : valueDivisor f a = 0 := by ext z; simp [valueDivisor_apply, h z]
  have hfun : (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) = fun _ ↦ 0 := by
    ext r; simp [kTruncatedLogCounting_def, hdiv]
  rw [truncatedDeficiency_def, hfun, Filter.limsup_const, sub_zero]

/-- Codiscrete congruence for `classicalDeficiency`. -/
theorem classicalDeficiency_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) : classicalDeficiency f a = classicalDeficiency g a := by
  have hev : (fun r ↦ logCounting f a r / characteristic f ⊤ r) =ᶠ[atTop]
      (fun r ↦ logCounting g a r / characteristic g ⊤ r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← logCounting_valueDivisor, ← logCounting_valueDivisor,
      valueDivisor_congr_codiscrete hfg, characteristic_congr_codiscrete hfg hr.ne']
  simp only [classicalDeficiency_def, Filter.limsup_congr hev]

/-- Codiscrete congruence for `truncatedDeficiency`. -/
theorem truncatedDeficiency_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (p : ℕ) : truncatedDeficiency f a p = truncatedDeficiency g a p := by
  have hev : (fun r ↦ kTruncatedLogCounting f a p r / characteristic f ⊤ r) =ᶠ[atTop]
      (fun r ↦ kTruncatedLogCounting g a p r / characteristic g ⊤ r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [kTruncatedLogCounting_congr_codiscrete hfg a p, characteristic_congr_codiscrete hfg hr.ne']
  simp only [truncatedDeficiency_def, Filter.limsup_congr hev]

/-- Codiscrete congruence for `ramificationDeficiency`. -/
theorem ramificationDeficiency_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) : ramificationDeficiency f a = ramificationDeficiency g a := by
  simp only [← truncatedDeficiency_one_eq_ramificationDeficiency]
  exact truncatedDeficiency_congr_codiscrete hfg a 1

/-- Bridge between `classicalDeficiency` and the `ENNReal.ofReal` `limsup` representation used
in `Defs` and `Clunie`. -/
theorem classicalDeficiency_eq_one_sub_toReal_limsup (f : ℂ → ℂ) (a : WithTop ℂ) :
    classicalDeficiency f a =
      1 - (Filter.limsup (fun r : ℝ ↦
        ENNReal.ofReal (logCounting f a r / characteristic f ⊤ r)) atTop).toReal := by
  let u : ℝ → ℝ := fun r ↦ logCounting f a r / characteristic f ⊤ r
  let L : ℝ := Filter.limsup u atTop
  let E : ℝ≥0∞ := Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop
  have hL0 : 0 ≤ L := by linarith [classicalDeficiency_def f a, classicalDeficiency_le_one f a]
  have hE_le : ∀ {ε : ℝ}, 0 < ε → E ≤ ENNReal.ofReal (L + ε) := fun {ε} hε ↦ by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_lt_add_pos_of_limsup_le
      (ratio_logCounting_isBoundedUnder f a) le_rfl hε] with r hr
    exact ENNReal.ofReal_le_ofReal hr.le
  have hE_ne_top : E ≠ ⊤ := ((hE_le zero_lt_one).trans_lt ENNReal.ofReal_lt_top).ne
  have hE_le_L : E.toReal ≤ L := le_of_forall_pos_le_add fun ε hε ↦
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE_le hε)).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  have hL_le_E : L ≤ E.toReal := by
    by_contra! hlt
    let c : ℝ := (E.toReal + L) / 2
    have hEc : E < ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal hE_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (by dsimp only [c]; linarith [ENNReal.toReal_nonneg (a := E)])).mpr
        (by dsimp only [c]; linarith)
    have hev : ∀ᶠ r : ℝ in atTop, u r ≤ c := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt hEc] with r hr
      by_contra! hcu
      exact not_lt.mpr (ENNReal.ofReal_le_ofReal hcu.le) hr
    have hLc : L ≤ c := Filter.limsup_le_of_le (ratio_logCounting_isCoboundedUnder f a) hev
    dsimp only [c] at hLc; linarith
  rw [classicalDeficiency_def, show E.toReal = L from le_antisymm hE_le_L hL_le_E]

/-- Unification of `ValueDistribution.nevanlinnaDeficiency` (`Defs`) and
`ValueDistribution.classicalDeficiency` (`WeightedDeficiency`): for any non-constant meromorphic
function `f : ℂ → ℂ` and `a : WithTop ℂ`,
`nevanlinnaDeficiency f a = ENNReal.ofReal (classicalDeficiency f a)`. -/
theorem nevanlinnaDeficiency_eq_ofReal_classicalDeficiency {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a : WithTop ℂ) :
    nevanlinnaDeficiency f a = ENNReal.ofReal (classicalDeficiency f a) := by
  let u : ℝ → ℝ := fun r ↦ logCounting f a r / characteristic f ⊤ r
  let v : ℝ → ℝ := fun r ↦ proximity f a r / characteristic f ⊤ r
  let δ : ℝ := classicalDeficiency f a
  have hδ0 : 0 ≤ δ := classicalDeficiency_nonneg f a
  have hlimsup : Filter.limsup u atTop = 1 - δ := by
    simp only [u, δ, classicalDeficiency_def]; ring
  obtain ⟨C, _, hC⟩ := exists_abs_proximity_add_logCounting_sub_characteristic_le hf a
  have hT_atTop := tendsto_characteristic_top_atTop hf hne
  have hCT : Tendsto (fun r : ℝ ↦ C / characteristic f ⊤ r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hT_atTop
  have hev_bound : ∀ {η : ℝ}, 0 < η →
      ∀ᶠ r : ℝ in atTop, 1 - u r - η ≤ v r ∧ v r ≤ 1 - u r + η := fun {η} hη ↦ by
    filter_upwards [hT_atTop.eventually_gt_atTop 0, hCT.eventually (Iio_mem_nhds hη)] with
      r hTpos hCdiv
    have hdiv : |v r - (1 - u r)| ≤ C / characteristic f ⊤ r := by
      have heq : v r - (1 - u r) =
          (proximity f a r + logCounting f a r - characteristic f ⊤ r) /
            characteristic f ⊤ r := by
        dsimp only [u, v]; field_simp [hTpos.ne']; ring
      rw [heq, abs_div, abs_of_pos hTpos]
      exact div_le_div_of_nonneg_right (hC r) hTpos.le
    have hab := abs_le.mp (hdiv.trans (Set.mem_Iio.mp hCdiv).le)
    exact ⟨by linarith, by linarith⟩
  have hupper : nevanlinnaDeficiency f a ≤ ENNReal.ofReal δ := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
    have hfreq_u : ∃ᶠ r : ℝ in atTop, 1 - δ - (ε : ℝ) / 2 < u r := by
      by_contra! hnot
      have hnot' : ∀ᶠ r : ℝ in atTop, u r ≤ 1 - δ - (ε : ℝ) / 2 := by
        simpa only [not_lt] using hnot
      have hle := Filter.limsup_le_of_le (ratio_logCounting_isCoboundedUnder f a) hnot'
      rw [hlimsup] at hle; linarith
    have hlim_le : nevanlinnaDeficiency f a ≤ ENNReal.ofReal (δ + ε) := by
      rw [nevanlinnaDeficiency_def]
      refine Filter.liminf_le_of_le (by isBoundedDefault) fun c hc ↦ ?_
      obtain ⟨_, ⟨_, hv⟩, hcr⟩ :=
        ((hfreq_u.and_eventually (hev_bound hε2)).and_eventually hc).exists
      exact hcr.trans (ENNReal.ofReal_le_ofReal (by linarith [hv.2]))
    rwa [ENNReal.ofReal_add hδ0 (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal] at hlim_le
  have hlower : ENNReal.ofReal δ ≤ nevanlinnaDeficiency f a := by
    have hne_top : nevanlinnaDeficiency f a ≠ ⊤ := (hupper.trans_lt ENNReal.ofReal_lt_top).ne
    rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hη : 0 < ε / 2 := half_pos hε
    have hev_c : ∀ᶠ r : ℝ in atTop, ENNReal.ofReal (δ - ε) ≤ ENNReal.ofReal (v r) := by
      filter_upwards [Filter.eventually_lt_add_pos_of_limsup_le
        (ratio_logCounting_isBoundedUnder f a) hlimsup.le hη, hev_bound hη] with r hu hv
      exact ENNReal.ofReal_le_ofReal (by linarith [hv.1])
    have hcle : ENNReal.ofReal (δ - ε) ≤ nevanlinnaDeficiency f a := by
      rw [nevanlinnaDeficiency_def]; exact Filter.le_liminf_of_le (by isBoundedDefault) hev_c
    linarith [(ENNReal.ofReal_le_iff_le_toReal hne_top).mp hcle]
  exact le_antisymm hupper hlower

/-- For a non-constant meromorphic function `f : ℂ → ℂ` and `a : WithTop ℂ`,
`classicalDeficiency f a = (nevanlinnaDeficiency f a).toReal`. -/
theorem classicalDeficiency_eq_toReal_nevanlinnaDeficiency {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a : WithTop ℂ) :
    classicalDeficiency f a = (nevanlinnaDeficiency f a).toReal := by
  rw [nevanlinnaDeficiency_eq_ofReal_classicalDeficiency hf hne a,
    ENNReal.toReal_ofReal (classicalDeficiency_nonneg f a)]

/-- For a non-constant meromorphic function `f : ℂ → ℂ` and `a : WithTop ℂ`,
`nevanlinnaDeficiency f a ≤ 1`. -/
theorem nevanlinnaDeficiency_le_one {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a : WithTop ℂ) :
    nevanlinnaDeficiency f a ≤ 1 := by
  rw [nevanlinnaDeficiency_eq_ofReal_classicalDeficiency hf hne a]
  exact ENNReal.ofReal_le_one.mpr (classicalDeficiency_le_one f a)

end Deficiencies

/-! ### Section 6: Weighted Value and Set Sharing -/

section WeightedSharing

/-- Weighted `a`-point preimage `E_k(a, f)` of Lahiri (2001): pairs `(z, j)` with
`1 ≤ j ≤ min (valueMultiplicity f a z) (k + 1)`. -/
@[expose] def weightedPreimage (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) : Set (ℂ × ℕ) :=
  {p : ℂ × ℕ | 1 ≤ p.2 ∧ (p.2 : ℕ∞) ≤ min (valueMultiplicity f a p.1 : ℕ∞) (k + 1)}

/-- Weighted set preimage `E_k(S, f) = ⋃ a ∈ S, E_k(a, f)`. -/
@[expose] def weightedSetPreimage (f : ℂ → ℂ) (S : Set (WithTop ℂ)) (k : ℕ∞) : Set (ℂ × ℕ) :=
  ⋃ a ∈ S, weightedPreimage f a k

/-- `f` and `g` share the value `a` with weight `k : ℕ∞` (`E_k(a, f) = E_k(a, g)`). -/
@[expose] def ShareValueWithWeight (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) : Prop :=
  weightedPreimage f a k = weightedPreimage g a k

/-- `f` and `g` share the set `S` with weight `k : ℕ∞` (`E_k(S, f) = E_k(S, g)`). -/
@[expose] def ShareSetWithWeight (f g : ℂ → ℂ) (S : Set (WithTop ℂ)) (k : ℕ∞) : Prop :=
  weightedSetPreimage f S k = weightedSetPreimage g S k

/-- Definitional formula for `ValueDistribution.weightedPreimage`. -/
theorem weightedPreimage_def (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    weightedPreimage f a k =
      {p : ℂ × ℕ | 1 ≤ p.2 ∧ (p.2 : ℕ∞) ≤ min (valueMultiplicity f a p.1 : ℕ∞) (k + 1)} := rfl

/-- Definitional formula for `ValueDistribution.weightedSetPreimage`. -/
theorem weightedSetPreimage_def (f : ℂ → ℂ) (S : Set (WithTop ℂ)) (k : ℕ∞) :
    weightedSetPreimage f S k = ⋃ a ∈ S, weightedPreimage f a k := rfl

/-- Definitional characterization of `ValueDistribution.ShareValueWithWeight`. -/
theorem shareValueWithWeight_def (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    ShareValueWithWeight f g a k ↔ weightedPreimage f a k = weightedPreimage g a k := Iff.rfl

/-- Definitional characterization of `ValueDistribution.ShareSetWithWeight`. -/
theorem shareSetWithWeight_def (f g : ℂ → ℂ) (S : Set (WithTop ℂ)) (k : ℕ∞) :
    ShareSetWithWeight f g S k ↔ weightedSetPreimage f S k = weightedSetPreimage g S k := Iff.rfl

/-- Membership characterization for `ValueDistribution.weightedPreimage`. -/
theorem mem_weightedPreimage {f : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞} {p : ℂ × ℕ} :
    p ∈ weightedPreimage f a k ↔
      1 ≤ p.2 ∧ (p.2 : ℕ∞) ≤ min (valueMultiplicity f a p.1 : ℕ∞) (k + 1) := Iff.rfl

/-- Membership characterization for `ValueDistribution.weightedSetPreimage`. -/
theorem mem_weightedSetPreimage {f : ℂ → ℂ} {S : Set (WithTop ℂ)} {k : ℕ∞} {p : ℂ × ℕ} :
    p ∈ weightedSetPreimage f S k ↔ ∃ a ∈ S, p ∈ weightedPreimage f a k := by
  simp [weightedSetPreimage_def]

private lemma min_le_min_of_set_eq {k : ℕ∞} {s t : Set (ℂ × ℕ)} {M N : ℂ → ℕ} {z : ℂ}
    (hs : ∀ {j : ℕ}, 1 ≤ j → ((z, j) ∈ s ↔ (j : ℕ∞) ≤ min (M z : ℕ∞) (k + 1)))
    (ht : ∀ {j : ℕ}, 1 ≤ j → ((z, j) ∈ t ↔ (j : ℕ∞) ≤ min (N z : ℕ∞) (k + 1)))
    (hst : s = t) : min (M z : ℕ∞) (k + 1) ≤ min (N z : ℕ∞) (k + 1) := by
  let U : ℕ∞ := min (M z : ℕ∞) (k + 1)
  have hU_ne : U ≠ ⊤ := ((min_le_left _ _).trans_lt (ENat.natCast_lt_top _)).ne
  change U ≤ _
  rcases eq_or_ne U.toNat 0 with hu0 | hupos
  · have hU0 : U = 0 := by rw [← ENat.natCast_toNat hU_ne, hu0]; rfl
    rw [hU0]; exact zero_le
  · have hmem : (z, U.toNat) ∈ s :=
      (hs (Nat.pos_of_ne_zero hupos)).mpr (by rw [ENat.natCast_toNat hU_ne])
    rw [hst] at hmem
    exact ENat.natCast_toNat hU_ne ▸ (ht (Nat.pos_of_ne_zero hupos)).mp hmem

/-- Pointwise multiplicity characterization of `ShareValueWithWeight`: `f` and `g` share `a`
with weight `k` iff `min (valueMultiplicity f a z) (k + 1) =
min (valueMultiplicity g a z) (k + 1)` for all `z : ℂ`. -/
theorem shareValueWithWeight_iff {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞} :
    ShareValueWithWeight f g a k ↔
      ∀ z : ℂ, min (valueMultiplicity f a z : ℕ∞) (k + 1) =
        min (valueMultiplicity g a z : ℕ∞) (k + 1) := by
  constructor
  · exact fun h z ↦ le_antisymm
      (min_le_min_of_set_eq (fun hj ↦ by simp [mem_weightedPreimage, hj])
        (fun hj ↦ by simp [mem_weightedPreimage, hj]) h)
      (min_le_min_of_set_eq (fun hj ↦ by simp [mem_weightedPreimage, hj])
        (fun hj ↦ by simp [mem_weightedPreimage, hj]) h.symm)
  · intro h; ext ⟨z, j⟩; simp only [weightedPreimage_def, Set.mem_ofPred_eq]; rw [h z]

/-- For a finite set `S : Finset (WithTop ℂ)`, membership of `(z, j)` (with `1 ≤ j`) in
`weightedSetPreimage f S k` is equivalent to
`(j : ℕ∞) ≤ min ((∑ a ∈ S, valueMultiplicity f a z : ℕ) : ℕ∞) (k + 1)`. -/
theorem mem_weightedSetPreimage_finset {f : ℂ → ℂ} {S : Finset (WithTop ℂ)} {k : ℕ∞}
    {z : ℂ} {j : ℕ} (hj : 1 ≤ j) :
    (z, j) ∈ weightedSetPreimage f (S : Set (WithTop ℂ)) k ↔
      (j : ℕ∞) ≤ min ((∑ a ∈ S, valueMultiplicity f a z : ℕ) : ℕ∞) (k + 1) := by
  have hzero : (∀ a ∈ S, valueMultiplicity f a z = 0) →
      ((z, j) ∈ weightedSetPreimage f (S : Set (WithTop ℂ)) k ↔
        (j : ℕ∞) ≤ min ((∑ a ∈ S, valueMultiplicity f a z : ℕ) : ℕ∞) (k + 1)) := fun h0 ↦ by
    rw [Finset.sum_eq_zero h0, Nat.cast_zero, min_eq_left zero_le]
    have h0 : (z, j) ∉ weightedSetPreimage f (S : Set (WithTop ℂ)) k := fun hm ↦ by
      rcases (mem_weightedSetPreimage.mp hm) with ⟨a, haS, _, hjle⟩
      rw [h0 a (Finset.mem_coe.mp haS), Nat.cast_zero, min_eq_left zero_le] at hjle
      exact absurd hjle (not_le_of_gt (by exact_mod_cast hj))
    exact ⟨fun hm ↦ absurd hm h0, fun hjle ↦ absurd hjle (not_le_of_gt (by exact_mod_cast hj))⟩
  by_cases hf : Meromorphic f
  · by_cases hex : ∃ a ∈ S, 0 < valueMultiplicity f a z
    · obtain ⟨a₀, ha₀S, ha₀pos⟩ := hex
      have hother : ∀ a ∈ S, a ≠ a₀ → valueMultiplicity f a z = 0 := fun a _ hne ↦ by
        by_contra hnz
        exact hne (valueMultiplicity_eq_of_pos_of_pos hf (Nat.pos_of_ne_zero hnz) ha₀pos)
      rw [Finset.sum_eq_single_of_mem a₀ ha₀S hother, mem_weightedSetPreimage]
      refine ⟨?_, fun hjle ↦ ⟨a₀, Finset.mem_coe.mpr ha₀S, hj, hjle⟩⟩
      rintro ⟨a, haS, _, hjle⟩
      by_cases haa₀ : a = a₀
      · subst haa₀; exact hjle
      · rw [hother a (Finset.mem_coe.mp haS) haa₀, Nat.cast_zero, min_eq_left zero_le] at hjle
        exact absurd hjle (not_le_of_gt (by exact_mod_cast hj))
    · push Not at hex; exact hzero fun a ha ↦ Nat.eq_zero_of_le_zero (hex a ha)
  · exact hzero fun a _ ↦ by
      simp [valueMultiplicity_def, valueDivisor_eq_zero_of_not_meromorphic hf a]

/-- Pointwise multiplicity characterization of `ShareSetWithWeight` for a finite set `S`:
`f` and `g` share `(S : Set (WithTop ℂ))` with weight `k` iff
`min (∑ a ∈ S, valueMultiplicity f a z) (k + 1) = min (∑ a ∈ S, valueMultiplicity g a z) (k + 1)`
for all `z : ℂ`. -/
theorem shareSetWithWeight_finset_iff {f g : ℂ → ℂ} {S : Finset (WithTop ℂ)} {k : ℕ∞} :
    ShareSetWithWeight f g (S : Set (WithTop ℂ)) k ↔
      ∀ z : ℂ, min ((∑ a ∈ S, valueMultiplicity f a z : ℕ) : ℕ∞) (k + 1) =
        min ((∑ a ∈ S, valueMultiplicity g a z : ℕ) : ℕ∞) (k + 1) := by
  constructor
  · exact fun h z ↦ le_antisymm
      (min_le_min_of_set_eq
        (M := fun w ↦ ∑ a ∈ S, valueMultiplicity f a w)
        (N := fun w ↦ ∑ a ∈ S, valueMultiplicity g a w)
        mem_weightedSetPreimage_finset mem_weightedSetPreimage_finset h)
      (min_le_min_of_set_eq
        (M := fun w ↦ ∑ a ∈ S, valueMultiplicity g a w)
        (N := fun w ↦ ∑ a ∈ S, valueMultiplicity f a w)
        mem_weightedSetPreimage_finset mem_weightedSetPreimage_finset h.symm)
  · intro h; ext ⟨z, j⟩
    by_cases hj : 1 ≤ j
    · simp only [mem_weightedSetPreimage_finset hj, h z]
    · simp only [mem_weightedSetPreimage, mem_weightedPreimage]
      exact ⟨fun ⟨_, _, h1, _⟩ ↦ absurd h1 hj, fun ⟨_, _, h1, _⟩ ↦ absurd h1 hj⟩

/-- Sharing a singleton set `{a}` with weight `k` is equivalent to sharing `a` with weight `k`. -/
theorem shareSetWithWeight_singleton (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    ShareSetWithWeight f g {a} k ↔ ShareValueWithWeight f g a k := by
  simp [ShareSetWithWeight, ShareValueWithWeight, weightedSetPreimage]

private lemma weightedSetPreimage_eq_inter_le (f : ℂ → ℂ) (S : Set (WithTop ℂ)) {k l : ℕ∞}
    (hlk : l ≤ k) : weightedSetPreimage f S l =
      weightedSetPreimage f S k ∩ {p : ℂ × ℕ | (p.2 : ℕ∞) ≤ l + 1} := by
  ext ⟨z, j⟩
  simp only [mem_weightedSetPreimage, mem_weightedPreimage, mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun ⟨a, haS, hj1, hjmin⟩ ↦ ?_, fun ⟨⟨a, haS, hj1, hjmin⟩, hj_l⟩ ↦
    ⟨a, haS, hj1, le_min (hjmin.trans (min_le_left _ _)) hj_l⟩⟩
  have hj_l : (j : ℕ∞) ≤ l + 1 := hjmin.trans (min_le_right _ _)
  exact ⟨⟨a, haS, hj1, le_min (hjmin.trans (min_le_left _ _)) (hj_l.trans (by gcongr))⟩, hj_l⟩

/-- Weight monotonicity for `ShareSetWithWeight`: sharing `S` with weight `k` implies sharing `S`
with any smaller weight `l ≤ k`. -/
theorem shareSetWithWeight_mono {f g : ℂ → ℂ} {S : Set (WithTop ℂ)} {k l : ℕ∞}
    (h : ShareSetWithWeight f g S k) (hlk : l ≤ k) : ShareSetWithWeight f g S l := by
  rw [ShareSetWithWeight, weightedSetPreimage_eq_inter_le f S hlk,
    weightedSetPreimage_eq_inter_le g S hlk, h]

/-- Weight monotonicity for `ShareValueWithWeight`. -/
theorem shareValueWithWeight_mono {f g : ℂ → ℂ} {a : WithTop ℂ} {k l : ℕ∞}
    (h : ShareValueWithWeight f g a k) (hlk : l ≤ k) : ShareValueWithWeight f g a l := by
  rw [← shareSetWithWeight_singleton] at h ⊢; exact shareSetWithWeight_mono h hlk

/-- Symmetry of `ShareSetWithWeight`. -/
theorem shareSetWithWeight_symm {f g : ℂ → ℂ} {S : Set (WithTop ℂ)} {k : ℕ∞}
    (h : ShareSetWithWeight f g S k) : ShareSetWithWeight g f S k := h.symm

/-- Symmetry of `ShareValueWithWeight`. -/
theorem shareValueWithWeight_symm {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h : ShareValueWithWeight f g a k) : ShareValueWithWeight g f a k := h.symm

/-- If `f` and `g` share `a` with any weight `k : ℕ∞`, their truncated counting functions
`truncatedLogCounting · a` agree identically. -/
theorem truncatedLogCounting_eq_of_shareValueWithWeight {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h : ShareValueWithWeight f g a k) : truncatedLogCounting f a = truncatedLogCounting g a := by
  have hiff := shareValueWithWeight_iff.mp h
  have hdiv : (valueDivisor f a).truncate₁ = (valueDivisor g a).truncate₁ := by
    ext z
    simp only [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply]
    have hpos_iff : 0 < valueMultiplicity f a z ↔ 0 < valueMultiplicity g a z := by
      have h1 : ∀ u v : ℂ → ℂ,
          min (valueMultiplicity u a z : ℕ∞) (k + 1) =
            min (valueMultiplicity v a z : ℕ∞) (k + 1) →
          0 < valueMultiplicity u a z → 0 < valueMultiplicity v a z := fun u v huv hu ↦ by
        have hpos_min : (1 : ℕ∞) ≤ min (valueMultiplicity u a z : ℕ∞) (k + 1) :=
          le_min (by exact_mod_cast hu) le_add_self
        rw [huv] at hpos_min; exact_mod_cast hpos_min.trans (min_le_left _ _)
      exact ⟨h1 f g (hiff z), h1 g f (hiff z).symm⟩
    rcases Nat.eq_zero_or_pos (valueMultiplicity f a z) with hf0 | hfpos
    · have hg0 : valueMultiplicity g a z = 0 := by
        by_contra hne; exact absurd (hpos_iff.mpr (Nat.pos_of_ne_zero hne)) (by omega)
      simp [hf0, hg0]
    · have hgpos : 0 < valueMultiplicity g a z := hpos_iff.mp hfpos
      rw [min_eq_right (by omega : (1 : ℤ) ≤ _), min_eq_right (by omega : (1 : ℤ) ≤ _)]
  rw [← logCounting_valueDivisor_truncate₁, hdiv, logCounting_valueDivisor_truncate₁]

/-- If `f` and `g` share `a` with weight `k ≥ 1`, then `sharedSimpleCounting f g a r` equals
`filteredLogCounting f a (· = 1) r`. -/
theorem sharedSimpleCounting_eq_filteredLogCounting_of_shareValueWithWeight {f g : ℂ → ℂ}
    {a : WithTop ℂ} {k : ℕ∞} (hk : 1 ≤ k) (h : ShareValueWithWeight f g a k) (r : ℝ) :
    sharedSimpleCounting f g a r = filteredLogCounting f a (· = 1) r := by
  have hiff := shareValueWithWeight_iff.mp h
  have hk2 : (2 : ℕ∞) ≤ k + 1 :=
    (show (1 : ℕ∞) + 1 = 2 from rfl) ▸ add_le_add hk (le_refl 1)
  have hdiv : sharedSimpleDivisor f g a = reducedFilterDivisor (valueDivisor f a) (· = 1) := by
    ext z
    simp only [sharedSimpleDivisor_apply, reducedFilterDivisor_valueDivisor_apply]
    have hsimple : valueMultiplicity f a z = 1 → valueMultiplicity g a z = 1 := fun hf1 ↦ by
      have hmin_eq : min (valueMultiplicity g a z : ℕ∞) (k + 1) = 1 :=
        (hiff z).symm.trans <| by
          rw [hf1, Nat.cast_one]; exact min_eq_left (le_trans (by decide) hk2)
      rcases Nat.lt_trichotomy (valueMultiplicity g a z) 1 with hg0 | hg1 | hg2
      · simp [show valueMultiplicity g a z = 0 by omega] at hmin_eq
      · exact hg1
      · have hge2 : (2 : ℕ∞) ≤ min (valueMultiplicity g a z : ℕ∞) (k + 1) :=
          le_min (by exact_mod_cast hg2) hk2
        rw [hmin_eq] at hge2; exact absurd hge2 (by decide)
    split_ifs with h1 h2 h2 <;> first
      | rfl | exact absurd ⟨by omega, h1.1⟩ h2 | exact absurd ⟨h2.2, hsimple h2.2⟩ h1
  rw [sharedSimpleCounting_def, hdiv, ← reducedFilteredLogCounting_def,
    ← filteredLogCounting_eq_one_eq_reduced]

end WeightedSharing

end ValueDistribution
