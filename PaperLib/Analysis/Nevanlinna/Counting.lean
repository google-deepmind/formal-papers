module

public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Unintegrated Counting, Hyper-Order, Upper Density, and Subnormal Shift Estimates

Foundational tools of classical and difference Nevanlinna theory on `ℂ`:

1. Pole/zero multiplicities (`poleMultiplicity`, `zeroMultiplicity`) and unintegrated,
   restricted, and reduced pole counting functions (`unintegratedCounting`, `restrictedCounting`,
   `reducedUnintegratedCounting`).
2. Stieltjes integral bridge `integral_unintegratedCounting_div_eq_logCounting_sub` linking
   `unintegratedCounting` and `logCounting`, plus two-sided comparison bounds.
3. Transcendence (`IsTranscendental`), subnormality (`IsSubnormal`), hyper-order (`hyperOrder`),
   zero upper density (`HasZeroUpperDensity`, `exists_hasZeroUpperDensity_diagonal`), and small
   error terms (`IsSmallError`).
4. Subnormal integral-over-blocks lemma (`monotone_shift_sub_isSmallError`) and specializations
   to `characteristic`, `logCounting · ⊤`, and `logCounting · 0`.

## Main declarations

* `ValueDistribution.poleMultiplicity`, `ValueDistribution.zeroMultiplicity`
* `ValueDistribution.unintegratedCounting`, `ValueDistribution.restrictedCounting`,
  `ValueDistribution.reducedUnintegratedCounting`
* `ValueDistribution.integral_unintegratedCounting_div_eq_logCounting_sub`
* `ValueDistribution.IsTranscendental`, `ValueDistribution.IsSubnormal`,
  `ValueDistribution.hyperOrder`, `ValueDistribution.HasZeroUpperDensity`,
  `ValueDistribution.exists_hasZeroUpperDensity_diagonal`, `ValueDistribution.IsSmallError`
* `ValueDistribution.monotone_shift_sub_isSmallError`,
  `ValueDistribution.characteristic_shift_sub_isSmallError`,
  `ValueDistribution.logCounting_top_shift_sub_isSmallError`,
  `ValueDistribution.logCounting_zero_shift_sub_isSmallError`

## References

* Rui-Chun Chen, Zhi-Tao Wen, *Difference "abc" theorem for entire functions and Difference
  analogue of truncated version of Nevanlinna second main theorem*, arXiv:2405.06317 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal

namespace ValueDistribution

/-! ### Section 1: Pole and Zero Multiplicities and Unintegrated Counting Functions -/

section Multiplicities

/-- Pole multiplicity of `f : ℂ → ℂ` at `z : ℂ` from `MeromorphicOn.divisor f Set.univ`. -/
noncomputable def poleMultiplicity (f : ℂ → ℂ) (z : ℂ) : ℕ :=
  (-(divisor f univ z)).toNat

/-- Zero multiplicity of `f : ℂ → ℂ` at `z : ℂ` from `MeromorphicOn.divisor f Set.univ`. -/
noncomputable def zeroMultiplicity (f : ℂ → ℂ) (z : ℂ) : ℕ :=
  (divisor f univ z).toNat

/-- Definitional formula for `ValueDistribution.poleMultiplicity`. -/
theorem poleMultiplicity_def (f : ℂ → ℂ) (z : ℂ) :
    poleMultiplicity f z = (-(divisor f univ z)).toNat := rfl

/-- Definitional formula for `ValueDistribution.zeroMultiplicity`. -/
theorem zeroMultiplicity_def (f : ℂ → ℂ) (z : ℂ) :
    zeroMultiplicity f z = (divisor f univ z).toNat := rfl

private lemma int_cast_poleMultiplicity (f : ℂ → ℂ) (z : ℂ) :
    (poleMultiplicity f z : ℤ) = (divisor f univ)⁻ z := by
  rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega

private lemma real_cast_poleMultiplicity (f : ℂ → ℂ) (z : ℂ) :
    (poleMultiplicity f z : ℝ) = ((divisor f univ)⁻ z : ℝ) := by
  exact_mod_cast int_cast_poleMultiplicity f z

/-- A constant function has pole multiplicity `0` everywhere. -/
@[simp]
theorem poleMultiplicity_const (c z : ℂ) : poleMultiplicity (fun _ ↦ c) z = 0 := by
  simp [poleMultiplicity_def, divisor_const]

/-- A constant function has zero multiplicity `0` everywhere. -/
@[simp]
theorem zeroMultiplicity_const (c z : ℂ) : zeroMultiplicity (fun _ ↦ c) z = 0 := by
  simp [zeroMultiplicity_def, divisor_const]

/-- If `f` is analytic at `z`, its pole multiplicity at `z` is `0`. -/
theorem poleMultiplicity_eq_zero_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) :
    poleMultiplicity f z = 0 := by
  rw [poleMultiplicity_def]
  by_cases hf : MeromorphicOn f univ
  · have hnn : 0 ≤ divisor f univ z := by
      rw [divisor_apply hf (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr h.meromorphicOrderAt_nonneg
    omega
  · rw [divisor_eq_zero_of_not_meromorphicOn hf]; simp

/-- Pole multiplicity of `f⁻¹` equals zero multiplicity of `f`. -/
@[simp]
theorem poleMultiplicity_inv_eq_zeroMultiplicity (f : ℂ → ℂ) (z : ℂ) :
    poleMultiplicity f⁻¹ z = zeroMultiplicity f z := by
  simp [poleMultiplicity_def, zeroMultiplicity_def, divisor_inv]

/-- Zero multiplicity of `f⁻¹` equals pole multiplicity of `f`. -/
@[simp]
theorem zeroMultiplicity_inv_eq_poleMultiplicity (f : ℂ → ℂ) (z : ℂ) :
    zeroMultiplicity f⁻¹ z = poleMultiplicity f z := by
  simp [poleMultiplicity_def, zeroMultiplicity_def, divisor_inv]

/-- Shifting the argument of `f` by `c` shifts `poleMultiplicity` by `c`. -/
@[simp]
theorem poleMultiplicity_shift (f : ℂ → ℂ) (c z : ℂ) :
    poleMultiplicity (fun w ↦ f (w + c)) z = poleMultiplicity f (z + c) := by
  simp [poleMultiplicity_def, divisor_shift_univ]

/-- Shifting the argument of `f` by `c` shifts `zeroMultiplicity` by `c`. -/
@[simp]
theorem zeroMultiplicity_shift (f : ℂ → ℂ) (c z : ℂ) :
    zeroMultiplicity (fun w ↦ f (w + c)) z = zeroMultiplicity f (z + c) := by
  simp [zeroMultiplicity_def, divisor_shift_univ]

/-- Subadditivity of pole multiplicity under addition of meromorphic functions. -/
theorem poleMultiplicity_add_le {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) (z : ℂ) :
    poleMultiplicity (f + g) z ≤ poleMultiplicity f z + poleMultiplicity g z := by
  have h1 : (poleMultiplicity (f + g) z : ℤ) ≤
      (poleMultiplicity f z : ℤ) + (poleMultiplicity g z : ℤ) := by
    simpa only [int_cast_poleMultiplicity, Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
      using negPart_divisor_add_le_add (U := (univ : Set ℂ)) hf.meromorphicOn hg.meromorphicOn z
  omega

/-- Subadditivity of pole multiplicity under multiplication of meromorphic functions. -/
theorem poleMultiplicity_mul_le {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) (z : ℂ) :
    poleMultiplicity (f * g) z ≤ poleMultiplicity f z + poleMultiplicity g z := by
  by_cases hfg : meromorphicOrderAt (f * g) z = ⊤
  · have hdiv : divisor (f * g) univ z = 0 := by
      rw [divisor_apply (hf.mul hg).meromorphicOn (mem_univ z), hfg]; rfl
    rw [poleMultiplicity_def, hdiv]; simp
  · have hord := meromorphicOrderAt_mul (hf z) (hg z)
    lift meromorphicOrderAt f z to ℤ using fun h ↦ hfg (by rw [hord, h, WithTop.top_add]) with a ha
    lift meromorphicOrderAt g z to ℤ using fun h ↦ hfg (by rw [hord, h, WithTop.add_top]) with b hb
    have hdiv_fg : divisor (f * g) univ z = a + b := by
      rw [divisor_apply (hf.mul hg).meromorphicOn (mem_univ z), hord]; rfl
    have hdiv_f : divisor f univ z = a := by
      rw [divisor_apply hf.meromorphicOn (mem_univ z), ← ha]; rfl
    have hdiv_g : divisor g univ z = b := by
      rw [divisor_apply hg.meromorphicOn (mem_univ z), ← hb]; rfl
    rw [poleMultiplicity_def, poleMultiplicity_def, poleMultiplicity_def, hdiv_fg, hdiv_f, hdiv_g]
    omega

/-- Unintegrated pole counting function `n(r, f)` on `closedBall 0 r`. -/
noncomputable def unintegratedCounting (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑ᶠ z ∈ closedBall (0 : ℂ) r, (poleMultiplicity f z : ℝ)

/-- Restricted unintegrated pole counting function for poles satisfying `P`. -/
noncomputable def restrictedCounting (f : ℂ → ℂ) (P : ℕ → Prop) (r : ℝ) : ℝ :=
  ∑ᶠ z ∈ closedBall (0 : ℂ) r,
    let _ := Classical.propDecidable (P (poleMultiplicity f z))
    if P (poleMultiplicity f z) then (poleMultiplicity f z : ℝ) else 0

/-- Reduced unintegrated pole counting function `n̄(r, f)` on `closedBall 0 r`. -/
noncomputable def reducedUnintegratedCounting (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑ᶠ z ∈ closedBall (0 : ℂ) r, if 0 < poleMultiplicity f z then (1 : ℝ) else 0

/-- Definitional formula for `ValueDistribution.unintegratedCounting`. -/
theorem unintegratedCounting_def (f : ℂ → ℂ) (r : ℝ) :
    unintegratedCounting f r = ∑ᶠ z ∈ closedBall (0 : ℂ) r, (poleMultiplicity f z : ℝ) := rfl

/-- Definitional formula for `ValueDistribution.restrictedCounting`. -/
theorem restrictedCounting_def (f : ℂ → ℂ) (P : ℕ → Prop) (r : ℝ) :
    restrictedCounting f P r =
      ∑ᶠ z ∈ closedBall (0 : ℂ) r,
        let _ := Classical.propDecidable (P (poleMultiplicity f z))
        if P (poleMultiplicity f z) then (poleMultiplicity f z : ℝ) else 0 := rfl

/-- Definitional formula for `ValueDistribution.reducedUnintegratedCounting`. -/
theorem reducedUnintegratedCounting_def (f : ℂ → ℂ) (r : ℝ) :
    reducedUnintegratedCounting f r =
      ∑ᶠ z ∈ closedBall (0 : ℂ) r, if 0 < poleMultiplicity f z then (1 : ℝ) else 0 := rfl

private lemma finite_poles_in_closedBall (f : ℂ → ℂ) (r : ℝ) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}.Finite := by
  refine (Function.locallyFinsuppWithin.finiteSupport ((divisor f univ).toClosedBall r)
    (isCompact_closedBall (0 : ℂ) |r|)).subset fun z hz ↦ ?_
  have hzr : z ∈ closedBall (0 : ℂ) |r| :=
    closedBall_subset_closedBall (le_abs_self r) hz.1
  rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
  intro h0
  have hpm : poleMultiplicity f z = 0 := by simp [poleMultiplicity_def, h0]
  linarith [hz.2]

private lemma finsum_mem_closedBall_eq_sum {f : ℂ → ℂ} {g : ℂ → ℝ} {r : ℝ} {s : Finset ℂ}
    (hg : ∀ z, g z ≠ 0 → 0 < poleMultiplicity f z)
    (hs : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z} ⊆ s) :
    (∑ᶠ z ∈ closedBall (0 : ℂ) r, g z) = ∑ z ∈ s, (closedBall (0 : ℂ) r).indicator g z := by
  classical
  rw [finsum_mem_eq_sum_of_subset g (t := s.filter (· ∈ closedBall (0 : ℂ) r))
    (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hs ⟨hz.1, hg z hz.2⟩, hz.1⟩))
    (fun z hz ↦ (Finset.mem_filter.mp hz).2), Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ ↦ by
    by_cases hmem : z ∈ closedBall (0 : ℂ) r <;> simp [Set.indicator, hmem]

private lemma unintegratedCounting_eq_sum_of_subset (f : ℂ → ℂ) (r : ℝ) {s : Finset ℂ}
    (hs : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z} ⊆ s) :
    unintegratedCounting f r =
      ∑ z ∈ s, (closedBall (0 : ℂ) r).indicator (fun w ↦ (poleMultiplicity f w : ℝ)) z :=
  finsum_mem_closedBall_eq_sum
    (fun _ hne ↦ Nat.pos_of_ne_zero (by exact_mod_cast hne)) hs

private lemma restrictedCounting_eq_sum_of_subset (f : ℂ → ℂ) (P : ℕ → Prop) (r : ℝ)
    {s : Finset ℂ} (hs : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z} ⊆ s) :
    restrictedCounting f P r =
      ∑ z ∈ s, (closedBall (0 : ℂ) r).indicator
        (fun w ↦ let _ := Classical.propDecidable (P (poleMultiplicity f w))
          if P (poleMultiplicity f w) then (poleMultiplicity f w : ℝ) else 0) z :=
  finsum_mem_closedBall_eq_sum (fun _ hne ↦ by
    dsimp only at hne; split_ifs at hne
    · exact Nat.pos_of_ne_zero (by exact_mod_cast hne)
    · exact absurd rfl hne) hs

/-- `unintegratedCounting f r` vanishes for constant functions. -/
@[simp]
theorem unintegratedCounting_const (c : ℂ) (r : ℝ) :
    unintegratedCounting (fun _ ↦ c) r = 0 := by simp [unintegratedCounting_def]

/-- `restrictedCounting f P r` vanishes for constant functions. -/
@[simp]
theorem restrictedCounting_const (c : ℂ) (P : ℕ → Prop) (r : ℝ) :
    restrictedCounting (fun _ ↦ c) P r = 0 := by simp [restrictedCounting_def]

/-- `reducedUnintegratedCounting f r` vanishes for constant functions. -/
@[simp]
theorem reducedUnintegratedCounting_const (c : ℂ) (r : ℝ) :
    reducedUnintegratedCounting (fun _ ↦ c) r = 0 := by simp [reducedUnintegratedCounting_def]

/-- `unintegratedCounting f r` is always non-negative. -/
theorem unintegratedCounting_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ unintegratedCounting f r :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ Nat.cast_nonneg _

/-- `restrictedCounting f P r` is always non-negative. -/
theorem restrictedCounting_nonneg (f : ℂ → ℂ) (P : ℕ → Prop) (r : ℝ) :
    0 ≤ restrictedCounting f P r :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- `reducedUnintegratedCounting f r` is always non-negative. -/
theorem reducedUnintegratedCounting_nonneg (f : ℂ → ℂ) (r : ℝ) :
    0 ≤ reducedUnintegratedCounting f r :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ by split_ifs <;> norm_num

/-- `unintegratedCounting f` is monotone in the radius `r`. -/
theorem unintegratedCounting_mono (f : ℂ → ℂ) : Monotone (unintegratedCounting f) := by
  classical
  intro r₁ r₂ hr
  have hfin := finite_poles_in_closedBall f r₂
  rw [unintegratedCounting_eq_sum_of_subset f r₁ (s := hfin.toFinset)
      (fun z hz ↦ hfin.mem_toFinset.mpr ⟨closedBall_subset_closedBall hr hz.1, hz.2⟩),
    unintegratedCounting_eq_sum_of_subset f r₂ (s := hfin.toFinset)
      (fun z hz ↦ hfin.mem_toFinset.mpr hz)]
  exact Finset.sum_le_sum fun z _ ↦ Set.indicator_le_indicator_of_subset
    (closedBall_subset_closedBall hr) (fun _ ↦ Nat.cast_nonneg _) z

/-- Pointwise dominance of pole multiplicities on `closedBall 0 r` implies monotonicity of
`unintegratedCounting`. -/
theorem unintegratedCounting_mono_of_pointwise {f g : ℂ → ℂ} {r : ℝ}
    (h : ∀ z ∈ closedBall (0 : ℂ) r, poleMultiplicity f z ≤ poleMultiplicity g z) :
    unintegratedCounting f r ≤ unintegratedCounting g r := by
  classical
  have hf := finite_poles_in_closedBall f r
  have hg := finite_poles_in_closedBall g r
  let s := hf.toFinset ∪ hg.toFinset
  rw [unintegratedCounting_eq_sum_of_subset f r (s := s)
      (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (hf.mem_toFinset.mpr hz))),
    unintegratedCounting_eq_sum_of_subset g r (s := s)
      (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hg.mem_toFinset.mpr hz)))]
  exact Finset.sum_le_sum fun z _ ↦ by
    by_cases hmem : z ∈ closedBall (0 : ℂ) r
    · simpa [Set.indicator_of_mem hmem] using h z hmem
    · simp [Set.indicator_of_notMem hmem]

/-- Shifting the argument of `f` by `c` satisfies `n(r, f(· + c)) ≤ n(r + ‖c‖, f)`. -/
theorem unintegratedCounting_shift_le (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    unintegratedCounting (fun w ↦ f (w + c)) r ≤ unintegratedCounting f (r + ‖c‖) := by
  classical
  have hf := finite_poles_in_closedBall f (r + ‖c‖)
  have hsub₁ : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧
      0 < poleMultiplicity (fun w ↦ f (w + c)) z} ⊆ hf.toFinset.image (· - c) := fun z hz ↦ by
    have hzc : z + c ∈ closedBall (0 : ℂ) (r + ‖c‖) := by
      rw [mem_closedBall_zero_iff]; linarith [mem_closedBall_zero_iff.mp hz.1, norm_add_le z c]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨z + c, hf.mem_toFinset.mpr ⟨hzc, by simpa using hz.2⟩, add_sub_cancel_right z c⟩)
  rw [unintegratedCounting_eq_sum_of_subset _ r hsub₁,
    unintegratedCounting_eq_sum_of_subset f (r + ‖c‖) (fun w hw ↦ hf.mem_toFinset.mpr hw),
    Finset.sum_image (fun x _ y _ hxy ↦ sub_left_inj.mp hxy)]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hmem : w - c ∈ closedBall (0 : ℂ) r
  · have hw : w ∈ closedBall (0 : ℂ) (r + ‖c‖) := by
      rw [mem_closedBall_zero_iff] at hmem ⊢
      linarith [sub_add_cancel w c ▸ norm_add_le (w - c) c]
    simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hw]
  · simp only [Set.indicator_of_notMem hmem]
    exact Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) w

/-- Restricted pole counting is bounded above by full unintegrated pole counting. -/
theorem restrictedCounting_le_unintegratedCounting (f : ℂ → ℂ) (P : ℕ → Prop) (r : ℝ) :
    restrictedCounting f P r ≤ unintegratedCounting f r := by
  classical
  have hfin := finite_poles_in_closedBall f r
  have hsub := fun z (hz : z ∈ {z | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}) ↦
    hfin.mem_toFinset.mpr hz
  rw [restrictedCounting_eq_sum_of_subset f P r hsub,
    unintegratedCounting_eq_sum_of_subset f r hsub]
  exact Finset.sum_le_sum fun z _ ↦ by
    by_cases hmem : z ∈ closedBall (0 : ℂ) r
    · simp only [Set.indicator_of_mem hmem]; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
    · simp [Set.indicator_of_notMem hmem]

/-- Splitting `unintegratedCounting` along a predicate `P` and its negation `¬ P`. -/
theorem restrictedCounting_add_compl (f : ℂ → ℂ) (P : ℕ → Prop) (r : ℝ) :
    restrictedCounting f P r + restrictedCounting f (fun k ↦ ¬ P k) r =
      unintegratedCounting f r := by
  classical
  have hfin := finite_poles_in_closedBall f r
  have hsub := fun z (hz : z ∈ {z | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}) ↦
    hfin.mem_toFinset.mpr hz
  rw [restrictedCounting_eq_sum_of_subset f P r hsub,
    restrictedCounting_eq_sum_of_subset f (fun k ↦ ¬ P k) r hsub,
    unintegratedCounting_eq_sum_of_subset f r hsub, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by
    by_cases hmem : z ∈ closedBall (0 : ℂ) r
    · simp only [Set.indicator_of_mem hmem]; by_cases hP : P (poleMultiplicity f z) <;> simp [hP]
    · simp [Set.indicator_of_notMem hmem]

/-- If `f` has finitely many poles in `ℂ`, then `unintegratedCounting f` is uniformly bounded. -/
theorem unintegratedCounting_bdd_of_finite {f : ℂ → ℂ}
    (hfin : {z : ℂ | 0 < poleMultiplicity f z}.Finite) :
    ∃ C ≥ 0, ∀ r : ℝ, unintegratedCounting f r ≤ C := by
  classical
  refine ⟨∑ z ∈ hfin.toFinset, (poleMultiplicity f z : ℝ),
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, fun r ↦ ?_⟩
  rw [unintegratedCounting_eq_sum_of_subset f r (s := hfin.toFinset)
    (fun z hz ↦ hfin.mem_toFinset.mpr hz.2)]
  exact Finset.sum_le_sum fun z _ ↦ Set.indicator_le_self' (fun _ _ ↦ Nat.cast_nonneg _) z

/-- If `f` has finitely many poles in `ℂ`, then `restrictedCounting f P` is uniformly bounded. -/
theorem restrictedCounting_bdd_of_finite {f : ℂ → ℂ} (P : ℕ → Prop)
    (hfin : {z : ℂ | 0 < poleMultiplicity f z}.Finite) :
    ∃ C ≥ 0, ∀ r : ℝ, restrictedCounting f P r ≤ C := by
  obtain ⟨C, hC0, hC⟩ := unintegratedCounting_bdd_of_finite hfin
  exact ⟨C, hC0, fun r ↦ (restrictedCounting_le_unintegratedCounting f P r).trans (hC r)⟩

end Multiplicities

/-! ### Section 2: Stieltjes Integral Bridge Between `unintegratedCounting` and `logCounting` -/

section StieltjesBridge

private lemma logCounting_top_eq_sum_of_subset (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) {s : Finset ℂ}
    (h0 : (0 : ℂ) ∈ s)
    (hs : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z} ⊆ s) :
    logCounting f ⊤ r =
      ∑ z ∈ s, if z = 0 then (poleMultiplicity f 0 : ℝ) * log r
        else if ‖z‖ ≤ r then (poleMultiplicity f z : ℝ) * log (r / ‖z‖) else 0 := by
  classical
  rw [logCounting_top, Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]
  have habs : |r| = r := abs_of_pos hr
  have hsupp : Function.support (fun z : ℂ ↦
      (((divisor f univ)⁻.toClosedBall r z : ℤ) : ℝ) * log (r * ‖z‖⁻¹)) ⊆ s := by
    intro z hz
    rw [Function.mem_support] at hz
    have hmem : z ∈ closedBall (0 : ℂ) r := by
      by_contra hnot
      have hnot' : z ∉ closedBall (0 : ℂ) |r| := by rwa [habs]
      simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot'] at hz
    have hmem' : z ∈ closedBall (0 : ℂ) |r| := by rwa [habs]
    rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem',
      ← real_cast_poleMultiplicity] at hz
    exact hs ⟨hmem, Nat.pos_of_ne_zero fun h0' ↦ hz (by simp [h0'])⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsplit : ∑ z ∈ s, (if z = 0 then (poleMultiplicity f 0 : ℝ) * log r
      else if ‖z‖ ≤ r then (poleMultiplicity f z : ℝ) * log (r / ‖z‖) else 0) =
      (∑ z ∈ s, if z = 0 then 0 else if ‖z‖ ≤ r then
        (poleMultiplicity f z : ℝ) * log (r / ‖z‖) else 0) +
      (poleMultiplicity f 0 : ℝ) * log r := by
    have hrew : ∀ z ∈ s, (if z = 0 then (poleMultiplicity f 0 : ℝ) * log r
        else if ‖z‖ ≤ r then (poleMultiplicity f z : ℝ) * log (r / ‖z‖) else 0) =
        (if z = 0 then 0 else if ‖z‖ ≤ r then
          (poleMultiplicity f z : ℝ) * log (r / ‖z‖) else 0) +
        (if z = 0 then (poleMultiplicity f 0 : ℝ) * log r else 0) :=
      fun z _ ↦ by by_cases hz : z = 0 <;> simp [hz]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq' s 0, ite_eq_left h0]
  rw [hsplit, ← real_cast_poleMultiplicity f 0]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz0 : z = 0
  · simp [hz0]
  · simp only [hz0, ↓reduceIte]
    by_cases hzr : ‖z‖ ≤ r
    · have hmem : z ∈ closedBall (0 : ℂ) |r| := by rw [mem_closedBall_zero_iff, habs]; exact hzr
      rw [ite_eq_left hzr, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem,
        ← real_cast_poleMultiplicity, div_eq_mul_inv]
    · have hnot : z ∉ closedBall (0 : ℂ) |r| := by rw [mem_closedBall_zero_iff, habs]; exact hzr
      rw [ite_eq_right hzr, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot]; simp

private lemma eqOn_indicator_div_zero {a c : ℝ} :
    (uIoo a (max a c)).EqOn (fun t : ℝ ↦ (if c ≤ t then (1 : ℝ) else 0) / t) (fun _ ↦ 0) := by
  intro x hx
  rw [uIoo_of_le (le_max_left a c)] at hx
  have hxc : ¬ c ≤ x := fun hcx ↦ by
    rcases le_total c a with hca | hac
    · linarith [max_eq_left hca, hx.1, hx.2]
    · linarith [max_eq_right hac, hx.2]
  simp [hxc]

private lemma intervalIntegrable_indicator_div {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (if c ≤ t then (1 : ℝ) else 0) / t) volume a b := by
  by_cases hcb : c ≤ b
  · set m := max a c
    have hmb : m ≤ b := max_le hab hcb
    have hm_pos : 0 < m := ha.trans_le (le_max_left a c)
    exact ((intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo eqOn_indicator_div_zero.symm).trans
      ((ContinuousOn.intervalIntegrable fun x hx ↦
        (continuousAt_inv₀ (by rw [uIcc_of_le hmb] at hx; exact (hm_pos.trans_le hx.1).ne')
          ).continuousWithinAt).congr_uIoo fun x hx ↦ by
        rw [uIoo_of_le hmb] at hx; simp [(le_max_right a c).trans hx.1.le, one_div])
  · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun x hx ↦ by
      rw [uIoo_of_le hab] at hx; simp [show ¬ c ≤ x from fun h ↦ hcb (h.trans hx.2.le)]

private lemma intervalIntegral_indicator_div {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (if c ≤ t then (1 : ℝ) else 0) / t =
      (if c ≤ b then log b - log (max a c) else 0) := by
  have hb : 0 < b := ha.trans_le hab
  by_cases hcb : c ≤ b
  · rw [ite_eq_left hcb]
    set m := max a c
    have hmb : m ≤ b := max_le hab hcb
    have hm_pos : 0 < m := ha.trans_le (le_max_left a c)
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_indicator_div ha (le_max_left a c))
        (intervalIntegrable_indicator_div hm_pos hmb),
      intervalIntegral.integral_congr_uIoo eqOn_indicator_div_zero, intervalIntegral.integral_zero,
      zero_add, intervalIntegral.integral_congr_uIoo (g := fun t : ℝ ↦ t⁻¹) fun t ht ↦ by
        rw [uIoo_of_le hmb] at ht; simp [(le_max_right a c).trans ht.1.le, one_div],
      integral_inv_of_pos hm_pos hb, log_div hb.ne' hm_pos.ne']
  · rw [ite_eq_right hcb, intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [uIoo_of_le hab] at ht; simp [show ¬ c ≤ t from fun h ↦ hcb (h.trans ht.2.le)],
      intervalIntegral.integral_zero]

/-- **Stieltjes integral bridge**: for `f : ℂ → ℂ` and `0 < a ≤ b`,
`∫ t in a..b, unintegratedCounting f t / t = logCounting f ⊤ b - logCounting f ⊤ a`. -/
theorem integral_unintegratedCounting_div_eq_logCounting_sub (f : ℂ → ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, unintegratedCounting f t / t = logCounting f ⊤ b - logCounting f ⊤ a := by
  classical
  have hb : 0 < b := ha.trans_le hab
  have hfin := finite_poles_in_closedBall f b
  let s : Finset ℂ := insert 0 hfin.toFinset
  have h0s : (0 : ℂ) ∈ s := Finset.mem_insert_self 0 _
  have hsub_t : ∀ t ∈ uIcc a b,
      {z : ℂ | z ∈ closedBall (0 : ℂ) t ∧ 0 < poleMultiplicity f z} ⊆ s := fun t ht z hz ↦ by
    rw [uIcc_of_le hab] at ht
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr
      ⟨closedBall_subset_closedBall ht.2 hz.1, hz.2⟩))
  have hcongr : (uIcc a b).EqOn (fun t ↦ unintegratedCounting f t / t)
      (fun t ↦ ∑ z ∈ s, (poleMultiplicity f z : ℝ) * ((if ‖z‖ ≤ t then (1 : ℝ) else 0) / t)) := by
    intro t ht; dsimp only
    rw [unintegratedCounting_eq_sum_of_subset f t (hsub_t t ht), Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ ↦ by
      by_cases hzt : ‖z‖ ≤ t <;> simp [hzt, div_eq_mul_inv]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum fun z _ ↦
      (intervalIntegrable_indicator_div (c := ‖z‖) ha hab).const_mul _,
    logCounting_top_eq_sum_of_subset f hb h0s
      (hsub_t b (by rw [uIcc_of_le hab]; exact ⟨hab, le_rfl⟩)),
    logCounting_top_eq_sum_of_subset f ha h0s
      (hsub_t a (by rw [uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_indicator_div ha hab]
  by_cases hz0 : z = 0
  · subst hz0; simp only [norm_zero, hb.le, ↓reduceIte, max_eq_left ha.le]; ring
  · simp only [hz0, ↓reduceIte]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    by_cases hzb : ‖z‖ ≤ b
    · rw [ite_eq_left hzb, ite_eq_left hzb]
      by_cases hza : ‖z‖ ≤ a
      · rw [ite_eq_left hza, max_eq_left hza, log_div hb.ne' hz_pos.ne',
          log_div ha.ne' hz_pos.ne']; ring
      · rw [ite_eq_right hza, sub_zero, max_eq_right (le_of_not_ge hza), log_div hb.ne' hz_pos.ne']
    · simp [hzb, show ¬ ‖z‖ ≤ a from fun h ↦ hzb (h.trans hab)]

private lemma continuousOn_inv_uIcc {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc r R) := fun x hx ↦
  (continuousAt_inv₀ (by rw [uIcc_of_le hrR] at hx; exact (hr.trans_le hx.1).ne')
    ).continuousWithinAt

private lemma intervalIntegrable_unintegratedCounting_div (f : ℂ → ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting f t / t) volume r R := by
  simpa [div_eq_mul_inv] using ((unintegratedCounting_mono f).monotoneOn
    (uIcc r R)).intervalIntegrable.mul_continuousOn (continuousOn_inv_uIcc hr hrR)

private lemma const_mul_log_div_eq_integral (c : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    c * log (R / r) = ∫ t in r..R, c / t := by
  rw [show (fun t : ℝ ↦ c / t) = fun t : ℝ ↦ c * t⁻¹ from funext fun t ↦ div_eq_mul_inv _ _,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hr (hr.trans_le hrR)]

/-- Lower comparison bound: for `0 < r ≤ R`,
`unintegratedCounting f r * log (R / r) ≤ logCounting f ⊤ R - logCounting f ⊤ r`. -/
theorem unintegratedCounting_mul_log_div_le_logCounting_sub (f : ℂ → ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    unintegratedCounting f r * log (R / r) ≤ logCounting f ⊤ R - logCounting f ⊤ r := by
  rw [← integral_unintegratedCounting_div_eq_logCounting_sub f hr hrR,
    const_mul_log_div_eq_integral _ hr hrR]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting f r / t) volume r R := by
    simp_rw [div_eq_mul_inv]; exact (continuousOn_inv_uIcc hr hrR).intervalIntegrable.const_mul _
  exact intervalIntegral.integral_mono_on hrR hint1
    (intervalIntegrable_unintegratedCounting_div f hr hrR) fun t ht ↦
    div_le_div_of_nonneg_right (unintegratedCounting_mono f ht.1) (hr.trans_le ht.1).le

/-- Linearized lower comparison bound: for `0 < r < R`,
`unintegratedCounting f r ≤ (R / (R - r)) * (logCounting f ⊤ R - logCounting f ⊤ r)`. -/
theorem unintegratedCounting_le_mul_logCounting_sub (f : ℂ → ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    unintegratedCounting f r ≤ (R / (R - r)) * (logCounting f ⊤ R - logCounting f ⊤ r) := by
  have hR : 0 < R := hr.trans hrR
  have hdiff : 0 < R - r := sub_pos.mpr hrR
  have hlog : (R - r) / R ≤ log (R / r) := by
    have h1 := one_sub_inv_le_log_of_pos (div_pos hR hr)
    have h2 : 1 - (R / r)⁻¹ = (R - r) / R := by field_simp [hR.ne', hr.ne']
    linarith
  have hstep := (mul_le_mul_of_nonneg_left hlog (unintegratedCounting_nonneg f r)).trans
    (unintegratedCounting_mul_log_div_le_logCounting_sub f hr hrR.le)
  have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg hR.le hdiff.le)
  have hcancel : (R / (R - r)) * (unintegratedCounting f r * ((R - r) / R)) =
      unintegratedCounting f r := by field_simp [hR.ne', hdiff.ne']
  linarith

/-- Upper comparison bound: for `0 < r ≤ R`,
`logCounting f ⊤ R - logCounting f ⊤ r ≤ unintegratedCounting f R * log (R / r)`. -/
theorem logCounting_sub_le_unintegratedCounting_mul_log_div (f : ℂ → ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    logCounting f ⊤ R - logCounting f ⊤ r ≤ unintegratedCounting f R * log (R / r) := by
  rw [← integral_unintegratedCounting_div_eq_logCounting_sub f hr hrR,
    const_mul_log_div_eq_integral _ hr hrR]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting f R / t) volume r R := by
    simp_rw [div_eq_mul_inv]; exact (continuousOn_inv_uIcc hr hrR).intervalIntegrable.const_mul _
  exact intervalIntegral.integral_mono_on hrR
    (intervalIntegrable_unintegratedCounting_div f hr hrR) hint2 fun t ht ↦
    div_le_div_of_nonneg_right (unintegratedCounting_mono f ht.2) (hr.trans_le ht.1).le

end StieltjesBridge

/-! ### Section 3: Transcendence, Subnormality, Hyper-Order, Upper Density, and Small Error -/

section GrowthAndDensity

/-- A function `f : ℂ → ℂ` is transcendental meromorphic if it is meromorphic on `ℂ`,
its Nevanlinna characteristic is eventually positive (guarding against Lean's totalized
`x / 0 = 0`), and `log r / characteristic f ⊤ r → 0` as `r → +∞`. -/
def IsTranscendental (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ (∀ᶠ r in atTop, 0 < characteristic f ⊤ r) ∧
    Tendsto (fun r : ℝ ↦ log r / characteristic f ⊤ r) atTop (𝓝 0)

/-- Definitional characterization of `ValueDistribution.IsTranscendental`. -/
theorem isTranscendental_def (f : ℂ → ℂ) :
    IsTranscendental f ↔ Meromorphic f ∧ (∀ᶠ r in atTop, 0 < characteristic f ⊤ r) ∧
      Tendsto (fun r : ℝ ↦ log r / characteristic f ⊤ r) atTop (𝓝 0) := Iff.rfl

/-- A transcendental meromorphic function is meromorphic. -/
theorem IsTranscendental.meromorphic {f : ℂ → ℂ} (hf : IsTranscendental f) : Meromorphic f := hf.1

/-- For a transcendental meromorphic function `f`, `characteristic f ⊤ r → +∞` as `r → +∞`. -/
theorem IsTranscendental.tendsto_characteristic_top_atTop {f : ℂ → ℂ} (hf : IsTranscendental f) :
    Tendsto (characteristic f ⊤) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  set A := max M 1
  have hA_pos : 0 < A := zero_lt_one.trans_le (le_max_right M 1)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hf.2.1
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp hf.2.2) A⁻¹ (inv_pos.mpr hA_pos)
  refine ⟨max (max R₁ R₂) (Real.exp A), fun r hr ↦ ?_⟩
  have hT_pos := hR₁ r ((le_max_left R₁ R₂).trans ((le_max_left _ _).trans hr))
  have hdist : |log r / characteristic f ⊤ r| < A⁻¹ := by
    have hd := hR₂ r ((le_max_right R₁ R₂).trans ((le_max_left _ _).trans hr))
    rwa [Real.dist_eq, sub_zero] at hd
  have hlog_ge : A ≤ log r := by
    simpa [log_exp] using log_le_log (Real.exp_pos A) ((le_max_right _ _).trans hr)
  rw [abs_of_nonneg (div_nonneg (hA_pos.trans_le hlog_ge).le hT_pos.le),
    div_lt_iff₀ hT_pos] at hdist
  have hmul := mul_lt_mul_of_pos_left hdist hA_pos
  rw [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at hmul
  nlinarith [le_max_left M 1, le_max_right M 1]

/-- A transcendental meromorphic function is not codiscretely constant. -/
theorem IsTranscendental.not_eventuallyEq_codiscrete_const {f : ℂ → ℂ}
    (hf : IsTranscendental f) : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  obtain ⟨r, hr1, hgt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hf.tendsto_characteristic_top_atTop.eventually_gt_atTop (posLog ‖w‖))).exists
  rw [characteristic_congr_codiscrete hw (by linarith), characteristic_const] at hgt
  exact lt_irrefl _ hgt

/-- A constant function is not transcendental. -/
theorem not_isTranscendental_const (w : ℂ) : ¬ IsTranscendental (fun _ ↦ w) :=
  fun h ↦ h.not_eventuallyEq_codiscrete_const ⟨w, EventuallyEq.rfl⟩

/-- The complex exponential `Complex.exp` is transcendental meromorphic. -/
theorem isTranscendental_exp : IsTranscendental Complex.exp := by
  have hdiff : Differentiable ℂ Complex.exp := Complex.differentiable_exp
  have hm : Meromorphic Complex.exp :=
    fun z ↦ ((hdiff.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  have hlower : ∀ r : ℝ, 1 ≤ r → r / 6 ≤ characteristic Complex.exp ⊤ r := fun r hr ↦ by
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    set w : ℂ := ((r / 2 : ℝ) : ℂ)
    have hw_norm : ‖w‖ = r / 2 := by
      simp only [w, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
    have hbound := posLog_norm_le_characteristic_of_differentiable hdiff w (R := r)
      (by rw [hw_norm]; linarith)
    have hratio : (r + ‖w‖) / (r - ‖w‖) = 3 := by rw [hw_norm]; field_simp [hr_pos.ne']; ring
    have hfw : ‖Complex.exp w‖ = Real.exp (r / 2) := by
      simp only [w, Complex.norm_exp, Complex.ofReal_re]
    have hpos : posLog ‖Complex.exp w‖ = r / 2 := by
      rw [hfw, posLog_eq_log (by
        rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.one_le_exp (by positivity)),
        Real.log_exp]
    rw [hratio, hpos] at hbound; linarith
  refine ⟨hm, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by linarith [hlower r hr],
    squeeze_zero_norm' (a := fun r ↦ 6 * (log r / r)) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hT_pos : 0 < characteristic Complex.exp ⊤ r := by linarith [hlower r hr]
    rw [Real.norm_of_nonneg (div_nonneg (log_nonneg hr) hT_pos.le)]
    calc log r / characteristic Complex.exp ⊤ r
        ≤ log r / (r / 6) :=
          div_le_div_of_nonneg_left (log_nonneg hr) (by positivity) (hlower r hr)
      _ = 6 * (log r / r) := by field_simp [hr_pos.ne']
  · simpa [rpow_one] using
      ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).const_mul (6 : ℝ)

/-- `f : ℂ → ℂ` has subnormal growth if `log⁺ (characteristic f ⊤ r) / r → 0` as `r → +∞`. -/
def IsSubnormal (f : ℂ → ℂ) : Prop :=
  Tendsto (fun r : ℝ ↦ posLog (characteristic f ⊤ r) / r) atTop (𝓝 0)

/-- Definitional characterization of `ValueDistribution.IsSubnormal`. -/
theorem isSubnormal_def (f : ℂ → ℂ) :
    IsSubnormal f ↔ Tendsto (fun r : ℝ ↦ posLog (characteristic f ⊤ r) / r) atTop (𝓝 0) := Iff.rfl

/-- Every constant function has subnormal growth. -/
theorem isSubnormal_const (w : ℂ) : IsSubnormal (fun _ ↦ w) := by
  have heq : (fun r : ℝ ↦ posLog (characteristic (fun _ : ℂ ↦ w) ⊤ r) / r) =ᶠ[atTop]
      fun r : ℝ ↦ posLog (posLog ‖w‖) / r :=
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by rw [characteristic_const]
  exact (tendsto_const_nhds.div_atTop tendsto_id).congr' heq.symm

/-- Every meromorphic function of finite Nevanlinna order is subnormal. -/
theorem IsFiniteNevanlinnaOrder.isSubnormal {f : ℂ → ℂ} (hf : IsFiniteNevanlinnaOrder f) :
    IsSubnormal f := by
  obtain ⟨σ, hσ0, hσ⟩ := hf
  obtain ⟨C, hC_pos, hC⟩ := (hσ (σ + 1) (by linarith)).exists_pos
  have hC1_pos : 0 < max C 1 := zero_lt_one.trans_le (le_max_right C 1)
  have hbound : ∀ᶠ r : ℝ in atTop,
      0 ≤ posLog (characteristic f ⊤ r) / r ∧
        posLog (characteristic f ⊤ r) / r ≤ (log (max C 1) + (σ + 1) * log r) / r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hC.bound] with r hr1 hrC
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    refine ⟨div_nonneg posLog_nonneg hr_pos.le, div_le_div_of_nonneg_right ?_ hr_pos.le⟩
    rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
      Real.norm_of_nonneg (rpow_nonneg hr_pos.le (σ + 1))] at hrC
    have hTle := hrC.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (rpow_nonneg hr_pos.le _))
    have hprod_ge : 1 ≤ max C 1 * r ^ (σ + 1) :=
      one_le_mul_of_one_le_of_one_le (le_max_right C 1) (one_le_rpow hr1 (by linarith))
    have hT0 : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
    refine (posLog_le_posLog (by linarith) hTle).trans_eq ?_
    rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hprod_ge),
      log_mul hC1_pos.ne' (rpow_pos_of_pos hr_pos _).ne', log_rpow hr_pos]
  have hlim_top : Tendsto (fun r : ℝ ↦ (log (max C 1) + (σ + 1) * log r) / r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ log (max C 1) / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlogr : Tendsto (fun r : ℝ ↦ log r / r) atTop (𝓝 0) := by
      simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have h2 : Tendsto (fun r : ℝ ↦ (σ + 1) * (log r / r)) atTop (𝓝 0) := by
      simpa using hlogr.const_mul (σ + 1)
    simpa [add_div, mul_div_assoc] using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- The hyper-order `ς(f) ∈ [0, ∞]` of `f : ℂ → ℂ`. -/
noncomputable def hyperOrder (f : ℂ → ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ENNReal.ofReal (posLog (posLog (characteristic f ⊤ r)) / log r)) atTop

/-- Definitional formula for `ValueDistribution.hyperOrder`. -/
theorem hyperOrder_def (f : ℂ → ℂ) :
    hyperOrder f =
      limsup (fun r : ℝ ↦ ENNReal.ofReal (posLog (posLog (characteristic f ⊤ r)) / log r))
        atTop := rfl

/-- If `hyperOrder f < 1`, then `f` is subnormal. -/
theorem isSubnormal_of_hyperOrder_lt_one {f : ℂ → ℂ} (h : hyperOrder f < 1) : IsSubnormal f := by
  lift hyperOrder f to NNReal using h.ne_top with σ hσ
  have hσ_lt : (σ : ℝ) < 1 := by exact_mod_cast (hσ ▸ h : (σ : ℝ≥0∞) < 1)
  set β : ℝ := ((σ : ℝ) + 1) / 2
  have hβ0 : 0 < β := by dsimp [β]; linarith [σ.coe_nonneg]
  have hlt_β : hyperOrder f < ENNReal.ofReal β := by
    rw [← hσ, ENNReal.ofReal_eq_coe_nnreal hβ0.le]; exact_mod_cast (show (σ : ℝ) < β by
      dsimp [β]; linarith)
  have hbound : ∀ᶠ r : ℝ in atTop,
      0 ≤ posLog (characteristic f ⊤ r) / r ∧ posLog (characteristic f ⊤ r) / r ≤ r ^ (β - 1) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_lt_of_limsup_lt hlt_β] with r hr1 hrβ
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    refine ⟨div_nonneg posLog_nonneg hr_pos.le, ?_⟩
    have hdiv_lt : posLog (posLog (characteristic f ⊤ r)) / log r < β := by
      by_contra! hge; exact not_le.mpr hrβ (ENNReal.ofReal_le_ofReal hge)
    have hpl2 := (div_lt_iff₀ (log_pos hr1)).mp hdiv_lt
    have hpl1 : posLog (characteristic f ⊤ r) ≤ r ^ β := by
      rcases le_or_gt (posLog (characteristic f ⊤ r)) 1 with hle1 | hgt1
      · exact hle1.trans (one_le_rpow hr1.le hβ0.le)
      · rw [posLog_eq_log (by rw [abs_of_nonneg posLog_nonneg]; exact hgt1.le)] at hpl2
        have hexp := exp_lt_exp.mpr hpl2
        rw [exp_log (zero_lt_one.trans hgt1), mul_comm, ← rpow_def_of_pos hr_pos] at hexp
        exact hexp.le
    exact (div_le_div_of_nonneg_right hpl1 hr_pos.le).trans_eq (by rw [rpow_sub hr_pos, rpow_one])
  have hlim : Tendsto (fun r : ℝ ↦ r ^ (β - 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by dsimp [β]; linarith : 0 < -(β - 1))).congr fun _ ↦ by ring_nf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Exponential lower growth of `characteristic f ⊤` rules out subnormality. -/
theorem not_isSubnormal_of_exponential_growth {f : ℂ → ℂ} {C α : ℝ} (hC : 0 < C) (hα : 1 < α)
    (h : ∀ᶠ r : ℝ in atTop, C * α ^ r ≤ characteristic f ⊤ r) : ¬ IsSubnormal f := by
  intro hsub
  have hlogα : 0 < log α := log_pos hα
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hev_ge : ∀ᶠ r : ℝ in atTop, log α / 2 ≤ posLog (characteristic f ⊤ r) / r := by
    have h1 := (Filter.Tendsto.const_mul_atTop hC
      (tendsto_rpow_atTop_of_base_gt_one α hα)).eventually_ge_atTop 1
    have h2 : ∀ᶠ r : ℝ in atTop, -log α / 2 ≤ log C / r :=
      (tendsto_const_nhds.div_atTop tendsto_id).eventually (Ici_mem_nhds (by linarith))
    filter_upwards [eventually_gt_atTop (0 : ℝ), h, h1, h2] with r hr_pos hr_le hCα1 hlogC
    have hpl := posLog_le_posLog (by linarith) hr_le
    rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hCα1),
      log_mul hC.ne' (rpow_pos_of_pos hα_pos r).ne', log_rpow hα_pos] at hpl
    have h4 := div_le_div_of_nonneg_right hpl hr_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hr_pos.ne'] at h4; linarith
  obtain ⟨r, hge, hlt'⟩ :=
    (hev_ge.and (hsub.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < log α / 2)))).exists
  linarith

/-- The iterated complex exponential `z ↦ exp (exp z)` does not have subnormal growth. -/
theorem not_isSubnormal_exp_exp : ¬ IsSubnormal (fun z : ℂ ↦ Complex.exp (Complex.exp z)) := by
  refine not_isSubnormal_of_exponential_growth (C := (1 / 3 : ℝ)) (α := Real.exp (1 / 2))
    (by norm_num) (Real.one_lt_exp_iff.mpr (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (Complex.exp z)) :=
    Complex.differentiable_exp.comp Complex.differentiable_exp
  set w : ℂ := ((r / 2 : ℝ) : ℂ)
  have hw_norm : ‖w‖ = r / 2 := by
    simp only [w, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
  have hbound := posLog_norm_le_characteristic_of_differentiable hdiff w (R := r)
    (by rw [hw_norm]; linarith)
  have hratio : (r + ‖w‖) / (r - ‖w‖) = 3 := by rw [hw_norm]; field_simp [hr_pos.ne']; ring
  have hfw : ‖Complex.exp (Complex.exp w)‖ = Real.exp (Real.exp (r / 2)) := by
    simp only [w, Complex.norm_exp, Complex.exp_ofReal_re]
  have hpos : posLog ‖Complex.exp (Complex.exp w)‖ = Real.exp (r / 2) := by
    rw [hfw, posLog_eq_log (by
      rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.one_le_exp (Real.exp_pos _).le),
      Real.log_exp]
  have hrpow : (Real.exp (1 / 2)) ^ r = Real.exp (r / 2) := by
    rw [← Real.exp_mul]; ring_nf
  rw [hratio, hpos] at hbound
  rw [hrpow]; linarith

/-- Exponential lower growth of `characteristic f ⊤` forces `1 ≤ hyperOrder f`. -/
theorem one_le_hyperOrder_of_exponential_growth {f : ℂ → ℂ} {C α : ℝ} (hC : 0 < C) (hα : 1 < α)
    (h : ∀ᶠ r : ℝ in atTop, C * α ^ r ≤ characteristic f ⊤ r) : 1 ≤ hyperOrder f := by
  by_contra! hlt
  exact not_isSubnormal_of_exponential_growth hC hα h (isSubnormal_of_hyperOrder_lt_one hlt)

/-- Exponential lower growth of `logCounting f ⊤` rules out subnormality. -/
theorem not_isSubnormal_of_logCounting_exponential_growth {f : ℂ → ℂ} {C α : ℝ}
    (hC : 0 < C) (hα : 1 < α) (h : ∀ᶠ r : ℝ in atTop, C * α ^ r ≤ logCounting f ⊤ r) :
    ¬ IsSubnormal f :=
  not_isSubnormal_of_exponential_growth hC hα <| h.mono fun r hr ↦ hr.trans (by
    have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
    change logCounting f ⊤ r ≤ proximity f ⊤ r + logCounting f ⊤ r; linarith)

/-- Exponential lower growth of `logCounting f ⊤` forces `1 ≤ hyperOrder f`. -/
theorem one_le_hyperOrder_of_logCounting_exponential_growth {f : ℂ → ℂ} {C α : ℝ}
    (hC : 0 < C) (hα : 1 < α) (h : ∀ᶠ r : ℝ in atTop, C * α ^ r ≤ logCounting f ⊤ r) :
    1 ≤ hyperOrder f := by
  by_contra! hlt
  exact not_isSubnormal_of_logCounting_exponential_growth hC hα h
    (isSubnormal_of_hyperOrder_lt_one hlt)

/-- A set `E ⊆ ℝ` has zero upper density on `[0, ∞)` if `volume (E ∩ [0, R]).toReal / R → 0`. -/
def HasZeroUpperDensity (E : Set ℝ) : Prop :=
  Tendsto (fun R : ℝ ↦ (volume (E ∩ Icc 0 R)).toReal / R) atTop (𝓝 0)

/-- Definitional characterization of `ValueDistribution.HasZeroUpperDensity`. -/
theorem hasZeroUpperDensity_def (E : Set ℝ) :
    HasZeroUpperDensity E ↔
      Tendsto (fun R : ℝ ↦ (volume (E ∩ Icc 0 R)).toReal / R) atTop (𝓝 0) := Iff.rfl

private lemma volume_inter_Icc_ne_top (E : Set ℝ) (R : ℝ) : volume (E ∩ Icc 0 R) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne

/-- The empty set has zero upper density. -/
@[simp]
theorem hasZeroUpperDensity_empty : HasZeroUpperDensity (∅ : Set ℝ) := by
  simp [HasZeroUpperDensity]

/-- Every subset of a set of zero upper density has zero upper density. -/
theorem hasZeroUpperDensity_subset {E₁ E₂ : Set ℝ} (hsub : E₁ ⊆ E₂)
    (h₂ : HasZeroUpperDensity E₂) : HasZeroUpperDensity E₁ :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦ div_nonneg ENNReal.toReal_nonneg hR.le)
    ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (volume_inter_Icc_ne_top E₂ R)
        (measure_mono (inter_subset_inter_left _ hsub))) hR.le)

/-- Any set of finite Lebesgue measure has zero upper density. -/
theorem hasZeroUpperDensity_of_measure_ne_top {E : Set ℝ} (hE : volume E ≠ ⊤) :
    HasZeroUpperDensity E :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦ div_nonneg ENNReal.toReal_nonneg hR.le)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦ div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hE (measure_mono inter_subset_left)) hR.le)

/-- The union of two sets of zero upper density has zero upper density. -/
theorem hasZeroUpperDensity_union {E₁ E₂ : Set ℝ}
    (h₁ : HasZeroUpperDensity E₁) (h₂ : HasZeroUpperDensity E₂) :
    HasZeroUpperDensity (E₁ ∪ E₂) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h₁.add h₂)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦ div_nonneg ENNReal.toReal_nonneg hR.le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hR.le
  rw [union_inter_distrib_right]
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨volume_inter_Icc_ne_top E₁ R, volume_inter_Icc_ne_top E₂ R⟩)
    (measure_union_le _ _)
  rwa [ENNReal.toReal_add (volume_inter_Icc_ne_top E₁ R) (volume_inter_Icc_ne_top E₂ R)] at hto

/-- Any finite indexed union of sets of zero upper density has zero upper density. -/
theorem hasZeroUpperDensity_biUnion_finset {ι : Type*} (s : Finset ι) {E : ι → Set ℝ}
    (hE : ∀ i ∈ s, HasZeroUpperDensity (E i)) : HasZeroUpperDensity (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    exact hasZeroUpperDensity_union (hE a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))

/-- If `E` has zero upper density, then arbitrarily large real numbers lie outside `E`. -/
theorem HasZeroUpperDensity.frequently_notMem {E : Set ℝ} (hE : HasZeroUpperDensity E) :
    ∃ᶠ r : ℝ in atTop, r ∉ E := by
  rw [frequently_atTop]; intro R₀
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp hE) (1 / 4) (by norm_num)
  set R := max (2 * max R₀ 1) R₂
  have hR_pos : 0 < R := by linarith [le_max_right R₀ 1, le_max_left (2 * max R₀ 1) R₂]
  have hR_ge : R₀ ≤ R / 2 := by linarith [le_max_left R₀ 1, le_max_left (2 * max R₀ 1) R₂]
  have hdist : (volume (E ∩ Icc 0 R)).toReal / R < 1 / 4 := by
    have hd := hR₂ R (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hR_pos.le)] at hd
  by_contra! hall
  have hmeas : ENNReal.ofReal (R / 2) ≤ volume (E ∩ Icc 0 R) := by
    have h1 : volume (Icc (R / 2) R) ≤ volume (E ∩ Icc 0 R) :=
      measure_mono fun x hx ↦ ⟨hall x (hR_ge.trans hx.1), ⟨by linarith [hx.1], hx.2⟩⟩
    rwa [Real.volume_Icc, show R - R / 2 = R / 2 by ring] at h1
  have hto := ENNReal.toReal_mono (volume_inter_Icc_ne_top E R) hmeas
  rw [ENNReal.toReal_ofReal (by linarith)] at hto
  linarith [(le_div_iff₀ hR_pos).mpr (by linarith : 1 / 2 * R ≤ (volume (E ∩ Icc 0 R)).toReal)]

/-- `Set.univ` does not have zero upper density on `[0, ∞)`. -/
theorem not_hasZeroUpperDensity_univ : ¬ HasZeroUpperDensity (univ : Set ℝ) := fun h ↦ by
  obtain ⟨r, hr⟩ := h.frequently_notMem.exists
  exact hr (mem_univ r)

private lemma natFind_bracket {T : ℕ → ℝ} (hT_mono : Monotone T)
    (hT_atTop : Tendsto T atTop atTop) {n : ℕ} {x : ℝ} (hx : T n ≤ x) :
    ∃ k : ℕ, n ≤ k ∧ T k ≤ x ∧ x < T (k + 1) := by
  have hexk : ∃ k : ℕ, x < T (k + 1) := by
    obtain ⟨m, hm⟩ := (hT_atTop.eventually_gt_atTop x).exists
    exact ⟨m, hm.trans_le (hT_mono (Nat.le_succ m))⟩
  let k := Nat.find hexk
  have hk_gt : x < T (k + 1) := Nat.find_spec hexk
  have hk_le : T k ≤ x := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]; exact (hT_mono (Nat.zero_le n)).trans hx
    · have hnot : ¬ x < T (k - 1 + 1) := Nat.find_min hexk (Nat.sub_lt hkpos zero_lt_one)
      rw [Nat.sub_add_cancel hkpos] at hnot; exact le_of_not_gt hnot
  exact ⟨k, by by_contra! hlt; linarith [hT_mono hlt], hk_le, hk_gt⟩

/-- **Countable diagonalization for zero upper density**: for `E : ℕ → Set ℝ` of zero upper
density, there exists `E'` of zero upper density eventually containing every `E n`. -/
theorem exists_hasZeroUpperDensity_diagonal (E : ℕ → Set ℝ)
    (hE : ∀ n : ℕ, HasZeroUpperDensity (E n)) :
    ∃ E' : Set ℝ, HasZeroUpperDensity E' ∧ ∀ n : ℕ, ∃ R₀ : ℝ, ∀ r ≥ R₀, r ∈ E n → r ∈ E' := by
  let U : ℕ → Set ℝ := fun k ↦ ⋃ i ∈ Finset.range (k + 1), E i
  have hU : ∀ k, HasZeroUpperDensity (U k) := fun k ↦
    hasZeroUpperDensity_biUnion_finset (Finset.range (k + 1)) fun i _ ↦ hE i
  have hex : ∀ k : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R,
      (volume (U k ∩ Icc 0 r)).toReal / r < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp (hU k)) _
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    refine ⟨max R 1, zero_lt_one.trans_le (le_max_right R 1), fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_right R 1).trans hr)
    have hd := hR r ((le_max_left R 1).trans hr)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hr_pos.le)] at hd
  choose R₀ hR₀_pos hR₀_bound using hex
  let T : ℕ → ℝ := Nat.rec (R₀ 0) (fun k tk ↦ max (tk + 1) (R₀ (k + 1)))
  have hT_ge_R₀ : ∀ k, R₀ k ≤ T k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
  have hT_pos : ∀ k, 0 < T k := fun k ↦ (hR₀_pos k).trans_le (hT_ge_R₀ k)
  have hT_step : ∀ k, T k + 1 ≤ T (k + 1) := fun k ↦ le_max_left _ _
  have hT_mono : Monotone T := monotone_nat_of_le_succ fun k ↦ by linarith [hT_step k]
  have hT_atTop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ ↦ (k : ℝ) + T 0) (fun k ↦ by
      induction k with | zero => simp | succ k ih => push_cast; linarith [hT_step k])
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let E' : Set ℝ := ⋃ k : ℕ, (U k ∩ Ico (T k) (T (k + 1)))
  refine ⟨E', ?_, fun n ↦ ⟨T n, fun r hr hrmem ↦ ?_⟩⟩
  · rw [HasZeroUpperDensity, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    have hN_pos : 0 < (N : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((N : ℝ) + 1) < ε / 2 := by
      rw [div_lt_div_iff₀ hN_pos two_pos]; nlinarith [(div_lt_iff₀ hε).mp hN]
    refine ⟨max (T N) (2 * T (N + 1) / ε + 1), fun R hR ↦ ?_⟩
    have hR_ge_TN : T N ≤ R := (le_max_left _ _).trans hR
    have hR_pos : 0 < R := (hT_pos N).trans_le hR_ge_TN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hR_pos.le)]
    obtain ⟨k, hk_ge_N, hk_le, _⟩ := natFind_bracket hT_mono hT_atTop hR_ge_TN
    have hsub : E' ∩ Icc 0 R ⊆ Icc 0 (T (N + 1)) ∪ (U k ∩ Icc 0 R) := by
      intro x ⟨hxE', hxIcc⟩
      obtain ⟨j, hjU, hjIco⟩ := mem_iUnion.mp hxE'
      rcases le_or_gt j N with hjN | hjN
      · exact Or.inl ⟨hxIcc.1, hjIco.2.le.trans (hT_mono (Nat.succ_le_succ hjN))⟩
      · have hjk : j ≤ k := by by_contra! hgt; linarith [hT_mono hgt, hjIco.1, hxIcc.2]
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hjU
        exact Or.inr ⟨mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr
          ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_succ hjk)), hxi⟩, hxIcc⟩
    have hfin1 : volume (Icc (0 : ℝ) (T (N + 1))) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
    have hto : (volume (E' ∩ Icc 0 R)).toReal ≤ T (N + 1) + (volume (U k ∩ Icc 0 R)).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hfin1, volume_inter_Icc_ne_top (U k) R⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
      rwa [ENNReal.toReal_add hfin1 (volume_inter_Icc_ne_top (U k) R),
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (hT_pos (N + 1)).le] at h1
    have hdiv1 : T (N + 1) / R < ε / 2 := by
      rw [div_lt_div_iff₀ hR_pos two_pos]
      linarith [(div_lt_iff₀ hε).mp (by linarith [le_max_right (T N) (2 * T (N + 1) / ε + 1)] :
        2 * T (N + 1) / ε < R)]
    have hdiv2 : (volume (U k ∩ Icc 0 R)).toReal / R < 1 / ((N : ℝ) + 1) :=
      (hR₀_bound k R ((hT_ge_R₀ k).trans hk_le)).trans_le
        (one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.succ_le_succ hk_ge_N))
    have htot := (div_le_div_of_nonneg_right hto hR_pos.le).trans_eq (add_div _ _ _)
    linarith
  · obtain ⟨k, hnk, hk_le, hk_gt⟩ := natFind_bracket hT_mono hT_atTop hr
    exact mem_iUnion.mpr ⟨k,
      mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnk), hrmem⟩, hk_le, hk_gt⟩

/-- `S : ℝ → ℝ` is a small error term `S(r, f)` if `|S r| ≤ ε * characteristic f ⊤ r` eventually
outside some set `E` of zero upper density for every `ε > 0`. -/
def IsSmallError (f : ℂ → ℂ) (S : ℝ → ℝ) : Prop :=
  ∃ E : Set ℝ, HasZeroUpperDensity E ∧
    ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → |S r| ≤ ε * characteristic f ⊤ r

/-- Definitional characterization of `ValueDistribution.IsSmallError`. -/
theorem isSmallError_def (f : ℂ → ℂ) (S : ℝ → ℝ) :
    IsSmallError f S ↔ ∃ E : Set ℝ, HasZeroUpperDensity E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → |S r| ≤ ε * characteristic f ⊤ r := Iff.rfl

/-- The zero function is a small error term for every `f`. -/
theorem IsSmallError.zero (f : ℂ → ℂ) : IsSmallError f (fun _ ↦ 0) :=
  ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦ (eventually_ge_atTop (1 : ℝ)).mono fun _ hr _ ↦ by
    simpa using mul_nonneg hε.le (characteristic_nonneg hr)⟩

/-- For a transcendental meromorphic function `f`, `characteristic f ⊤` is not `IsSmallError f`. -/
theorem IsTranscendental.not_isSmallError_characteristic {f : ℂ → ℂ} (hf : IsTranscendental f) :
    ¬ IsSmallError f (characteristic f ⊤) := by
  rintro ⟨E, hE, hS⟩
  obtain ⟨r, hrE, hT_pos, hr_le⟩ :=
    (hE.frequently_notMem.and_eventually (hf.2.1.and (hS (1 / 2) (by norm_num)))).exists
  have h1 := hr_le hrE
  rw [abs_of_pos hT_pos] at h1
  linarith

/-- Small error terms are closed under negation. -/
theorem IsSmallError.neg {f : ℂ → ℂ} {S : ℝ → ℝ} (h : IsSmallError f S) :
    IsSmallError f (fun r ↦ -S r) := by
  obtain ⟨E, hE, hS⟩ := h
  exact ⟨E, hE, fun ε hε ↦ (hS ε hε).mono fun _ hr hrE ↦ by simpa using hr hrE⟩

/-- Small error terms are closed under addition. -/
theorem IsSmallError.add {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallError f S₁) (h₂ : IsSmallError f S₂) : IsSmallError f (fun r ↦ S₁ r + S₂ r) := by
  obtain ⟨E₁, hE₁, hS₁⟩ := h₁; obtain ⟨E₂, hE₂, hS₂⟩ := h₂
  refine ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
  filter_upwards [hS₁ (ε / 2) (half_pos hε), hS₂ (ε / 2) (half_pos hε)] with r hr₁ hr₂ hrE
  linarith [abs_add_le (S₁ r) (S₂ r), hr₁ fun h ↦ hrE (Or.inl h), hr₂ fun h ↦ hrE (Or.inr h)]

/-- Small error terms are closed under subtraction. -/
theorem IsSmallError.sub {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallError f S₁) (h₂ : IsSmallError f S₂) : IsSmallError f (fun r ↦ S₁ r - S₂ r) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Small error terms are closed under multiplication by real constants. -/
theorem IsSmallError.const_mul {f : ℂ → ℂ} {S : ℝ → ℝ} (c : ℝ) (h : IsSmallError f S) :
    IsSmallError f (fun r ↦ c * S r) := by
  by_cases hc : c = 0
  · subst hc; simpa using IsSmallError.zero f
  · obtain ⟨E, hE, hS⟩ := h
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨E, hE, fun ε hε ↦ (hS (ε / |c|) (div_pos hε hc_pos)).mono fun r hr hrE ↦ ?_⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hr hrE) hc_pos.le).trans_eq (by field_simp [hc_pos.ne'])

/-- Small error terms are closed under finite sums. -/
theorem IsSmallError.sum {ι : Type*} {f : ℂ → ℂ} (s : Finset ι) {S : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IsSmallError f (S i)) : IsSmallError f (fun r ↦ ∑ i ∈ s, S i r) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsSmallError.zero f
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Any function dominated in absolute value by a small error term is itself a small error term. -/
theorem IsSmallError.of_abs_le {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : ∀ᶠ r : ℝ in atTop, |S₁ r| ≤ |S₂ r|) (h₂ : IsSmallError f S₂) : IsSmallError f S₁ := by
  obtain ⟨E, hE, hS⟩ := h₂
  refine ⟨E, hE, fun ε hε ↦ ?_⟩
  filter_upwards [h₁, hS ε hε] with r hr₁ hr₂ hrE
  exact hr₁.trans (hr₂ hrE)

/-- Congruence of `IsSmallError` under eventual equality at `+∞`. -/
theorem IsSmallError.congr_eventually {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (heq : S₁ =ᶠ[atTop] S₂) (h : IsSmallError f S₁) : IsSmallError f S₂ :=
  IsSmallError.of_abs_le (heq.mono fun _ hr ↦ by rw [hr]) h

/-- For a transcendental meromorphic function `f`, any `S = O(log r)` is `IsSmallError f S`. -/
theorem IsSmallError.of_isBigO_log {f : ℂ → ℂ} (hf : IsTranscendental f) {S : ℝ → ℝ}
    (hO : S =O[atTop] log) : IsSmallError f S := by
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  refine ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hf.2.2) (ε / C) (div_pos hε hC_pos)
  filter_upwards [eventually_ge_atTop (max R₀ 1), hf.2.1, hC.bound] with r hr hT_pos hrC _
  have hlog_nn : 0 ≤ log r := log_nonneg ((le_max_right R₀ 1).trans hr)
  have hdist : log r / characteristic f ⊤ r < ε / C := by
    have hd := hR₀ r ((le_max_left R₀ 1).trans hr)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hT_pos.le)] at hd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog_nn] at hrC
  exact hrC.trans ((mul_le_mul_of_nonneg_left ((div_lt_iff₀ hT_pos).mp hdist).le
    hC_pos.le).trans_eq (by field_simp [hC_pos.ne']))

/-- For a transcendental meromorphic function `f`, every constant function is a small error term. -/
theorem IsSmallError.of_const {f : ℂ → ℂ} (hf : IsTranscendental f) (c : ℝ) :
    IsSmallError f (fun _ ↦ c) :=
  IsSmallError.of_isBigO_log hf (Asymptotics.IsBigO.of_bound |c| <|
    (eventually_ge_atTop (Real.exp 1)).mono fun r hr ↦ by
      have h1 : 1 ≤ log r := by simpa [log_exp] using log_le_log (Real.exp_pos 1) hr
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans h1)]
      exact le_mul_of_one_le_right (abs_nonneg c) h1)

end GrowthAndDensity

/-! ### Section 4: Subnormal Integral-over-Blocks Lemma -/

section SubnormalBlocks

private lemma card_doubling_le_log {a : ℕ → ℝ} (ha_mono : Monotone a) (ha1 : ∀ n, 1 ≤ a n)
    (m : ℕ) (S : Finset ℕ) (hS : ∀ k ∈ S, k < m ∧ 2 * a k < a (k + 1)) :
    (S.card : ℝ) * log 2 ≤ log (a m) := by
  have haux : ∀ n : ℕ, (2 : ℝ) ^ (S.filter (· < n)).card ≤ a n := by
    intro n
    induction n with
    | zero => simpa using ha1 0
    | succ n ih =>
      by_cases hn : n ∈ S
      · have heq : S.filter (· < n + 1) = insert n (S.filter (· < n)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hlt⟩
            exact (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h ↦ Or.inr ⟨hx, h⟩) Or.inl
          · rintro (rfl | ⟨hx, hlt⟩)
            · exact ⟨hn, Nat.lt_succ_self _⟩
            · exact ⟨hx, hlt.trans (Nat.lt_succ_self n)⟩
        rw [heq, Finset.card_insert_of_notMem (by simp), pow_succ']
        exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (hS n hn).2.le
      · have heq : S.filter (· < n + 1) = S.filter (· < n) := by
          ext x; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun h ↦ hn (h ▸ hx)⟩,
            fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.trans (Nat.lt_succ_self n)⟩⟩
        rw [heq]; exact ih.trans (ha_mono (Nat.le_succ n))
  have hprod : (2 : ℝ) ^ S.card ≤ a m := by
    simpa [Finset.filter_true_of_mem fun k hk ↦ (hS k hk).1] using haux m
  simpa [log_pow] using log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.card) hprod

private lemma bad_blocks_card_le {T : ℝ → ℝ} {r₀ L s₂ : ℝ} (hL : 0 < L) (hs₂ : 0 ≤ s₂)
    (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r)
    (K : ℕ) (hK : s₂ ≤ (K : ℝ) * L) (N : ℕ) :
    ((((Finset.range N).filter fun k : ℕ ↦
      2 * T (r₀ + (k : ℝ) * L) < T (r₀ + ((k : ℝ) + 1) * L + s₂)).card : ℕ) : ℝ) * log 2 ≤
      ((K + 2 : ℕ) : ℝ) * log (T (r₀ + ((N + 2 * (K + 2) : ℕ) : ℝ) * L)) := by
  classical
  set P := K + 2
  have hP_pos : 0 < P := by omega
  set B : Finset ℕ := (Finset.range N).filter fun k : ℕ ↦
    2 * T (r₀ + (k : ℝ) * L) < T (r₀ + ((k : ℝ) + 1) * L + s₂)
  have hdecomp : B.card = ∑ j ∈ Finset.range P, (B.filter fun k ↦ k % P = j).card := by
    rw [← Finset.card_biUnion fun j₁ _ j₂ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)]
    congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hk ↦ ⟨k % P, Nat.mod_lt k hP_pos, hk, rfl⟩, fun ⟨_, _, hk, _⟩ ↦ hk⟩
  rw [hdecomp, Nat.cast_sum, Finset.sum_mul]
  have hmem : ∀ n : ℕ, r₀ + (n : ℝ) * L ∈ Ici r₀ :=
    fun n ↦ mem_Ici.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hbound_j : ∀ j ∈ Finset.range P,
      ((B.filter fun k ↦ k % P = j).card : ℝ) * log 2 ≤
        log (T (r₀ + ((N + 2 * P : ℕ) : ℝ) * L)) := by
    intro j hj
    have hjP : j < P := Finset.mem_range.mp hj
    let a : ℕ → ℝ := fun q ↦ T (r₀ + ((q * P + j : ℕ) : ℝ) * L)
    have ha_mono : Monotone a := fun q₁ q₂ hq ↦ hT_mono (hmem _) (hmem _) (by
      have hcast : ((q₁ * P + j : ℕ) : ℝ) ≤ ((q₂ * P + j : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right P hq) j
      nlinarith)
    have ha1 : ∀ q, 1 ≤ a q := fun q ↦ hT1 _ (hmem _)
    let S : Finset ℕ := (B.filter fun k ↦ k % P = j).image (· / P)
    have hcard : (B.filter fun k ↦ k % P = j).card = S.card :=
      (Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ hdiv ↦ by
        have hm₁ := (Finset.mem_filter.mp hk₁).2; have hm₂ := (Finset.mem_filter.mp hk₂).2
        have h1 := Nat.div_add_mod k₁ P; have h2 := Nat.div_add_mod k₂ P
        rw [hdiv, hm₁, ← hm₂] at h1; linarith).symm
    rw [hcard]
    set m := N / P + 1
    have hS : ∀ q ∈ S, q < m ∧ 2 * a q < a (q + 1) := by
      intro q hq
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      have hkB := (Finset.mem_filter.mp hk).1; have hmod := (Finset.mem_filter.mp hk).2
      have hkN : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hkB).1
      have hk_eq : k / P * P + j = k := by rw [← hmod, mul_comm]; exact Nat.div_add_mod k P
      have hdiv_le : k / P ≤ N / P := Nat.div_le_div_right hkN.le
      refine ⟨by omega, ?_⟩
      dsimp only [a]; rw [hk_eq]
      refine (Finset.mem_filter.mp hkB).2.trans_le
        (hT_mono (mem_Ici.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])) (hmem _) ?_)
      have hnat : k + (K + 1) ≤ (k / P + 1) * P + j := by
        have : (k / P + 1) * P + j = k / P * P + j + P := by ring
        omega
      have hcast : (k : ℝ) + ((K : ℝ) + 1) ≤ (((k / P + 1) * P + j : ℕ) : ℝ) := by
        exact_mod_cast hnat
      nlinarith
    have ham_le : a m ≤ T (r₀ + ((N + 2 * P : ℕ) : ℝ) * L) := by
      refine hT_mono (hmem _) (hmem _) ?_
      have hdiv_mul : N / P * P ≤ N := Nat.div_mul_le_self N P
      have hnat : m * P + j ≤ N + 2 * P := by
        have : m * P + j = N / P * P + P + j := by dsimp only [m]; ring
        omega
      have hcast : ((m * P + j : ℕ) : ℝ) ≤ ((N + 2 * P : ℕ) : ℝ) := by exact_mod_cast hnat
      nlinarith
    exact (card_doubling_le_log ha_mono ha1 m S hS).trans
      (log_le_log (zero_lt_one.trans_le (ha1 m)) ham_le)
  exact (Finset.sum_le_sum hbound_j).trans_eq (by simp [P])

private lemma good_block_bad_set_measure_le {T g : ℝ → ℝ} {r₀ C s₁ s₂ a b η : ℝ}
    (ha : r₀ ≤ a) (hab : a ≤ b) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂) (hη : 0 < η)
    (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r)
    (hg_mono : MonotoneOn g (Ici r₀)) (hg_bd : ∀ r ≥ r₀, 0 ≤ g r ∧ g r ≤ C * T r)
    (hgood : T (b + s₂) ≤ 2 * T a) :
    volume ({r : ℝ | g (r + s₂) - g (r + s₁) > η * T r} ∩ Ico a b) ≤
      ENNReal.ofReal (2 * C * (s₂ - s₁) / η) := by
  have hs_pos : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
  have hTa_pos : 0 < T a := zero_lt_one.trans_le (hT1 a ha)
  set E_k := {r : ℝ | r ∈ Ico a b ∧ η * T a ≤ g (r + s₂) - g (r + s₁)}
  have hmeas_le : volume ({r : ℝ | g (r + s₂) - g (r + s₁) > η * T r} ∩ Ico a b) ≤ volume E_k :=
    measure_mono fun r ⟨hgt, hrIco⟩ ↦ ⟨hrIco, by
      nlinarith [hT_mono (mem_Ici.mpr ha) (mem_Ici.mpr (ha.trans hrIco.1)) hrIco.1,
        show η * T r < g (r + s₂) - g (r + s₁) from hgt]⟩
  have hg_shift_int : ∀ s, 0 ≤ s → IntervalIntegrable (fun r : ℝ ↦ g (r + s)) volume a b :=
    fun s hs ↦ MonotoneOn.intervalIntegrable fun x hx y hy hxy ↦ by
      rw [uIcc_of_le hab] at hx hy
      exact hg_mono (mem_Ici.mpr (by linarith [hx.1])) (mem_Ici.mpr (by linarith [hy.1]))
        (by linarith)
  have hg_int₁ := hg_shift_int s₁ hs₁; have hg_int₂ := hg_shift_int s₂ (by linarith)
  have hdiff_int : IntegrableOn (fun r : ℝ ↦ g (r + s₂) - g (r + s₁)) (Ico a b) volume :=
    (hg_int₂.sub hg_int₁).1.congr_set_ae Ico_ae_eq_Ioc
  have hmarkov : η * T a * (volume E_k).toReal ≤ ∫ r in Ico a b, (g (r + s₂) - g (r + s₁)) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Ico a b))
      (f := fun r ↦ g (r + s₂) - g (r + s₁))
      (ae_restrict_of_forall_mem measurableSet_Ico fun r hr ↦
        sub_nonneg.mpr (hg_mono (mem_Ici.mpr (by linarith [hr.1]))
          (mem_Ici.mpr (by linarith [hr.1])) (by linarith))) hdiff_int (η * T a)
    have hset : volume.restrict (Ico a b) {r | η * T a ≤ g (r + s₂) - g (r + s₁)} = volume E_k := by
      rw [Measure.restrict_apply' measurableSet_Ico]; congr 1; ext r; simp [E_k, and_comm]
    rwa [Measure.real, hset] at h1
  have hint_eq : ∫ r in Ico a b, (g (r + s₂) - g (r + s₁)) =
      ∫ r in a..b, (g (r + s₂) - g (r + s₁)) := by
    rw [intervalIntegral.integral_of_le hab]; exact setIntegral_congr_set Ico_ae_eq_Ioc
  have hint_le : ∫ r in a..b, (g (r + s₂) - g (r + s₁)) ≤ 2 * C * (s₂ - s₁) * T a := by
    rw [intervalIntegral.integral_sub hg_int₂ hg_int₁,
      intervalIntegral.integral_comp_add_right g s₂, intervalIntegral.integral_comp_add_right g s₁]
    have hg_all : IntervalIntegrable g volume (a + s₁) (b + s₂) :=
      MonotoneOn.intervalIntegrable fun x hx y hy hxy ↦ by
        rw [uIcc_of_le (by linarith)] at hx hy
        exact hg_mono (mem_Ici.mpr (by linarith [hx.1])) (mem_Ici.mpr (by linarith [hy.1])) hxy
    have hsubI : ∀ u v, a + s₁ ≤ u → u ≤ v → v ≤ b + s₂ → IntervalIntegrable g volume u v :=
      fun u v hu huv hv ↦ hg_all.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith)]; exact ⟨hu, huv.trans hv⟩)
        (by rw [uIcc_of_le (by linarith)]; exact ⟨hu.trans huv, hv⟩))
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hsubI (a + s₁) (a + s₂) le_rfl (by linarith) (by linarith))
      (hsubI (a + s₂) (b + s₂) (by linarith) (by linarith) le_rfl)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (hsubI (a + s₁) (b + s₁) le_rfl (by linarith) (by linarith))
      (hsubI (b + s₁) (b + s₂) (by linarith) (by linarith) le_rfl)
    have hneg : 0 ≤ ∫ r in (a + s₁)..(a + s₂), g r :=
      intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ (hg_bd r (by linarith [hr.1])).1
    have htop : ∫ r in (b + s₁)..(b + s₂), g r ≤ (s₂ - s₁) * g (b + s₂) := by
      have hle := intervalIntegral.integral_mono_on (by linarith : b + s₁ ≤ b + s₂)
        (hsubI (b + s₁) (b + s₂) (by linarith) (by linarith) le_rfl) intervalIntegrable_const
        fun r hr ↦ hg_mono (mem_Ici.mpr (by linarith [hr.1])) (mem_Ici.mpr (by linarith)) hr.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      simpa [show b + s₂ - (b + s₁) = s₂ - s₁ by ring] using hle
    have hg_bs₂ : g (b + s₂) ≤ 2 * C * T a := by
      have hC0 : 0 ≤ C := by nlinarith [hg_bd a ha]
      nlinarith [(hg_bd (b + s₂) (by linarith)).2, mul_le_mul_of_nonneg_left hgood hC0]
    nlinarith [mul_le_mul_of_nonneg_left hg_bs₂ hs_pos.le]
  have hEk_fin : volume E_k ≠ ⊤ :=
    ((measure_mono fun (_ : ℝ) (h : _ ∈ E_k) ↦ h.1).trans_lt
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  have hto_le : (volume E_k).toReal ≤ 2 * C * (s₂ - s₁) / η := by
    rw [le_div_iff₀ hη]
    exact (mul_le_mul_iff_left₀ hTa_pos).mp (by linarith [hmarkov.trans (hint_eq.trans_le hint_le)])
  exact hmeas_le.trans ((ENNReal.ofReal_toReal hEk_fin).symm.trans_le
    (ENNReal.ofReal_le_ofReal hto_le))

/-- **Subnormal integral-over-blocks lemma**: if `T, g : ℝ → ℝ` are monotone on `[r₀, ∞)` with
`1 ≤ T r`, `log (T r) / r → 0`, and `0 ≤ g r ≤ C * T r` for `r ≥ r₀`, then for `0 ≤ s₁ < s₂`,
there exists `E ⊆ ℝ` of zero upper density such that for all `ε > 0`, eventually
`g (r + s₂) - g (r + s₁) ≤ ε * T r` for `r ∉ E`. -/
theorem monotone_shift_sub_isSmallError {T g : ℝ → ℝ} {r₀ C s₁ s₂ : ℝ}
    (hr₀ : 0 < r₀) (hC : 0 < C)
    (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r)
    (hT_sub : Tendsto (fun r : ℝ ↦ log (T r) / r) atTop (𝓝 0))
    (hg_mono : MonotoneOn g (Ici r₀)) (hg_bd : ∀ r ≥ r₀, 0 ≤ g r ∧ g r ≤ C * T r)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂) :
    ∃ E : Set ℝ, HasZeroUpperDensity E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → g (r + s₂) - g (r + s₁) ≤ ε * T r := by
  have hs_pos : 0 < s₂ - s₁ := sub_pos.mpr hs₁₂
  have hs₂_nn : 0 ≤ s₂ := by linarith
  have hfixed : ∀ η : ℝ, 0 < η →
      HasZeroUpperDensity {r : ℝ | r₀ ≤ r ∧ g (r + s₂) - g (r + s₁) > η * T r} := by
    intro η hη
    set Eη : Set ℝ := {r : ℝ | r₀ ≤ r ∧ g (r + s₂) - g (r + s₁) > η * T r}
    rw [HasZeroUpperDensity, Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨M, hM⟩ := exists_nat_gt (6 * C / (η * δ))
    have hM_pos : (0 : ℝ) < (M : ℝ) := (by positivity : (0 : ℝ) < 6 * C / (η * δ)).trans hM
    set L : ℝ := (M : ℝ) * (s₂ - s₁)
    have hL_pos : 0 < L := mul_pos hM_pos hs_pos
    obtain ⟨K, hK⟩ := exists_nat_ge (s₂ / L)
    have hKL : s₂ ≤ (K : ℝ) * L := (div_le_iff₀ hL_pos).mp hK
    have h2C_lt : 2 * C / (η * (M : ℝ)) < δ / 3 := by
      rw [div_lt_div_iff₀ (mul_pos hη hM_pos) three_pos]
      nlinarith [(div_lt_iff₀ (mul_pos hη hδ)).mp hM]
    set shift : ℝ := (2 * (K + 2) + 1 : ℝ) * L
    have hshift_nn : 0 ≤ shift := by positivity
    have hbad_lim : Tendsto (fun R : ℝ ↦
        ((K + 2 : ℕ) : ℝ) * L / log 2 * (log (T (R + shift)) / R)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun R : ℝ ↦ log (T (R + shift)) / (R + shift)) atTop (𝓝 0) :=
        hT_sub.comp (tendsto_id.atTop_add tendsto_const_nhds)
      have hratio : Tendsto (fun R : ℝ ↦ (R + shift) / R) atTop (𝓝 1) := by
        have h1 : Tendsto (fun R : ℝ ↦ 1 + shift / R) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at h1
        exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by
          dsimp only; rw [add_div, div_self hR.ne'])
      have hprod : Tendsto (fun R : ℝ ↦ log (T (R + shift)) / R) atTop (𝓝 0) := by
        have hmul := hcomp.mul hratio; rw [zero_mul] at hmul
        exact hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by
          have hRs : 0 < R + shift := by linarith
          dsimp only; field_simp [hR.ne', hRs.ne'])
      simpa using hprod.const_mul (((K + 2 : ℕ) : ℝ) * L / log 2)
    obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hbad_lim) (δ / 3) (by positivity)
    set c₀ := 2 * C * (s₂ - s₁) / η
    have hc₀_nn : 0 ≤ c₀ := by positivity
    refine ⟨max (max r₀ R₁) (3 * c₀ / δ + 1), fun R hR ↦ ?_⟩
    have hR_r₀ : r₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hR_R₁ : R₁ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have hR_pos : 0 < R := hr₀.trans_le hR_r₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hR_pos.le)]
    let N : ℕ := Nat.floor ((R - r₀) / L) + 1
    have hN_le : (N : ℝ) ≤ (R - r₀) / L + 1 := by
      have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hR_r₀) hL_pos.le)
      dsimp only [N]; push_cast; linarith
    have hcov : Eη ∩ Icc 0 R ⊆
        ⋃ k ∈ Finset.range N, (Eη ∩ Ico (r₀ + (k : ℝ) * L) (r₀ + ((k : ℝ) + 1) * L)) := by
      intro r ⟨hrE, hrIcc⟩
      let k := Nat.floor ((r - r₀) / L)
      have hk_le := Nat.floor_le (div_nonneg (sub_nonneg.mpr hrE.1) hL_pos.le)
      have hk_lt := Nat.lt_floor_add_one ((r - r₀) / L)
      have hk_N : k < N := Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (sub_le_sub_right hrIcc.2 r₀) hL_pos.le))
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_N, hrE,
        by linarith [(le_div_iff₀ hL_pos).mp hk_le], by linarith [(div_lt_iff₀ hL_pos).mp hk_lt]⟩
    let bad : ℕ → Prop := fun k ↦ 2 * T (r₀ + (k : ℝ) * L) < T (r₀ + ((k : ℝ) + 1) * L + s₂)
    classical
    have hterm_le : ∀ k ∈ Finset.range N,
        volume (Eη ∩ Ico (r₀ + (k : ℝ) * L) (r₀ + ((k : ℝ) + 1) * L)) ≤
          if bad k then ENNReal.ofReal L else ENNReal.ofReal c₀ := by
      intro k _
      by_cases hb : bad k
      · rw [ite_eq_left hb]
        refine (measure_mono inter_subset_right).trans ?_
        rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
      · rw [ite_eq_right hb]
        have hsub : Eη ∩ Ico (r₀ + (k : ℝ) * L) (r₀ + ((k : ℝ) + 1) * L) ⊆
            {r : ℝ | g (r + s₂) - g (r + s₁) > η * T r} ∩
              Ico (r₀ + (k : ℝ) * L) (r₀ + ((k : ℝ) + 1) * L) := fun _ hr ↦ ⟨hr.1.2, hr.2⟩
        exact (measure_mono hsub).trans (good_block_bad_set_measure_le
          (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith) hs₁ hs₁₂ hη
          hT_mono hT1 hg_mono hg_bd (le_of_not_gt hb))
    have hsum_le : volume (Eη ∩ Icc 0 R) ≤
        ENNReal.ofReal ((((Finset.range N).filter bad).card : ℝ) * L + (N : ℝ) * c₀) :=
      calc volume (Eη ∩ Icc 0 R)
          ≤ ∑ k ∈ Finset.range N,
              volume (Eη ∩ Ico (r₀ + (k : ℝ) * L) (r₀ + ((k : ℝ) + 1) * L)) :=
            (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ k ∈ Finset.range N, (if bad k then ENNReal.ofReal L else ENNReal.ofReal c₀) :=
            Finset.sum_le_sum hterm_le
        _ ≤ (∑ _ ∈ (Finset.range N).filter bad, ENNReal.ofReal L) +
              (∑ _ ∈ Finset.range N, ENNReal.ofReal c₀) := by
            rw [Finset.sum_ite]; gcongr; exact Finset.filter_subset _ _
        _ = ENNReal.ofReal ((((Finset.range N).filter bad).card : ℝ) * L) +
              ENNReal.ofReal ((N : ℝ) * c₀) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = ENNReal.ofReal ((((Finset.range N).filter bad).card : ℝ) * L + (N : ℝ) * c₀) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    have hto : (volume (Eη ∩ Icc 0 R)).toReal ≤
        (((Finset.range N).filter bad).card : ℝ) * L + (N : ℝ) * c₀ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have harg_le : r₀ + ((N + 2 * (K + 2) : ℕ) : ℝ) * L ≤ R + shift := by
      have hNL := mul_le_mul_of_nonneg_right hN_le hL_pos.le
      rw [add_mul, div_mul_cancel₀ _ hL_pos.ne', one_mul] at hNL
      push_cast; dsimp only [shift]; linarith
    have hlog_arg : log (T (r₀ + ((N + 2 * (K + 2) : ℕ) : ℝ) * L)) ≤ log (T (R + shift)) :=
      log_le_log (zero_lt_one.trans_le
          (hT1 _ (by nlinarith [Nat.cast_nonneg (α := ℝ) (N + 2 * (K + 2))])))
        (hT_mono (mem_Ici.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (N + 2 * (K + 2))]))
          (mem_Ici.mpr (by linarith)) harg_le)
    have hbad_div : (((Finset.range N).filter bad).card : ℝ) * L / R < δ / 3 := by
      have hcard_le : (((Finset.range N).filter bad).card : ℝ) ≤
          ((K + 2 : ℕ) : ℝ) * log (T (R + shift)) / log 2 := by
        rw [le_div_iff₀ (log_pos one_lt_two)]
        exact (bad_blocks_card_le hL_pos hs₂_nn hT_mono hT1 K hKL N).trans
          (mul_le_mul_of_nonneg_left hlog_arg (Nat.cast_nonneg _))
      have hstep := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le hL_pos.le)
        hR_pos.le).trans_eq (show ((K + 2 : ℕ) : ℝ) * log (T (R + shift)) / log 2 * L / R =
          ((K + 2 : ℕ) : ℝ) * L / log 2 * (log (T (R + shift)) / R) by ring)
      have hd := hR₁ R hR_R₁; rw [Real.dist_eq, sub_zero] at hd
      exact hstep.trans_lt ((le_abs_self _).trans_lt hd)
    have hgood_div : (N : ℝ) * c₀ / R < 2 * δ / 3 := by
      have hN_R : (N : ℝ) ≤ R / L + 1 := by
        linarith [div_le_div_of_nonneg_right (by linarith : R - r₀ ≤ R) hL_pos.le]
      have hprod := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN_R hc₀_nn)
        hR_pos.le).trans_eq (show (R / L + 1) * c₀ / R = c₀ / L + c₀ / R by
          field_simp [hR_pos.ne', hL_pos.ne'])
      have hcL : c₀ / L < δ / 3 := by
        rwa [show c₀ / L = 2 * C / (η * (M : ℝ)) by
          dsimp only [c₀, L]; field_simp [hη.ne', hs_pos.ne', hM_pos.ne']]
      have hcR : c₀ / R < δ / 3 := by
        rw [div_lt_div_iff₀ hR_pos three_pos]
        linarith [(div_lt_iff₀ hδ).mp
          (by linarith [le_max_right (max r₀ R₁) (3 * c₀ / δ + 1)] : 3 * c₀ / δ < R)]
      linarith
    have htot := (div_le_div_of_nonneg_right hto hR_pos.le).trans_eq (add_div _ _ _)
    linarith
  let Eseq : ℕ → Set ℝ := fun n ↦
    {r : ℝ | r₀ ≤ r ∧ g (r + s₂) - g (r + s₁) > (1 / ((n : ℝ) + 1)) * T r}
  obtain ⟨E', hE'_dens, hE'_diag⟩ := exists_hasZeroUpperDensity_diagonal Eseq fun n ↦
    hfixed (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨E', hE'_dens, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hinv_le : 1 / ((n : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; nlinarith [(div_lt_iff₀ hε).mp hn]
  obtain ⟨R₀, hR₀⟩ := hE'_diag n
  filter_upwards [eventually_ge_atTop (max r₀ R₀)] with r hr hrE'
  have hr_r₀ : r₀ ≤ r := (le_max_left r₀ R₀).trans hr
  have hle : g (r + s₂) - g (r + s₁) ≤ (1 / ((n : ℝ) + 1)) * T r := by
    by_contra! hgt; exact hrE' (hR₀ r ((le_max_right r₀ R₀).trans hr) ⟨hr_r₀, hgt⟩)
  exact hle.trans (mul_le_mul_of_nonneg_right hinv_le (zero_le_one.trans (hT1 r hr_r₀)))

private lemma shift_sub_isSmallError_of_monotone_le {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hf_tr : IsTranscendental f) (hf_sub : IsSubnormal f) {C s₁ s₂ : ℝ} (hC : 0 < C)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hg_mono : MonotoneOn g (Ioi 0))
    (hg_bd : ∀ᶠ r : ℝ in atTop, 0 ≤ g r ∧ g r ≤ C * characteristic f ⊤ r) :
    IsSmallError f (fun r ↦ g (r + s₂) - g (r + s₁)) := by
  rcases hs₁₂.eq_or_lt with rfl | hs_lt
  · simpa using IsSmallError.zero f
  · obtain ⟨r₁, hr₁⟩ :=
      eventually_atTop.mp (hf_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop 1)
    obtain ⟨r₂, hr₂⟩ := eventually_atTop.mp hg_bd
    set R₀ := max (max r₁ r₂) 1
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_right _ 1)
    have hT1 : ∀ r ≥ R₀, 1 ≤ characteristic f ⊤ r := fun r hr ↦
      hr₁ r ((le_max_left r₁ r₂).trans ((le_max_left _ 1).trans hr))
    have hT_sub : Tendsto (fun r : ℝ ↦ log (characteristic f ⊤ r) / r) atTop (𝓝 0) :=
      hf_sub.congr' ((eventually_ge_atTop R₀).mono fun r hr ↦ by
        rw [posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans (hT1 r hr))]; exact hT1 r hr)])
    have hg_mono' : MonotoneOn g (Ici R₀) := hg_mono.mono fun r hr ↦ hR₀_pos.trans_le hr
    obtain ⟨E, hE, hbound⟩ := monotone_shift_sub_isSmallError hR₀_pos hC
      ((characteristic_monotoneOn hf_tr.meromorphic).mono fun r hr ↦ hR₀_pos.trans_le hr)
      hT1 hT_sub hg_mono'
      (fun r hr ↦ hr₂ r ((le_max_right r₁ r₂).trans ((le_max_left _ 1).trans hr))) hs₁ hs_lt
    refine ⟨E, hE, fun ε hε ↦ ?_⟩
    filter_upwards [eventually_ge_atTop R₀, hbound ε hε] with r hr hle hrE
    rw [abs_of_nonneg (sub_nonneg.mpr (hg_mono' (mem_Ici.mpr (by linarith))
      (mem_Ici.mpr (by linarith)) (by linarith)))]
    exact hle hrE

/-- For a transcendental subnormal meromorphic function `f` and `s ≥ 0`,
`characteristic f ⊤ (r + s) - characteristic f ⊤ r` is a small error term `S(r, f)`. -/
theorem characteristic_shift_sub_isSmallError {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hf_sub : IsSubnormal f) {s : ℝ} (hs : 0 ≤ s) :
    IsSmallError f (fun r ↦ characteristic f ⊤ (r + s) - characteristic f ⊤ r) := by
  simpa using shift_sub_isSmallError_of_monotone_le hf_tr hf_sub zero_lt_one le_rfl hs
    (characteristic_monotoneOn hf_tr.meromorphic)
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ⟨characteristic_nonneg hr, by linarith⟩)

/-- For a transcendental subnormal meromorphic function `f` and `0 ≤ s₁ ≤ s₂`,
`logCounting f ⊤ (r + s₂) - logCounting f ⊤ (r + s₁)` is a small error term `S(r, f)`. -/
theorem logCounting_top_shift_sub_isSmallError {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hf_sub : IsSubnormal f) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    IsSmallError f (fun r ↦ logCounting f ⊤ (r + s₂) - logCounting f ⊤ (r + s₁)) :=
  shift_sub_isSmallError_of_monotone_le hf_tr hf_sub zero_lt_one hs₁ hs₁₂
    logCounting_monotoneOn ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦
      ⟨logCounting_nonneg hr, by
        have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
        change logCounting f ⊤ r ≤ 1 * (proximity f ⊤ r + logCounting f ⊤ r); linarith⟩)

/-- For a transcendental subnormal meromorphic function `f` and `0 ≤ s₁ ≤ s₂`,
`logCounting f 0 (r + s₂) - logCounting f 0 (r + s₁)` is a small error term `S(r, f)`. -/
theorem logCounting_zero_shift_sub_isSmallError {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hf_sub : IsSubnormal f) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    IsSmallError f (fun r ↦ logCounting f 0 (r + s₂) - logCounting f 0 (r + s₁)) := by
  set K := max |log ‖f 0‖| |log ‖meromorphicTrailingCoeffAt f 0‖|
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  refine shift_sub_isSmallError_of_monotone_le hf_tr hf_sub (by linarith : 0 < 1 + K) hs₁ hs₁₂
    logCounting_monotoneOn ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hf_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop 1] with r hr1 hT1
  refine ⟨logCounting_nonneg hr1, ?_⟩
  have hinv : characteristic f⁻¹ ⊤ r ≤ characteristic f ⊤ r + K := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf_tr.meromorphic (R := r))).1]
  have hN0 : logCounting f 0 r ≤ characteristic f⁻¹ ⊤ r := by
    have hm : 0 ≤ proximity f⁻¹ ⊤ r := proximity_nonneg (f := f⁻¹) (a := ⊤) r
    rw [← logCounting_inv]
    change logCounting f⁻¹ ⊤ r ≤ proximity f⁻¹ ⊤ r + logCounting f⁻¹ ⊤ r; linarith
  nlinarith

end SubnormalBlocks

end ValueDistribution
