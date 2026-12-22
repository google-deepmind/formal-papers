module

public import PaperLib.Analysis.Complex.HadamardQuotient
public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic
public import TauCeti.Analysis.Complex.FiniteOrder

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.RationalFunction
import PaperLib.Analysis.Nevanlinna.SubnormalShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Exponent of Convergence of Zeros, CM Value Sharing, and Small Functions

This module develops three foundational components of Nevanlinna value distribution theory for
meromorphic and entire functions on `ℂ`:

1. **Exponent of convergence of zeros**:
   The upper-bound predicate `ValueDistribution.HasZeroExponentLE` (`N(r, 1/f) = O(r ^ σ')` for
   all `σ' > σ`), the extended non-negative real exponent of convergence of zeros
   `ValueDistribution.zeroExponent`, monotonicity `zeroExponent f ≤ nevanlinnaOrder f`, vanishing
   for zero-free entire functions (`zeroExponent (fun z ↦ exp (P.eval z)) = 0`), translation
   invariance `zeroExponent (f (· + c)) = zeroExponent f`, and the order-reduction criterion
   `ValueDistribution.nevanlinnaOrder_le_max_of_characteristic_sub_logCounting_le` yielding
   `zeroExponent f = nevanlinnaOrder f` whenever `T(r, f) ≤ N(r, 1/f) + O(r ^ (β + ε))` with
   `β < ρ(f)`.
2. **CM value sharing**:
   Counting-multiplicity zero sharing `ValueDistribution.ShareZeroCM` and general function sharing
   `ValueDistribution.ShareCM` (`ShareZeroCM (f - a) (g - a)`), equivalence-relation structure,
   non-vanishing transfer, equality of `analyticOrderNatAt` for entire functions, and finite-order /
   prescribed-order Hadamard quotient factorizations
   `ValueDistribution.ShareZeroCM.exists_polynomial_cexp_mul` and
   `ValueDistribution.ShareZeroCM.exists_polynomial_cexp_mul_of_orderLE`.
3. **Small functions**:
   The small-function predicate `ValueDistribution.IsSmallFunction` (`Meromorphic a` and
   `T(r, a) = S(r, f)`), ring closure (`const`, `neg`, `add`, `sub`, `mul`), subnormality transfer
   (`ValueDistribution.IsSmallFunction.isSubnormal`), shift and forward-difference invariance for
   entire small functions (`ValueDistribution.IsSmallFunction.shift_of_differentiable`,
   `ValueDistribution.IsSmallFunction.fwdDiff_of_differentiable`,
   `ValueDistribution.IsSmallFunction.fwdDiff_iter_of_differentiable`), order dominance
   (`ValueDistribution.IsSmallFunction.nevanlinnaOrder_le`), and polynomial triviality
   (`ValueDistribution.IsSmallFunction.exists_const_of_polynomial`).

## Main declarations

* `ValueDistribution.HasZeroExponentLE`, `ValueDistribution.zeroExponent`: exponent-of-convergence
  upper-bound predicate and extended non-negative real zero exponent `λ(f) : ℝ≥0∞`.
* `ValueDistribution.zeroExponent_le_nevanlinnaOrder`,
  `ValueDistribution.zeroExponent_eq_zero_of_ne_zero`,
  `ValueDistribution.zeroExponent_cexp_polynomial_eval`, `ValueDistribution.zeroExponent_shift`,
  `ValueDistribution.nevanlinnaOrder_le_max_of_characteristic_sub_logCounting_le`,
  `ValueDistribution.zeroExponent_eq_nevanlinnaOrder_of_lt`: core properties and order-equality
  criterion for `zeroExponent`.
* `ValueDistribution.ShareZeroCM`, `ValueDistribution.ShareCM`,
  `ValueDistribution.ShareZeroCM.analyticOrderNatAt_eq`, `ValueDistribution.ShareZeroCM.ne_zero`,
  `ValueDistribution.ShareZeroCM.exists_polynomial_cexp_mul`,
  `ValueDistribution.ShareZeroCM.exists_polynomial_cexp_mul_of_orderLE`: CM zero and target
  sharing predicates and Hadamard quotient factorizations.
* `ValueDistribution.IsSmallFunction`, `ValueDistribution.IsSmallFunction.const`,
  `ValueDistribution.IsSmallFunction.neg`, `ValueDistribution.IsSmallFunction.add`,
  `ValueDistribution.IsSmallFunction.sub`, `ValueDistribution.IsSmallFunction.mul`,
  `ValueDistribution.IsSmallFunction.isSubnormal`,
  `ValueDistribution.IsSmallFunction.shift_of_differentiable`,
  `ValueDistribution.IsSmallFunction.fwdDiff_of_differentiable`,
  `ValueDistribution.IsSmallFunction.fwdDiff_iter_of_differentiable`,
  `ValueDistribution.IsSmallFunction.nevanlinnaOrder_le`,
  `ValueDistribution.IsSmallFunction.exists_const_of_polynomial`: small-function API and
  invariance theorems.

## References

* Abdallah El Farissi, Zinelâabidine Latreuch, Benharrat Belaïdi, Asim Asiri, *On The Problem Of
  Entire Functions That Share a Small Function With Their Difference Operators*,
  arXiv:1507.08337 (2015) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology
open scoped ENNReal NNReal fwdDiff

namespace ValueDistribution

/-! ### Section 1: Exponent of Convergence of Zeros -/

section ZeroExponent

private lemma isBigO_of_eventually_nonneg_le {u v : ℝ → ℝ} (hu : ∀ᶠ r in atTop, 0 ≤ u r)
    (hle : u ≤ᶠ[atTop] v) {w : ℝ → ℝ} (hvw : v =O[atTop] w) :
    u =O[atTop] w :=
  (IsBigO.of_norm_eventuallyLE <| (hu.and hle).mono fun _ ⟨h0, huv⟩ ↦
    (Real.norm_of_nonneg h0).trans_le huv).trans hvw

private lemma isBigO_const_rpow_atTop (C : ℝ) {σ' : ℝ} (hσ' : 0 < σ') :
    (fun _ : ℝ ↦ C) =O[atTop] fun r : ℝ ↦ r ^ σ' :=
  (isLittleO_const_left.mpr <| .inr <|
    tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hσ')).isBigO

/-- A function `f : ℂ → ℂ` has exponent of convergence of zeros at most `σ : ℝ` if for every
`σ' > σ`, its zero logarithmic counting function satisfies
`logCounting f 0 =O[Filter.atTop] fun r : ℝ ↦ r ^ σ'`. -/
@[expose] def HasZeroExponentLE (f : ℂ → ℂ) (σ : ℝ) : Prop :=
  ∀ σ' > σ, logCounting f 0 =O[atTop] fun r : ℝ ↦ r ^ σ'

/-- Explicit characterization of `ValueDistribution.HasZeroExponentLE`. -/
theorem hasZeroExponentLE_def (f : ℂ → ℂ) (σ : ℝ) :
    HasZeroExponentLE f σ ↔ ∀ σ' > σ, logCounting f 0 =O[atTop] fun r : ℝ ↦ r ^ σ' :=
  Iff.rfl

/-- Characterization of `ValueDistribution.HasZeroExponentLE`. -/
theorem hasZeroExponentLE_iff {f : ℂ → ℂ} {σ : ℝ} :
    HasZeroExponentLE f σ ↔ ∀ σ', σ < σ' → logCounting f 0 =O[atTop] fun r : ℝ ↦ r ^ σ' :=
  Iff.rfl

/-- `ValueDistribution.HasZeroExponentLE` is upward closed in the exponent `σ`. -/
theorem HasZeroExponentLE.mono {f : ℂ → ℂ} {σ₁ σ₂ : ℝ} (h : HasZeroExponentLE f σ₁)
    (h₁₂ : σ₁ ≤ σ₂) : HasZeroExponentLE f σ₂ :=
  fun σ' hσ' ↦ h σ' (h₁₂.trans_lt hσ')

/-- The extended non-negative real exponent of convergence of zeros `λ(f) ∈ [0, ∞]` of
`f : ℂ → ℂ`, defined as the infimum of all non-negative exponents `σ : ℝ≥0` satisfying
`HasZeroExponentLE f (σ : ℝ)`. -/
@[expose] noncomputable def zeroExponent (f : ℂ → ℂ) : ℝ≥0∞ :=
  sInf {ρ : ℝ≥0∞ | ∃ σ : ℝ≥0, (σ : ℝ≥0∞) = ρ ∧ HasZeroExponentLE f (σ : ℝ)}

/-- Explicit `sInf` formula for `ValueDistribution.zeroExponent`. -/
theorem zeroExponent_def (f : ℂ → ℂ) :
    zeroExponent f =
      sInf {ρ : ℝ≥0∞ | ∃ σ : ℝ≥0, (σ : ℝ≥0∞) = ρ ∧ HasZeroExponentLE f (σ : ℝ)} :=
  rfl

/-- `zeroExponent f < ⊤` holds if and only if `HasZeroExponentLE f σ` holds for some
non-negative real exponent `σ ≥ 0`. -/
theorem zeroExponent_lt_top_iff {f : ℂ → ℂ} :
    zeroExponent f < ⊤ ↔ ∃ σ : ℝ, 0 ≤ σ ∧ HasZeroExponentLE f σ := by
  rw [zeroExponent_def, sInf_lt_iff]
  refine ⟨fun ⟨_, ⟨σ, rfl, hσ⟩, _⟩ ↦ ⟨σ, σ.coe_nonneg, hσ⟩, fun ⟨σ, hσ0, hσ⟩ ↦ ?_⟩
  let σ₀ : ℝ≥0 := ⟨σ, hσ0⟩
  exact ⟨(σ₀ : ℝ≥0∞), ⟨σ₀, rfl, hσ⟩, ENNReal.coe_lt_top⟩

/-- `zeroExponent f < ⊤` holds if and only if `HasZeroExponentLE f σ` holds for some `σ : ℝ`. -/
theorem zeroExponent_lt_top_iff_exists {f : ℂ → ℂ} :
    zeroExponent f < ⊤ ↔ ∃ σ : ℝ, HasZeroExponentLE f σ :=
  zeroExponent_lt_top_iff.trans
    ⟨fun ⟨σ, _, h⟩ ↦ ⟨σ, h⟩, fun ⟨σ, h⟩ ↦ ⟨max σ 0, le_max_right _ _, h.mono (le_max_left _ _)⟩⟩

/-- For every `σ : ℝ≥0`, `zeroExponent f ≤ (σ : ℝ≥0∞)` if and only if
`HasZeroExponentLE f (σ : ℝ)`. -/
theorem zeroExponent_le_coe_iff {f : ℂ → ℂ} {σ : ℝ≥0} :
    zeroExponent f ≤ (σ : ℝ≥0∞) ↔ HasZeroExponentLE f (σ : ℝ) := by
  rw [zeroExponent_def]
  refine ⟨fun hle σ' hσ' ↦ ?_, fun hσ ↦ sInf_le ⟨σ, rfl, hσ⟩⟩
  let σ'₀ : ℝ≥0 := ⟨σ', (σ.coe_nonneg.trans_lt hσ').le⟩
  have hlt : (σ : ℝ≥0∞) < (σ'₀ : ℝ≥0∞) := by exact_mod_cast hσ'
  obtain ⟨_, ⟨τ, rfl, hτ⟩, hτρ⟩ := sInf_lt_iff.mp (hle.trans_lt hlt)
  exact hτ σ' (by exact_mod_cast hτρ)

/-- For every non-negative real `0 ≤ σ`, `zeroExponent f ≤ ENNReal.ofReal σ` if and only if
`HasZeroExponentLE f σ`. -/
theorem zeroExponent_le_ofReal_iff {f : ℂ → ℂ} {σ : ℝ} (hσ : 0 ≤ σ) :
    zeroExponent f ≤ ENNReal.ofReal σ ↔ HasZeroExponentLE f σ := by
  rw [ENNReal.ofReal_eq_coe_nnreal hσ, zeroExponent_le_coe_iff]
  rfl

/-- For a meromorphic function `f : ℂ → ℂ` and `0 ≤ σ`, `HasOrderLE f σ` implies
`HasZeroExponentLE f σ`. -/
theorem HasOrderLE.hasZeroExponentLE {f : ℂ → ℂ} (hf : Meromorphic f) {σ : ℝ} (hσ : 0 ≤ σ)
    (h : HasOrderLE f σ) : HasZeroExponentLE f σ := by
  intro σ' hσ'
  have hσ'_pos : 0 < σ' := hσ.trans_lt hσ'
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hle : logCounting f 0 ≤ᶠ[atTop] fun r : ℝ ↦ characteristic f ⊤ r + K := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    have hfmt : characteristic f⁻¹ ⊤ r ≤ characteristic f ⊤ r + K := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).1]
    have hinv : logCounting f 0 r ≤ characteristic f⁻¹ ⊤ r := by
      have hprox : 0 ≤ proximity f⁻¹ ⊤ r := proximity_nonneg r
      change logCounting f 0 r ≤ proximity f⁻¹ ⊤ r + logCounting f⁻¹ ⊤ r
      rw [logCounting_inv]
      linarith
    exact hinv.trans hfmt
  exact isBigO_of_eventually_nonneg_le logCounting_eventually_nonneg hle
    ((h σ' hσ').add (isBigO_const_rpow_atTop K hσ'_pos))

/-- For every meromorphic function `f : ℂ → ℂ`, the exponent of convergence of zeros is at most
the Nevanlinna order: `zeroExponent f ≤ nevanlinnaOrder f`. -/
theorem zeroExponent_le_nevanlinnaOrder {f : ℂ → ℂ} (hf : Meromorphic f) :
    zeroExponent f ≤ nevanlinnaOrder f := by
  rcases eq_or_ne (nevanlinnaOrder f) ⊤ with htop | hne
  · simp [htop]
  · lift nevanlinnaOrder f to ℝ≥0 using hne with σ hσ
    exact zeroExponent_le_coe_iff.mpr
      ((nevanlinnaOrder_le_coe_iff.mp hσ.ge).hasZeroExponentLE hf σ.coe_nonneg)

/-- Every zero-free entire function `f : ℂ → ℂ` has zero exponent equal to `0`. -/
theorem zeroExponent_eq_zero_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∀ z : ℂ, f z ≠ 0) : zeroExponent f = 0 := by
  have hlog0 : logCounting f 0 = 0 := by
    have hdiv : (divisor f univ)⁺ = 0 := posPart_eq_zero.mpr fun z ↦ by
      rw [divisor_apply (fun w _ ↦ (hf.analyticAt w).meromorphicAt) (mem_univ z),
        (hf.analyticAt z).meromorphicOrderAt_eq,
        (hf.analyticAt z).analyticOrderAt_eq_zero.mpr (hne z)]
      simp
    rw [logCounting_zero, hdiv, map_zero]
  rw [← nonpos_iff_eq_zero]
  refine (zeroExponent_le_coe_iff (σ := 0)).mpr fun σ' _ ↦ ?_
  rw [hlog0]
  exact isBigO_zero _ atTop

/-- For every complex polynomial `P : Polynomial ℂ`, the exponential `z ↦ Complex.exp (P.eval z)`
has exponent of convergence of zeros equal to `0`. -/
@[simp]
theorem zeroExponent_cexp_polynomial_eval (P : Polynomial ℂ) :
    zeroExponent (fun z : ℂ ↦ Complex.exp (P.eval z)) = 0 :=
  zeroExponent_eq_zero_of_ne_zero (by fun_prop) fun z ↦ Complex.exp_ne_zero (P.eval z)

private lemma eventuallyEq_codiscrete_shift_complex {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g)
    (c : ℂ) :
    (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] fun z ↦ g (z + c) := by
  rw [EventuallyEq, eventually_iff, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  exact fun x ↦ Filter.Tendsto.eventually (Filter.map_add_right_nhdsNE (c := c) (a := x)).le
    (h (x + c))

private lemma toClosedBall_posPart_nonneg (D : Function.locallyFinsupp ℂ ℤ) (ρ : ℝ) (w : ℂ) :
    (0 : ℝ) ≤ ((D⁺.toClosedBall ρ w : ℤ) : ℝ) := by
  by_cases hw : w ∈ closedBall (0 : ℂ) |ρ|
  · rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hw,
      Function.locallyFinsuppWithin.posPart_apply]
    exact Int.cast_nonneg (le_max_right _ _)
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw]
    simp

/-- **Shift invariance of exponent-of-convergence bounds**: for every meromorphic function
`f : ℂ → ℂ`, every shift `c : ℂ`, and every real exponent `σ : ℝ`, `z ↦ f (z + c)` satisfies
`HasZeroExponentLE · σ` if and only if `f` does. -/
theorem hasZeroExponentLE_shift_iff {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) (σ : ℝ) :
    HasZeroExponentLE (fun z ↦ f (z + c)) σ ↔ HasZeroExponentLE f σ := by
  have hdir : ∀ {g : ℂ → ℂ}, Meromorphic g → ∀ a : ℂ,
      HasZeroExponentLE g σ → HasZeroExponentLE (fun z ↦ g (z + a)) σ := by
    intro g hg a hord σ' hσ'
    rcases lt_or_ge 0 σ' with hσ'_pos | hσ'_nonpos
    · set r₀ := shiftRadiusThreshold 2 a
      set K := logCounting (fun z ↦ g (z + a)) 0 r₀
      have hle : logCounting (fun z ↦ g (z + a)) 0 ≤ᶠ[atTop]
          fun r : ℝ ↦ logCounting g 0 (2 * r) + K :=
        (eventually_ge_atTop r₀).mono fun r hr ↦
          logCounting_shift_le g 0 a (by norm_num : (1 : ℝ) < 2) hr
      have htend : Tendsto (fun r : ℝ ↦ 2 * r) atTop atTop :=
        Filter.tendsto_id.const_mul_atTop zero_lt_two
      have hscale : (fun r : ℝ ↦ logCounting g 0 (2 * r)) =O[atTop] fun r : ℝ ↦ r ^ σ' := by
        refine ((hord σ' hσ').comp_tendsto htend).trans (IsBigO.of_bound (2 ^ σ') ?_)
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        have hr0 : 0 ≤ r ^ σ' := rpow_nonneg hr σ'
        rw [Function.comp_apply, mul_rpow zero_le_two hr,
          Real.norm_of_nonneg (mul_nonneg (rpow_nonneg zero_le_two σ') hr0),
          Real.norm_of_nonneg hr0]
      exact isBigO_of_eventually_nonneg_le logCounting_eventually_nonneg hle
        (hscale.add (isBigO_const_rpow_atTop K hσ'_pos))
    · by_cases hg0 : g =ᶠ[codiscrete ℂ] 0
      · have hg0_shift : (fun z ↦ g (z + a)) =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) :=
          eventuallyEq_codiscrete_shift_complex hg0 a
        have hlog0 : logCounting (fun z ↦ g (z + a)) 0 = 0 := by
          rw [logCounting_congr_codiscrete hg0_shift, logCounting_const_zero]
        rw [hlog0]
        exact isBigO_zero _ atTop
      · have hpos_zero : (divisor g univ)⁺ = 0 := by
          ext z
          simp only [Function.locallyFinsuppWithin.posPart_apply,
            Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
          by_contra hz_ne
          have hz_pos : 0 < (divisor g univ)⁺ z :=
            lt_of_le_of_ne (posPart_nonneg (divisor g univ) z) (Ne.symm hz_ne)
          set ρ : ℝ := max ‖z‖ 1
          have hρ1 : 1 ≤ ρ := le_max_right _ 1
          have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
          have hz_mem : z ∈ closedBall (0 : ℂ) |ρ| := by
            rw [mem_closedBall_zero_iff, abs_of_pos hρ_pos]
            exact le_max_left _ 1
          have hterm_ge : (1 : ℝ) ≤ (((divisor g univ)⁺.toClosedBall ρ z : ℤ) : ℝ) := by
            rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hz_mem]
            exact_mod_cast (by omega : (1 : ℤ) ≤ (divisor g univ)⁺ z)
          have hfin : ((divisor g univ)⁺.toClosedBall ρ).support.Finite :=
            Function.locallyFinsuppWithin.finiteSupport
              ((divisor g univ)⁺.toClosedBall ρ) (isCompact_closedBall 0 |ρ|)
          have hsupp : Function.support
              (fun w : ℂ ↦ (((divisor g univ)⁺.toClosedBall ρ w : ℤ) : ℝ)) ⊆ hfin.toFinset := by
            intro w hw
            rw [Function.mem_support] at hw
            exact hfin.mem_toFinset.mpr fun h0 ↦ hw (by simp [h0])
          have hsum_ge :
              (1 : ℝ) ≤ ∑ᶠ w : ℂ, (((divisor g univ)⁺.toClosedBall ρ w : ℤ) : ℝ) := by
            have hz_fin : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr fun h0 ↦ by
              have hz0 : (((divisor g univ)⁺.toClosedBall ρ z : ℤ) : ℝ) = 0 := by simp [h0]
              linarith
            rw [finsum_eq_sum_of_support_subset _ hsupp]
            exact hterm_ge.trans
              (Finset.single_le_sum (fun w _ ↦ toClosedBall_posPart_nonneg (divisor g univ) ρ w)
                hz_fin)
          obtain ⟨C, hC_nonneg, hC⟩ := (hord σ' hσ').exists_pos
          obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hC.bound
          set r : ℝ := max (max (2 * ρ) R₁) (ρ * Real.exp (C + 1))
          have hr_gt_ρ : ρ < r := by
            linarith [le_max_left (2 * ρ) R₁, le_max_left (max (2 * ρ) R₁) (ρ * Real.exp (C + 1))]
          have hr_R₁ : R₁ ≤ r := (le_max_right (2 * ρ) R₁).trans (le_max_left _ _)
          have hr1 : 1 ≤ r := hρ1.trans hr_gt_ρ.le
          have hr_pos : 0 < r := zero_lt_one.trans_le hr1
          have hlog_ge : Real.log (r / ρ) ≤ logCounting g 0 r := by
            rw [logCounting_zero]
            refine (le_mul_of_one_le_left (Real.log_nonneg ((one_le_div hρ_pos).mpr hr_gt_ρ.le))
              hsum_ge).trans (Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting
                (posPart_nonneg _) hρ1 hr_gt_ρ)
          have hlog_le : logCounting g 0 r ≤ C := by
            have hb := hR₁ r hr_R₁
            rw [Real.norm_of_nonneg (logCounting_nonneg hr1),
              Real.norm_of_nonneg (rpow_nonneg hr_pos.le σ')] at hb
            exact hb.trans (mul_le_of_le_one_right hC_nonneg.le
              (Real.rpow_le_one_of_one_le_of_nonpos hr1 hσ'_nonpos))
          have hexp_lt : C < Real.log (r / ρ) := by
            have hrexp : Real.exp (C + 1) ≤ r / ρ := (le_div_iff₀ hρ_pos).mpr
              (by linarith [le_max_right (max (2 * ρ) R₁) (ρ * Real.exp (C + 1))])
            have hl := Real.log_le_log (Real.exp_pos (C + 1)) hrexp
            rw [Real.log_exp] at hl
            linarith
          linarith
        have hshift_zero : (divisor (fun z ↦ g (z + a)) univ)⁺ = 0 := by
          rw [MeromorphicOn.divisor_shift_univ, Function.locallyFinsupp.posPart_translate,
            hpos_zero, map_zero]
        have hlog0 : logCounting (fun z ↦ g (z + a)) 0 = 0 := by
          rw [logCounting_zero, hshift_zero, map_zero]
        rw [hlog0]
        exact isBigO_zero _ atTop
  refine ⟨fun h ↦ ?_, hdir hf c⟩
  simpa using hdir (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf) (-c) h

/-- **Shift invariance of the exponent of convergence of zeros**: for every meromorphic function
`f : ℂ → ℂ` and every shift `c : ℂ`, `zeroExponent (fun z ↦ f (z + c)) = zeroExponent f`. -/
@[simp]
theorem zeroExponent_shift {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    zeroExponent (fun z ↦ f (z + c)) = zeroExponent f := by
  simp_rw [zeroExponent_def, hasZeroExponentLE_shift_iff hf c]

/-- If `0 ≤ β` and for every `ε > 0` there exists `C > 0` such that eventually
`characteristic f ⊤ r ≤ logCounting f 0 r + C * r ^ (β + ε)`, then
`nevanlinnaOrder f ≤ max (ENNReal.ofReal β) (zeroExponent f)`. -/
theorem nevanlinnaOrder_le_max_of_characteristic_sub_logCounting_le {f : ℂ → ℂ} {β : ℝ}
    (hβ : 0 ≤ β)
    (h : ∀ ε > 0, ∃ C > 0, ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ r ≤ logCounting f 0 r + C * r ^ (β + ε)) :
    nevanlinnaOrder f ≤ max (ENNReal.ofReal β) (zeroExponent f) := by
  set M : ℝ≥0∞ := max (ENNReal.ofReal β) (zeroExponent f)
  rcases eq_or_ne M ⊤ with htop | hne
  · simp [htop]
  · lift M to ℝ≥0 using hne with σ hσ
    have hβ_le : β ≤ (σ : ℝ) := by
      have h1 : ENNReal.ofReal β ≤ (σ : ℝ≥0∞) := hσ ▸ le_max_left _ _
      rw [ENNReal.ofReal_eq_coe_nnreal hβ] at h1
      exact_mod_cast h1
    have hlam_le : HasZeroExponentLE f (σ : ℝ) := by
      have h1 : zeroExponent f ≤ (σ : ℝ≥0∞) := hσ ▸ le_max_right _ _
      exact zeroExponent_le_coe_iff.mp h1
    refine nevanlinnaOrder_le_coe_iff.mpr fun σ' hσ' ↦ ?_
    set ε : ℝ := σ' - β
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C, _, hbound⟩ := h ε hε
    rw [show β + ε = σ' by ring] at hbound
    have hC_bigO : (fun r : ℝ ↦ C * r ^ σ') =O[atTop] fun r : ℝ ↦ r ^ σ' :=
      (isBigO_refl (fun r : ℝ ↦ r ^ σ') atTop).const_mul_left C
    exact isBigO_of_eventually_nonneg_le characteristic_eventually_nonneg hbound
      ((hlam_le σ' hσ').add hC_bigO)

/-- **Order-equality criterion for the zero exponent**: if `f : ℂ → ℂ` is meromorphic, `0 ≤ β`,
for every `ε > 0` there exists `C > 0` such that eventually
`characteristic f ⊤ r ≤ logCounting f 0 r + C * r ^ (β + ε)`, and
`ENNReal.ofReal β < nevanlinnaOrder f`, then `zeroExponent f = nevanlinnaOrder f`. -/
theorem zeroExponent_eq_nevanlinnaOrder_of_lt {f : ℂ → ℂ} (hf : Meromorphic f) {β : ℝ}
    (hβ : 0 ≤ β)
    (h : ∀ ε > 0, ∃ C > 0, ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ r ≤ logCounting f 0 r + C * r ^ (β + ε))
    (hlt : ENNReal.ofReal β < nevanlinnaOrder f) :
    zeroExponent f = nevanlinnaOrder f := by
  refine le_antisymm (zeroExponent_le_nevanlinnaOrder hf) ?_
  have hle := nevanlinnaOrder_le_max_of_characteristic_sub_logCounting_le hβ h
  rcases le_total (ENNReal.ofReal β) (zeroExponent f) with h1 | h2
  · rwa [max_eq_right h1] at hle
  · rw [max_eq_left h2] at hle
    exact absurd (hle.trans_lt hlt) (lt_irrefl _)

end ZeroExponent

/-! ### Section 2: CM Value Sharing -/

section ValueSharing

/-- Two functions `f, g : ℂ → ℂ` share `0` counting multiplicities (`ShareZeroCM f g`) if
`max (meromorphicOrderAt f z) 0 = max (meromorphicOrderAt g z) 0` for every `z : ℂ`. -/
@[expose] def ShareZeroCM (f g : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, max (meromorphicOrderAt f z) 0 = max (meromorphicOrderAt g z) 0

/-- Explicit characterization of `ValueDistribution.ShareZeroCM`. -/
theorem shareZeroCM_def (f g : ℂ → ℂ) :
    ShareZeroCM f g ↔ ∀ z : ℂ, max (meromorphicOrderAt f z) 0 = max (meromorphicOrderAt g z) 0 :=
  Iff.rfl

/-- Characterization of `ValueDistribution.ShareZeroCM`. -/
theorem shareZeroCM_iff {f g : ℂ → ℂ} :
    ShareZeroCM f g ↔ ∀ z : ℂ, max (meromorphicOrderAt f z) 0 = max (meromorphicOrderAt g z) 0 :=
  Iff.rfl

/-- Reflexivity of `ValueDistribution.ShareZeroCM`. -/
@[refl]
theorem ShareZeroCM.refl (f : ℂ → ℂ) : ShareZeroCM f f := fun _ ↦ rfl

/-- Symmetry of `ValueDistribution.ShareZeroCM`. -/
@[symm]
theorem ShareZeroCM.symm {f g : ℂ → ℂ} (h : ShareZeroCM f g) : ShareZeroCM g f :=
  fun z ↦ (h z).symm

/-- Transitivity of `ValueDistribution.ShareZeroCM`. -/
@[trans]
theorem ShareZeroCM.trans {f g h : ℂ → ℂ} (hfg : ShareZeroCM f g) (hgh : ShareZeroCM g h) :
    ShareZeroCM f h :=
  fun z ↦ (hfg z).trans (hgh z)

private lemma max_meromorphicOrderAt_zero_eq_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) :
    max (meromorphicOrderAt f z) 0 = (analyticOrderAt f z).map Nat.cast := by
  rw [(hf.analyticAt z).meromorphicOrderAt_eq]
  exact max_eq_left (by cases analyticOrderAt f z <;> simp)

/-- Entire functions `f, g : ℂ → ℂ` sharing `0` CM have identical natural analytic vanishing
multiplicity `analyticOrderNatAt f z = analyticOrderNatAt g z` at every point `z : ℂ`. -/
theorem ShareZeroCM.analyticOrderNatAt_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ShareZeroCM f g) (z : ℂ) :
    analyticOrderNatAt f z = analyticOrderNatAt g z := by
  have hz := h z
  rw [max_meromorphicOrderAt_zero_eq_of_differentiable hf z,
    max_meromorphicOrderAt_zero_eq_of_differentiable hg z] at hz
  have hord : analyticOrderAt f z = analyticOrderAt g z :=
    WithTop.map_injective Nat.cast_injective hz
  simp [analyticOrderNatAt, hord]

private lemma meromorphicOrderAt_eq_top_iff_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    meromorphicOrderAt f z = ⊤ ↔ f = 0 := by
  refine ⟨fun htop ↦ ?_, fun hf0 ↦ ?_⟩
  · rw [(hf.analyticAt z).meromorphicOrderAt_eq] at htop
    have han_top : analyticOrderAt f z = ⊤ := by
      cases h : analyticOrderAt f z with
      | top => rfl
      | coe n => rw [h] at htop; simp at htop
    have hev : f =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp han_top
    ext w
    exact (hf.differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) hev (mem_univ w)
  · rw [(hf.analyticAt z).meromorphicOrderAt_eq,
      analyticOrderAt_eq_top.mpr (Eventually.of_forall fun w ↦ congrFun hf0 w)]
    rfl

/-- If entire functions `f, g : ℂ → ℂ` share `0` CM and `f ≠ 0`, then `g ≠ 0`. -/
theorem ShareZeroCM.ne_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf0 : f ≠ 0) (h : ShareZeroCM f g) : g ≠ 0 := by
  intro hg0
  have h0 := h 0
  rw [(meromorphicOrderAt_eq_top_iff_eq_zero hg 0).mpr hg0, max_eq_left le_top] at h0
  rcases max_choice (meromorphicOrderAt f 0) 0 with h1 | h1
  · rw [h1] at h0
    exact hf0 ((meromorphicOrderAt_eq_top_iff_eq_zero hf 0).mp h0)
  · rw [h1] at h0
    simp at h0

/-- **Finite-order Hadamard quotient factorization for CM zero-sharing entire functions**: if
`f, g : ℂ → ℂ` are entire functions of finite Nevanlinna order with `f ≠ 0` and `ShareZeroCM f g`,
then there exists a polynomial `P : Polynomial ℂ` such that
`g z = Complex.exp (P.eval z) * f z` for all `z : ℂ`. -/
theorem ShareZeroCM.exists_polynomial_cexp_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf0 : f ≠ 0) (hoF : IsFiniteNevanlinnaOrder f)
    (hoG : IsFiniteNevanlinnaOrder g) (h : ShareZeroCM f g) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, g z = Complex.exp (P.eval z) * f z :=
  Complex.exists_polynomial_cexp_mul_of_isFiniteOrder hg hf (h.ne_zero hf hg hf0) hf0
    ((isFiniteNevanlinnaOrder_iff_isFiniteOrder hg).mp hoG)
    ((isFiniteNevanlinnaOrder_iff_isFiniteOrder hf).mp hoF)
    fun z ↦ (h.analyticOrderNatAt_eq hf hg z).symm

/-- **Prescribed-order Hadamard quotient factorization for CM zero-sharing entire functions**: if
`0 ≤ A` and `f, g : ℂ → ℂ` are entire functions with `HasOrderLE f A`, `HasOrderLE g A`,
`f ≠ 0`, and `ShareZeroCM f g`, then there exists a polynomial `P : Polynomial ℂ` of degree at
most `⌊A⌋₊` such that `g z = Complex.exp (P.eval z) * f z` for all `z : ℂ`. -/
theorem ShareZeroCM.exists_polynomial_cexp_mul_of_orderLE {f g : ℂ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hf0 : f ≠ 0)
    (hoF : HasOrderLE f A) (hoG : HasOrderLE g A) (h : ShareZeroCM f g) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ ⌊A⌋₊ ∧ ∀ z : ℂ, g z = Complex.exp (P.eval z) * f z :=
  Complex.exists_polynomial_cexp_mul_of_orderLE hA hg hf (h.ne_zero hf hg hf0) hf0
    ((hasOrderLE_iff_orderLE hg hA).mp hoG) ((hasOrderLE_iff_orderLE hf hA).mp hoF)
    fun z ↦ (h.analyticOrderNatAt_eq hf hg z).symm

/-- Two functions `f, g : ℂ → ℂ` share a target function `a : ℂ → ℂ` counting multiplicities
(`ShareCM f g a`) if `f - a` and `g - a` share `0` counting multiplicities. -/
@[expose] def ShareCM (f g a : ℂ → ℂ) : Prop :=
  ShareZeroCM (f - a) (g - a)

/-- Explicit characterization of `ValueDistribution.ShareCM` in terms of `ShareZeroCM`. -/
theorem shareCM_def (f g a : ℂ → ℂ) :
    ShareCM f g a ↔ ShareZeroCM (f - a) (g - a) :=
  Iff.rfl

/-- Characterization of `ValueDistribution.ShareCM`. -/
theorem shareCM_iff {f g a : ℂ → ℂ} :
    ShareCM f g a ↔
      ∀ z : ℂ, max (meromorphicOrderAt (f - a) z) 0 = max (meromorphicOrderAt (g - a) z) 0 :=
  Iff.rfl

/-- Reflexivity of `ValueDistribution.ShareCM` in its first two arguments. -/
theorem ShareCM.refl (f a : ℂ → ℂ) : ShareCM f f a :=
  ShareZeroCM.refl (f - a)

/-- Symmetry of `ValueDistribution.ShareCM` in its first two arguments. -/
theorem ShareCM.symm {f g a : ℂ → ℂ} (h : ShareCM f g a) : ShareCM g f a :=
  ShareZeroCM.symm h

/-- Transitivity of `ValueDistribution.ShareCM` in its first two arguments. -/
theorem ShareCM.trans {f g h a : ℂ → ℂ} (hfg : ShareCM f g a) (hgh : ShareCM g h a) :
    ShareCM f h a :=
  ShareZeroCM.trans hfg hgh

end ValueSharing

/-! ### Section 3: Small Functions -/

section SmallFunctions

/-- A function `a : ℂ → ℂ` is a small function with respect to `f : ℂ → ℂ` (`IsSmallFunction f a`)
if `a` is meromorphic on `ℂ` and `characteristic a ⊤` is a small error term `IsSmallError f`. -/
@[expose] def IsSmallFunction (f a : ℂ → ℂ) : Prop :=
  Meromorphic a ∧ IsSmallError f (characteristic a ⊤)

/-- Explicit characterization of `ValueDistribution.IsSmallFunction`. -/
theorem isSmallFunction_def (f a : ℂ → ℂ) :
    IsSmallFunction f a ↔ Meromorphic a ∧ IsSmallError f (characteristic a ⊤) :=
  Iff.rfl

/-- Characterization of `ValueDistribution.IsSmallFunction`. -/
theorem isSmallFunction_iff {f a : ℂ → ℂ} :
    IsSmallFunction f a ↔ Meromorphic a ∧ IsSmallError f (characteristic a ⊤) :=
  Iff.rfl

/-- A small function of `f` is meromorphic on `ℂ`. -/
theorem IsSmallFunction.meromorphic {f a : ℂ → ℂ} (ha : IsSmallFunction f a) : Meromorphic a :=
  ha.1

/-- The Nevanlinna characteristic of a small function of `f` is `IsSmallError f`. -/
theorem IsSmallFunction.isSmallError {f a : ℂ → ℂ} (ha : IsSmallFunction f a) :
    IsSmallError f (characteristic a ⊤) :=
  ha.2

/-- Every complex constant function is a small function with respect to any transcendental
meromorphic function `f : ℂ → ℂ`. -/
theorem IsSmallFunction.const {f : ℂ → ℂ} (hf : IsTranscendental f) (c : ℂ) :
    IsSmallFunction f (fun _ ↦ c) := by
  refine ⟨Meromorphic.const c, ?_⟩
  rw [characteristic_const]
  exact IsSmallError.of_const hf (posLog ‖c‖)

/-- Small functions are closed under negation. -/
theorem IsSmallFunction.neg {f a : ℂ → ℂ} (ha : IsSmallFunction f a) :
    IsSmallFunction f (-a) :=
  ⟨ha.meromorphic.neg, by simpa [characteristic_neg] using ha.isSmallError⟩

/-- For a transcendental meromorphic function `f : ℂ → ℂ`, small functions are closed under
addition. -/
theorem IsSmallFunction.add {f a b : ℂ → ℂ} (hf : IsTranscendental f)
    (ha : IsSmallFunction f a) (hb : IsSmallFunction f b) :
    IsSmallFunction f (a + b) := by
  refine ⟨ha.meromorphic.fun_add hb.meromorphic, IsSmallError.of_abs_le ?_
    ((ha.isSmallError.add hb.isSmallError).add (IsSmallError.of_const hf (Real.log 2)))⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have h1 : 0 ≤ characteristic (a + b) ⊤ r := characteristic_nonneg hr1
  have h2 : characteristic (a + b) ⊤ r ≤
      characteristic a ⊤ r + characteristic b ⊤ r + Real.log 2 :=
    characteristic_add_top_le ha.meromorphic hb.meromorphic hr1
  exact (abs_of_nonneg h1).symm ▸ (h2.trans (le_abs_self _))

/-- For a transcendental meromorphic function `f : ℂ → ℂ`, small functions are closed under
subtraction. -/
theorem IsSmallFunction.sub {f a b : ℂ → ℂ} (hf : IsTranscendental f)
    (ha : IsSmallFunction f a) (hb : IsSmallFunction f b) :
    IsSmallFunction f (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hf hb.neg

/-- Small functions are closed under multiplication. -/
theorem IsSmallFunction.mul {f a b : ℂ → ℂ} (ha : IsSmallFunction f a)
    (hb : IsSmallFunction f b) : IsSmallFunction f (a * b) := by
  refine ⟨ha.meromorphic.fun_mul hb.meromorphic,
    IsSmallError.of_abs_le ?_ (ha.isSmallError.add hb.isSmallError)⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have h1 : 0 ≤ characteristic (a * b) ⊤ r := characteristic_nonneg hr1
  have h2 : characteristic (a * b) ⊤ r ≤ characteristic a ⊤ r + characteristic b ⊤ r :=
    characteristic_mul_top_le_add ha.meromorphic hb.meromorphic hr1
  exact (abs_of_nonneg h1).symm ▸ (h2.trans (le_abs_self _))

private lemma eventually_exists_notMem_Icc_half {E : Set ℝ} (hE : HasZeroUpperDensity E) :
    ∀ᶠ r : ℝ in atTop, ∃ t ∈ Icc (r / 2) r, t ∉ E := by
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp ((hasZeroUpperDensity_def E).mp hE))
    (1 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop (max R₁ 1)] with r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_right R₁ 1).trans hr)
  by_contra! hall
  have hmeas : ENNReal.ofReal (r / 2) ≤ MeasureTheory.volume (E ∩ Icc 0 r) := by
    have h1 : MeasureTheory.volume (Icc (r / 2) r) ≤ MeasureTheory.volume (E ∩ Icc 0 r) :=
      MeasureTheory.measure_mono fun t ht ↦ ⟨hall t ht, by linarith [ht.1], ht.2⟩
    rwa [Real.volume_Icc, show r - r / 2 = r / 2 by ring] at h1
  have hfin : MeasureTheory.volume (E ∩ Icc 0 r) ≠ ⊤ :=
    ((MeasureTheory.measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hto := ENNReal.toReal_mono hfin hmeas
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  have hd := hR₁ r ((le_max_left R₁ 1).trans hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hr_pos.le)] at hd
  have hlt := (div_lt_iff₀ hr_pos).mp hd
  linarith

/-- Every small function `a` of a subnormal function `f : ℂ → ℂ` is itself subnormal. -/
theorem IsSmallFunction.isSubnormal {f a : ℂ → ℂ} (hf_sub : IsSubnormal f)
    (ha : IsSmallFunction f a) : IsSubnormal a := by
  obtain ⟨E, hE, hbd⟩ := (isSmallError_def f _).mp ha.isSmallError
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hbd 1 zero_lt_one)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (eventually_exists_notMem_Icc_half hE)
  rw [isSubnormal_def, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp ((isSubnormal_def f).mp hf_sub))
    (ε / 2) (half_pos hε)
  refine ⟨max (max (max R₀ R₁) (R₂ / 2)) 1, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_right _ 1).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hR₀_le : R₀ ≤ r :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hr))
  have hR₁_le : R₁ ≤ r :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hr))
  have h2r_R₂ : R₂ ≤ 2 * r := by
    have : R₂ / 2 ≤ r := (le_max_right _ _).trans ((le_max_left _ 1).trans hr)
    linarith
  obtain ⟨t, htIcc, htE⟩ := hR₂ (2 * r) h2r_R₂
  have hrt : r ≤ t := by linarith [htIcc.1]
  have ht2r : t ≤ 2 * r := htIcc.2
  have ht_pos : 0 < t := hr_pos.trans_le hrt
  have ha_le_t : characteristic a ⊤ r ≤ characteristic a ⊤ t :=
    characteristic_monotoneOn ha.meromorphic (mem_Ioi.mpr hr_pos) (mem_Ioi.mpr ht_pos) hrt
  have ht_le_f : characteristic a ⊤ t ≤ characteristic f ⊤ t := by
    have h1 := hR₁ t (hR₁_le.trans hrt) htE
    rw [one_mul] at h1
    exact (le_abs_self _).trans h1
  have hpl_le : posLog (characteristic a ⊤ r) ≤ posLog (characteristic f ⊤ t) :=
    posLog_le_posLog (by linarith [characteristic_nonneg (f := a) (a := ⊤) hr1])
      (ha_le_t.trans ht_le_f)
  have hf_t_lt : posLog (characteristic f ⊤ t) / t < ε / 2 := by
    have hd := hR₀ t (hR₀_le.trans hrt)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg posLog_nonneg ht_pos.le)] at hd
  have hratio_le : t / r ≤ 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
  have hdiv_nonneg : 0 ≤ posLog (characteristic a ⊤ r) / r :=
    div_nonneg posLog_nonneg hr_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg]
  calc posLog (characteristic a ⊤ r) / r
      ≤ posLog (characteristic f ⊤ t) / r := div_le_div_of_nonneg_right hpl_le hr_pos.le
    _ = (t / r) * (posLog (characteristic f ⊤ t) / t) := by field_simp [hr_pos.ne', ht_pos.ne']
    _ ≤ 2 * (posLog (characteristic f ⊤ t) / t) :=
        mul_le_mul_of_nonneg_right hratio_le (div_nonneg posLog_nonneg ht_pos.le)
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hf_t_lt zero_lt_two
    _ = ε := by ring

private lemma isSmallError_trans {f g : ℂ → ℂ} {S : ℝ → ℝ}
    (hg : IsSmallError f (characteristic g ⊤)) (hS : IsSmallError g S) :
    IsSmallError f S := by
  obtain ⟨E₁, hE₁, hbd₁⟩ := (isSmallError_def f _).mp hg
  obtain ⟨E₂, hE₂, hbd₂⟩ := (isSmallError_def g _).mp hS
  refine (isSmallError_def f S).mpr ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
  filter_upwards [hbd₁ ε hε, hbd₂ 1 zero_lt_one] with r hr₁ hr₂ hrE
  have h1 := hr₁ fun h ↦ hrE (Or.inl h)
  have h2 := hr₂ fun h ↦ hrE (Or.inr h)
  rw [one_mul] at h2
  exact h2.trans ((le_abs_self _).trans h1)

/-- For a transcendental subnormal meromorphic function `f : ℂ → ℂ` and an entire small function
`a : ℂ → ℂ`, every shift `z ↦ a (z + c)` is also a small function of `f`. -/
theorem IsSmallFunction.shift_of_differentiable {f a : ℂ → ℂ} (hf : IsTranscendental f)
    (hf_sub : IsSubnormal f) (ha_diff : Differentiable ℂ a) (ha : IsSmallFunction f a)
    (c : ℂ) : IsSmallFunction f (fun z ↦ a (z + c)) := by
  have hshift_diff : Differentiable ℂ (fun z ↦ a (z + c)) :=
    ha_diff.comp (differentiable_id.add_const c)
  have hshift_mero : Meromorphic (fun z ↦ a (z + c)) :=
    fun z ↦ (hshift_diff.analyticAt z).meromorphicAt
  refine ⟨hshift_mero, ?_⟩
  rcases exists_eq_polynomial_eval_or_isTranscendental ha_diff with ⟨p, rfl⟩ | ha_tr
  · set q : Polynomial ℂ := p.comp (X + C c)
    have hq_eq : (fun z : ℂ ↦ p.eval (z + c)) = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) q) := by
      ext z
      rw [evalRatFunc_algebraMap]
      simp [q]
    rw [hq_eq]
    exact IsSmallError.of_isBigO_log hf (isBigO_characteristic_evalRatFunc_log _)
  · have ha_sub : IsSubnormal a := ha.isSubnormal hf_sub
    have hdiff_err : IsSmallError f
        (fun r ↦ characteristic (fun z ↦ a (z + c)) ⊤ r - characteristic a ⊤ r) :=
      isSmallError_trans ha.isSmallError
        (characteristic_shift_sub_isSmallError_complex ha_tr ha_sub c)
    exact (hdiff_err.add ha.isSmallError).congr_eventually (Eventually.of_forall fun r ↦
      sub_add_cancel (characteristic (fun z ↦ a (z + c)) ⊤ r) (characteristic a ⊤ r))

/-- For a transcendental subnormal meromorphic function `f : ℂ → ℂ` and an entire small function
`a : ℂ → ℂ`, the forward difference `Δ_[c] a` is also a small function of `f`. -/
theorem IsSmallFunction.fwdDiff_of_differentiable {f a : ℂ → ℂ} (hf : IsTranscendental f)
    (hf_sub : IsSubnormal f) (ha_diff : Differentiable ℂ a) (ha : IsSmallFunction f a)
    (c : ℂ) : IsSmallFunction f (Δ_[c] a) :=
  (ha.shift_of_differentiable hf hf_sub ha_diff c).sub hf ha

/-- For a transcendental subnormal meromorphic function `f : ℂ → ℂ` and an entire small function
`a : ℂ → ℂ`, every iterated forward difference `(Δ_[c])^[n] a` is also a small function of `f`. -/
theorem IsSmallFunction.fwdDiff_iter_of_differentiable {f a : ℂ → ℂ} (hf : IsTranscendental f)
    (hf_sub : IsSubnormal f) (ha_diff : Differentiable ℂ a) (ha : IsSmallFunction f a)
    (c : ℂ) (n : ℕ) : IsSmallFunction f ((Δ_[c])^[n] a) := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hdiff : Differentiable ℂ (Δ_[c] a) :=
      (ha_diff.comp (differentiable_id.add_const c)).sub ha_diff
    exact ih hdiff (ha.fwdDiff_of_differentiable hf hf_sub ha_diff c)

/-- Every small function `a` of a transcendental meromorphic function `f : ℂ → ℂ` satisfies
`nevanlinnaOrder a ≤ nevanlinnaOrder f`. -/
theorem IsSmallFunction.nevanlinnaOrder_le {f a : ℂ → ℂ} (hf : IsTranscendental f)
    (ha : IsSmallFunction f a) : nevanlinnaOrder a ≤ nevanlinnaOrder f := by
  rcases eq_or_ne (nevanlinnaOrder f) ⊤ with htop | hne
  · simp [htop]
  · lift nevanlinnaOrder f to ℝ≥0 using hne with σ hσ
    have hord_f : HasOrderLE f (σ : ℝ) := nevanlinnaOrder_le_coe_iff.mp hσ.ge
    refine nevanlinnaOrder_le_coe_iff.mpr fun σ' hσ' ↦ ?_
    obtain ⟨E, hE, hbd⟩ := (isSmallError_def f _).mp ha.isSmallError
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hbd 1 zero_lt_one)
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (eventually_exists_notMem_Icc_half hE)
    have hle : characteristic a ⊤ ≤ᶠ[atTop] fun r : ℝ ↦ characteristic f ⊤ (2 * r) := by
      filter_upwards [eventually_ge_atTop (max (max R₁ (R₂ / 2)) 1)] with r hr
      have hr1 : 1 ≤ r := (le_max_right _ 1).trans hr
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      have hR₁_le : R₁ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
      have h2r_R₂ : R₂ ≤ 2 * r := by
        have : R₂ / 2 ≤ r := (le_max_right _ _).trans ((le_max_left _ 1).trans hr)
        linarith
      obtain ⟨t, htIcc, htE⟩ := hR₂ (2 * r) h2r_R₂
      have hrt : r ≤ t := by linarith [htIcc.1]
      have ht2r : t ≤ 2 * r := htIcc.2
      have ht_pos : 0 < t := hr_pos.trans_le hrt
      have h2r_pos : 0 < 2 * r := by linarith
      have ha_le : characteristic a ⊤ r ≤ characteristic a ⊤ t :=
        characteristic_monotoneOn ha.meromorphic (mem_Ioi.mpr hr_pos) (mem_Ioi.mpr ht_pos) hrt
      have ht_le : characteristic a ⊤ t ≤ characteristic f ⊤ t := by
        have h1 := hR₁ t (hR₁_le.trans hrt) htE
        rw [one_mul] at h1
        exact (le_abs_self _).trans h1
      have hf_le : characteristic f ⊤ t ≤ characteristic f ⊤ (2 * r) :=
        characteristic_monotoneOn hf.meromorphic (mem_Ioi.mpr ht_pos) (mem_Ioi.mpr h2r_pos) ht2r
      exact ha_le.trans (ht_le.trans hf_le)
    have htend : Tendsto (fun r : ℝ ↦ 2 * r) atTop atTop :=
      Filter.tendsto_id.const_mul_atTop zero_lt_two
    have hscale : (fun r : ℝ ↦ characteristic f ⊤ (2 * r)) =O[atTop] fun r : ℝ ↦ r ^ σ' := by
      refine ((hord_f σ' hσ').comp_tendsto htend).trans (IsBigO.of_bound (2 ^ σ') ?_)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      have hr0 : 0 ≤ r ^ σ' := rpow_nonneg hr σ'
      rw [Function.comp_apply, mul_rpow zero_le_two hr,
        Real.norm_of_nonneg (mul_nonneg (rpow_nonneg zero_le_two σ') hr0),
        Real.norm_of_nonneg hr0]
    exact isBigO_of_eventually_nonneg_le characteristic_eventually_nonneg hle hscale

private lemma exists_mul_log_le_characteristic_of_one_le_natDegree {q : Polynomial ℂ}
    (hq : 1 ≤ q.natDegree) :
    ∃ R₀ ≥ (2 : ℝ), ∀ r ≥ R₀, (1 / 6 : ℝ) * Real.log r ≤ characteristic q.eval ⊤ r := by
  let q₁ : Polynomial ℂ := ∑ i ∈ Finset.range q.natDegree, C (q.coeff (i + 1)) * X ^ i
  have hq_decomp : ∀ w : ℂ, q.eval w = w * q₁.eval w + q.coeff 0 := fun w ↦ by
    rw [q.eval_eq_sum_range, Finset.sum_range_succ']
    change (∑ k ∈ Finset.range q.natDegree, q.coeff (k + 1) * w ^ (k + 1)) + q.coeff 0 * w ^ 0 =
      w * Polynomial.evalRingHom w q₁ + q.coeff 0
    rw [map_sum, Finset.mul_sum]
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
    ring
  have hq_lead : q.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hq)
  have hq₁_large : ∃ c > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      c ≤ ‖q₁.eval ((r / 2 : ℝ) : ℂ)‖ := by
    rcases Nat.eq_or_lt_of_le hq with hdeg1 | hdeg_gt
    · have hq₁_eq : q₁ = C (q.coeff 1) := by
        simp [q₁, ← hdeg1]
      refine ⟨‖q.leadingCoeff‖, norm_pos_iff.mpr hq_lead, Eventually.of_forall fun r ↦ ?_⟩
      rw [hq₁_eq, eval_C, Polynomial.leadingCoeff, ← hdeg1]
    · have hq₁_coeff : q₁.coeff (q.natDegree - 1) ≠ 0 := by
        have hmem : q.natDegree - 1 ∈ Finset.range q.natDegree :=
          Finset.mem_range.mpr (Nat.sub_lt (by omega) one_pos)
        change (Polynomial.lcoeff ℂ (q.natDegree - 1)) q₁ ≠ 0
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single (q.natDegree - 1)
          (fun b _ hb ↦ ite_eq_right hb.symm) (fun hnot ↦ absurd hmem hnot),
          ite_eq_left rfl, Nat.sub_add_cancel hq]
        exact hq_lead
      have hq₁_deg : 0 < q₁.degree :=
        lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (by omega : 0 < q.natDegree - 1))
          (Polynomial.le_degree_of_ne_zero hq₁_coeff)
      have htend_norm : Tendsto (fun r : ℝ ↦ ‖((r / 2 : ℝ) : ℂ)‖) atTop atTop := by
        have h1 : Tendsto (fun r : ℝ ↦ r / 2) atTop atTop := by
          simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
        exact h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ by
          dsimp only
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
      exact ⟨1, zero_lt_one, (q₁.tendsto_norm_atTop hq₁_deg htend_norm).eventually_ge_atTop 1⟩
  obtain ⟨c, hc_pos, hc_ev⟩ := hq₁_large
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp hc_ev
  refine ⟨max R₂ (max ((4 / c) ^ 2) (max (4 * ‖q.coeff 0‖ / c + 1) 2)),
    (le_max_right _ 2).trans ((le_max_right _ _).trans (le_max_right _ _)), fun r hr ↦ ?_⟩
  have hr2 : 2 ≤ r :=
    (le_max_right _ 2).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hr_pos : 0 < r := by linarith
  have hrR₂ : R₂ ≤ r := (le_max_left _ _).trans hr
  have hr_sq : (4 / c) ^ 2 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr_coeff : 4 * ‖q.coeff 0‖ / c + 1 ≤ r :=
    (le_max_left _ 2).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  set w : ℂ := ((r / 2 : ℝ) : ℂ)
  have hw_norm : ‖w‖ = r / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsqrt_le : r ^ (1 / 2 : ℝ) ≤ (c / 4) * r := by
    have h4c_le : 4 / c ≤ √r := Real.le_sqrt_of_sq_le hr_sq
    have h1_le : 1 ≤ (c / 4) * √r := by
      have hmul := mul_le_mul_of_nonneg_left h4c_le (by positivity : 0 ≤ c / 4)
      rwa [show (c / 4) * (4 / c) = 1 by field_simp [hc_pos.ne']] at hmul
    calc r ^ (1 / 2 : ℝ)
        = √r := (Real.sqrt_eq_rpow r).symm
      _ = √r * 1 := (mul_one _).symm
      _ ≤ √r * ((c / 4) * √r) := mul_le_mul_of_nonneg_left h1_le (Real.sqrt_nonneg r)
      _ = (c / 4) * (√r * √r) := by ring
      _ = (c / 4) * r := by rw [Real.mul_self_sqrt hr_pos.le]
  have hcoeff_le : ‖q.coeff 0‖ ≤ (c / 4) * r := by
    have h1 : 4 * ‖q.coeff 0‖ / c < r := by linarith
    have h2 : 4 * ‖q.coeff 0‖ < c * r := ((div_lt_iff₀ hc_pos).mp h1).trans_eq (mul_comm r c)
    linarith
  have hqw_ge : r ^ (1 / 2 : ℝ) ≤ ‖q.eval w‖ := by
    rw [hq_decomp w]
    have htri : ‖w‖ * ‖q₁.eval w‖ - ‖q.coeff 0‖ ≤ ‖w * q₁.eval w + q.coeff 0‖ := by
      rw [← norm_mul]
      simpa [sub_neg_eq_add] using norm_sub_norm_le (w * q₁.eval w) (-q.coeff 0)
    have hmul_ge : (r / 2) * c ≤ ‖w‖ * ‖q₁.eval w‖ := by
      rw [hw_norm]
      exact mul_le_mul_of_nonneg_left (hR₂ r hrR₂) (by positivity)
    linarith
  have hpl := posLog_norm_le_characteristic_of_differentiable q.differentiable w (R := r)
    (by rw [hw_norm]; linarith)
  have hratio : (r + ‖w‖) / (r - ‖w‖) = 3 := by
    rw [hw_norm]; field_simp [hr_pos.ne']; ring
  have hsqrt_ge_one : 1 ≤ r ^ (1 / 2 : ℝ) := one_le_rpow (by linarith) (by norm_num)
  have hlog_le : (1 / 2 : ℝ) * Real.log r ≤ posLog ‖q.eval w‖ := by
    calc (1 / 2 : ℝ) * Real.log r
        = Real.log (r ^ (1 / 2 : ℝ)) := (Real.log_rpow hr_pos (1 / 2)).symm
      _ = posLog (r ^ (1 / 2 : ℝ)) := (posLog_eq_log (by
          rw [abs_of_nonneg (by positivity)]; exact hsqrt_ge_one)).symm
      _ ≤ posLog ‖q.eval w‖ :=
          posLog_le_posLog (by linarith [rpow_nonneg hr_pos.le (1 / 2 : ℝ)]) hqw_ge
  rw [hratio] at hpl
  linarith

/-- Every entire small function `a : ℂ → ℂ` with respect to a polynomial `p.eval` is
constant. -/
theorem IsSmallFunction.exists_const_of_polynomial {p : Polynomial ℂ} {a : ℂ → ℂ}
    (ha_diff : Differentiable ℂ a) (ha : IsSmallFunction p.eval a) :
    ∃ c : ℂ, a = fun _ ↦ c := by
  have hp_bigO : characteristic p.eval ⊤ =O[atTop] Real.log := by
    have heq : p.eval = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) p) :=
      funext fun z ↦ (evalRatFunc_algebraMap p z).symm
    rw [heq]
    exact isBigO_characteristic_evalRatFunc_log _
  obtain ⟨M, hM_pos, hM_bound⟩ := hp_bigO.exists_pos
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hM_bound.bound
  obtain ⟨E, hE, hbd⟩ := (isSmallError_def _ _).mp ha.isSmallError
  have hpoly : ∃ q : Polynomial ℂ, a = q.eval := by
    rcases exists_eq_polynomial_eval_or_isTranscendental ha_diff with hq | ha_tr
    · exact hq
    · obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hbd 1 zero_lt_one)
      obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp ((isTranscendental_def a).mp ha_tr).2.2)
        (1 / (2 * M)) (by positivity)
      obtain ⟨R₃, hR₃⟩ := eventually_atTop.mp ((isTranscendental_def a).mp ha_tr).2.1
      have hfreq := hE.frequently_notMem
      rw [frequently_atTop] at hfreq
      obtain ⟨R, hR_ge, hRE⟩ := hfreq (max (max R₀ R₁) (max (max R₂ R₃) 2))
      have hR2 : 2 ≤ R := (le_max_right _ 2).trans ((le_max_right _ _).trans hR_ge)
      have hRR₀ : R₀ ≤ R := (le_max_left R₀ R₁).trans ((le_max_left _ _).trans hR_ge)
      have hRR₁ : R₁ ≤ R := (le_max_right R₀ R₁).trans ((le_max_left _ _).trans hR_ge)
      have hRR₂ : R₂ ≤ R :=
        (le_max_left R₂ R₃).trans ((le_max_left _ 2).trans ((le_max_right _ _).trans hR_ge))
      have hRR₃ : R₃ ≤ R :=
        (le_max_right R₂ R₃).trans ((le_max_left _ 2).trans ((le_max_right _ _).trans hR_ge))
      have hlog_pos : 0 < Real.log R := Real.log_pos (by linarith)
      have hT_pos : 0 < characteristic a ⊤ R := hR₃ R hRR₃
      have hTa_le : characteristic a ⊤ R ≤ M * Real.log R := by
        have h1 := hR₁ R hRR₁ hRE
        rw [one_mul] at h1
        have hp_le : characteristic p.eval ⊤ R ≤ M * Real.log R := by
          have hb := hR₀ R hRR₀
          rwa [Real.norm_of_nonneg (characteristic_nonneg (by linarith)),
            Real.norm_of_nonneg hlog_pos.le] at hb
        exact ((le_abs_self _).trans h1).trans hp_le
      have hTa_gt : 2 * M * Real.log R < characteristic a ⊤ R := by
        have hd := hR₂ R hRR₂
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_pos.le hT_pos.le),
          div_lt_iff₀ hT_pos] at hd
        have hmul := mul_lt_mul_of_pos_left hd (by positivity : (0 : ℝ) < 2 * M)
        have hcancel : 2 * M * (1 / (2 * M)) = 1 := by field_simp [hM_pos.ne']
        rw [← mul_assoc, hcancel, one_mul] at hmul
        linarith
      linarith
  obtain ⟨q, rfl⟩ := hpoly
  by_cases hdeg : q.natDegree = 0
  · have hqC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    refine ⟨q.coeff 0, funext fun z ↦ ?_⟩
    conv_lhs => rw [hqC]
    simp
  · have hdeg1 : 1 ≤ q.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
    obtain ⟨Rq, hRq2, hRq⟩ := exists_mul_log_le_characteristic_of_one_le_natDegree hdeg1
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hbd (1 / (12 * M)) (by positivity))
    have hfreq := hE.frequently_notMem
    rw [frequently_atTop] at hfreq
    obtain ⟨R, hR_ge, hRE⟩ := hfreq (max (max R₀ R₁) Rq)
    have hRR₀ : R₀ ≤ R := (le_max_left R₀ R₁).trans ((le_max_left _ _).trans hR_ge)
    have hRR₁ : R₁ ≤ R := (le_max_right R₀ R₁).trans ((le_max_left _ _).trans hR_ge)
    have hRRq : Rq ≤ R := (le_max_right _ Rq).trans hR_ge
    have hR2 : 2 ≤ R := hRq2.trans hRRq
    have hlog_pos : 0 < Real.log R := Real.log_pos (by linarith)
    have hp_le : characteristic p.eval ⊤ R ≤ M * Real.log R := by
      have hb := hR₀ R hRR₀
      rwa [Real.norm_of_nonneg (characteristic_nonneg (by linarith)),
        Real.norm_of_nonneg hlog_pos.le] at hb
    have hq_ge : (1 / 6 : ℝ) * Real.log R ≤ characteristic q.eval ⊤ R := hRq R hRRq
    have hq_le : characteristic q.eval ⊤ R ≤ (1 / 12 : ℝ) * Real.log R := by
      have h1 := hR₁ R hRR₁ hRE
      have h2 : characteristic q.eval ⊤ R ≤ (1 / (12 * M)) * (M * Real.log R) :=
        ((le_abs_self _).trans h1).trans
          (mul_le_mul_of_nonneg_left hp_le (by positivity))
      have heq : (1 / (12 * M)) * (M * Real.log R) = (1 / 12 : ℝ) * Real.log R := by
        field_simp [hM_pos.ne']
      linarith
    linarith

end SmallFunctions

/-! ### Section 4: Examples -/

section Witnesses

/-- The complex exponential `Complex.exp` has exponent of convergence of zeros equal to `0`
(strictly smaller than `nevanlinnaOrder Complex.exp = 1`). -/
@[simp]
theorem zeroExponent_cexp : zeroExponent Complex.exp = 0 :=
  zeroExponent_eq_zero_of_ne_zero Complex.differentiable_exp Complex.exp_ne_zero

/-- The complex sine `Complex.sin` has exponent of convergence of zeros equal to `1`, matching
its Nevanlinna order. -/
@[simp]
theorem zeroExponent_sin : zeroExponent Complex.sin = 1 := by
  have hle : zeroExponent Complex.sin ≤ 1 := by
    have hord : HasOrderLE Complex.sin 1 :=
      (hasOrderLE_iff_orderLE Complex.differentiable_sin zero_le_one).mpr Complex.orderLE_sin_one
    have hne : nevanlinnaOrder Complex.sin ≤ ((1 : ℝ≥0) : ℝ≥0∞) :=
      nevanlinnaOrder_le_coe_iff.mpr hord
    exact (zeroExponent_le_nevanlinnaOrder
      (fun z ↦ (Complex.differentiable_sin.analyticAt z).meromorphicAt)).trans
      (by simpa using hne)
  refine le_antisymm hle ?_
  by_contra! hlt
  rw [zeroExponent_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨σ, rfl, hσ⟩, hσ_lt⟩ := hlt
  have hσ_real : (σ : ℝ) < 1 := by exact_mod_cast hσ_lt
  set σ' : ℝ := ((σ : ℝ) + 1) / 2
  have hσσ' : (σ : ℝ) < σ' := by dsimp [σ']; linarith
  have hσ'1 : σ' < 1 := by dsimp [σ']; linarith
  obtain ⟨C, hC_nonneg, hC⟩ := (hσ σ' hσσ').exists_pos
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hC.bound
  have hpow_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - σ')) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hσ'1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN1, hNR₁, hN_gt⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (R₁ / (2 * Real.pi))).and
      (hpow_atTop.eventually_gt_atTop (C * (2 * Real.pi) ^ σ' / Real.log 2)))).exists
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let φ : ℕ → ℂ := fun k ↦ ((k * Real.pi : ℝ) : ℂ)
  have hφ_inj : Function.Injective φ := fun k₁ k₂ hk ↦
    Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero (Complex.ofReal_injective hk))
  let S : Finset ℂ := (Finset.Icc 1 N).image φ
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hφ_inj, Nat.card_Icc, Nat.add_sub_cancel]
  set ρ : ℝ := (N : ℝ) * Real.pi
  have hρ1 : 1 ≤ ρ := by
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    nlinarith [Real.two_le_pi]
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
  have hsin_nz : Complex.sin ≠ 0 := fun h0 ↦ by
    have hpi2 : Complex.sin (((Real.pi / 2 : ℝ) : ℂ)) = 0 := congrFun h0 _
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one] at hpi2
    exact one_ne_zero hpi2
  have hD_ge : ∀ z ∈ S, (1 : ℝ) ≤ (((divisor Complex.sin univ)⁺.toClosedBall ρ z : ℤ) : ℝ) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hz_norm : ‖φ k‖ = (k : ℝ) * Real.pi := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hz_mem : φ k ∈ closedBall (0 : ℂ) |ρ| := by
      rw [mem_closedBall_zero_iff, abs_of_pos hρ_pos, hz_norm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkN) Real.pi_pos.le
    rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hz_mem,
      Function.locallyFinsuppWithin.posPart_apply,
      divisor_apply (fun w _ ↦ (Complex.differentiable_sin.analyticAt w).meromorphicAt)
        (mem_univ _),
      (Complex.differentiable_sin.analyticAt _).meromorphicOrderAt_eq]
    have hsin0 : Complex.sin (φ k) = 0 := by
      dsimp only [φ]
      rw [← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
    have han_ne : analyticOrderAt Complex.sin (φ k) ≠ 0 :=
      mt (AnalyticAt.analyticOrderAt_eq_zero (Complex.differentiable_sin.analyticAt _)).mp
        (not_not.mpr hsin0)
    have han_ntop : analyticOrderAt Complex.sin (φ k) ≠ ⊤ := by
      intro htop
      have hev := analyticOrderAt_eq_top.mp htop
      exact hsin_nz (funext fun w ↦
        (Complex.differentiable_sin.differentiableOn.analyticOnNhd
          isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (mem_univ _) hev (mem_univ w))
    cases hord : analyticOrderAt Complex.sin (φ k) with
    | top => exact absurd hord han_ntop
    | coe m =>
      rw [hord] at han_ne
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by simpa using han_ne)
      simp only [ENat.map_natCast, WithTop.untop₀_coe]
      change (1 : ℝ) ≤ ((max (m : ℤ) 0 : ℤ) : ℝ)
      rw [max_eq_left (Int.natCast_nonneg m)]
      exact_mod_cast hm1
  have hfin : ((divisor Complex.sin univ)⁺.toClosedBall ρ).support.Finite :=
    Function.locallyFinsuppWithin.finiteSupport
      ((divisor Complex.sin univ)⁺.toClosedBall ρ) (isCompact_closedBall 0 |ρ|)
  have hsupp : Function.support
      (fun w : ℂ ↦ (((divisor Complex.sin univ)⁺.toClosedBall ρ w : ℤ) : ℝ)) ⊆ hfin.toFinset := by
    intro w hw
    rw [Function.mem_support] at hw
    exact hfin.mem_toFinset.mpr fun h0 ↦ hw (by simp [h0])
  have hsum_ge : (N : ℝ) ≤ ∑ᶠ w : ℂ, (((divisor Complex.sin univ)⁺.toClosedBall ρ w : ℤ) : ℝ) := by
    have hS_sub : S ⊆ hfin.toFinset := fun z hz ↦ hfin.mem_toFinset.mpr fun h0 ↦ by
      have h1 := hD_ge z hz
      have hz0 : (((divisor Complex.sin univ)⁺.toClosedBall ρ z : ℤ) : ℝ) = 0 := by simp [h0]
      linarith
    calc (N : ℝ)
        = ∑ _ ∈ S, (1 : ℝ) := by simp [hS_card]
      _ ≤ ∑ z ∈ S, (((divisor Complex.sin univ)⁺.toClosedBall ρ z : ℤ) : ℝ) :=
          Finset.sum_le_sum hD_ge
      _ ≤ ∑ z ∈ hfin.toFinset, (((divisor Complex.sin univ)⁺.toClosedBall ρ z : ℤ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub
            fun w _ _ ↦ toClosedBall_posPart_nonneg (divisor Complex.sin univ) ρ w
      _ = ∑ᶠ w : ℂ, (((divisor Complex.sin univ)⁺.toClosedBall ρ w : ℤ) : ℝ) :=
          (finsum_eq_sum_of_support_subset _ hsupp).symm
  set r : ℝ := 2 * ρ
  have hr_gt_ρ : ρ < r := by linarith
  have hr_R₁ : R₁ ≤ r := by
    have h1 : R₁ / (2 * Real.pi) ≤ (N : ℝ) := hNR₁
    have h2 : R₁ ≤ (N : ℝ) * (2 * Real.pi) := (div_le_iff₀ (by positivity)).mp h1
    dsimp [r, ρ]; linarith
  have hr1 : 1 ≤ r := hρ1.trans hr_gt_ρ.le
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hlog_ge : (N : ℝ) * Real.log 2 ≤ logCounting Complex.sin 0 r := by
    rw [logCounting_zero]
    have hdiv_eq : r / ρ = 2 := by dsimp [r]; field_simp [hρ_pos.ne']
    rw [← hdiv_eq]
    exact (mul_le_mul_of_nonneg_right hsum_ge
      (Real.log_nonneg ((one_le_div hρ_pos).mpr hr_gt_ρ.le))).trans
      (Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting
        (posPart_nonneg _) hρ1 hr_gt_ρ)
  have hlog_le : logCounting Complex.sin 0 r ≤ (C * (2 * Real.pi) ^ σ') * (N : ℝ) ^ σ' := by
    have hb := hR₁ r hr_R₁
    rw [Real.norm_of_nonneg (logCounting_nonneg hr1),
      Real.norm_of_nonneg (rpow_nonneg hr_pos.le σ')] at hb
    have hr_pow : r ^ σ' = (2 * Real.pi) ^ σ' * (N : ℝ) ^ σ' := by
      rw [show r = (2 * Real.pi) * (N : ℝ) by dsimp [r, ρ]; ring,
        mul_rpow (by positivity) hN_pos.le]
    rw [hr_pow] at hb
    linarith
  have hpow_le : (N : ℝ) ^ (1 - σ') ≤ C * (2 * Real.pi) ^ σ' / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos one_lt_two)]
    have hmul : (N : ℝ) ^ (1 - σ') * (N : ℝ) ^ σ' = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    have hcomb : (N : ℝ) ^ (1 - σ') * (N : ℝ) ^ σ' * Real.log 2 ≤
        (C * (2 * Real.pi) ^ σ') * (N : ℝ) ^ σ' := by
      rw [hmul]; exact hlog_ge.trans hlog_le
    have hrpow_pos : 0 < (N : ℝ) ^ σ' := rpow_pos_of_pos hN_pos σ'
    nlinarith
  linarith

/-- Non-vacuity witness for `ShareZeroCM`: `z ↦ Complex.sin z` and
`z ↦ Complex.exp (z ^ 2) * Complex.sin z` share `0` counting multiplicities. -/
theorem shareZeroCM_sin_cexp_sq_mul_sin :
    ShareZeroCM Complex.sin (fun z : ℂ ↦ Complex.exp (z ^ 2) * Complex.sin z) := by
  intro z
  have hsin_an := Complex.differentiable_sin.analyticAt z
  have hexp_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (w ^ 2)) z := by fun_prop
  change max (meromorphicOrderAt Complex.sin z) 0 =
    max (meromorphicOrderAt ((fun w : ℂ ↦ Complex.exp (w ^ 2)) * Complex.sin) z) 0
  rw [hsin_an.meromorphicOrderAt_eq, (hexp_an.mul hsin_an).meromorphicOrderAt_eq,
    analyticOrderAt_mul hexp_an hsin_an,
    (AnalyticAt.analyticOrderAt_eq_zero hexp_an).mpr (Complex.exp_ne_zero _), zero_add]

/-- Non-vacuity witness for `IsSmallFunction`: the identity function `z ↦ z` is a small function
with respect to `Complex.exp`. -/
theorem isSmallFunction_cexp_id : IsSmallFunction Complex.exp (fun z : ℂ ↦ z) := by
  refine ⟨Meromorphic.id, ?_⟩
  have heq : (fun z : ℂ ↦ z) = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) X) := by
    ext z; simp
  rw [heq]
  exact IsSmallError.of_isBigO_log isTranscendental_exp (isBigO_characteristic_evalRatFunc_log _)

end Witnesses

end ValueDistribution
