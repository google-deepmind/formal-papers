module

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic
public import TauCeti.Analysis.Complex.FiniteOrder

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Nevanlinna Order of Growth, Entire Equivalence, and Yanagihara's Theorem

This module formalizes the Nevanlinna order of growth of meromorphic maps on `ℂ`, establishes its
algebraic, rational-composition, shift, and difference stability properties, proves the
Poisson--Jensen interior maximum inequality and equivalence with maximum-modulus growth order
(`TauCeti.OrderLE`, `TauCeti.IsFiniteOrder`) for entire functions, and deduces Yanagihara's
autonomous difference Malmquist theorem (`max (deg P) (deg Q) ≤ 1` for nonconstant finite-order
meromorphic solutions of `f (z + c) = P(f z) / Q(f z)`).

## Main declarations

* `ValueDistribution.HasOrderLE`, `ValueDistribution.IsFiniteNevanlinnaOrder`,
  `ValueDistribution.nevanlinnaOrder`: Nevanlinna order upper-bound predicate, finite-order
  predicate, and extended non-negative real Nevanlinna order `ρ(f) : ℝ≥0∞`.
* `ValueDistribution.hasOrderLE_shift_iff`, `ValueDistribution.nevanlinnaOrder_shift`,
  `ValueDistribution.nevanlinnaOrder_fwdDiff_le`,
  `ValueDistribution.nevanlinnaOrder_fwdDiff_div_le`,
  `ValueDistribution.nevanlinnaOrder_fwdDiffList_le`: shift invariance and difference bounds.
* `ValueDistribution.posLog_norm_le_proximity_of_differentiable`,
  `ValueDistribution.posLog_norm_le_characteristic_of_differentiable`,
  `ValueDistribution.hasOrderLE_iff_orderLE`,
  `ValueDistribution.isFiniteNevanlinnaOrder_iff_isFiniteOrder`: Poisson--Jensen interior maximum
  inequality and equivalence of Nevanlinna and maximum-modulus orders for entire functions.
* `ValueDistribution.nevanlinnaOrder_eq_top_of_autonomous_rat_diff`,
  `ValueDistribution.max_natDegree_le_one_of_isFiniteNevanlinnaOrder`: Yanagihara's autonomous
  difference Malmquist theorem and difference Riccati reduction.

## References

* Rui-Chun Chen, Zhi-Tao Wen, *Difference "abc" theorem for entire functions and Difference
  analogue of truncated version of Nevanlinna second main theorem*, arXiv:2405.06317 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Bornology Filter Function InnerProductSpace MeromorphicOn Metric Polynomial Real
  Set Topology
open scoped ComplexConjugate ENNReal NNReal fwdDiff

namespace ValueDistribution

/-! ### Section 1: Nevanlinna Order Definitions and Finiteness Characterizations -/

section OrderDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map `f : ℂ → E` has Nevanlinna order at most `σ : ℝ` if for every `σ' > σ`, its pole
characteristic satisfies `characteristic f ⊤ =O[Filter.atTop] fun r : ℝ ↦ r ^ σ'`. -/
def HasOrderLE (f : ℂ → E) (σ : ℝ) : Prop :=
  ∀ σ' > σ, characteristic f ⊤ =O[atTop] fun r : ℝ ↦ r ^ σ'

/-- Simplifier characterization of `ValueDistribution.HasOrderLE`. -/
@[simp, grind =]
theorem hasOrderLE_iff {f : ℂ → E} {σ : ℝ} :
    HasOrderLE f σ ↔ ∀ σ', σ < σ' → characteristic f ⊤ =O[atTop] fun r : ℝ ↦ r ^ σ' := Iff.rfl

/-- `ValueDistribution.HasOrderLE` is upward closed in the exponent `σ`. -/
theorem HasOrderLE.mono {f : ℂ → E} {σ₁ σ₂ : ℝ} (h : HasOrderLE f σ₁) (h₁₂ : σ₁ ≤ σ₂) :
    HasOrderLE f σ₂ :=
  fun σ' hσ' ↦ h σ' (h₁₂.trans_lt hσ')

/-- A map `f : ℂ → E` has finite Nevanlinna order if there exists `0 ≤ σ` such that
`HasOrderLE f σ`. -/
def IsFiniteNevanlinnaOrder (f : ℂ → E) : Prop :=
  ∃ σ : ℝ, 0 ≤ σ ∧ HasOrderLE f σ

/-- Explicit existential characterization of `ValueDistribution.IsFiniteNevanlinnaOrder`. -/
theorem isFiniteNevanlinnaOrder_def (f : ℂ → E) :
    IsFiniteNevanlinnaOrder f ↔ ∃ σ : ℝ, 0 ≤ σ ∧ HasOrderLE f σ := Iff.rfl

/-- Simplifier characterization of `ValueDistribution.IsFiniteNevanlinnaOrder`. -/
@[simp, grind =]
theorem isFiniteNevanlinnaOrder_iff {f : ℂ → E} :
    IsFiniteNevanlinnaOrder f ↔
      ∃ σ : ℝ, 0 ≤ σ ∧ ∀ σ', σ < σ' → characteristic f ⊤ =O[atTop] fun r : ℝ ↦ r ^ σ' := Iff.rfl

/-- A map has finite Nevanlinna order if and only if it has Nevanlinna order at most some real
exponent `σ : ℝ` (without sign restriction). -/
theorem isFiniteNevanlinnaOrder_iff_exists {f : ℂ → E} :
    IsFiniteNevanlinnaOrder f ↔ ∃ σ : ℝ, HasOrderLE f σ :=
  ⟨fun ⟨σ, _, h⟩ ↦ ⟨σ, h⟩, fun ⟨σ, h⟩ ↦ ⟨max σ 0, le_max_right _ _, h.mono (le_max_left _ _)⟩⟩

/-- The extended non-negative real Nevanlinna order `ρ(f) ∈ [0, ∞]` of `f : ℂ → E`, defined as
the infimum of all non-negative exponents `σ : ℝ≥0` satisfying `HasOrderLE f σ` (equal to `⊤`
when no finite upper bound exists). -/
noncomputable def nevanlinnaOrder (f : ℂ → E) : ℝ≥0∞ :=
  sInf {ρ : ℝ≥0∞ | ∃ σ : ℝ≥0, (σ : ℝ≥0∞) = ρ ∧ HasOrderLE f (σ : ℝ)}

/-- Explicit `sInf` definition of `ValueDistribution.nevanlinnaOrder`. -/
theorem nevanlinnaOrder_def (f : ℂ → E) :
    nevanlinnaOrder f = sInf {ρ : ℝ≥0∞ | ∃ σ : ℝ≥0, (σ : ℝ≥0∞) = ρ ∧ HasOrderLE f (σ : ℝ)} := rfl

/-- `nevanlinnaOrder f < ⊤` holds if and only if `f` has finite Nevanlinna order. -/
theorem nevanlinnaOrder_lt_top_iff {f : ℂ → E} :
    nevanlinnaOrder f < ⊤ ↔ IsFiniteNevanlinnaOrder f := by
  rw [nevanlinnaOrder_def, isFiniteNevanlinnaOrder_def, sInf_lt_iff]
  refine ⟨fun ⟨_, ⟨σ, rfl, hσ⟩, _⟩ ↦ ⟨σ, σ.coe_nonneg, hσ⟩, fun ⟨σ, hσ0, hσ⟩ ↦ ?_⟩
  let σ₀ : ℝ≥0 := ⟨σ, hσ0⟩
  exact ⟨(σ₀ : ℝ≥0∞), ⟨σ₀, rfl, hσ⟩, ENNReal.coe_lt_top⟩

/-- `nevanlinnaOrder f = ⊤` holds if and only if `f` does not have finite Nevanlinna order. -/
theorem nevanlinnaOrder_eq_top_iff {f : ℂ → E} :
    nevanlinnaOrder f = ⊤ ↔ ¬ IsFiniteNevanlinnaOrder f := by
  rw [← nevanlinnaOrder_lt_top_iff, lt_top_iff_ne_top, not_ne_iff]

/-- For every `σ : ℝ≥0`, `nevanlinnaOrder f ≤ (σ : ℝ≥0∞)` if and only if `HasOrderLE f (σ : ℝ)`. -/
theorem nevanlinnaOrder_le_coe_iff {f : ℂ → E} {σ : ℝ≥0} :
    nevanlinnaOrder f ≤ (σ : ℝ≥0∞) ↔ HasOrderLE f (σ : ℝ) := by
  rw [nevanlinnaOrder_def]
  refine ⟨fun hle σ' hσ' ↦ ?_, fun hσ ↦ sInf_le ⟨σ, rfl, hσ⟩⟩
  let σ'₀ : ℝ≥0 := ⟨σ', (σ.coe_nonneg.trans_lt hσ').le⟩
  have hlt : (σ : ℝ≥0∞) < (σ'₀ : ℝ≥0∞) := by exact_mod_cast hσ'
  obtain ⟨_, ⟨τ, rfl, hτ⟩, hτρ⟩ := sInf_lt_iff.mp (hle.trans_lt hlt)
  exact hτ σ' (by exact_mod_cast hτρ)

/-- For every non-negative real `0 ≤ σ`, `nevanlinnaOrder f ≤ ENNReal.ofReal σ` if and only if
`HasOrderLE f σ`. -/
theorem nevanlinnaOrder_le_ofReal_iff {f : ℂ → E} {σ : ℝ} (hσ : 0 ≤ σ) :
    nevanlinnaOrder f ≤ ENNReal.ofReal σ ↔ HasOrderLE f σ := by
  rw [ENNReal.ofReal_eq_coe_nnreal hσ, nevanlinnaOrder_le_coe_iff]
  rfl

end OrderDefs

/-! ### Section 2: Algebraic, Shift, and Difference Stability -/

section OrderCalculus

private lemma isBigO_const_rpow_atTop (C : ℝ) {σ' : ℝ} (hσ' : 0 < σ') :
    (fun _ : ℝ ↦ C) =O[atTop] fun r : ℝ ↦ r ^ σ' :=
  (isLittleO_const_left.mpr <| .inr <|
    tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hσ')).isBigO

private lemma isBigO_of_eventually_nonneg_le {u v : ℝ → ℝ} (hu : ∀ᶠ r in atTop, 0 ≤ u r)
    (hle : u ≤ᶠ[atTop] v) {w : ℝ → ℝ} (hvw : v =O[atTop] w) :
    u =O[atTop] w :=
  (IsBigO.of_norm_eventuallyLE <| (hu.and hle).mono fun _ ⟨h0, huv⟩ ↦
    (Real.norm_of_nonneg h0).trans_le huv).trans hvw

private lemma nevanlinnaOrder_le_of_forall_hasOrderLE
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {f : ℂ → E₁} {g : ℂ → E₂}
    (h : ∀ ⦃σ : ℝ⦄, 0 ≤ σ → HasOrderLE f σ → HasOrderLE g σ) :
    nevanlinnaOrder g ≤ nevanlinnaOrder f := by
  rcases eq_or_ne (nevanlinnaOrder f) ⊤ with htop | hne
  · simp [htop]
  · lift nevanlinnaOrder f to ℝ≥0 using hne with σ hσ
    exact nevanlinnaOrder_le_coe_iff.mpr (h σ.coe_nonneg (nevanlinnaOrder_le_coe_iff.mp hσ.ge))

private lemma nevanlinnaOrder_le_max_of_forall_hasOrderLE
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {f₁ : ℂ → E₁} {f₂ : ℂ → E₂} {g : ℂ → E₃}
    (h : ∀ ⦃σ : ℝ⦄, 0 ≤ σ → HasOrderLE f₁ σ → HasOrderLE f₂ σ → HasOrderLE g σ) :
    nevanlinnaOrder g ≤ max (nevanlinnaOrder f₁) (nevanlinnaOrder f₂) := by
  rcases eq_or_ne (max (nevanlinnaOrder f₁) (nevanlinnaOrder f₂)) ⊤ with htop | hne
  · simp [htop]
  · lift max (nevanlinnaOrder f₁) (nevanlinnaOrder f₂) to ℝ≥0 using hne with σ hσ
    exact nevanlinnaOrder_le_coe_iff.mpr <| h σ.coe_nonneg
      (nevanlinnaOrder_le_coe_iff.mp (hσ ▸ le_max_left _ _))
      (nevanlinnaOrder_le_coe_iff.mp (hσ ▸ le_max_right _ _))

/-- Negating a map preserves its `nevanlinnaOrder`. -/
@[simp]
theorem nevanlinnaOrder_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) :
    nevanlinnaOrder (-f) = nevanlinnaOrder f := by
  simp_rw [nevanlinnaOrder_def, hasOrderLE_iff, characteristic_neg]

/-- Submax inequality for the Nevanlinna order of a sum of meromorphic maps:
`nevanlinnaOrder (f + g) ≤ max (nevanlinnaOrder f) (nevanlinnaOrder g)`. -/
theorem nevanlinnaOrder_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} (hf : Meromorphic f) (hg : Meromorphic g) :
    nevanlinnaOrder (f + g) ≤ max (nevanlinnaOrder f) (nevanlinnaOrder g) := by
  refine nevanlinnaOrder_le_max_of_forall_hasOrderLE fun σ hσ h₁ h₂ σ' hσ' ↦ ?_
  refine isBigO_of_eventually_nonneg_le characteristic_eventually_nonneg
    (characteristic_add_top_eventuallyLE hf hg) ?_
  exact ((h₁ σ' hσ').add (h₂ σ' hσ')).add (isBigO_const_rpow_atTop (log 2) (hσ.trans_lt hσ'))

/-- Submax inequality for the Nevanlinna order of a difference of meromorphic maps:
`nevanlinnaOrder (f - g) ≤ max (nevanlinnaOrder f) (nevanlinnaOrder g)`. -/
theorem nevanlinnaOrder_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} (hf : Meromorphic f) (hg : Meromorphic g) :
    nevanlinnaOrder (f - g) ≤ max (nevanlinnaOrder f) (nevanlinnaOrder g) := by
  rw [sub_eq_add_neg, ← nevanlinnaOrder_neg g]
  exact nevanlinnaOrder_add_le hf hg.neg

/-- Unconditional submultiplicativity of the Nevanlinna characteristic at `⊤` for `1 ≤ r`, without
finite-order restrictions at zeros: for any meromorphic `f, g : ℂ → ℂ` and `1 ≤ r`,
`characteristic (f * g) ⊤ r ≤ characteristic f ⊤ r + characteristic g ⊤ r`. -/
theorem characteristic_mul_top_le_add {f g : ℂ → ℂ} {r : ℝ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hr : 1 ≤ r) :
    characteristic (f * g) ⊤ r ≤ characteristic f ⊤ r + characteristic g ⊤ r := by
  by_cases hf0 : ∀ z, meromorphicOrderAt f z ≠ ⊤
  · by_cases hg0 : ∀ z, meromorphicOrderAt g z ≠ ⊤
    · exact characteristic_mul_top_le hr hf hf0 hg hg0
    · push Not at hg0
      have hgeq : g =ᶠ[codiscrete ℂ] 0 :=
        (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hg).mp hg0
      have hprod : f * g =ᶠ[codiscrete ℂ] 0 := hgeq.mono fun z hz ↦ by simp [hz]
      rw [characteristic_congr_codiscrete hprod (by linarith), characteristic_zero]
      exact add_nonneg (characteristic_nonneg hr) (characteristic_nonneg hr)
  · push Not at hf0
    have hfeq : f =ᶠ[codiscrete ℂ] 0 :=
      (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp hf0
    have hprod : f * g =ᶠ[codiscrete ℂ] 0 := hfeq.mono fun z hz ↦ by simp [hz]
    rw [characteristic_congr_codiscrete hprod (by linarith), characteristic_zero]
    exact add_nonneg (characteristic_nonneg hr) (characteristic_nonneg hr)

/-- Submax inequality for the Nevanlinna order of a product of meromorphic functions:
`nevanlinnaOrder (f * g) ≤ max (nevanlinnaOrder f) (nevanlinnaOrder g)`. -/
theorem nevanlinnaOrder_mul_le {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) :
    nevanlinnaOrder (f * g) ≤ max (nevanlinnaOrder f) (nevanlinnaOrder g) := by
  refine nevanlinnaOrder_le_max_of_forall_hasOrderLE fun σ _ h₁ h₂ σ' hσ' ↦ ?_
  have hev : characteristic (f * g) ⊤ ≤ᶠ[atTop] characteristic f ⊤ + characteristic g ⊤ :=
    (eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ characteristic_mul_top_le_add hf hg hr
  exact isBigO_of_eventually_nonneg_le characteristic_eventually_nonneg hev
    ((h₁ σ' hσ').add (h₂ σ' hσ'))

/-- Inversion invariance of the Nevanlinna order for meromorphic functions on `ℂ`:
`nevanlinnaOrder f⁻¹ = nevanlinnaOrder f`. -/
@[simp]
theorem nevanlinnaOrder_inv {f : ℂ → ℂ} (hf : Meromorphic f) :
    nevanlinnaOrder f⁻¹ = nevanlinnaOrder f := by
  have hle : ∀ {h : ℂ → ℂ}, Meromorphic h → nevanlinnaOrder h⁻¹ ≤ nevanlinnaOrder h := fun hh ↦
    nevanlinnaOrder_le_of_forall_hasOrderLE fun σ hσ hord σ' hσ' ↦ by
      have hdiff := (isBigO_characteristic_sub_characteristic_inv hh).trans
        (isBigO_const_rpow_atTop 1 (hσ.trans_lt hσ'))
      exact ((hord σ' hσ').sub hdiff).congr_left fun r ↦ by simp [Pi.sub_apply]
  exact le_antisymm (hle hf) (by simpa using hle hf.inv)

/-- Any map whose Nevanlinna characteristic is `O(log r)` as `r → ∞` has Nevanlinna order `0`. -/
theorem nevanlinnaOrder_eq_zero_of_isBigO_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (h : characteristic f ⊤ =O[atTop] log) :
    nevanlinnaOrder f = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (nevanlinnaOrder_le_coe_iff (σ := 0)).mpr fun σ' hσ' ↦
    h.trans (isLittleO_log_rpow_atTop (by simpa using hσ')).isBigO

/-- Rational composition invariance of Nevanlinna order: if `P, Q : ℂ[X]` are nonzero coprime
polynomials with `1 ≤ max P.natDegree Q.natDegree`, `f : ℂ → ℂ` is meromorphic, and `Q ∘ f` has
finite meromorphic order everywhere on `ℂ`, then
`nevanlinnaOrder (fun z ↦ P.eval (f z) / Q.eval (f z)) = nevanlinnaOrder f`. -/
theorem nevanlinnaOrder_polynomial_div_comp {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) (hd : 1 ≤ max P.natDegree Q.natDegree) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hQord : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ Q.eval (f w)) z ≠ ⊤) :
    nevanlinnaOrder (fun z ↦ P.eval (f z) / Q.eval (f z)) = nevanlinnaOrder f := by
  let g : ℂ → ℂ := fun z ↦ P.eval (f z) / Q.eval (f z)
  let d : ℝ := ((max P.natDegree Q.natDegree : ℕ) : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hO : (fun r ↦ characteristic g ⊤ r - d * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
    simpa [g, d, Nat.cast_max] using
      isBigO_characteristic_polynomial_div_comp_sub hP hQ hcop hf hQord
  apply le_antisymm
  · refine nevanlinnaOrder_le_of_forall_hasOrderLE fun σ hσ hord σ' hσ' ↦ ?_
    have hrem := hO.trans (isBigO_const_rpow_atTop 1 (hσ.trans_lt hσ'))
    exact (((hord σ' hσ').const_mul_left d).add hrem).congr_left fun r ↦ by ring
  · refine nevanlinnaOrder_le_of_forall_hasOrderLE fun σ hσ hord σ' hσ' ↦ ?_
    have hrem := hO.trans (isBigO_const_rpow_atTop 1 (hσ.trans_lt hσ'))
    exact (((hord σ' hσ').sub hrem).const_mul_left d⁻¹).congr_left fun r ↦ by
      field_simp [hd_pos.ne']; ring

private lemma eventuallyEq_codiscrete_shift_complex {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g)
    (c : ℂ) :
    (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] fun z ↦ g (z + c) := by
  rw [EventuallyEq, eventually_iff, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  exact fun x ↦ Filter.Tendsto.eventually (Filter.map_add_right_nhdsNE (c := c) (a := x)).le
    (h (x + c))

/-- **Shift invariance of Nevanlinna order bounds**: for every meromorphic function `f : ℂ → ℂ`,
every shift `c : ℂ`, and every real exponent `σ : ℝ` (including negative `σ`), `z ↦ f (z + c)`
has Nevanlinna order at most `σ` if and only if `f` has Nevanlinna order at most `σ`. -/
theorem hasOrderLE_shift_iff {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) (σ : ℝ) :
    HasOrderLE (fun z ↦ f (z + c)) σ ↔ HasOrderLE f σ := by
  have hdir : ∀ {g : ℂ → ℂ}, Meromorphic g → ∀ a : ℂ,
      HasOrderLE g σ → HasOrderLE (fun z ↦ g (z + a)) σ := by
    intro g hg a hord σ' hσ'
    rcases lt_or_ge 0 σ' with hσ'_pos | hσ'_nonpos
    · obtain ⟨K, _, hK⟩ :=
        exists_characteristic_shift_top_eventuallyLE hg a (by norm_num : (1 : ℝ) < 2)
      have htend : Tendsto (fun r : ℝ ↦ 2 * r) atTop atTop :=
        Filter.tendsto_id.const_mul_atTop (by norm_num)
      have hscale : (fun r : ℝ ↦ characteristic g ⊤ (2 * r)) =O[atTop] fun r : ℝ ↦ r ^ σ' := by
        refine ((hord σ' hσ').comp_tendsto htend).trans (IsBigO.of_bound (2 ^ σ') ?_)
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        have hr0 : 0 ≤ r ^ σ' := rpow_nonneg hr σ'
        rw [Function.comp_apply, mul_rpow (by norm_num) hr,
          Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (by norm_num) σ') hr0),
          Real.norm_of_nonneg hr0]
      exact isBigO_of_eventually_nonneg_le characteristic_eventually_nonneg hK
        (hscale.add (isBigO_const_rpow_atTop K hσ'_pos))
    · have hO1 : characteristic g ⊤ =O[atTop] (1 : ℝ → ℝ) :=
        (hord 0 (hσ'.trans_le hσ'_nonpos)).trans
          (IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by simp))
      obtain ⟨w, hw⟩ := (isBigO_characteristic_top_one_iff hg).mp hO1
      have hw_shift := eventuallyEq_codiscrete_shift_complex hw a
      have heq_char : characteristic (fun z ↦ g (z + a)) ⊤ =ᶠ[atTop] characteristic g ⊤ := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        rw [characteristic_congr_codiscrete hw_shift (by linarith),
          characteristic_congr_codiscrete hw (by linarith)]
      exact heq_char.trans_isBigO (hord σ' hσ')
  refine ⟨fun h ↦ ?_, hdir hf c⟩
  simpa using hdir (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf) (-c) h

/-- **Shift invariance of the Nevanlinna order**: for every meromorphic function `f : ℂ → ℂ` and
every shift `c : ℂ`, `nevanlinnaOrder (fun z ↦ f (z + c)) = nevanlinnaOrder f`. -/
@[simp]
theorem nevanlinnaOrder_shift {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    nevanlinnaOrder (fun z ↦ f (z + c)) = nevanlinnaOrder f := by
  simp_rw [nevanlinnaOrder_def, hasOrderLE_shift_iff hf c]

/-- The forward difference `Δ_[c] f` of a meromorphic function `f : ℂ → ℂ` has Nevanlinna order at
most `nevanlinnaOrder f`. -/
theorem nevanlinnaOrder_fwdDiff_le {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    nevanlinnaOrder (Δ_[c] f) ≤ nevanlinnaOrder f := by
  have hf_shift : Meromorphic (fun z ↦ f (z + c)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  change nevanlinnaOrder ((fun z ↦ f (z + c)) - f) ≤ nevanlinnaOrder f
  exact (nevanlinnaOrder_sub_le hf_shift hf).trans (by simp [nevanlinnaOrder_shift hf c])

/-- The logarithmic difference `z ↦ Δ_[c] f z / f z` of a meromorphic function `f : ℂ → ℂ` has
Nevanlinna order at most `nevanlinnaOrder f`. -/
theorem nevanlinnaOrder_fwdDiff_div_le {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    nevanlinnaOrder (fun z ↦ Δ_[c] f z / f z) ≤ nevanlinnaOrder f := by
  change nevanlinnaOrder (Δ_[c] f * f⁻¹) ≤ nevanlinnaOrder f
  exact (nevanlinnaOrder_mul_le (hf.fwdDiff c) hf.inv).trans
    (max_le (nevanlinnaOrder_fwdDiff_le hf c) (nevanlinnaOrder_inv hf).le)

/-- Every multi-increment forward difference `TauCeti.fwdDiffList cs f` of a meromorphic function
`f : ℂ → ℂ` has Nevanlinna order at most `nevanlinnaOrder f`. -/
theorem nevanlinnaOrder_fwdDiffList_le {f : ℂ → ℂ} (hf : Meromorphic f) (cs : List ℂ) :
    nevanlinnaOrder (TauCeti.fwdDiffList cs f) ≤ nevanlinnaOrder f := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [TauCeti.fwdDiffList_cons]
    exact (nevanlinnaOrder_fwdDiff_le (hf.fwdDiffList cs) c).trans ih

/-- Every iterated single-step forward difference `(Δ_[c])^[n] f` of a meromorphic function
`f : ℂ → ℂ` has Nevanlinna order at most `nevanlinnaOrder f`. -/
theorem nevanlinnaOrder_fwdDiff_iter_le {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) (n : ℕ) :
    nevanlinnaOrder ((Δ_[c])^[n] f) ≤ nevanlinnaOrder f := by
  rw [← TauCeti.fwdDiffList_replicate]
  exact nevanlinnaOrder_fwdDiffList_le hf (List.replicate n c)

end OrderCalculus

/-! ### Section 3: Poisson--Jensen Inequality and Entire Growth Equivalence -/

section EntireEquivalence

/-- For an entire function `f : ℂ → ℂ`, the pole logarithmic counting function vanishes
identically: `logCounting f ⊤ r = 0`. -/
theorem logCounting_top_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (r : ℝ) :
    logCounting f ⊤ r = 0 := by
  have hf_an : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  rw [logCounting_top, negPart_eq_zero.mpr hf_an.divisor_nonneg, map_zero, Pi.zero_apply]

/-- For an entire function `f : ℂ → ℂ`, the Nevanlinna characteristic at `⊤` coincides identically
with the proximity function: `characteristic f ⊤ r = proximity f ⊤ r`. -/
theorem characteristic_top_eq_proximity_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (r : ℝ) :
    characteristic f ⊤ r = proximity f ⊤ r := by
  change proximity f ⊤ r + logCounting f ⊤ r = proximity f ⊤ r
  rw [logCounting_top_of_differentiable hf r, add_zero]

private lemma log_norm_sub_le_planarPoissonIntegral {u w : ℂ} {R : ℝ}
    (hu : ‖u‖ ≤ R) (hw : ‖w‖ < R) (hwu : w ≠ u) :
    log ‖w - u‖ ≤ TauCeti.planarPoissonIntegral (fun z ↦ log ‖z - u‖) 0 R w := by
  have hR : 0 < R := (norm_nonneg w).trans_lt hw
  have habsR : |R| = R := abs_of_pos hR
  have hw_ball : w ∈ ball (0 : ℂ) R := by simpa using hw
  rcases hu.eq_or_lt with hu_eq | hu_lt
  · have hu_sphere : u ∈ sphere (0 : ℂ) R := by simpa using hu_eq
    rw [TauCeti.planarPoissonIntegral_def,
      circleAverage_poissonKernel_smul_log₀ hu_sphere hw_ball]
  · let q : ℂ → ℂ := fun z ↦ ((R : ℂ) ^ 2 - conj u * z) / (R : ℂ)
    have hq_an : AnalyticOnNhd ℂ q (closedBall 0 R) := by
      intro z _
      change AnalyticAt ℂ (fun z ↦ ((R : ℂ) ^ 2 - conj u * z) * ((R : ℂ))⁻¹) z
      fun_prop
    have hq_ne : ∀ z ∈ closedBall (0 : ℂ) R, q z ≠ 0 := fun z hz ↦ by
      have hzR : ‖z‖ ≤ R := by simpa using hz
      have hlt : ‖conj u * z‖ < ‖((R : ℂ) ^ 2)‖ := by
        rw [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, norm_eq_abs, habsR]
        calc ‖u‖ * ‖z‖ ≤ ‖u‖ * R := by gcongr
          _ < R * R := by gcongr
          _ = R ^ 2 := (sq R).symm
      exact div_ne_zero (fun h0 ↦ lt_irrefl _ (sub_eq_zero.mp h0 ▸ hlt))
        (Complex.ofReal_ne_zero.mpr hR.ne')
    have hharm : HarmonicOnNhd (fun z ↦ log ‖q z‖) (closedBall 0 R) :=
      fun z hz ↦ (hq_an z hz).harmonicAt_log_norm (hq_ne z hz)
    have hsphere_eq : Set.EqOn (fun z ↦ log ‖z - u‖) (fun z ↦ log ‖q z‖) (sphere 0 |R|) := by
      intro z hz
      have hz_norm : ‖z‖ = R := by simpa [habsR] using hz
      have hzz : (R : ℂ) ^ 2 = z * conj z := by rw [mul_comm, Complex.conj_mul', hz_norm]
      have hnum : (R : ℂ) ^ 2 - conj u * z = z * conj (z - u) := by rw [hzz, map_sub]; ring
      have hzq : ‖q z‖ = ‖z - u‖ := by
        dsimp only [q]
        rw [hnum, norm_div, norm_mul, RCLike.norm_conj, hz_norm, Complex.norm_real, norm_eq_abs,
          habsR, mul_div_cancel_left₀ _ hR.ne']
      dsimp only; rw [hzq]
    rw [TauCeti.planarPoissonIntegral_congr_sphere hsphere_eq, TauCeti.planarPoissonIntegral_def,
      hharm.circleAverage_poissonKernel_smul hw_ball]
    apply log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hwu))
    have hsq_le : ‖w - u‖ ^ 2 ≤ ‖q w‖ ^ 2 := by
      dsimp only [q]
      rw [norm_div, Complex.norm_real, norm_eq_abs, habsR, div_pow, le_div_iff₀ (sq_pos_of_pos hR)]
      have hu2 : u.re * u.re + u.im * u.im < R ^ 2 := by
        have h1 : ‖u‖ ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg u), habsR])
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
      have hw2 : w.re * w.re + w.im * w.im < R ^ 2 := by
        have h1 : ‖w‖ ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg w), habsR])
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [mul_pos (sub_pos.mpr hu2) (sub_pos.mpr hw2)]
    have habs_le := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs_le

private lemma planarPoissonIntegral_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℝ)
    {c w : ℂ} {R : ℝ} (hF : ∀ i ∈ s, CircleIntegrable (F i) c R) (hw : w ∉ sphere c |R|) :
    TauCeti.planarPoissonIntegral (fun z ↦ ∑ i ∈ s, F i z) c R w =
      ∑ i ∈ s, TauCeti.planarPoissonIntegral (F i) c R w := by
  have hK := TauCeti.continuousOn_poissonKernel (c := c) hw
  simp only [TauCeti.planarPoissonIntegral_def]
  convert circleAverage_fun_sum fun i hi ↦ (hF i hi).continuousOn_smul hK using 2
  ext z
  simp [Finset.mul_sum]

/-- **Poisson--Jensen interior maximum inequality (proximity form)**: for every entire function
`f : ℂ → ℂ`, every `w : ℂ`, and every radius `R > ‖w‖`,
`log⁺ ‖f w‖ ≤ ((R + ‖w‖) / (R - ‖w‖)) * proximity f ⊤ R`. -/
theorem posLog_norm_le_proximity_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (w : ℂ) {R : ℝ} (hwR : ‖w‖ < R) :
    posLog ‖f w‖ ≤ (R + ‖w‖) / (R - ‖w‖) * proximity f ⊤ R := by
  have hR : 0 < R := (norm_nonneg w).trans_lt hwR
  have habsR : |R| = R := abs_of_pos hR
  have hfac_nonneg : 0 ≤ (R + ‖w‖) / (R - ‖w‖) :=
    div_nonneg (by linarith [norm_nonneg w]) (sub_nonneg.mpr hwR.le)
  rcases le_or_gt ‖f w‖ 1 with hfw_le | hfw_gt
  · rw [(posLog_eq_zero_iff _).mpr (by rwa [abs_of_nonneg (norm_nonneg _)])]
    exact mul_nonneg hfac_nonneg (proximity_nonneg (f := f) (a := ⊤) R)
  · have hfw_ne : f w ≠ 0 := fun h0 ↦ by simp only [h0, norm_zero] at hfw_gt; linarith
    have hf_an_univ : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
    have hf_mero : Meromorphic f := fun z ↦ (hf_an_univ z trivial).meromorphicAt
    let CB := closedBall (0 : ℂ) |R|
    have hf_an : AnalyticOnNhd ℂ f CB := hf_an_univ.mono (subset_univ _)
    have hw_CB : w ∈ CB := by rw [mem_closedBall_zero_iff, habsR]; exact hwR.le
    have hw_ball : w ∈ ball (0 : ℂ) R := by simpa using hwR
    have hw_ball_abs : w ∈ ball (0 : ℂ) |R| := by simpa [habsR] using hwR
    have hw_not_sphere : w ∉ sphere (0 : ℂ) |R| :=
      Set.disjoint_right.mp sphere_disjoint_ball hw_ball_abs
    have hfw_ord0 : meromorphicOrderAt f w = 0 := by
      rw [(hf_an w hw_CB).meromorphicOrderAt_eq,
        (hf_an w hw_CB).analyticOrderAt_eq_zero.mpr hfw_ne]; simp
    have hord_ne_top : ∀ u : CB, meromorphicOrderAt f u ≠ ⊤ := by
      rw [← hf_an.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
        ⟨nonempty_closedBall.mpr (abs_nonneg R), (convex_closedBall 0 |R|).isPreconnected⟩]
      exact ⟨⟨w, hw_CB⟩, by rw [hfw_ord0]; exact WithTop.zero_ne_top⟩
    have hD_fin := (divisor f CB).finiteSupport (isCompact_closedBall 0 |R|)
    obtain ⟨g, hg_an, hg_ne, hfg_cod⟩ :=
      hf_an.meromorphicOn.extract_zeros_poles hord_ne_top hD_fin
    have hw_acc : AccPt w (𝓟 CB) := accPt_iff_frequently_nhdsNE.mpr <| compl_notMem <|
      mem_nhdsWithin.mpr
        ⟨ball 0 |R|, isOpen_ball, hw_ball_abs, fun _ hx ↦ ball_subset_closedBall hx.1⟩
    have hlog_fw : log ‖f w‖ = ∑ᶠ u, (divisor f CB u : ℝ) * log ‖w - u‖ + log ‖g w‖ := by
      have htrail := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt_extract_zeros_poles
        hD_fin hw_CB hw_acc (hf_an.meromorphicOn w hw_CB) (hg_an w hw_CB) (hg_ne ⟨w, hw_CB⟩)
        hfg_cod
      rwa [(hf_an w hw_CB).meromorphicTrailingCoeffAt_of_ne_zero hfw_ne] at htrail
    have hlog_f_cod := MeromorphicOn.extract_zeros_poles_log hg_ne hfg_cod
    have hpoisson_congr : TauCeti.planarPoissonIntegral (fun z ↦ log ‖f z‖) 0 R w =
        TauCeti.planarPoissonIntegral
          (∑ᶠ u, ((divisor f CB u : ℝ) * log ‖· - u‖) + fun z ↦ log ‖g z‖) 0 R w := by
      rw [TauCeti.planarPoissonIntegral_def, TauCeti.planarPoissonIntegral_def]
      refine circleAverage_congr_codiscreteWithin ?_ hR.ne'
      filter_upwards [codiscreteWithin_mono sphere_subset_closedBall hlog_f_cod] with z hz
      exact congr_arg (poissonKernel 0 w z * ·) hz
    have hg_an_R : AnalyticOnNhd ℂ g (closedBall 0 R) := by simpa [CB, habsR] using hg_an
    have hg_harm : HarmonicOnNhd (fun z ↦ log ‖g z‖) (closedBall 0 R) :=
      fun z hz ↦ (hg_an_R z hz).harmonicAt_log_norm (hg_ne ⟨z, by simpa [CB, habsR] using hz⟩)
    have hpoisson_g : TauCeti.planarPoissonIntegral (fun z ↦ log ‖g z‖) 0 R w = log ‖g w‖ := by
      rw [TauCeti.planarPoissonIntegral_def]
      exact hg_harm.circleAverage_poissonKernel_smul hw_ball
    have hsum_int : CircleIntegrable (∑ᶠ u, ((divisor f CB u : ℝ) * log ‖· - u‖)) 0 R := by
      fun_prop
    have hg_int : CircleIntegrable (fun z ↦ log ‖g z‖) 0 R :=
      (hg_an.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have hpoisson_split :
        TauCeti.planarPoissonIntegral
          (∑ᶠ u, ((divisor f CB u : ℝ) * log ‖· - u‖) + fun z ↦ log ‖g z‖) 0 R w =
          (∑ u ∈ hD_fin.toFinset, (divisor f CB u : ℝ) *
            TauCeti.planarPoissonIntegral (fun z ↦ log ‖z - u‖) 0 R w) + log ‖g w‖ := by
      rw [TauCeti.planarPoissonIntegral_add hsum_int hg_int hw_not_sphere, hpoisson_g]
      congr 1
      have hfin_eq : (∑ᶠ u, ((divisor f CB u : ℝ) * log ‖· - u‖)) =
          fun z ↦ ∑ u ∈ hD_fin.toFinset, (divisor f CB u : ℝ) * log ‖z - u‖ := by
        rw [finsum_eq_sum_of_support_subset _ (s := hD_fin.toFinset)]
        · ext z; simp
        · intro u hu
          exact Finset.mem_coe.mpr (hD_fin.mem_toFinset.mpr fun h0 ↦ hu (by ext z; simp [h0]))
      rw [hfin_eq, planarPoissonIntegral_sum hD_fin.toFinset _ _ hw_not_sphere]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        change TauCeti.planarPoissonIntegral ((divisor f CB u : ℝ) • fun z ↦ log ‖z - u‖) 0 R w = _
        rw [TauCeti.planarPoissonIntegral_smul, smul_eq_mul]
      · intro u _
        exact ((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
          ).const_mul _
    have hsum_w_le : ∑ᶠ u, (divisor f CB u : ℝ) * log ‖w - u‖ ≤
        ∑ u ∈ hD_fin.toFinset, (divisor f CB u : ℝ) *
          TauCeti.planarPoissonIntegral (fun z ↦ log ‖z - u‖) 0 R w := by
      rw [finsum_eq_sum_of_support_subset _ (s := hD_fin.toFinset) (fun u hu ↦
        Finset.mem_coe.mpr (hD_fin.mem_toFinset.mpr fun h0 ↦ hu (by simp [h0])))]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hu_supp : divisor f CB u ≠ 0 := hD_fin.mem_toFinset.mp hu
      have hu_norm : ‖u‖ ≤ R := by
        simpa [CB, habsR] using (divisor f CB).supportWithinDomain hu_supp
      have hwu : w ≠ u := by
        rintro rfl
        exact hu_supp (by rw [hf_an.meromorphicOn.divisor_apply hw_CB, hfw_ord0]; simp)
      exact mul_le_mul_of_nonneg_left (log_norm_sub_le_planarPoissonIntegral hu_norm hwR hwu)
        (Int.cast_nonneg (hf_an.divisor_nonneg u))
    have hlog_le_poisson : log ‖f w‖ ≤ TauCeti.planarPoissonIntegral (fun z ↦ log ‖f z‖) 0 R w := by
      rw [hlog_fw, hpoisson_congr, hpoisson_split]; linarith
    have hf_log_int := hf_mero.meromorphicOn.circleIntegrable_log_norm (c := 0) (R := R)
    have hf_posLog_int := hf_mero.meromorphicOn.circleIntegrable_posLog_norm (c := 0) (R := R)
    have hpoisson_le_posLog :
        TauCeti.planarPoissonIntegral (fun z ↦ log ‖f z‖) 0 R w ≤
          TauCeti.planarPoissonIntegral (fun z ↦ posLog ‖f z‖) 0 R w :=
      TauCeti.planarPoissonIntegral_mono hf_log_int hf_posLog_int hw_ball_abs fun z _ ↦ by
        rw [posLog]; exact le_max_right 0 _
    have hpoisson_le_prox :
        TauCeti.planarPoissonIntegral (fun z ↦ posLog ‖f z‖) 0 R w ≤
          (R + ‖w‖) / (R - ‖w‖) * proximity f ⊤ R := by
      rw [TauCeti.planarPoissonIntegral_def, proximity_top]
      have hsmul_int : CircleIntegrable (poissonKernel 0 w • fun z ↦ posLog ‖f z‖) 0 R :=
        hf_posLog_int.continuousOn_smul (TauCeti.continuousOn_poissonKernel hw_not_sphere)
      have havg_smul : circleAverage (fun z ↦ (R + ‖w‖) / (R - ‖w‖) * posLog ‖f z‖) 0 R =
          (R + ‖w‖) / (R - ‖w‖) * circleAverage (fun z ↦ posLog ‖f z‖) 0 R := by
        simpa [smul_eq_mul] using
          circleAverage_fun_smul (a := (R + ‖w‖) / (R - ‖w‖)) (f := fun z ↦ posLog ‖f z‖)
            (c := 0) (R := R)
      rw [← havg_smul]
      refine circleAverage_mono hsmul_int (hf_posLog_int.const_mul _) fun z hz ↦ ?_
      have hz_R : z ∈ sphere (0 : ℂ) R := by simpa [habsR] using hz
      have hK_le : poissonKernel 0 w z ≤ (R + ‖w‖) / (R - ‖w‖) := by
        rw [poissonKernel_eq_re_herglotzRieszKernel]
        simpa [herglotzRieszKernel_def] using re_herglotzRieszKernel_le hz_R hw_ball
      exact mul_le_mul_of_nonneg_right hK_le posLog_nonneg
    rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hfw_gt.le)]
    exact hlog_le_poisson.trans (hpoisson_le_posLog.trans hpoisson_le_prox)

/-- **Poisson--Jensen interior maximum inequality (characteristic form)**: for every entire
function `f : ℂ → ℂ`, every `w : ℂ`, and every radius `R > ‖w‖`,
`log⁺ ‖f w‖ ≤ ((R + ‖w‖) / (R - ‖w‖)) * characteristic f ⊤ R`. -/
theorem posLog_norm_le_characteristic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (w : ℂ) {R : ℝ} (hwR : ‖w‖ < R) :
    posLog ‖f w‖ ≤ (R + ‖w‖) / (R - ‖w‖) * characteristic f ⊤ R := by
  rw [characteristic_top_eq_proximity_of_differentiable hf R]
  exact posLog_norm_le_proximity_of_differentiable hf w hwR

/-- **Equivalence of Nevanlinna order and maximum-modulus order**: for every entire function
`f : ℂ → ℂ` and every non-negative exponent `0 ≤ σ`, `f` has Nevanlinna order at most `σ`
(`ValueDistribution.HasOrderLE f σ`) if and only if `f` has maximum-modulus order at most `σ`
(`TauCeti.OrderLE f σ`). -/
theorem hasOrderLE_iff_orderLE {f : ℂ → ℂ} (hf : Differentiable ℂ f) {σ : ℝ} (hσ : 0 ≤ σ) :
    HasOrderLE f σ ↔ TauCeti.OrderLE f σ := by
  rw [hasOrderLE_iff, TauCeti.orderLE_def]
  constructor
  · intro h σ' hσ'
    let σ'' := (σ + σ') / 2
    have hσσ'' : σ < σ'' := by dsimp [σ'']; linarith
    have hσ''σ' : σ'' < σ' := by dsimp [σ'']; linarith
    obtain ⟨M, _, hM⟩ := (h σ'' hσσ'').exists_pos
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hM.bound
    set R₀ := max 1 R₁
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
    have hbound : f =O[cobounded ℂ] fun w : ℂ ↦ exp ((3 * M * 2 ^ σ'') * ‖w‖ ^ σ'') := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_cobounded_le_norm R₀] with w hw
      have hw_pos : 0 < ‖w‖ := hR₀_pos.trans_le hw
      have h2w_ge_R₁ : R₁ ≤ 2 * ‖w‖ := (le_max_right 1 R₁).trans (hw.trans (by linarith))
      have h2w_ge_one : 1 ≤ 2 * ‖w‖ := (le_max_left 1 R₁).trans (hw.trans (by linarith))
      have hchar_le : characteristic f ⊤ (2 * ‖w‖) ≤ M * (2 * ‖w‖) ^ σ'' := by
        have hm := hR₁ (2 * ‖w‖) h2w_ge_R₁
        rwa [Real.norm_of_nonneg (characteristic_nonneg h2w_ge_one),
          Real.norm_of_nonneg (rpow_nonneg (by positivity) σ'')] at hm
      have hratio : (2 * ‖w‖ + ‖w‖) / (2 * ‖w‖ - ‖w‖) = 3 := by
        field_simp [hw_pos.ne']; ring
      have hpl := posLog_norm_le_characteristic_of_differentiable hf w (by linarith : ‖w‖ < 2 * ‖w‖)
      rw [hratio] at hpl
      have hpl_le : posLog ‖f w‖ ≤ (3 * M * 2 ^ σ'') * ‖w‖ ^ σ'' := calc
        posLog ‖f w‖ ≤ 3 * characteristic f ⊤ (2 * ‖w‖) := hpl
        _ ≤ 3 * (M * (2 * ‖w‖) ^ σ'') := by gcongr
        _ = (3 * M * 2 ^ σ'') * ‖w‖ ^ σ'' := by rw [mul_rpow (by norm_num) hw_pos.le]; ring
      have hnorm_le_exp : ‖f w‖ ≤ exp (posLog ‖f w‖) := by
        rcases le_or_gt ‖f w‖ 1 with h1 | h1
        · exact h1.trans (one_le_exp posLog_nonneg)
        · rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1.le),
            exp_log (zero_lt_one.trans h1)]
      rw [Real.norm_of_nonneg (exp_pos _).le, one_mul]
      exact hnorm_le_exp.trans (exp_le_exp.mpr hpl_le)
    exact hbound.trans (TauCeti.isBigO_exp_mul_norm_rpow (3 * M * 2 ^ σ'') hσ''σ')
  · intro h σ' hσ'
    let σ'' := (σ + σ') / 2
    have hσσ'' : σ < σ'' := by dsimp [σ'']; linarith
    have hσ''σ' : σ'' < σ' := by dsimp [σ'']; linarith
    have hσ'_pos : 0 < σ' := hσ.trans_lt hσ'
    obtain ⟨C, _, hC⟩ := (h σ'' hσσ'').exists_pos
    obtain ⟨R₁, -, hR₁⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hC.bound
    set C₀ := max C 1
    have hC₀_ge_one : 1 ≤ C₀ := le_max_right _ _
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge_one
    have hf_mero : Meromorphic f :=
      fun z ↦ ((hf.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
    refine IsBigO.of_bound (log C₀ + 1) ?_
    filter_upwards [eventually_ge_atTop (max 1 R₁)] with r hr
    have hr1 : 1 ≤ r := (le_max_left 1 R₁).trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hpt : ∀ z ∈ sphere (0 : ℂ) |r|, posLog ‖f z‖ ≤ log C₀ + r ^ σ'' := fun z hz ↦ by
      have hzr : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
      have hfz : ‖f z‖ ≤ C₀ * exp (r ^ σ'') := by
        have hb := hR₁ (((le_max_right 1 R₁).trans hr).trans_eq hzr.symm)
        rw [Real.norm_of_nonneg (exp_pos _).le, hzr] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (exp_pos _).le)
      rcases le_or_gt ‖f z‖ 1 with hle1 | hgt1
      · rw [(posLog_eq_zero_iff _).mpr (by rwa [abs_of_nonneg (norm_nonneg _)])]
        exact add_nonneg (log_nonneg hC₀_ge_one) (rpow_nonneg hr_pos.le σ'')
      · rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le)]
        calc log ‖f z‖ ≤ log (C₀ * exp (r ^ σ'')) := log_le_log (zero_lt_one.trans hgt1) hfz
          _ = log C₀ + r ^ σ'' := by rw [log_mul hC₀_pos.ne' (exp_pos _).ne', log_exp]
    have hprox_le : characteristic f ⊤ r ≤ log C₀ + r ^ σ'' := by
      rw [characteristic_top_eq_proximity_of_differentiable hf r, proximity_top]
      exact circleAverage_mono_on_of_le_circle
        hf_mero.meromorphicOn.circleIntegrable_posLog_norm hpt
    rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
      Real.norm_of_nonneg (rpow_nonneg hr_pos.le σ')]
    calc characteristic f ⊤ r ≤ log C₀ + r ^ σ'' := hprox_le
      _ ≤ log C₀ * r ^ σ' + r ^ σ' := add_le_add
          (le_mul_of_one_le_right (log_nonneg hC₀_ge_one) (one_le_rpow hr1 hσ'_pos.le))
          (rpow_le_rpow_of_exponent_le hr1 hσ''σ'.le)
      _ = (log C₀ + 1) * r ^ σ' := by ring

/-- An entire function `f : ℂ → ℂ` has finite Nevanlinna order if and only if it has finite
maximum-modulus order (`TauCeti.IsFiniteOrder f`). -/
theorem isFiniteNevanlinnaOrder_iff_isFiniteOrder {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    IsFiniteNevanlinnaOrder f ↔ TauCeti.IsFiniteOrder f := by
  rw [isFiniteNevanlinnaOrder_def]
  refine ⟨fun ⟨σ, hσ0, hσ⟩ ↦ ((hasOrderLE_iff_orderLE hf hσ0).mp hσ).isFiniteOrder, fun h ↦ ?_⟩
  obtain ⟨σ, hσ0, hσ⟩ := h.exists_nonneg
  exact ⟨σ, hσ0, (hasOrderLE_iff_orderLE hf hσ0).mpr hσ⟩

/-- Every complex polynomial `P : ℂ[X]` has Nevanlinna order `0`. -/
@[simp]
theorem nevanlinnaOrder_polynomial_eval (P : ℂ[X]) :
    nevanlinnaOrder P.eval = 0 := by
  have hP_diff : Differentiable ℂ P.eval := by
    have h : P.eval = fun z ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i := by
      ext z; exact P.eval_eq_sum_range z
    rw [h]; fun_prop
  rw [← nonpos_iff_eq_zero]
  exact (nevanlinnaOrder_le_coe_iff (σ := 0)).mpr
    ((hasOrderLE_iff_orderLE hP_diff le_rfl).mpr P.orderLE_eval)

/-- For every integer `1 ≤ n`, the entire function `z ↦ Complex.exp (z ^ n)` has Nevanlinna order
`n`. -/
theorem nevanlinnaOrder_cexp_pow {n : ℕ} (hn : 1 ≤ n) :
    nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (z ^ n)) = n := by
  set g : ℂ → ℂ := fun z ↦ Complex.exp (z ^ n)
  have hg : Differentiable ℂ g := by fun_prop
  have hn0 : n ≠ 0 := by omega
  have hle : nevanlinnaOrder g ≤ (n : ℝ≥0∞) := by
    have h1 : ((n : ℝ≥0) : ℝ≥0∞) = (n : ℝ≥0∞) := by simp
    rw [← h1, nevanlinnaOrder_le_coe_iff, NNReal.coe_natCast,
      hasOrderLE_iff_orderLE hg (Nat.cast_nonneg n), TauCeti.orderLE_cexp_pow_iff hn0]
  refine le_antisymm hle ?_
  lift nevanlinnaOrder g to ℝ≥0 using (hle.trans_lt (ENNReal.natCast_lt_top n)).ne with σ hσ
  have hord : TauCeti.OrderLE g (σ : ℝ) :=
    (hasOrderLE_iff_orderLE hg σ.coe_nonneg).mp (nevanlinnaOrder_le_coe_iff.mp hσ.ge)
  exact_mod_cast (TauCeti.orderLE_cexp_pow_iff hn0).mp hord

/-- The complex exponential `Complex.exp` has Nevanlinna order `1`. -/
@[simp]
theorem nevanlinnaOrder_cexp :
    nevanlinnaOrder Complex.exp = 1 := by
  simpa using nevanlinnaOrder_cexp_pow (n := 1) le_rfl

/-- For `0 ≤ σ`, `Complex.exp` has Nevanlinna order at most `σ` if and only if `1 ≤ σ` (providing
non-trivial positive and negative witnesses for `HasOrderLE` at `σ = 1` and `σ = 0`). -/
theorem hasOrderLE_cexp_iff {σ : ℝ} (hσ : 0 ≤ σ) :
    HasOrderLE Complex.exp σ ↔ 1 ≤ σ := by
  rw [hasOrderLE_iff_orderLE Complex.differentiable_exp hσ, TauCeti.orderLE_cexp_iff]

/-- The complex exponential `Complex.exp` has finite Nevanlinna order. -/
theorem isFiniteNevanlinnaOrder_cexp :
    IsFiniteNevanlinnaOrder Complex.exp :=
  (isFiniteNevanlinnaOrder_iff_isFiniteOrder Complex.differentiable_exp).mpr
    TauCeti.isFiniteOrder_cexp

/-- The iterated exponential `Complex.exp ∘ Complex.exp` does not have finite Nevanlinna order. -/
theorem not_isFiniteNevanlinnaOrder_cexp_comp_cexp :
    ¬ IsFiniteNevanlinnaOrder (Complex.exp ∘ Complex.exp) := by
  rw [isFiniteNevanlinnaOrder_iff_isFiniteOrder (by fun_prop)]
  exact TauCeti.not_isFiniteOrder_cexp_cexp

/-- The iterated exponential `Complex.exp ∘ Complex.exp` has infinite Nevanlinna order (`⊤`). -/
@[simp]
theorem nevanlinnaOrder_cexp_comp_cexp :
    nevanlinnaOrder (Complex.exp ∘ Complex.exp) = ⊤ :=
  nevanlinnaOrder_eq_top_iff.mpr not_isFiniteNevanlinnaOrder_cexp_comp_cexp

end EntireEquivalence

/-! ### Section 4: Yanagihara's Autonomous Difference Malmquist Theorem -/

section Yanagihara

/-- **Yanagihara's autonomous difference Malmquist theorem (infinite-order obstruction)**: if
`P, Q : ℂ[X]` are nonzero coprime polynomials with `2 ≤ max P.natDegree Q.natDegree` and
`f : ℂ → ℂ` is a meromorphic function that is not codiscretely constant and satisfies
`f (z + c) = P.eval (f z) / Q.eval (f z)` outside a discrete subset of `ℂ`, then `f` does not have
finite Nevanlinna order. -/
theorem not_isFiniteNevanlinnaOrder_of_autonomous_rat_diff {c : ℂ} {P Q : ℂ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q)
    (hd : 2 ≤ max P.natDegree Q.natDegree) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (heq : (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] fun z ↦ P.eval (f z) / Q.eval (f z)) :
    ¬ IsFiniteNevanlinnaOrder f := by
  rw [isFiniteNevanlinnaOrder_def]
  rintro ⟨σ, hσ0, hσ⟩
  let d : ℝ := ((max P.natDegree Q.natDegree : ℕ) : ℝ)
  have hd_ge_two : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_gt_one : 1 < d := by linarith
  have hd_pos : 0 < d := by linarith
  have hO := isBigO_characteristic_polynomial_div_comp_sub_of_coprime hP hQ hcop hf hne
  obtain ⟨C₁, hC₁_pos, hC₁_ev⟩ := hO.exists_pos
  set lam : ℝ := d ^ ((1 : ℝ) / (2 * (σ + 1)))
  have hlam : 1 < lam := one_lt_rpow hd_gt_one (by positivity)
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hlam_pow_lt : lam ^ (σ + 1) < d := by
    have hmul : lam ^ (σ + 1) = d ^ ((1 : ℝ) / 2) := by
      rw [← rpow_mul hd_pos.le]; congr 1
      have hne1 : σ + 1 ≠ 0 := by linarith
      field_simp [hne1]
    rw [hmul]
    exact (rpow_lt_rpow_of_exponent_lt hd_gt_one (by norm_num)).trans_eq (rpow_one d)
  obtain ⟨C₂, hC₂_nonneg, hC₂_ev⟩ := exists_characteristic_shift_top_eventuallyLE hf c hlam
  have hstep_ev : ∀ᶠ r in atTop,
      d * characteristic f ⊤ r ≤ characteristic f ⊤ (lam * r) + (C₁ + C₂) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hC₁_ev.bound, hC₂_ev] with r hr1 h1 h2
    have hcongr := characteristic_congr_codiscrete heq (by linarith : r ≠ 0) (a := ⊤)
    rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one, ← Nat.cast_max] at h1
    change |characteristic (fun z ↦ P.eval (f z) / Q.eval (f z)) ⊤ r -
      d * characteristic f ⊤ r| ≤ C₁ at h1
    rw [← hcongr] at h1
    linarith [(abs_le.mp h1).1]
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hstep_ev
  set R₂ := max 1 R₀
  set M := (C₁ + C₂) / (d - 1)
  have hM_nonneg : 0 ≤ M := div_nonneg (by positivity) (by linarith)
  have hM_eq : (d - 1) * M = C₁ + C₂ := mul_div_cancel₀ _ (by linarith)
  have hstep : ∀ r ≥ R₂,
      d * (characteristic f ⊤ r - M) ≤ characteristic f ⊤ (lam * r) - M :=
    fun r hr ↦ by linarith [hR₀ r ((le_max_right 1 R₀).trans hr)]
  obtain ⟨r₁, hr₁_R₂, hr₁_gt⟩ := ((eventually_ge_atTop R₂).and
    ((tendsto_characteristic_top_atTop hf hne).eventually_gt_atTop M)).exists
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans_le ((le_max_left 1 R₀).trans hr₁_R₂)
  set α := characteristic f ⊤ r₁ - M
  have hα_pos : 0 < α := sub_pos.mpr hr₁_gt
  have hind : ∀ k : ℕ, d ^ k * α ≤ characteristic f ⊤ (lam ^ k * r₁) - M := fun k ↦ by
    induction k with
    | zero => simp [α]
    | succ k ih =>
      have hk_ge : R₂ ≤ lam ^ k * r₁ :=
        hr₁_R₂.trans ((one_mul r₁).symm.le.trans
          (mul_le_mul_of_nonneg_right (one_le_pow₀ hlam.le) hr₁_pos.le))
      rw [pow_succ' d k, pow_succ' lam k, mul_assoc d (d ^ k) α, mul_assoc lam (lam ^ k) r₁]
      exact (mul_le_mul_of_nonneg_left ih hd_pos.le).trans (hstep (lam ^ k * r₁) hk_ge)
  rw [hasOrderLE_iff] at hσ
  obtain ⟨B, _, hB_ev⟩ := (hσ (σ + 1) (by linarith)).exists_pos
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.mp hB_ev.bound
  have htend_rk : Tendsto (fun k : ℕ ↦ lam ^ k * r₁) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const hr₁_pos
  set q := d / lam ^ (σ + 1)
  have hlam_rpow_pos : 0 < lam ^ (σ + 1) := rpow_pos_of_pos hlam_pos (σ + 1)
  have htend_q : Tendsto (fun k : ℕ ↦ q ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hlam_rpow_pos).mpr hlam_pow_lt)
  obtain ⟨k, hk_R₃, hk_q⟩ := ((htend_rk.eventually_ge_atTop (max 1 R₃)).and
    (htend_q.eventually_gt_atTop (B * r₁ ^ (σ + 1) / α))).exists
  have hrk_ge_one : 1 ≤ lam ^ k * r₁ := (le_max_left 1 R₃).trans hk_R₃
  have hupper_k : characteristic f ⊤ (lam ^ k * r₁) ≤
      (B * r₁ ^ (σ + 1)) * (lam ^ (σ + 1)) ^ k := by
    have hb := hR₃ (lam ^ k * r₁) ((le_max_right 1 R₃).trans hk_R₃)
    rw [Real.norm_of_nonneg (characteristic_nonneg hrk_ge_one),
      Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hrk_ge_one) (σ + 1))] at hb
    have hpow_eq : (lam ^ k * r₁) ^ (σ + 1) = r₁ ^ (σ + 1) * (lam ^ (σ + 1)) ^ k := by
      rw [mul_rpow (pow_nonneg hlam_pos.le k) hr₁_pos.le, ← rpow_natCast lam k,
        ← rpow_mul hlam_pos.le, mul_comm (k : ℝ) (σ + 1), rpow_mul hlam_pos.le, rpow_natCast,
        mul_comm]
    rwa [hpow_eq, ← mul_assoc] at hb
  have hcomb : d ^ k * α ≤ (B * r₁ ^ (σ + 1)) * (lam ^ (σ + 1)) ^ k :=
    (by linarith [hind k] : d ^ k * α ≤ characteristic f ⊤ (lam ^ k * r₁)).trans hupper_k
  have hqk_le : q ^ k ≤ B * r₁ ^ (σ + 1) / α := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hlam_rpow_pos k) hα_pos]; linarith
  exact not_lt_of_ge hqk_le hk_q

/-- **Yanagihara's autonomous difference Malmquist theorem (`ℝ≥0∞` form)**: if `P, Q : ℂ[X]` are
nonzero coprime polynomials with `2 ≤ max P.natDegree Q.natDegree` and `f : ℂ → ℂ` is a
meromorphic function that is not codiscretely constant and satisfies
`f (z + c) = P.eval (f z) / Q.eval (f z)` codiscretely, then `nevanlinnaOrder f = ⊤`. -/
theorem nevanlinnaOrder_eq_top_of_autonomous_rat_diff {c : ℂ} {P Q : ℂ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q)
    (hd : 2 ≤ max P.natDegree Q.natDegree) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (heq : (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] fun z ↦ P.eval (f z) / Q.eval (f z)) :
    nevanlinnaOrder f = ⊤ :=
  nevanlinnaOrder_eq_top_iff.mpr
    (not_isFiniteNevanlinnaOrder_of_autonomous_rat_diff hP hQ hcop hd hf hne heq)

/-- **Difference Riccati degree reduction**: every finite-Nevanlinna-order meromorphic solution
`f : ℂ → ℂ` of `f (z + c) = P.eval (f z) / Q.eval (f z)` (outside a discrete subset of `ℂ`) that
is not codiscretely constant, with `P, Q : ℂ[X]` nonzero and coprime, satisfies
`max P.natDegree Q.natDegree ≤ 1`. -/
theorem max_natDegree_le_one_of_isFiniteNevanlinnaOrder {c : ℂ} {P Q : ℂ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (heq : (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] fun z ↦ P.eval (f z) / Q.eval (f z))
    (hfin : IsFiniteNevanlinnaOrder f) :
    max P.natDegree Q.natDegree ≤ 1 := by
  by_contra! hgt
  exact not_isFiniteNevanlinnaOrder_of_autonomous_rat_diff hP hQ hcop hgt hf hne heq hfin

/-- `ℝ≥0∞` version of the difference Riccati degree reduction: if `nevanlinnaOrder f < ⊤` under
the hypotheses of Yanagihara's theorem, then `max P.natDegree Q.natDegree ≤ 1`. -/
theorem max_natDegree_le_one_of_nevanlinnaOrder_lt_top {c : ℂ} {P Q : ℂ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (heq : (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] fun z ↦ P.eval (f z) / Q.eval (f z))
    (hlt : nevanlinnaOrder f < ⊤) :
    max P.natDegree Q.natDegree ≤ 1 :=
  max_natDegree_le_one_of_isFiniteNevanlinnaOrder hP hQ hcop hf hne heq
    (nevanlinnaOrder_lt_top_iff.mp hlt)

/-! #### Sharpness Witnesses -/

private lemma not_eventuallyEq_codiscrete_const_of_continuous {f : ℂ → ℂ} (hf : Continuous f)
    {z₁ z₂ : ℂ} (hne : f z₁ ≠ f z₂) :
    ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  have heval : ∀ z : ℂ, f z = w := fun z ↦
    ((hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp
      (mem_codiscrete_iff_forall_mem_nhdsNE.mp hw z)).eq_of_nhds
  exact hne ((heval z₁).trans (heval z₂).symm)

/-- Degree-`2` autonomous difference equation satisfied everywhere on `ℂ` by
`z ↦ Complex.exp (Complex.exp ((Real.log 2 : ℂ) * z))`: shifting by `1` squares the function. -/
theorem cexp_cexp_log_two_add_one (z : ℂ) :
    Complex.exp (Complex.exp ((Real.log 2 : ℂ) * (z + 1))) =
      Complex.exp (Complex.exp ((Real.log 2 : ℂ) * z)) ^ 2 := by
  have h1 : (Real.log 2 : ℂ) * (z + 1) = (Real.log 2 : ℂ) * z + (Real.log 2 : ℂ) := by ring
  have h2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have h3 : Complex.exp ((Real.log 2 : ℂ) * (z + 1)) =
      Complex.exp ((Real.log 2 : ℂ) * z) + Complex.exp ((Real.log 2 : ℂ) * z) := by
    rw [h1, Complex.exp_add, h2]; ring
  rw [h3, Complex.exp_add, sq]

/-- The entire witness `z ↦ Complex.exp (Complex.exp ((Real.log 2 : ℂ) * z))` is not codiscretely
constant on `ℂ`. -/
theorem not_eventuallyEq_codiscrete_const_cexp_cexp_log_two :
    ¬ ∃ w : ℂ,
      (fun z : ℂ ↦ Complex.exp (Complex.exp ((Real.log 2 : ℂ) * z))) =ᶠ[codiscrete ℂ]
        fun _ ↦ w := by
  set f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp ((Real.log 2 : ℂ) * z))
  refine not_eventuallyEq_codiscrete_const_of_continuous (by fun_prop) (z₁ := 0) (z₂ := 1)
    fun h01 ↦ ?_
  have hf0 : f 0 = Complex.exp ((1 : ℝ) : ℂ) := by simp [f]
  have hf1 : f 1 = Complex.exp ((2 : ℝ) : ℂ) := by
    dsimp only [f]; rw [mul_one, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  rw [hf0, hf1] at h01
  have hre := congr_arg Complex.re h01
  rw [Complex.exp_ofReal_re, Complex.exp_ofReal_re] at hre
  exact (Real.exp_strictMono (by norm_num : (1 : ℝ) < 2)).ne hre

/-- Sharpness witness for Yanagihara's theorem at degree `2`: the entire nonconstant function
`z ↦ Complex.exp (Complex.exp ((Real.log 2 : ℂ) * z))` satisfies `f (z + 1) = f z ^ 2` everywhere
on `ℂ` and has infinite Nevanlinna order (`nevanlinnaOrder f = ⊤`). -/
theorem nevanlinnaOrder_cexp_cexp_log_two :
    nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (Complex.exp ((Real.log 2 : ℂ) * z))) = ⊤ := by
  set f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp ((Real.log 2 : ℂ) * z))
  have hf_diff : Differentiable ℂ f := by fun_prop
  have hf_mero : Meromorphic f :=
    fun z ↦ ((hf_diff.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  have hP : (X ^ 2 : ℂ[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  have hQ : (1 : ℂ[X]) ≠ 0 := one_ne_zero
  have hd : 2 ≤ max (X ^ 2 : ℂ[X]).natDegree (1 : ℂ[X]).natDegree := by simp
  have heq : (fun z ↦ f (z + 1)) =ᶠ[codiscrete ℂ]
      fun z ↦ (X ^ 2 : ℂ[X]).eval (f z) / (1 : ℂ[X]).eval (f z) := by
    filter_upwards with z
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, div_one]
    exact cexp_cexp_log_two_add_one z
  exact nevanlinnaOrder_eq_top_of_autonomous_rat_diff hP hQ isCoprime_one_right hd hf_mero
    not_eventuallyEq_codiscrete_const_cexp_cexp_log_two heq

/-- Degree-`1` autonomous difference equation satisfied everywhere on `ℂ` by `Complex.exp` (which
has finite Nevanlinna order `1` by `nevanlinnaOrder_cexp`): `exp (z + 1) = exp 1 * exp z`. -/
theorem cexp_add_one_eq_mul (z : ℂ) :
    Complex.exp (z + 1) = Complex.exp 1 * Complex.exp z := by
  rw [Complex.exp_add, mul_comm]

/-- `Complex.exp` is not codiscretely constant on `ℂ` (confirming sharpness of the degree bound
`max P.natDegree Q.natDegree ≤ 1` in Yanagihara's theorem). -/
theorem not_eventuallyEq_codiscrete_const_cexp :
    ¬ ∃ w : ℂ, Complex.exp =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  refine not_eventuallyEq_codiscrete_const_of_continuous Complex.continuous_exp (z₁ := 0) (z₂ := 1)
    fun h01 ↦ ?_
  have hre := congr_arg Complex.re h01
  have h1 : (Complex.exp 1).re = Real.exp 1 := by simpa using Complex.exp_ofReal_re 1
  rw [Complex.exp_zero, Complex.one_re, h1] at hre
  have hgt : (1 : ℝ) < Real.exp 1 := by simp
  linarith

end Yanagihara

end ValueDistribution
