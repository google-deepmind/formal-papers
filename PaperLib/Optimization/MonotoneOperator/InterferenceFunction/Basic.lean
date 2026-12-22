/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MonotoneOperator.StandardInterference
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Standard Interference Functions and Max-Min SINR Power Balancing

This module develops Yates's framework of standard and strict standard interference functions on
nonnegative power vectors together with existence, balanced characterization, and uniqueness for
box-constrained max-min SINR power control, and bridges to `Optimization.IsStandardInterference` on
finite nonempty index types.

## Main definitions

- `PaperLib.Optimization.InterferenceFunction.IsStandardInterference`: positive, coordinatewise
  monotone, and strictly sub-homogeneous interference maps on the nonnegative orthant.
- `PaperLib.Optimization.InterferenceFunction.IsStrictStandardInterference`: standard interference
  functions satisfying strict coordinatewise monotonicity.
- `IsStrictStandardInterference.toIsStandardInterference`: every strict standard interference
  function is a standard interference function.
- `PaperLib.Optimization.InterferenceFunction.powerBox`: the feasible power box
  `{q | ∀ k, 0 ≤ q k ∧ q k ≤ pMax k}` bounded by `pMax`.
- `PaperLib.Optimization.InterferenceFunction.sinr`: the per-user signal-to-interference-plus-noise
  ratio `q k / I q k`.
- `PaperLib.Optimization.InterferenceFunction.minSinr`: the worst-case SINR across a finite
  nonempty user index set.

## Main results

- `PaperLib.Optimization.InterferenceFunction.IsStandardInterference.toOptimization`,
  `PaperLib.Optimization.InterferenceFunction.IsStandardInterference.ofOptimization`,
  `PaperLib.Optimization.InterferenceFunction.isStandardInterference_iff_optimization`: bridge
  between `PaperLib.Optimization.InterferenceFunction.IsStandardInterference` and
  `Optimization.IsStandardInterference` on finite nonempty index types.
- `PaperLib.Optimization.InterferenceFunction.IsStandardInterference.lt_smul_of_pos_of_lt_one`,
  `PaperLib.Optimization.InterferenceFunction.IsStandardInterference.le_smul_of_pos_of_le_one`:
  reverse sub-homogeneity on `(0, 1]` for standard interference functions.
- `PaperLib.Optimization.InterferenceFunction.IsStandardInterference.of_attained_iInf`,
  `PaperLib.Optimization.InterferenceFunction.IsStrictStandardInterference.of_attained_iInf`:
  closure of (strict) standard interference functions under attained pointwise infima.
- `PaperLib.Optimization.InterferenceFunction.isCompact_powerBox`,
  `PaperLib.Optimization.InterferenceFunction.nonempty_powerBox`,
  `PaperLib.Optimization.InterferenceFunction.pMax_mem_powerBox`,
  `PaperLib.Optimization.InterferenceFunction.continuousOn_minSinr`: compactness and nonemptiness
  of `powerBox pMax` and continuity of `minSinr I`.
- `PaperLib.Optimization.InterferenceFunction.exists_isMaxOn_minSinr`,
  `PaperLib.Optimization.InterferenceFunction.pos_of_isMaxOn_minSinr`: existence and strict
  positivity of box-constrained max-min SINR optima.
- `PaperLib.Optimization.InterferenceFunction.isMaxOn_minSinr_of_balanced`,
  `PaperLib.Optimization.InterferenceFunction.isMaxOn_minSinr_iff_balanced`: sufficiency and
  characterization of max-min SINR maximizers via balanced SINR and power-ceiling saturation.
- `PaperLib.Optimization.InterferenceFunction.unique_isMaxOn_minSinr`: uniqueness of the max-min
  SINR optimal power vector for strict standard interference functions.
- `PaperLib.Optimization.InterferenceFunction.exists_fin2_linear_standardInterference_balanced`,
  `PaperLib.Optimization.InterferenceFunction.exists_non_strict_standardInterference_nonunique_max`:
  two-user linear witness and decoupled non-uniqueness counterexample.

## References

- R. D. Yates, *A framework for uplink power control in cellular radio systems*, IEEE Journal on
  Selected Areas in Communications 13(7), 1341–1347, 1995. `doi:10.1109/49.414651`
- H.-S. Jo, C. Mun, J. Moon, and J.-G. Yook, *Interference mitigation using uplink power control
  for two-tier femtocell networks*, IEEE Transactions on Wireless Communications 8(10), 4906–4910,
  2009. `doi:10.1109/twc.2009.080457`
- J. Zhang, Y. Jiang, P. Li, F. Zheng, and X. You, *Energy efficient power allocation in massive
  MIMO systems based on standard interference function*, 2016 IEEE 83rd Vehicular Technology
  Conference (VTC Spring), 1–6, 2016. `doi:10.1109/vtcspring.2016.7504223`
- U. Krause, *Positive Dynamical Systems in Discrete Time: Theory, Models, and Applications*,
  De Gruyter Studies in Mathematics 62, De Gruyter, 2015. `doi:10.1515/9783110365696`
* Manijeh Bashar, Kanapathippillai Cumanan, Alister G. Burr, Merouane Debbah, Hien Quoc Ngo,
  *Enhanced Max-Min SINR for Uplink Cell-Free Massive MIMO Systems*, arXiv:1801.10188 (2018)
  (source licensed under CC0 1.0).

## Tags

interference function, standard interference function, power control, max-min SINR, monotone
operator
-/

public section

open Filter Set Topology

namespace PaperLib.Optimization.InterferenceFunction

/-! ### Standard and strict standard interference functions -/

section Definitions

/-- A standard interference function `I : (ι → ℝ) → (ι → ℝ)` on the nonnegative orthant:
strictly positive on nonnegative power vectors, coordinatewise monotone on the nonnegative
orthant, and strictly sub-homogeneous under scaling by factors `α > 1`. -/
class IsStandardInterference {ι : Type*} (I : (ι → ℝ) → (ι → ℝ)) : Prop where
  pos : ∀ q : ι → ℝ, (∀ k, 0 ≤ q k) → ∀ k, 0 < I q k
  mono : ∀ q q' : ι → ℝ, (∀ k, 0 ≤ q k) → (∀ k, q k ≤ q' k) → ∀ k, I q k ≤ I q' k
  strictScalable :
    ∀ q : ι → ℝ, (∀ k, 0 ≤ q k) → ∀ α : ℝ, 1 < α → ∀ k, I (α • q) k < α * I q k

/-- A strict standard interference function `I : (ι → ℝ) → (ι → ℝ)` on the nonnegative orthant:
strictly positive on nonnegative power vectors, strictly coordinatewise monotone whenever
`0 ≤ q ≤ q'` with `q j < q' j` for some index `j`, and strictly sub-homogeneous for `α > 1`. -/
class IsStrictStandardInterference {ι : Type*} (I : (ι → ℝ) → (ι → ℝ)) : Prop where
  pos : ∀ q : ι → ℝ, (∀ k, 0 ≤ q k) → ∀ k, 0 < I q k
  strictMono :
    ∀ q q' : ι → ℝ, (∀ k, 0 ≤ q k) → (∀ k, q k ≤ q' k) → ∀ j, q j < q' j → ∀ k, I q k < I q' k
  strictScalable :
    ∀ q : ι → ℝ, (∀ k, 0 ≤ q k) → ∀ α : ℝ, 1 < α → ∀ k, I (α • q) k < α * I q k

/-- Every strict standard interference function is a standard interference function. -/
instance (priority := 100) IsStrictStandardInterference.toIsStandardInterference
    {ι : Type*} (I : (ι → ℝ) → (ι → ℝ)) [h : IsStrictStandardInterference I] :
    IsStandardInterference I where
  pos := h.pos
  mono q q' hq hqq' k := by
    by_cases heq : q = q'
    · subst heq
      exact le_rfl
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp heq
      exact le_of_lt (h.strictMono q q' hq hqq' j (lt_of_le_of_ne (hqq' j) hj) k)
  strictScalable := h.strictScalable

/-- Coerce a `PaperLib.Optimization.InterferenceFunction.IsStandardInterference` function on a
finite nonempty index type to `Optimization.IsStandardInterference`. -/
theorem IsStandardInterference.toOptimization
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : IsStandardInterference I) :
    _root_.Optimization.IsStandardInterference I where
  pos := hI.pos
  mono q₁ q₂ hq₂ hle k := hI.mono q₂ q₁ hq₂ hle k
  scalable q c hq hc k := hI.strictScalable q hq c hc k

/-- Construct a `PaperLib.Optimization.InterferenceFunction.IsStandardInterference` witness from
an `Optimization.IsStandardInterference` witness. -/
theorem IsStandardInterference.ofOptimization
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} (hI : _root_.Optimization.IsStandardInterference I) :
    IsStandardInterference I where
  pos := hI.pos
  mono q q' hq hqq' k := hI.mono q' q hq hqq' k
  strictScalable q hq α hα k := hI.scalable q α hq hα k

/-- Equivalence between `PaperLib.Optimization.InterferenceFunction.IsStandardInterference` and
`Optimization.IsStandardInterference` on finite nonempty index types. -/
theorem isStandardInterference_iff_optimization
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : (ι → ℝ) → (ι → ℝ)) :
    IsStandardInterference I ↔ _root_.Optimization.IsStandardInterference I :=
  ⟨fun hI ↦ hI.toOptimization, fun hI ↦ IsStandardInterference.ofOptimization hI⟩

/-- Strict sub-homogeneity reverses under scaling by `β ∈ (0, 1)`: `β * I q k < I (β • q) k`. -/
theorem IsStandardInterference.lt_smul_of_pos_of_lt_one
    {ι : Type*} {I : (ι → ℝ) → (ι → ℝ)} [hI : IsStandardInterference I]
    {q : ι → ℝ} (hq : ∀ k, 0 ≤ q k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (k : ι) :
    β * I q k < I (β • q) k := by
  have hα : 1 < β⁻¹ := (one_lt_inv₀ hβ0).mpr hβ1
  have hβq : ∀ j, 0 ≤ (β • q) j := fun j ↦ mul_nonneg (le_of_lt hβ0) (hq j)
  have hsc := hI.strictScalable (β • q) hβq β⁻¹ hα k
  have hsmul : β⁻¹ • (β • q) = q := by
    ext j
    simp [smul_eq_mul, inv_mul_cancel_left₀ hβ0.ne']
  rw [hsmul] at hsc
  calc
    β * I q k < β * (β⁻¹ * I (β • q) k) := mul_lt_mul_of_pos_left hsc hβ0
    _ = I (β • q) k := mul_inv_cancel_left₀ hβ0.ne' (I (β • q) k)

/-- Non-strict sub-homogeneity reverses under scaling by `β ∈ (0, 1]`: `β * I q k ≤ I (β • q) k`. -/
theorem IsStandardInterference.le_smul_of_pos_of_le_one
    {ι : Type*} {I : (ι → ℝ) → (ι → ℝ)} [hI : IsStandardInterference I]
    {q : ι → ℝ} (hq : ∀ k, 0 ≤ q k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : ι) :
    β * I q k ≤ I (β • q) k := by
  rcases eq_or_lt_of_le hβ1 with rfl | hlt
  · simp
  · exact le_of_lt (hI.lt_smul_of_pos_of_lt_one hq hβ0 hlt k)

private theorem bddBelow_range_of_isStandardInterference
    {ι Θ : Type*} (J : Θ → (ι → ℝ) → (ι → ℝ)) [hJ : ∀ θ, IsStandardInterference (J θ)]
    {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (k : ι) :
    BddBelow (Set.range (fun θ ↦ J θ q k)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact le_of_lt ((hJ θ).pos q hq k)⟩

/-- Any pointwise infimum of standard interference functions that is attained at each `(q, k)` with
`q ≥ 0` is itself a standard interference function. -/
theorem IsStandardInterference.of_attained_iInf
    {ι Θ : Type*} (J : Θ → (ι → ℝ) → (ι → ℝ)) [hJ : ∀ θ, IsStandardInterference (J θ)]
    (I : (ι → ℝ) → (ι → ℝ))
    (hI : ∀ q : ι → ℝ, (∀ j, 0 ≤ q j) → ∀ k, I q k = ⨅ θ, J θ q k)
    (hatt : ∀ q : ι → ℝ, (∀ j, 0 ≤ q j) → ∀ k, ∃ θ, J θ q k = I q k) :
    IsStandardInterference I where
  pos q hq k := by
    obtain ⟨θ, hθ⟩ := hatt q hq k
    rw [← hθ]
    exact (hJ θ).pos q hq k
  mono q q' hq hqq' k := by
    obtain ⟨θ', hθ'⟩ := hatt q' (fun j ↦ le_trans (hq j) (hqq' j)) k
    rw [hI q hq k, ← hθ']
    exact le_trans (ciInf_le (bddBelow_range_of_isStandardInterference J hq k) θ')
      ((hJ θ').mono q q' hq hqq' k)
  strictScalable q hq α hα k := by
    obtain ⟨θ, hθ⟩ := hatt q hq k
    have hαq : ∀ j, 0 ≤ (α • q) j := fun j ↦ mul_nonneg (by linarith) (hq j)
    rw [hI (α • q) hαq k, ← hθ]
    exact lt_of_le_of_lt (ciInf_le (bddBelow_range_of_isStandardInterference J hαq k) θ)
      ((hJ θ).strictScalable q hq α hα k)

/-- Any pointwise infimum of strict standard interference functions that is attained at each
`(q, k)` with `q ≥ 0` is itself a strict standard interference function. -/
theorem IsStrictStandardInterference.of_attained_iInf
    {ι Θ : Type*} (J : Θ → (ι → ℝ) → (ι → ℝ)) [hJ : ∀ θ, IsStrictStandardInterference (J θ)]
    (I : (ι → ℝ) → (ι → ℝ))
    (hI : ∀ q : ι → ℝ, (∀ j, 0 ≤ q j) → ∀ k, I q k = ⨅ θ, J θ q k)
    (hatt : ∀ q : ι → ℝ, (∀ j, 0 ≤ q j) → ∀ k, ∃ θ, J θ q k = I q k) :
    IsStrictStandardInterference I where
  pos q hq k := by
    obtain ⟨θ, hθ⟩ := hatt q hq k
    rw [← hθ]
    exact (hJ θ).pos q hq k
  strictMono q q' hq hqq' j hj k := by
    obtain ⟨θ', hθ'⟩ := hatt q' (fun i ↦ le_trans (hq i) (hqq' i)) k
    rw [hI q hq k, ← hθ']
    exact lt_of_le_of_lt (ciInf_le (bddBelow_range_of_isStandardInterference J hq k) θ')
      ((hJ θ').strictMono q q' hq hqq' j hj k)
  strictScalable q hq α hα k := by
    obtain ⟨θ, hθ⟩ := hatt q hq k
    have hαq : ∀ j, 0 ≤ (α • q) j := fun j ↦ mul_nonneg (by linarith) (hq j)
    rw [hI (α • q) hαq k, ← hθ]
    exact lt_of_le_of_lt (ciInf_le (bddBelow_range_of_isStandardInterference J hαq k) θ)
      ((hJ θ).strictScalable q hq α hα k)

end Definitions

/-! ### Feasible power box, SINR, and worst-case SINR -/

section PowerBoxAndSinr

/-- The feasible power box `{q | ∀ k, 0 ≤ q k ∧ q k ≤ pMax k}` bounded by `pMax`. -/
def powerBox {ι : Type*} (pMax : ι → ℝ) : Set (ι → ℝ) :=
  {q | ∀ k, 0 ≤ q k ∧ q k ≤ pMax k}

/-- Definitional equality for `PaperLib.Optimization.InterferenceFunction.powerBox`. -/
theorem powerBox_def {ι : Type*} (pMax : ι → ℝ) :
    powerBox pMax = {q | ∀ k, 0 ≤ q k ∧ q k ≤ pMax k} := by rfl

@[grind =]
theorem mem_powerBox_iff {ι : Type*} {pMax : ι → ℝ} {q : ι → ℝ} :
    q ∈ powerBox pMax ↔ ∀ k, 0 ≤ q k ∧ q k ≤ pMax k := by rfl

/-- Every vector in `powerBox pMax` is coordinatewise nonnegative. -/
theorem nonneg_of_mem_powerBox {ι : Type*} {pMax : ι → ℝ} {q : ι → ℝ}
    (hq : q ∈ powerBox pMax) (k : ι) : 0 ≤ q k :=
  (hq k).1

/-- The feasible power box `powerBox pMax` is compact in the product topology. -/
theorem isCompact_powerBox {ι : Type*} (pMax : ι → ℝ) :
    IsCompact (powerBox pMax) := by
  have heq : powerBox pMax = Set.univ.pi (fun k ↦ Set.Icc (0 : ℝ) (pMax k)) := by
    ext q
    simp only [powerBox_def, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    rfl
  rw [heq]
  exact isCompact_univ_pi (fun k ↦ isCompact_Icc)

/-- When `0 ≤ pMax k` for all `k`, the zero vector witnesses nonemptiness of `powerBox pMax`. -/
theorem nonempty_powerBox {ι : Type*} {pMax : ι → ℝ} (hpMax : ∀ k, 0 ≤ pMax k) :
    (powerBox pMax).Nonempty :=
  ⟨0, fun k ↦ ⟨le_rfl, hpMax k⟩⟩

/-- When `0 ≤ pMax k` for all `k`, the upper bound vector `pMax` lies in `powerBox pMax`. -/
theorem pMax_mem_powerBox {ι : Type*} {pMax : ι → ℝ} (hpMax : ∀ k, 0 ≤ pMax k) :
    pMax ∈ powerBox pMax :=
  fun k ↦ ⟨hpMax k, le_rfl⟩

/-- The signal-to-interference-plus-noise ratio `q k / I q k` of user `k` at power vector `q`. -/
noncomputable def sinr {ι : Type*} (I : (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) (k : ι) : ℝ :=
  q k / I q k

/-- Definitional equality for `PaperLib.Optimization.InterferenceFunction.sinr`. -/
theorem sinr_def {ι : Type*} (I : (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) (k : ι) :
    sinr I q k = q k / I q k := by rfl

@[grind =]
theorem sinr_apply {ι : Type*} (I : (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) (k : ι) :
    sinr I q k = q k / I q k := by rfl

/-- The minimum SINR across all users `k : ι` at power vector `q`. -/
noncomputable def minSinr {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ sinr I q k)

/-- Definitional equality for `PaperLib.Optimization.InterferenceFunction.minSinr`. -/
theorem minSinr_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) :
    minSinr I q = Finset.univ.inf' Finset.univ_nonempty (fun k ↦ sinr I q k) := by rfl

/-- The worst-case SINR is at most each individual user's SINR. -/
theorem minSinr_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) (k : ι) :
    minSinr I q ≤ sinr I q k :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- A threshold `t` is at most `minSinr I q` iff it is at most `sinr I q k` for every `k`. -/
theorem le_minSinr_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) (t : ℝ) :
    t ≤ minSinr I q ↔ ∀ k, t ≤ sinr I q k := by
  rw [minSinr_def, Finset.le_inf'_iff]
  simp

/-- A threshold `t` is strictly below `minSinr I q` iff it is strictly below `sinr I q k` for
every `k`. -/
theorem lt_minSinr_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) (t : ℝ) :
    t < minSinr I q ↔ ∀ k, t < sinr I q k := by
  rw [minSinr_def, Finset.lt_inf'_iff]
  simp

/-- If `I` is a standard interference function that is continuous on `powerBox pMax`, then
`minSinr I` is continuous on `powerBox pMax`. -/
theorem continuousOn_minSinr {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} [hI : IsStandardInterference I]
    {pMax : ι → ℝ} (hcont : ContinuousOn I (powerBox pMax)) :
    ContinuousOn (minSinr I) (powerBox pMax) := by
  change ContinuousOn
    (fun q : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ sinr I q k))
    (powerBox pMax)
  refine ContinuousOn.finset_inf'_apply Finset.univ_nonempty (fun k _ ↦ ?_)
  have hnum : ContinuousOn (fun q : ι → ℝ ↦ q k) (powerBox pMax) :=
    (continuous_apply k).continuousOn
  have hden : ContinuousOn (fun q : ι → ℝ ↦ I q k) (powerBox pMax) :=
    (continuous_apply k).comp_continuousOn hcont
  refine hnum.div hden (fun q hq ↦ ?_)
  exact (hI.pos q (nonneg_of_mem_powerBox hq) k).ne'

end PowerBoxAndSinr

/-! ### Max-min SINR balancing: existence, balancedness, and uniqueness -/

section MaxMinBalancing

/-- A continuous standard interference function attains a global maximum of `minSinr I` on
`powerBox pMax` whenever `0 ≤ pMax k` for all `k`. -/
theorem exists_isMaxOn_minSinr {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : (ι → ℝ) → (ι → ℝ)) [IsStandardInterference I]
    {pMax : ι → ℝ} (hpMax : ∀ k, 0 ≤ pMax k) (hcont : ContinuousOn I (powerBox pMax)) :
    ∃ qStar ∈ powerBox pMax, IsMaxOn (minSinr I) (powerBox pMax) qStar :=
  (isCompact_powerBox pMax).exists_isMaxOn (nonempty_powerBox hpMax) (continuousOn_minSinr hcont)

/-- When `0 < pMax k` for all `k`, any maximizer `qStar ∈ powerBox pMax` of `minSinr I` achieves a
strictly positive worst-case SINR and has strictly positive coordinates. -/
theorem pos_of_isMaxOn_minSinr {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} [hI : IsStandardInterference I]
    {pMax : ι → ℝ} (hpMax : ∀ k, 0 < pMax k)
    {qStar : ι → ℝ} (hq : qStar ∈ powerBox pMax)
    (hmax : IsMaxOn (minSinr I) (powerBox pMax) qStar) :
    0 < minSinr I qStar ∧ ∀ k, 0 < qStar k := by
  have hpMax_nonneg : ∀ k, 0 ≤ pMax k := fun k ↦ le_of_lt (hpMax k)
  have hmin_pos : 0 < minSinr I pMax := by
    rw [lt_minSinr_iff]
    intro k
    exact div_pos (hpMax k) (hI.pos pMax hpMax_nonneg k)
  have hq_pos : 0 < minSinr I qStar :=
    lt_of_lt_of_le hmin_pos (hmax (pMax_mem_powerBox hpMax_nonneg))
  refine ⟨hq_pos, fun k ↦ ?_⟩
  have hk_le : minSinr I qStar ≤ qStar k / I qStar k := minSinr_le I qStar k
  have hIk_pos : 0 < I qStar k := hI.pos qStar (nonneg_of_mem_powerBox hq) k
  have hmul : minSinr I qStar * I qStar k ≤ qStar k := (le_div_iff₀ hIk_pos).mp hk_le
  exact lt_of_lt_of_le (mul_pos hq_pos hIk_pos) hmul

/-- Any balanced power vector `qStar ∈ powerBox pMax` satisfying `qStar k = tStar * I qStar k` for
all `k` with `0 < tStar` and saturating `qStar k₀ = pMax k₀` at some index `k₀` is a global
maximizer of `minSinr I` on `powerBox pMax` with optimal value `tStar`. -/
theorem isMaxOn_minSinr_of_balanced {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} [hI : IsStandardInterference I]
    {pMax : ι → ℝ} {qStar : ι → ℝ} (hq : qStar ∈ powerBox pMax)
    {tStar : ℝ} (ht : 0 < tStar) (hbal : ∀ k, qStar k = tStar * I qStar k)
    (hsat : ∃ k₀, qStar k₀ = pMax k₀) :
    IsMaxOn (minSinr I) (powerBox pMax) qStar ∧ minSinr I qStar = tStar := by
  have hmin_eq : minSinr I qStar = tStar := by
    apply le_antisymm
    · obtain ⟨k₀, _⟩ := hsat
      have hIk₀ : 0 < I qStar k₀ := hI.pos qStar (nonneg_of_mem_powerBox hq) k₀
      calc
        minSinr I qStar ≤ sinr I qStar k₀ := minSinr_le I qStar k₀
        _ = (tStar * I qStar k₀) / I qStar k₀ := by rw [sinr_apply, hbal k₀]
        _ = tStar := mul_div_cancel_right₀ tStar hIk₀.ne'
    · rw [le_minSinr_iff]
      intro k
      have hIk : 0 < I qStar k := hI.pos qStar (nonneg_of_mem_powerBox hq) k
      rw [sinr_apply, hbal k, mul_div_cancel_right₀ tStar hIk.ne']
  refine ⟨fun q hq_mem ↦ ?_, hmin_eq⟩
  rw [hmin_eq]
  by_contra hle
  have hlt : tStar < minSinr I q := lt_of_not_ge hle
  rw [lt_minSinr_iff] at hlt
  have hq_pos : ∀ k, 0 < q k := by
    intro k
    have hIk : 0 < I q k := hI.pos q (nonneg_of_mem_powerBox hq_mem) k
    have hmul : tStar * I q k < q k := (lt_div_iff₀ hIk).mp (hlt k)
    exact lt_trans (mul_pos ht hIk) hmul
  have hqStar_pos : ∀ k, 0 < qStar k := by
    intro k
    rw [hbal k]
    exact mul_pos ht (hI.pos qStar (nonneg_of_mem_powerBox hq) k)
  obtain ⟨k₁, _, hk₁_min⟩ :=
    Finset.exists_min_image Finset.univ (fun k ↦ q k / qStar k) Finset.univ_nonempty
  set β : ℝ := q k₁ / qStar k₁
  have hβ_pos : 0 < β := div_pos (hq_pos k₁) (hqStar_pos k₁)
  have hβ_le_mul : ∀ k, β * qStar k ≤ q k := by
    intro k
    exact (le_div_iff₀ (hqStar_pos k)).mp (hk₁_min k (Finset.mem_univ k))
  have hβ_eq : β * qStar k₁ = q k₁ := div_mul_cancel₀ (q k₁) (hqStar_pos k₁).ne'
  obtain ⟨k₀, hk₀⟩ := hsat
  have hβ_le_one : β ≤ 1 := by
    have hk₀_le : β ≤ q k₀ / qStar k₀ := hk₁_min k₀ (Finset.mem_univ k₀)
    have hpMax₀_pos : 0 < pMax k₀ := hk₀ ▸ hqStar_pos k₀
    rw [hk₀] at hk₀_le
    exact le_trans hk₀_le ((div_le_one hpMax₀_pos).mpr (hq_mem k₀).2)
  have hsc : β * I qStar k₁ ≤ I (β • qStar) k₁ :=
    hI.le_smul_of_pos_of_le_one (nonneg_of_mem_powerBox hq) hβ_pos hβ_le_one k₁
  have hmono : I (β • qStar) k₁ ≤ I q k₁ :=
    hI.mono (β • qStar) q (fun j ↦ mul_nonneg (le_of_lt hβ_pos) (hq j).1) hβ_le_mul k₁
  have hIk₁ : 0 < I q k₁ := hI.pos q (nonneg_of_mem_powerBox hq_mem) k₁
  have hlt_k₁ : tStar * I q k₁ < q k₁ := (lt_div_iff₀ hIk₁).mp (hlt k₁)
  have hchain : q k₁ ≤ tStar * I q k₁ := by
    calc
      q k₁ = β * qStar k₁ := hβ_eq.symm
      _ = β * (tStar * I qStar k₁) := by rw [hbal k₁]
      _ = tStar * (β * I qStar k₁) := by ring
      _ ≤ tStar * I (β • qStar) k₁ := mul_le_mul_of_nonneg_left hsc (le_of_lt ht)
      _ ≤ tStar * I q k₁ := mul_le_mul_of_nonneg_left hmono (le_of_lt ht)
  exact lt_irrefl (q k₁) (lt_of_le_of_lt hchain hlt_k₁)

/-- For a strict standard interference function with strictly positive power bounds `pMax`, a
feasible power vector `qStar ∈ powerBox pMax` maximizes `minSinr I` on `powerBox pMax` with value
`tStar` if and only if `0 < tStar`, `qStar k = tStar * I qStar k` for all `k`, and at least one
coordinate saturates `qStar k₀ = pMax k₀`. -/
theorem isMaxOn_minSinr_iff_balanced {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} [hI : IsStrictStandardInterference I]
    {pMax : ι → ℝ} (hpMax : ∀ k, 0 < pMax k)
    {qStar : ι → ℝ} (hq : qStar ∈ powerBox pMax) {tStar : ℝ} :
    (IsMaxOn (minSinr I) (powerBox pMax) qStar ∧ minSinr I qStar = tStar) ↔
      0 < tStar ∧ (∀ k, qStar k = tStar * I qStar k) ∧ (∃ k₀, qStar k₀ = pMax k₀) := by
  refine ⟨?_, fun ⟨ht, hbal, hsat⟩ ↦ isMaxOn_minSinr_of_balanced hq ht hbal hsat⟩
  rintro ⟨hmax, rfl⟩
  obtain ⟨ht_pos, hq_pos⟩ := pos_of_isMaxOn_minSinr hpMax hq hmax
  refine ⟨ht_pos, ?_, ?_⟩
  · intro k
    have hIk : 0 < I qStar k := hI.pos qStar (nonneg_of_mem_powerBox hq) k
    have hle : minSinr I qStar * I qStar k ≤ qStar k :=
      (le_div_iff₀ hIk).mp (minSinr_le I qStar k)
    by_contra! hne
    have hlt : minSinr I qStar * I qStar k < qStar k := lt_of_le_of_ne hle hne.symm
    classical
    let mid : ℝ := (minSinr I qStar * I qStar k + qStar k) / 2
    have hmid_gt : minSinr I qStar * I qStar k < mid := by dsimp [mid]; linarith
    have hmid_lt : mid < qStar k := by dsimp [mid]; linarith
    have hmid_pos : 0 < mid := lt_trans (mul_pos ht_pos hIk) hmid_gt
    let q' : ι → ℝ := fun j ↦ if j = k then mid else qStar j
    have hq'_mem : q' ∈ powerBox pMax := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        simp only [q', ↓reduceIte]
        exact ⟨le_of_lt hmid_pos, le_trans (le_of_lt hmid_lt) (hq j).2⟩
      · simp only [q', hjk, ↓reduceIte]
        exact hq j
    have hq'_le : ∀ j, q' j ≤ qStar j := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        simp only [q', ↓reduceIte]
        exact le_of_lt hmid_lt
      · simp only [q', hjk, ↓reduceIte, le_rfl]
    have hq'_lt_k : q' k < qStar k := by
      simp only [q', ↓reduceIte]
      exact hmid_lt
    have hmin_lt : minSinr I qStar < minSinr I q' := by
      rw [lt_minSinr_iff]
      intro j
      have hIj' : 0 < I q' j := hI.pos q' (nonneg_of_mem_powerBox hq'_mem) j
      rw [sinr_apply, lt_div_iff₀ hIj']
      by_cases hjk : j = k
      · subst hjk
        have hmono : I q' j ≤ I qStar j :=
          IsStandardInterference.mono q' qStar (nonneg_of_mem_powerBox hq'_mem) hq'_le j
        have hmul_le : minSinr I qStar * I q' j ≤ minSinr I qStar * I qStar j :=
          mul_le_mul_of_nonneg_left hmono (le_of_lt ht_pos)
        simp only [q', ↓reduceIte]
        exact lt_of_le_of_lt hmul_le hmid_gt
      · have hsmono : I q' j < I qStar j :=
          hI.strictMono q' qStar (nonneg_of_mem_powerBox hq'_mem) hq'_le k hq'_lt_k j
        have hIj : 0 < I qStar j := hI.pos qStar (nonneg_of_mem_powerBox hq) j
        have hle_j : minSinr I qStar * I qStar j ≤ qStar j :=
          (le_div_iff₀ hIj).mp (minSinr_le I qStar j)
        simp only [q', hjk, ↓reduceIte]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hsmono ht_pos) hle_j
    exact lt_irrefl (minSinr I qStar) (lt_of_lt_of_le hmin_lt (hmax hq'_mem))
  · by_contra! hnosat
    have hstrict_lt : ∀ k, qStar k < pMax k :=
      fun k ↦ lt_of_le_of_ne (hq k).2 (hnosat k)
    obtain ⟨k₁, _, hk₁_min⟩ :=
      Finset.exists_min_image Finset.univ (fun k ↦ pMax k / qStar k) Finset.univ_nonempty
    set α : ℝ := pMax k₁ / qStar k₁
    have hα_gt_one : 1 < α := (one_lt_div (hq_pos k₁)).mpr (hstrict_lt k₁)
    have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt_one
    have hα_mem : α • qStar ∈ powerBox pMax := by
      intro k
      refine ⟨mul_nonneg (le_of_lt hα_pos) (hq k).1, ?_⟩
      exact (le_div_iff₀ (hq_pos k)).mp (hk₁_min k (Finset.mem_univ k))
    have hmin_lt : minSinr I qStar < minSinr I (α • qStar) := by
      rw [lt_minSinr_iff]
      intro k
      have hIαk : 0 < I (α • qStar) k := hI.pos (α • qStar) (nonneg_of_mem_powerBox hα_mem) k
      have hIk : 0 < I qStar k := hI.pos qStar (nonneg_of_mem_powerBox hq) k
      have hle_k : minSinr I qStar * I qStar k ≤ qStar k :=
        (le_div_iff₀ hIk).mp (minSinr_le I qStar k)
      have hsc := hI.strictScalable qStar (nonneg_of_mem_powerBox hq) α hα_gt_one k
      rw [sinr_apply, lt_div_iff₀ hIαk, Pi.smul_apply, smul_eq_mul]
      calc
        minSinr I qStar * I (α • qStar) k
          < minSinr I qStar * (α * I qStar k) := mul_lt_mul_of_pos_left hsc ht_pos
        _ = α * (minSinr I qStar * I qStar k) := by ring
        _ ≤ α * qStar k := mul_le_mul_of_nonneg_left hle_k (le_of_lt hα_pos)
    exact lt_irrefl (minSinr I qStar) (lt_of_lt_of_le hmin_lt (hmax hα_mem))

/-- For a strict standard interference function with strictly positive power bounds `pMax`, the
global maximizer of `minSinr I` on `powerBox pMax` is unique. -/
theorem unique_isMaxOn_minSinr {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : (ι → ℝ) → (ι → ℝ)} [hI : IsStrictStandardInterference I]
    {pMax : ι → ℝ} (hpMax : ∀ k, 0 < pMax k)
    {q₁ q₂ : ι → ℝ} (hq₁ : q₁ ∈ powerBox pMax) (hq₂ : q₂ ∈ powerBox pMax)
    (hmax₁ : IsMaxOn (minSinr I) (powerBox pMax) q₁)
    (hmax₂ : IsMaxOn (minSinr I) (powerBox pMax) q₂) :
    q₁ = q₂ := by
  set tStar : ℝ := minSinr I q₁
  have ht₂ : minSinr I q₂ = tStar := le_antisymm (hmax₁ hq₂) (hmax₂ hq₁)
  obtain ⟨ht_pos, hbal₁, ⟨k₁, hk₁⟩⟩ :=
    (isMaxOn_minSinr_iff_balanced hpMax hq₁).mp ⟨hmax₁, rfl⟩
  obtain ⟨_, hbal₂, _⟩ :=
    (isMaxOn_minSinr_iff_balanced hpMax hq₂).mp ⟨hmax₂, ht₂⟩
  have hq₁_pos : ∀ k, 0 < q₁ k := (pos_of_isMaxOn_minSinr hpMax hq₁ hmax₁).2
  have hq₂_pos : ∀ k, 0 < q₂ k := (pos_of_isMaxOn_minSinr hpMax hq₂ hmax₂).2
  by_contra hne
  obtain ⟨kStar, _, hkStar_min⟩ :=
    Finset.exists_min_image Finset.univ (fun k ↦ q₂ k / q₁ k) Finset.univ_nonempty
  set β : ℝ := q₂ kStar / q₁ kStar
  have hβ_pos : 0 < β := div_pos (hq₂_pos kStar) (hq₁_pos kStar)
  have hβ_le_mul : ∀ k, β * q₁ k ≤ q₂ k :=
    fun k ↦ (le_div_iff₀ (hq₁_pos k)).mp (hkStar_min k (Finset.mem_univ k))
  have hβ_eq : β * q₁ kStar = q₂ kStar := div_mul_cancel₀ (q₂ kStar) (hq₁_pos kStar).ne'
  have hβ_le_one : β ≤ 1 := by
    have hk₁_le : β ≤ q₂ k₁ / q₁ k₁ := hkStar_min k₁ (Finset.mem_univ k₁)
    rw [hk₁] at hk₁_le
    exact le_trans hk₁_le ((div_le_one (hpMax k₁)).mpr (hq₂ k₁).2)
  rcases eq_or_lt_of_le hβ_le_one with hβ_one | hβ_lt_one
  · have hle_all : ∀ k, q₁ k ≤ q₂ k := by
      intro k
      have h := hβ_le_mul k
      rwa [hβ_one, one_mul] at h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hj_lt : q₁ j < q₂ j := lt_of_le_of_ne (hle_all j) hj
    have hsmono : I q₁ k₁ < I q₂ k₁ :=
      hI.strictMono q₁ q₂ (nonneg_of_mem_powerBox hq₁) hle_all j hj_lt k₁
    have hlt_k₁ : q₁ k₁ < q₂ k₁ := by
      rw [hbal₁ k₁, hbal₂ k₁]
      exact mul_lt_mul_of_pos_left hsmono ht_pos
    have hle_k₁ : q₂ k₁ ≤ q₁ k₁ := hk₁ ▸ (hq₂ k₁).2
    exact lt_irrefl (q₁ k₁) (lt_of_lt_of_le hlt_k₁ hle_k₁)
  · have hsc : β * I q₁ kStar < I (β • q₁) kStar :=
      IsStandardInterference.lt_smul_of_pos_of_lt_one
        (nonneg_of_mem_powerBox hq₁) hβ_pos hβ_lt_one kStar
    have hmono : I (β • q₁) kStar ≤ I q₂ kStar :=
      IsStandardInterference.mono (β • q₁) q₂
        (fun j ↦ mul_nonneg (le_of_lt hβ_pos) (hq₁ j).1) hβ_le_mul kStar
    have hlt_kStar : q₂ kStar < q₂ kStar := by
      calc
        q₂ kStar = β * q₁ kStar := hβ_eq.symm
        _ = β * (tStar * I q₁ kStar) := by rw [hbal₁ kStar]
        _ = tStar * (β * I q₁ kStar) := by ring
        _ < tStar * I (β • q₁) kStar := mul_lt_mul_of_pos_left hsc ht_pos
        _ ≤ tStar * I q₂ kStar := mul_le_mul_of_nonneg_left hmono (le_of_lt ht_pos)
        _ = q₂ kStar := (hbal₂ kStar).symm
    exact lt_irrefl (q₂ kStar) hlt_kStar

end MaxMinBalancing

/-! ### Concrete witnesses and non-uniqueness counterexample -/

section Witnesses

private noncomputable def fin2LinearInterf (q : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => 2 + q 0 + q 1
  | 1 => 1 + (1 / 2) * q 0 + (1 / 2) * q 1

private theorem isStrictStandardInterference_fin2LinearInterf :
    IsStrictStandardInterference fin2LinearInterf where
  pos q hq k := by
    fin_cases k <;> simp only [fin2LinearInterf]
    · have h0 := hq 0; have h1 := hq 1; linarith
    · have h0 := hq 0; have h1 := hq 1; linarith
  strictMono q q' _hq hqq' j hj k := by
    have h0 : q 0 ≤ q' 0 := hqq' 0
    have h1 : q 1 ≤ q' 1 := hqq' 1
    have hlt : q 0 < q' 0 ∨ q 1 < q' 1 := by
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj
    fin_cases k <;> simp only [fin2LinearInterf]
    · rcases hlt with h0lt | h1lt <;> linarith
    · rcases hlt with h0lt | h1lt <;> linarith
  strictScalable q _hq α hα k := by
    fin_cases k <;> simp only [fin2LinearInterf, Pi.smul_apply, smul_eq_mul] <;> nlinarith

/-- Concrete `Fin 2` linear interference system with asymmetric power bounds `pMax = ![2, 3]`
where the unique max-min SINR optimal vector `qStar = ![2, 1]` saturates user `0` while keeping
user `1` strictly below its ceiling, achieving optimal SINR `2 / 5`. -/
theorem exists_fin2_linear_standardInterference_balanced :
    ∃ (I : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (pMax qStar : Fin 2 → ℝ) (tStar : ℝ),
      IsStrictStandardInterference I ∧
      ContinuousOn I (powerBox pMax) ∧
      (∀ k, 0 < pMax k) ∧
      qStar ∈ powerBox pMax ∧
      IsMaxOn (minSinr I) (powerBox pMax) qStar ∧
      minSinr I qStar = tStar ∧
      (∀ q ∈ powerBox pMax, IsMaxOn (minSinr I) (powerBox pMax) q → q = qStar) := by
  let pMax : Fin 2 → ℝ := ![2, 3]
  let qStar : Fin 2 → ℝ := ![2, 1]
  have hqStar : qStar ∈ powerBox pMax := by
    intro k
    fin_cases k <;> simp [pMax, qStar]
  have hbal : ∀ k, qStar k = (2 / 5) * fin2LinearInterf qStar k := by
    intro k
    fin_cases k <;> simp [fin2LinearInterf, qStar] <;> norm_num
  have hsat : ∃ k₀, qStar k₀ = pMax k₀ := ⟨0, by simp [pMax, qStar]⟩
  obtain ⟨hmaxStar, hminStar⟩ :=
    @isMaxOn_minSinr_of_balanced _ _ _ _
      isStrictStandardInterference_fin2LinearInterf.toIsStandardInterference
      pMax qStar hqStar (2 / 5) (by norm_num) hbal hsat
  refine ⟨fin2LinearInterf, pMax, qStar, 2 / 5, isStrictStandardInterference_fin2LinearInterf,
    ?_, ?_, hqStar, hmaxStar, hminStar, ?_⟩
  · refine continuousOn_pi.mpr (fun k ↦ ?_)
    fin_cases k
    · change ContinuousOn (fun q : Fin 2 → ℝ ↦ 2 + q 0 + q 1) (powerBox pMax)
      exact ((continuous_const.add (continuous_apply 0)).add (continuous_apply 1)).continuousOn
    · change ContinuousOn (fun q : Fin 2 → ℝ ↦ 1 + (1 / 2) * q 0 + (1 / 2) * q 1)
        (powerBox pMax)
      exact ((continuous_const.add (continuous_const.mul (continuous_apply 0))).add
        (continuous_const.mul (continuous_apply 1))).continuousOn
  · intro k
    fin_cases k <;> simp [pMax]
  · intro q hq hmax
    have hpMax : ∀ k, 0 < pMax k := fun k ↦ by fin_cases k <;> simp [pMax]
    exact @unique_isMaxOn_minSinr _ _ _ _ isStrictStandardInterference_fin2LinearInterf
      pMax hpMax q qStar hq hqStar hmax hmaxStar

private noncomputable def decoupledSelfInterf (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k ↦ 1 + q k

private theorem isStandardInterference_decoupledSelfInterf :
    IsStandardInterference decoupledSelfInterf := by
  have heq : decoupledSelfInterf =
      _root_.Optimization.affineInterference
        (fun i j : Fin 2 ↦ if i = j then 1 else 0) (fun _ ↦ 1) := by
    ext q k
    simp [decoupledSelfInterf, _root_.Optimization.affineInterference_apply, add_comm]
  rw [heq]
  exact IsStandardInterference.ofOptimization
    (_root_.Optimization.isStandardInterference_affineInterference
      (fun i j ↦ by split_ifs <;> norm_num) (fun _ ↦ by norm_num))

/-- Decoupled `Fin 2` self-interference witness `I q k = 1 + q k` showing that a non-strict
standard interference function can admit distinct global maximizers of `minSinr I` on
`powerBox ![1, 2]`. -/
theorem exists_non_strict_standardInterference_nonunique_max :
    ∃ (I : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (pMax q₁ q₂ : Fin 2 → ℝ),
      IsStandardInterference I ∧
      ¬ IsStrictStandardInterference I ∧
      (∀ k, 0 < pMax k) ∧
      q₁ ∈ powerBox pMax ∧
      q₂ ∈ powerBox pMax ∧
      q₁ ≠ q₂ ∧
      IsMaxOn (minSinr I) (powerBox pMax) q₁ ∧
      IsMaxOn (minSinr I) (powerBox pMax) q₂ := by
  let pMax : Fin 2 → ℝ := ![1, 2]
  let q₁ : Fin 2 → ℝ := ![1, 1]
  let q₂ : Fin 2 → ℝ := ![1, 2]
  have hq₁ : q₁ ∈ powerBox pMax := fun k ↦ by fin_cases k <;> simp [pMax, q₁]
  have hbal : ∀ k, q₁ k = (1 / 2) * decoupledSelfInterf q₁ k := by
    intro k
    fin_cases k <;> simp [decoupledSelfInterf, q₁] <;> norm_num
  have hmax₁ : IsMaxOn (minSinr decoupledSelfInterf) (powerBox pMax) q₁ :=
    (@isMaxOn_minSinr_of_balanced _ _ _ _ isStandardInterference_decoupledSelfInterf
      pMax q₁ hq₁ (1 / 2) (by norm_num) hbal ⟨0, by simp [pMax, q₁]⟩).1
  refine ⟨decoupledSelfInterf, pMax, q₁, q₂, isStandardInterference_decoupledSelfInterf,
    ?_, ?_, hq₁, ?_, ?_, hmax₁, ?_⟩
  · intro hstrict
    have h0 : ∀ k : Fin 2, 0 ≤ (0 : Fin 2 → ℝ) k := fun _ ↦ le_rfl
    have h01 : ∀ k : Fin 2, (0 : Fin 2 → ℝ) k ≤ (![0, 1] : Fin 2 → ℝ) k := by
      intro k; fin_cases k <;> simp
    have hlt : decoupledSelfInterf 0 0 < decoupledSelfInterf ![0, 1] 0 :=
      hstrict.strictMono 0 ![0, 1] h0 h01 1 (by simp) 0
    simp [decoupledSelfInterf] at hlt
  · intro k; fin_cases k <;> simp [pMax]
  · intro k; fin_cases k <;> simp [pMax, q₂]
  · intro h
    have h1 := congr_fun h 1
    simp [q₁, q₂] at h1
  · intro q hq
    have hq0_nonneg : 0 ≤ q 0 := (hq 0).1
    have hq0_le : q 0 ≤ 1 := by simpa [pMax] using (hq 0).2
    have hsinr0 : sinr decoupledSelfInterf q 0 ≤ 1 / 2 := by
      simp only [sinr_apply, decoupledSelfInterf]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hq_le : minSinr decoupledSelfInterf q ≤ 1 / 2 :=
      le_trans (minSinr_le decoupledSelfInterf q 0) hsinr0
    have hq₂_ge : 1 / 2 ≤ minSinr decoupledSelfInterf q₂ := by
      rw [le_minSinr_iff]
      intro k
      fin_cases k
      · simp [sinr_apply, decoupledSelfInterf, q₂]; norm_num
      · simp [sinr_apply, decoupledSelfInterf, q₂]; norm_num
    exact le_trans hq_le hq₂_ge

end Witnesses

end PaperLib.Optimization.InterferenceFunction
