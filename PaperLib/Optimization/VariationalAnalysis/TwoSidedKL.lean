/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Elementary Power-Norm Inequalities, Quasi-Additive Desingularizers, and Two-Sided KL Theory

This module develops three reusable components for nonmonotone and high-order variational
optimization in real normed spaces:

1. **Elementary `p`-norm power inequalities**: for any real exponent `1 ≤ p` and vectors `a b` in a
   seminormed additive commutative group `E`, we prove the weighted lower bound
   `lam ^ (p - 1) * ‖a‖ ^ p - (lam / (1 - lam)) ^ (p - 1) * ‖b‖ ^ p ≤ ‖a + b‖ ^ p` for
   `lam ∈ Set.Ioo 0 1`, its balanced specialization
   `2 ^ (1 - p) * ‖a‖ ^ p - ‖b‖ ^ p ≤ ‖a + b‖ ^ p`, and the paired upper bounds
   `‖a + b‖ ^ p ≤ 2 ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p)` and
   `‖a - b‖ ^ p ≤ 2 ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p)`.
   (For subadditive exponents `0 ≤ q ≤ 1`, `(x + y) ^ q ≤ x ^ q + y ^ q` is already available in
   Mathlib as `Real.rpow_add_le_add_rpow`.)
2. **Quasi-additive concave desingularizing functions**: `IsQuasiAdditiveDesingularizingOn η c ψ`
   requires `TauCeti.IsDesingularizingOn η ψ`, `0 < c`, and the reciprocal-derivative subadditivity
   bound `(deriv ψ (s + t))⁻¹ ≤ c * ((deriv ψ s)⁻¹ + (deriv ψ t)⁻¹)` whenever
   `s, t ∈ Set.Ioo 0 η` with `s + t < η`. We establish horizon/constant monotonicity, positive
   scaling invariance, the exact constant-`1` witness for `TauCeti.lojasiewiczProfile a θ`
   (`θ ∈ Set.Ico 0 1`), and closure under nonempty finite sums.
3. **Two-sided (absolute-value) subdifferential KL property and Łojasiewicz exponent**:
   `SatisfiesTwoSidedKLOn`, `HasLocalTwoSidedKLAt`, `HasLocalQuasiAdditiveTwoSidedKLAt`,
   `IsTwoSidedKLFun`, and `HasTwoSidedLojasiewiczAt` (for `θ ∈ Set.Ico 0 1`), together with
   positive-exponent gradient-bound characterizations, exponent monotonicity, bridges to one-sided
   subdifferential KL predicates, automatic satisfaction at noncritical points, three uniformized
   compact-level-set KL lemmas (general, quasi-additive, and exponent-preserving Łojasiewicz), and
   `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `VariationalAnalysis.weighted_rpow_sub_le_norm_add_rpow`, `VariationalAnalysis.norm_add_rpow_ge`,
  `VariationalAnalysis.norm_add_rpow_le`, `VariationalAnalysis.norm_sub_rpow_le`.
- `VariationalAnalysis.IsQuasiAdditiveDesingularizingOn`,
  `VariationalAnalysis.isQuasiAdditiveDesingularizingOn_const_mul`,
  `VariationalAnalysis.isQuasiAdditiveDesingularizingOn_lojasiewiczProfile`,
  `VariationalAnalysis.isQuasiAdditiveDesingularizingOn_finset_sum`.
- `VariationalAnalysis.SatisfiesTwoSidedKLOn`, `VariationalAnalysis.HasLocalTwoSidedKLAt`,
  `VariationalAnalysis.HasLocalQuasiAdditiveTwoSidedKLAt`, `VariationalAnalysis.IsTwoSidedKLFun`,
  `VariationalAnalysis.HasTwoSidedLojasiewiczAt`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm`,
  `VariationalAnalysis.HasTwoSidedLojasiewiczAt.mono_exponent`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_of_zero_notMem_limitingSubdiff`,
  `VariationalAnalysis.exists_uniform_twoSidedKL_of_isCompact`,
  `VariationalAnalysis.exists_uniform_quasiAdditiveTwoSidedKL_of_isCompact`,
  `VariationalAnalysis.exists_uniform_twoSidedLojasiewicz_of_isCompact`.
- `VariationalAnalysis.exists_nontrivial_isQuasiAdditiveDesingularizingOn`,
  `VariationalAnalysis.exists_nontrivial_isDesingularizingOn_not_isQuasiAdditive`,
  `VariationalAnalysis.exists_nontrivial_hasTwoSidedLojasiewiczAt`,
  `VariationalAnalysis.exists_nontrivial_not_isTwoSidedKLFun`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace VariationalAnalysis

/-! ### Elementary `p`-Norm Power Inequalities -/

section PowerNormInequalities

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Weighted `p`-norm reverse triangle inequality**: for `1 ≤ p`, `lam ∈ Set.Ioo 0 1`, and any
`a b : E`, `lam ^ (p - 1) * ‖a‖ ^ p - (lam / (1 - lam)) ^ (p - 1) * ‖b‖ ^ p ≤ ‖a + b‖ ^ p`. -/
theorem weighted_rpow_sub_le_norm_add_rpow {a b : E} {p lam : ℝ}
    (hp : 1 ≤ p) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    lam ^ (p - 1) * ‖a‖ ^ p - (lam / (1 - lam)) ^ (p - 1) * ‖b‖ ^ p ≤ ‖a + b‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam.2
  have htri : ‖a‖ ≤ lam * (‖a + b‖ / lam) + (1 - lam) * (‖b‖ / (1 - lam)) := by
    rw [mul_div_cancel₀ _ hlam.1.ne', mul_div_cancel₀ _ h1lam.ne']
    simpa [add_sub_cancel_right] using norm_sub_le (a + b) b
  have hconv := (convexOn_rpow hp).2
    (show ‖a + b‖ / lam ∈ Set.Ici (0 : ℝ) from div_nonneg (norm_nonneg _) hlam.1.le)
    (show ‖b‖ / (1 - lam) ∈ Set.Ici (0 : ℝ) from div_nonneg (norm_nonneg _) h1lam.le)
    hlam.1.le h1lam.le (add_sub_cancel lam 1)
  have hpow : ‖a‖ ^ p ≤
      lam * (‖a + b‖ / lam) ^ p + (1 - lam) * (‖b‖ / (1 - lam)) ^ p :=
    (Real.rpow_le_rpow (norm_nonneg a) htri hp_pos.le).trans hconv
  have hpow_mul : ∀ {t x : ℝ}, 0 < t → 0 ≤ x → t * (x / t) ^ p = t ^ (1 - p) * x ^ p := by
    intro t x ht hx
    rw [Real.div_rpow hx ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_left_comm,
      mul_comm t (t ^ (-p)), ← Real.rpow_add_one ht.ne', add_comm (-p), ← sub_eq_add_neg, mul_comm]
  rw [hpow_mul hlam.1 (norm_nonneg _), hpow_mul h1lam (norm_nonneg _)] at hpow
  have hlam_pow_pos : 0 < lam ^ (p - 1) := Real.rpow_pos_of_pos hlam.1 _
  have hmul := mul_le_mul_of_nonneg_left hpow hlam_pow_pos.le
  rw [mul_add, ← mul_assoc, ← mul_assoc] at hmul
  have hc1 : lam ^ (p - 1) * lam ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hlam.1, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
  have hc2 : lam ^ (p - 1) * (1 - lam) ^ (1 - p) = (lam / (1 - lam)) ^ (p - 1) := by
    rw [Real.div_rpow hlam.1.le h1lam.le, div_eq_mul_inv, ← Real.rpow_neg h1lam.le,
      show -(p - 1) = 1 - p by ring]
  rw [hc1, one_mul, hc2] at hmul
  linarith

/-- **Balanced `p`-norm reverse triangle inequality**: for `1 ≤ p` and `a b : E`,
`2 ^ (1 - p) * ‖a‖ ^ p - ‖b‖ ^ p ≤ ‖a + b‖ ^ p`. -/
theorem norm_add_rpow_ge {a b : E} {p : ℝ} (hp : 1 ≤ p) :
    (2 : ℝ) ^ (1 - p) * ‖a‖ ^ p - ‖b‖ ^ p ≤ ‖a + b‖ ^ p := by
  have h := weighted_rpow_sub_le_norm_add_rpow (a := a) (b := b) hp
    (show ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) from ⟨by norm_num, by norm_num⟩)
  have h1 : (1 / 2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (1 - p) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num),
      show -(p - 1) = 1 - p by ring]
  have h2 : ((1 / 2 : ℝ) / (1 - 1 / 2)) ^ (p - 1) = 1 := by norm_num
  rwa [h1, h2, one_mul] at h

/-- **Balanced `p`-norm sum upper bound**: for `1 ≤ p` and `a b : E`,
`‖a + b‖ ^ p ≤ 2 ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p)`. -/
theorem norm_add_rpow_le {a b : E} {p : ℝ} (hp : 1 ≤ p) :
    ‖a + b‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h1 : ‖a + b‖ ^ p ≤ (‖a‖ + ‖b‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_add_le a b) hp_pos.le
  have h2 : (‖a‖ + ‖b‖) ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p) := by
    have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨‖a‖, norm_nonneg a⟩ ⟨‖b‖, norm_nonneg b⟩ hp
    exact mod_cast hnn
  exact h1.trans h2

/-- **Balanced `p`-norm difference upper bound**: for `1 ≤ p` and `a b : E`,
`‖a - b‖ ^ p ≤ 2 ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p)`. -/
theorem norm_sub_rpow_le {a b : E} {p : ℝ} (hp : 1 ≤ p) :
    ‖a - b‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖a‖ ^ p + ‖b‖ ^ p) := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_rpow_le (a := a) (b := -b) hp

end PowerNormInequalities

/-! ### Quasi-Additive Concave Desingularizing Functions -/

section QuasiAdditiveDesingularizers

/-- A function `ψ : ℝ → ℝ` is a *quasi-additive concave desingularizing function on `[0, η)` with
constant `c`* if `TauCeti.IsDesingularizingOn η ψ`, `0 < c`, and for all `s, t ∈ Set.Ioo 0 η` with
`s + t < η`, `(deriv ψ (s + t))⁻¹ ≤ c * ((deriv ψ s)⁻¹ + (deriv ψ t)⁻¹)`. -/
def IsQuasiAdditiveDesingularizingOn (η c : ℝ) (ψ : ℝ → ℝ) : Prop :=
  TauCeti.IsDesingularizingOn η ψ ∧ 0 < c ∧
    ∀ s ∈ Ioo 0 η, ∀ t ∈ Ioo 0 η, s + t < η →
      (deriv ψ (s + t))⁻¹ ≤ c * ((deriv ψ s)⁻¹ + (deriv ψ t)⁻¹)

/-- Definitional unfolding of `VariationalAnalysis.IsQuasiAdditiveDesingularizingOn`. -/
theorem isQuasiAdditiveDesingularizingOn_def (η c : ℝ) (ψ : ℝ → ℝ) :
    IsQuasiAdditiveDesingularizingOn η c ψ =
      (TauCeti.IsDesingularizingOn η ψ ∧ 0 < c ∧
        ∀ s ∈ Ioo 0 η, ∀ t ∈ Ioo 0 η, s + t < η →
          (deriv ψ (s + t))⁻¹ ≤ c * ((deriv ψ s)⁻¹ + (deriv ψ t)⁻¹)) := rfl

/-- Simplification equivalence for `VariationalAnalysis.IsQuasiAdditiveDesingularizingOn`. -/
@[simp, grind =]
theorem isQuasiAdditiveDesingularizingOn_iff {η c : ℝ} {ψ : ℝ → ℝ} :
    IsQuasiAdditiveDesingularizingOn η c ψ ↔
      TauCeti.IsDesingularizingOn η ψ ∧ 0 < c ∧
        ∀ s ∈ Ioo 0 η, ∀ t ∈ Ioo 0 η, s + t < η →
          (deriv ψ (s + t))⁻¹ ≤ c * ((deriv ψ s)⁻¹ + (deriv ψ t)⁻¹) := Iff.rfl

namespace IsQuasiAdditiveDesingularizingOn

/-- A quasi-additive desingularizing function is in particular a concave desingularizing
function. -/
theorem isDesingularizingOn {η c : ℝ} {ψ : ℝ → ℝ}
    (h : IsQuasiAdditiveDesingularizingOn η c ψ) : TauCeti.IsDesingularizingOn η ψ := h.1

/-- The quasi-additivity constant `c` is strictly positive. -/
theorem const_pos {η c : ℝ} {ψ : ℝ → ℝ}
    (h : IsQuasiAdditiveDesingularizingOn η c ψ) : 0 < c := h.2.1

/-- Pointwise reciprocal-derivative subadditivity bound from
`IsQuasiAdditiveDesingularizingOn`. -/
theorem inv_deriv_add_le {η c : ℝ} {ψ : ℝ → ℝ}
    (h : IsQuasiAdditiveDesingularizingOn η c ψ) {s t : ℝ}
    (hs : s ∈ Ioo 0 η) (ht : t ∈ Ioo 0 η) (hst : s + t < η) :
    (deriv ψ (s + t))⁻¹ ≤ c * ((deriv ψ s)⁻¹ + (deriv ψ t)⁻¹) :=
  h.2.2 s hs t ht hst

/-- Horizon restriction of `IsQuasiAdditiveDesingularizingOn` to `0 < η' ≤ η`. -/
theorem mono_eta {η η' c : ℝ} {ψ : ℝ → ℝ}
    (h : IsQuasiAdditiveDesingularizingOn η c ψ) (hη' : 0 < η') (hle : η' ≤ η) :
    IsQuasiAdditiveDesingularizingOn η' c ψ :=
  ⟨h.1.mono hη' hle, h.2.1, fun s hs t ht hst ↦
    h.2.2 s (Ioo_subset_Ioo_right hle hs) (t) (Ioo_subset_Ioo_right hle ht) (hst.trans_le hle)⟩

/-- Monotonicity of `IsQuasiAdditiveDesingularizingOn` in the constant `c ≤ c'`. -/
theorem mono_const {η c c' : ℝ} {ψ : ℝ → ℝ}
    (h : IsQuasiAdditiveDesingularizingOn η c ψ) (hle : c ≤ c') :
    IsQuasiAdditiveDesingularizingOn η c' ψ :=
  ⟨h.1, h.2.1.trans_le hle, fun s hs t ht hst ↦ by
    have hnn : 0 ≤ (deriv ψ s)⁻¹ + (deriv ψ t)⁻¹ :=
      add_nonneg (inv_nonneg.2 (h.1.deriv_pos hs).le) (inv_nonneg.2 (h.1.deriv_pos ht).le)
    exact (h.2.2 s hs t ht hst).trans (mul_le_mul_of_nonneg_right hle hnn)⟩

end IsQuasiAdditiveDesingularizingOn

private lemma isDesingularizingOn_const_mul_twoSided {η a : ℝ} {ψ : ℝ → ℝ}
    (hψ : TauCeti.IsDesingularizingOn η ψ) (ha : 0 < a) :
    TauCeti.IsDesingularizingOn η (fun r ↦ a * ψ r) := by
  refine (TauCeti.isDesingularizingOn_iff).2 ⟨hψ.eta_pos, by simp [hψ.map_zero],
    continuousOn_const.mul hψ.continuousOn, hψ.concaveOn.smul ha.le, fun r hr ↦ ?_⟩
  have hd : HasDerivAt (fun t ↦ a * ψ t) (a * deriv ψ r) r :=
    (hψ.differentiableAt hr).hasDerivAt.const_mul a
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ mul_pos ha (hψ.deriv_pos hr)⟩

/-- Positive scalar multiples preserve `IsQuasiAdditiveDesingularizingOn` with the same
quasi-additivity constant `c`. -/
theorem isQuasiAdditiveDesingularizingOn_const_mul {η c a : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsQuasiAdditiveDesingularizingOn η c ψ) (ha : 0 < a) :
    IsQuasiAdditiveDesingularizingOn η c (fun r ↦ a * ψ r) := by
  refine ⟨isDesingularizingOn_const_mul_twoSided hψ.1 ha, hψ.2.1, fun s hs t ht hst ↦ ?_⟩
  have hst_mem : s + t ∈ Ioo 0 η := ⟨add_pos hs.1 ht.1, hst⟩
  have hds : deriv (fun r ↦ a * ψ r) s = a * deriv ψ s :=
    ((hψ.1.differentiableAt hs).hasDerivAt.const_mul a).deriv
  have hdt : deriv (fun r ↦ a * ψ r) t = a * deriv ψ t :=
    ((hψ.1.differentiableAt ht).hasDerivAt.const_mul a).deriv
  have hdst : deriv (fun r ↦ a * ψ r) (s + t) = a * deriv ψ (s + t) :=
    ((hψ.1.differentiableAt hst_mem).hasDerivAt.const_mul a).deriv
  rw [hds, hdt, hdst, mul_inv, mul_inv, mul_inv, ← mul_add, ← mul_assoc, mul_comm c a⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hψ.inv_deriv_add_le hs ht hst) (inv_pos.2 ha).le

/-- Every power Łojasiewicz profile `TauCeti.lojasiewiczProfile a θ` (`0 < η`, `0 < a`,
`θ ∈ Set.Ico 0 1`) is quasi-additive on `[0, η)` with constant `1`. -/
theorem isQuasiAdditiveDesingularizingOn_lojasiewiczProfile {η a θ : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hθ : θ ∈ Ico 0 1) :
    IsQuasiAdditiveDesingularizingOn η 1 (TauCeti.lojasiewiczProfile a θ) := by
  refine ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile hη ha hθ, zero_lt_one,
    fun s hs t ht hst ↦ ?_⟩
  have hst_pos : 0 < s + t := add_pos hs.1 ht.1
  rw [TauCeti.deriv_lojasiewiczProfile hθ.2 hst_pos,
    TauCeti.deriv_lojasiewiczProfile hθ.2 hs.1,
    TauCeti.deriv_lojasiewiczProfile hθ.2 ht.1,
    one_mul, mul_inv, mul_inv, mul_inv, ← mul_add,
    Real.rpow_neg hst_pos.le, Real.rpow_neg hs.1.le, Real.rpow_neg ht.1.le,
    inv_inv, inv_inv, inv_inv]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_add_le_add_rpow hs.1.le ht.1.le hθ.1 hθ.2.le) (inv_pos.2 ha).le

private lemma isDesingularizingOn_finset_sum' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {η : ℝ} {ψ : ι → ℝ → ℝ} (hη : 0 < η)
    (hψ : ∀ i ∈ s, TauCeti.IsDesingularizingOn η (ψ i)) :
    TauCeti.IsDesingularizingOn η (fun r ↦ ∑ i ∈ s, ψ i r) := by
  have hcont : ∀ (t : Finset ι), (∀ i ∈ t, ContinuousOn (ψ i) (Ico 0 η)) →
      ContinuousOn (fun r ↦ ∑ i ∈ t, ψ i r) (Ico 0 η) := fun t ht ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a t ha ih =>
      exact ((ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))).congr fun r _ ↦ by
          simp [Finset.sum_insert ha]
  have hconc : ∀ (t : Finset ι), (∀ i ∈ t, ConcaveOn ℝ (Ico 0 η) (ψ i)) →
      ConcaveOn ℝ (Ico 0 η) (fun r ↦ ∑ i ∈ t, ψ i r) := fun t ht ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using concaveOn_const (0 : ℝ) (convex_Ico 0 η)
    | insert a t ha ih =>
      exact ((ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))).congr fun r _ ↦ by
          simp [Finset.sum_insert ha]
  refine (TauCeti.isDesingularizingOn_iff).2
    ⟨hη, Finset.sum_eq_zero fun i hi ↦ (hψ i hi).map_zero,
      hcont s fun i hi ↦ (hψ i hi).continuousOn,
      hconc s fun i hi ↦ (hψ i hi).concaveOn, fun r hr ↦ ?_⟩
  have hderiv : HasDerivAt (fun t ↦ ∑ i ∈ s, ψ i t) (∑ i ∈ s, deriv (ψ i) r) r :=
    HasDerivAt.fun_sum fun i hi ↦ ((hψ i hi).differentiableAt hr).hasDerivAt
  exact ⟨hderiv.differentiableAt,
    hderiv.deriv.symm ▸ Finset.sum_pos (fun i hi ↦ (hψ i hi).deriv_pos hr) hs⟩

private lemma inv_sum_deriv_le_of_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {η : ℝ} {c : ι → ℝ} {ψ : ι → ℝ → ℝ}
    (hψ : ∀ i ∈ s, IsQuasiAdditiveDesingularizingOn η (c i) (ψ i))
    {u v : ℝ} (hu : u ∈ Ioo 0 η) (hv : v ∈ Ioo 0 η) (huv : u + v < η) (hle : u ≤ v) :
    (∑ i ∈ s, deriv (ψ i) (u + v))⁻¹ ≤
      (2 * (s.card : ℝ) * s.sup' hs c) *
        ((∑ i ∈ s, deriv (ψ i) u)⁻¹ + (∑ i ∈ s, deriv (ψ i) v)⁻¹) := by
  have huv_mem : u + v ∈ Ioo 0 η := ⟨add_pos hu.1 hv.1, huv⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ deriv (ψ i) v)
  have hd_i₀_uv_pos : 0 < deriv (ψ i₀) (u + v) := (hψ i₀ hi₀).1.deriv_pos huv_mem
  have hd_i₀_v_pos : 0 < deriv (ψ i₀) v := (hψ i₀ hi₀).1.deriv_pos hv
  have hsum_uv_ge : deriv (ψ i₀) (u + v) ≤ ∑ i ∈ s, deriv (ψ i) (u + v) :=
    Finset.single_le_sum (fun i hi ↦ ((hψ i hi).1.deriv_pos huv_mem).le) hi₀
  have hinv_u_le : (deriv (ψ i₀) u)⁻¹ ≤ (deriv (ψ i₀) v)⁻¹ :=
    inv_anti₀ hd_i₀_v_pos ((hψ i₀ hi₀).1.antitoneOn_deriv hu hv hle)
  have hsum_v_le : ∑ i ∈ s, deriv (ψ i) v ≤ (s.card : ℝ) * deriv (ψ i₀) v := by
    calc ∑ i ∈ s, deriv (ψ i) v
        ≤ ∑ _i ∈ s, deriv (ψ i₀) v :=
          Finset.sum_le_sum fun i hi ↦ hmax ▸ Finset.le_sup' (f := fun j ↦ deriv (ψ j) v) hi
      _ = (s.card : ℝ) * deriv (ψ i₀) v := by simp [nsmul_eq_mul]
  have hsum_v_pos : 0 < ∑ i ∈ s, deriv (ψ i) v :=
    Finset.sum_pos (fun i hi ↦ (hψ i hi).1.deriv_pos hv) hs
  have hsum_u_pos : 0 < ∑ i ∈ s, deriv (ψ i) u :=
    Finset.sum_pos (fun i hi ↦ (hψ i hi).1.deriv_pos hu) hs
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hs)
  have hinv_v_le : (deriv (ψ i₀) v)⁻¹ ≤ (s.card : ℝ) * (∑ i ∈ s, deriv (ψ i) v)⁻¹ := by
    rw [le_mul_inv_iff₀ hsum_v_pos, inv_mul_le_iff₀ hd_i₀_v_pos, mul_comm]
    exact hsum_v_le
  have hci₀_le : c i₀ ≤ s.sup' hs c := Finset.le_sup' (f := c) hi₀
  have hsum_inv_le : (∑ i ∈ s, deriv (ψ i) v)⁻¹ ≤
      (∑ i ∈ s, deriv (ψ i) u)⁻¹ + (∑ i ∈ s, deriv (ψ i) v)⁻¹ :=
    le_add_of_nonneg_left (inv_pos.2 hsum_u_pos).le
  calc (∑ i ∈ s, deriv (ψ i) (u + v))⁻¹
      ≤ (deriv (ψ i₀) (u + v))⁻¹ := inv_anti₀ hd_i₀_uv_pos hsum_uv_ge
    _ ≤ c i₀ * ((deriv (ψ i₀) u)⁻¹ + (deriv (ψ i₀) v)⁻¹) :=
        (hψ i₀ hi₀).inv_deriv_add_le hu hv huv
    _ ≤ c i₀ * (2 * (deriv (ψ i₀) v)⁻¹) := by nlinarith [(hψ i₀ hi₀).const_pos]
    _ ≤ c i₀ * (2 * ((s.card : ℝ) * (∑ i ∈ s, deriv (ψ i) v)⁻¹)) := by
        gcongr; exact (hψ i₀ hi₀).const_pos.le
    _ = (2 * (s.card : ℝ) * c i₀) * (∑ i ∈ s, deriv (ψ i) v)⁻¹ := by ring
    _ ≤ (2 * (s.card : ℝ) * s.sup' hs c) *
          ((∑ i ∈ s, deriv (ψ i) u)⁻¹ + (∑ i ∈ s, deriv (ψ i) v)⁻¹) := by
        have hsup_pos : 0 < s.sup' hs c := (hψ i₀ hi₀).const_pos.trans_le hci₀_le
        have h1 : 2 * (s.card : ℝ) * c i₀ ≤ 2 * (s.card : ℝ) * s.sup' hs c := by gcongr
        exact mul_le_mul h1 hsum_inv_le (inv_pos.2 hsum_v_pos).le (by positivity)

/-- **Closure of quasi-additive desingularizing functions under nonempty finite sums**: if each
`ψ i` (`i ∈ s`) is quasi-additive on `[0, η)` with constant `c i`, then `r ↦ ∑ i ∈ s, ψ i r` is
quasi-additive on `[0, η)` with constant `2 * (s.card : ℝ) * s.sup' hs c`. -/
theorem isQuasiAdditiveDesingularizingOn_finset_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {η : ℝ} {c : ι → ℝ} {ψ : ι → ℝ → ℝ} (hη : 0 < η)
    (hψ : ∀ i ∈ s, IsQuasiAdditiveDesingularizingOn η (c i) (ψ i)) :
    IsQuasiAdditiveDesingularizingOn η (2 * (s.card : ℝ) * s.sup' hs c)
      (fun r ↦ ∑ i ∈ s, ψ i r) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hs)
  have ⟨j₀, hj₀⟩ := hs
  have hsup_pos : 0 < s.sup' hs c :=
    (hψ j₀ hj₀).const_pos.trans_le (Finset.le_sup' (f := c) hj₀)
  refine ⟨isDesingularizingOn_finset_sum' hs hη fun i hi ↦ (hψ i hi).1, by positivity,
    fun x hx y hy hxy ↦ ?_⟩
  have hderiv_eq : ∀ r ∈ Ioo 0 η, deriv (fun t ↦ ∑ i ∈ s, ψ i t) r = ∑ i ∈ s, deriv (ψ i) r :=
    fun r hr ↦
      (HasDerivAt.fun_sum fun i hi ↦ ((hψ i hi).1.differentiableAt hr).hasDerivAt).deriv
  rw [hderiv_eq (x + y) ⟨add_pos hx.1 hy.1, hxy⟩, hderiv_eq x hx, hderiv_eq y hy]
  rcases le_total x y with hle | hle
  · exact inv_sum_deriv_le_of_le hs hψ hx hy hxy hle
  · have hswap := inv_sum_deriv_le_of_le hs hψ hy hx (by linarith) hle
    simpa [add_comm] using hswap

end QuasiAdditiveDesingularizers

private lemma tendsto_of_dist_lt_inv_succ {α : Type*} [PseudoMetricSpace α]
    {a : ℕ → α} {c : α} (h : ∀ n : ℕ, dist (a n) c < 1 / ((n : ℝ) + 1)) :
    Tendsto a atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun n hn ↦ (h n).trans_le (le_trans ?_ hK.le)⟩
  gcongr

private lemma exists_tube_subcover_of_isCompact {E : Type*} [SeminormedAddCommGroup E]
    {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {r : Ω → ℝ} (hr : ∀ x : Ω, 0 < r x) :
    ∃ (s : Finset Ω) (hs : s.Nonempty),
      0 < s.inf' hs (fun x ↦ r x / 2) ∧
      ∀ y, Metric.infDist y Ω < s.inf' hs (fun x ↦ r x / 2) →
        ∃ x ∈ s, y ∈ Metric.ball x.val (r x) := by
  have hcover : Ω ⊆ ⋃ x : Ω, Metric.ball x.val (r x / 2) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun x : Ω ↦ Metric.ball x.val (r x / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w, hw⟩ := hΩ_ne
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (hs_cover hw)
    exact ⟨x, hx⟩
  refine ⟨s, hs_ne, (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ half_pos (hr x), fun y hy ↦ ?_⟩
  obtain ⟨w, hwΩ, hyw⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hy
  obtain ⟨x, hxs, hwx⟩ := Set.mem_iUnion₂.1 (hs_cover hwΩ)
  refine ⟨x, hxs, ?_⟩
  rw [Metric.mem_ball] at hwx ⊢
  have hε_le : s.inf' hs_ne (fun z ↦ r z / 2) ≤ r x / 2 :=
    Finset.inf'_le (f := fun z ↦ r z / 2) hxs
  have htri : dist y x.val ≤ dist y w + dist w x.val := dist_triangle y w x.val
  linarith

/-! ### Two-Sided Subdifferential KL Property and Łojasiewicz Exponent -/

section TwoSidedKL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extended-real functional `φ : E → EReal` satisfies the *two-sided (absolute-value)
subdifferential Kurdyka–Łojasiewicz inequality* on `U ⊆ E` at level `c_star` over `(0, η)` with
concave desingularizing function `ψ` if `TauCeti.IsDesingularizingOn η ψ` holds and every `x ∈ U`
with finite value satisfying `0 < |(φ x).toReal - c_star| < η` obeys
`1 ≤ deriv ψ |(φ x).toReal - c_star| * ‖ξ‖` for every `ξ ∈ limitingSubdiff φ x`. -/
def SatisfiesTwoSidedKLOn (φ : E → EReal) (U : Set E) (c_star η : ℝ) (ψ : ℝ → ℝ) : Prop :=
  TauCeti.IsDesingularizingOn η ψ ∧
    ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ →
      0 < |(φ x).toReal - c_star| → |(φ x).toReal - c_star| < η →
      ∀ ξ ∈ limitingSubdiff φ x, 1 ≤ deriv ψ |(φ x).toReal - c_star| * ‖ξ‖

/-- Definitional unfolding of `VariationalAnalysis.SatisfiesTwoSidedKLOn`. -/
theorem satisfiesTwoSidedKLOn_def (φ : E → EReal) (U : Set E) (c_star η : ℝ) (ψ : ℝ → ℝ) :
    SatisfiesTwoSidedKLOn φ U c_star η ψ =
      (TauCeti.IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ →
          0 < |(φ x).toReal - c_star| → |(φ x).toReal - c_star| < η →
          ∀ ξ ∈ limitingSubdiff φ x, 1 ≤ deriv ψ |(φ x).toReal - c_star| * ‖ξ‖) := rfl

/-- Simplification equivalence for `VariationalAnalysis.SatisfiesTwoSidedKLOn`. -/
@[simp, grind =]
theorem satisfiesTwoSidedKLOn_iff {φ : E → EReal} {U : Set E} {c_star η : ℝ} {ψ : ℝ → ℝ} :
    SatisfiesTwoSidedKLOn φ U c_star η ψ ↔
      TauCeti.IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ →
          0 < |(φ x).toReal - c_star| → |(φ x).toReal - c_star| < η →
          ∀ ξ ∈ limitingSubdiff φ x, 1 ≤ deriv ψ |(φ x).toReal - c_star| * ‖ξ‖ := Iff.rfl

namespace SatisfiesTwoSidedKLOn

/-- The profile `ψ` in `SatisfiesTwoSidedKLOn` is desingularizing on `[0, η)`. -/
theorem isDesingularizingOn {φ : E → EReal} {U : Set E} {c_star η : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesTwoSidedKLOn φ U c_star η ψ) : TauCeti.IsDesingularizingOn η ψ := h.1

/-- Subset monotonicity of `SatisfiesTwoSidedKLOn`. -/
theorem mono_set {φ : E → EReal} {U V : Set E} {c_star η : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesTwoSidedKLOn φ U c_star η ψ) (hVU : V ⊆ U) :
    SatisfiesTwoSidedKLOn φ V c_star η ψ :=
  ⟨h.1, fun x hx ↦ h.2 x (hVU hx)⟩

/-- Horizon restriction of `SatisfiesTwoSidedKLOn` to `0 < η' ≤ η`. -/
theorem mono_eta {φ : E → EReal} {U : Set E} {c_star η η' : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesTwoSidedKLOn φ U c_star η ψ) (hη' : 0 < η') (hle : η' ≤ η) :
    SatisfiesTwoSidedKLOn φ U c_star η' ψ :=
  ⟨h.1.mono hη' hle, fun x hx hbot htop hpos hlt ↦
    h.2 x hx hbot htop hpos (hlt.trans_le hle)⟩

/-- Two-sided subdifferential KL implies one-sided `SatisfiesSubdiffKLOn`. -/
theorem satisfiesSubdiffKLOn {φ : E → EReal} {U : Set E} {c_star η : ℝ} {ψ : ℝ → ℝ}
    (h : SatisfiesTwoSidedKLOn φ U c_star η ψ) :
    SatisfiesSubdiffKLOn φ U c_star η ψ := by
  refine satisfiesSubdiffKLOn_iff.2 ⟨h.1, fun x hx hbot htop hmem ξ hξ ↦ ?_⟩
  have hpos : 0 < (φ x).toReal - c_star := sub_pos.2 hmem.1
  have hlt : (φ x).toReal - c_star < η := by linarith [hmem.2]
  have habs : |(φ x).toReal - c_star| = (φ x).toReal - c_star := abs_of_pos hpos
  have h1 := h.2 x hx hbot htop (habs.symm ▸ hpos) (habs.symm ▸ hlt) ξ hξ
  rwa [habs] at h1

end SatisfiesTwoSidedKLOn

/-- An extended-real functional `φ : E → EReal` satisfies the *local two-sided subdifferential
Kurdyka–Łojasiewicz property at `x₀`* if `φ x₀` is finite and there exist a neighborhood
`U ∈ 𝓝 x₀`, a horizon `η > 0`, and a desingularizing function `ψ` such that
`SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η ψ`. -/
def HasLocalTwoSidedKLAt (φ : E → EReal) (x₀ : E) : Prop :=
  φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
    ∃ U ∈ 𝓝 x₀, ∃ η ψ, SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η ψ

/-- Definitional unfolding of `VariationalAnalysis.HasLocalTwoSidedKLAt`. -/
theorem hasLocalTwoSidedKLAt_def (φ : E → EReal) (x₀ : E) :
    HasLocalTwoSidedKLAt φ x₀ =
      (φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η ψ, SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η ψ) := rfl

/-- Simplification equivalence for `VariationalAnalysis.HasLocalTwoSidedKLAt`. -/
@[simp, grind =]
theorem hasLocalTwoSidedKLAt_iff {φ : E → EReal} {x₀ : E} :
    HasLocalTwoSidedKLAt φ x₀ ↔
      φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η ψ, SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η ψ := Iff.rfl

/-- Local two-sided KL implies local one-sided `HasLocalSubdiffKLAt`. -/
theorem HasLocalTwoSidedKLAt.hasLocalSubdiffKLAt {φ : E → EReal} {x₀ : E}
    (h : HasLocalTwoSidedKLAt φ x₀) : HasLocalSubdiffKLAt φ x₀ := by
  rcases h with ⟨hbot, htop, U, hU, η, ψ, hsat⟩
  exact hasLocalSubdiffKLAt_iff.2 ⟨hbot, htop, U, hU, η, ψ, hsat.satisfiesSubdiffKLOn⟩

/-- An extended-real functional `φ : E → EReal` satisfies the *local quasi-additive two-sided
subdifferential Kurdyka–Łojasiewicz property at `x₀`* if `φ x₀` is finite and there exist
`U ∈ 𝓝 x₀`, `η > 0`, `c > 0`, and a quasi-additive desingularizing function `ψ` such that
`IsQuasiAdditiveDesingularizingOn η c ψ` and `SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η ψ`. -/
def HasLocalQuasiAdditiveTwoSidedKLAt (φ : E → EReal) (x₀ : E) : Prop :=
  φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
    ∃ U ∈ 𝓝 x₀, ∃ η c ψ,
      IsQuasiAdditiveDesingularizingOn η c ψ ∧
        SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η ψ

/-- Definitional unfolding of `VariationalAnalysis.HasLocalQuasiAdditiveTwoSidedKLAt`. -/
theorem hasLocalQuasiAdditiveTwoSidedKLAt_def (φ : E → EReal) (x₀ : E) :
    HasLocalQuasiAdditiveTwoSidedKLAt φ x₀ =
      (φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η c ψ,
          IsQuasiAdditiveDesingularizingOn η c ψ ∧
            SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η ψ) := rfl

/-- Simplification equivalence for `VariationalAnalysis.HasLocalQuasiAdditiveTwoSidedKLAt`. -/
@[simp, grind =]
theorem hasLocalQuasiAdditiveTwoSidedKLAt_iff {φ : E → EReal} {x₀ : E} :
    HasLocalQuasiAdditiveTwoSidedKLAt φ x₀ ↔
      φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η c ψ,
          IsQuasiAdditiveDesingularizingOn η c ψ ∧
            SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η ψ := Iff.rfl

/-- Local quasi-additive two-sided KL implies `HasLocalTwoSidedKLAt`. -/
theorem HasLocalQuasiAdditiveTwoSidedKLAt.hasLocalTwoSidedKLAt {φ : E → EReal} {x₀ : E}
    (h : HasLocalQuasiAdditiveTwoSidedKLAt φ x₀) : HasLocalTwoSidedKLAt φ x₀ := by
  rcases h with ⟨hbot, htop, U, hU, η, _, ψ, _, hsat⟩
  exact ⟨hbot, htop, U, hU, η, ψ, hsat⟩

/-- Local quasi-additive two-sided KL implies one-sided `HasLocalSubdiffKLAt`. -/
theorem HasLocalQuasiAdditiveTwoSidedKLAt.hasLocalSubdiffKLAt {φ : E → EReal} {x₀ : E}
    (h : HasLocalQuasiAdditiveTwoSidedKLAt φ x₀) : HasLocalSubdiffKLAt φ x₀ :=
  h.hasLocalTwoSidedKLAt.hasLocalSubdiffKLAt

/-- An extended-real functional `φ : E → EReal` is a *two-sided Kurdyka–Łojasiewicz function* if it
satisfies `HasLocalTwoSidedKLAt φ x` at every point `x` with nonempty `limitingSubdiff φ x`. -/
def IsTwoSidedKLFun (φ : E → EReal) : Prop :=
  ∀ x, (limitingSubdiff φ x).Nonempty → HasLocalTwoSidedKLAt φ x

/-- Definitional unfolding of `VariationalAnalysis.IsTwoSidedKLFun`. -/
theorem isTwoSidedKLFun_def (φ : E → EReal) :
    IsTwoSidedKLFun φ = (∀ x, (limitingSubdiff φ x).Nonempty → HasLocalTwoSidedKLAt φ x) := rfl

/-- Simplification equivalence for `VariationalAnalysis.IsTwoSidedKLFun`. -/
@[simp, grind =]
theorem isTwoSidedKLFun_iff {φ : E → EReal} :
    IsTwoSidedKLFun φ ↔ ∀ x, (limitingSubdiff φ x).Nonempty → HasLocalTwoSidedKLAt φ x := Iff.rfl

/-- Every two-sided KL function is a one-sided `IsSubdiffKLFun`. -/
theorem IsTwoSidedKLFun.isSubdiffKLFun {φ : E → EReal} (h : IsTwoSidedKLFun φ) :
    IsSubdiffKLFun φ :=
  isSubdiffKLFun_iff.2 fun x hx ↦ (h x hx).hasLocalSubdiffKLAt

/-- An extended-real functional `φ : E → EReal` has the *two-sided subdifferential Łojasiewicz
property with exponent `θ ∈ Set.Ico 0 1` at `x₀`* if `φ x₀` is finite and `φ` satisfies
`SatisfiesTwoSidedKLOn` near `x₀` with power profile `TauCeti.lojasiewiczProfile c θ` for some
`c > 0` and horizon `η > 0`. -/
def HasTwoSidedLojasiewiczAt (φ : E → EReal) (x₀ : E) (θ : ℝ) : Prop :=
  θ ∈ Set.Ico 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
    ∃ U ∈ 𝓝 x₀, ∃ η c : ℝ, 0 < c ∧
      SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η (TauCeti.lojasiewiczProfile c θ)

/-- Definitional unfolding of `VariationalAnalysis.HasTwoSidedLojasiewiczAt`. -/
theorem hasTwoSidedLojasiewiczAt_def (φ : E → EReal) (x₀ : E) (θ : ℝ) :
    HasTwoSidedLojasiewiczAt φ x₀ θ =
      (θ ∈ Set.Ico 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η c : ℝ, 0 < c ∧
          SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η (TauCeti.lojasiewiczProfile c θ)) := rfl

/-- Simplification equivalence for `VariationalAnalysis.HasTwoSidedLojasiewiczAt`. -/
@[simp, grind =]
theorem hasTwoSidedLojasiewiczAt_iff {φ : E → EReal} {x₀ : E} {θ : ℝ} :
    HasTwoSidedLojasiewiczAt φ x₀ θ ↔
      θ ∈ Set.Ico 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η c : ℝ, 0 < c ∧
          SatisfiesTwoSidedKLOn φ U (φ x₀).toReal η (TauCeti.lojasiewiczProfile c θ) := Iff.rfl

/-- Positive-exponent gradient-bound characterization of `HasTwoSidedLojasiewiczAt`:
`c * |(φ y).toReal - (φ x₀).toReal| ^ θ ≤ ‖ξ‖` on a neighborhood of `x₀`. -/
theorem hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm {φ : E → EReal} {x₀ : E} {θ : ℝ} :
    HasTwoSidedLojasiewiczAt φ x₀ θ ↔
      θ ∈ Set.Ico 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
          ∀ y ∈ U, φ y ≠ ⊥ → φ y ≠ ⊤ →
            0 < |(φ y).toReal - (φ x₀).toReal| → |(φ y).toReal - (φ x₀).toReal| < η →
            ∀ ξ ∈ limitingSubdiff φ y,
              c * |(φ y).toReal - (φ x₀).toReal| ^ θ ≤ ‖ξ‖ := by
  constructor
  · rintro ⟨hθ, hbot, htop, U, hU, η, c, hc, hdes, hkl⟩
    refine ⟨hθ, hbot, htop, U, hU, η, hdes.eta_pos, c⁻¹, inv_pos.2 hc,
      fun y hy hybot hytop hpos hlt ξ hξ ↦ ?_⟩
    set t : ℝ := |(φ y).toReal - (φ x₀).toReal|
    have htθ_pos : 0 < t ^ θ := Real.rpow_pos_of_pos hpos θ
    have h1 := hkl y hy hybot hytop hpos hlt ξ hξ
    rw [TauCeti.deriv_lojasiewiczProfile hθ.2 hpos, Real.rpow_neg hpos.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos (inv_pos.2 hc) htθ_pos).le
    have hlhs : c⁻¹ * t ^ θ * (c * (t ^ θ)⁻¹ * ‖ξ‖) = ‖ξ‖ := by
      field_simp [hc.ne', htθ_pos.ne']
    linarith
  · rintro ⟨hθ, hbot, htop, U, hU, η, hη, c, hc, hkl⟩
    refine ⟨hθ, hbot, htop, U, hU, η, c⁻¹, inv_pos.2 hc,
      TauCeti.isDesingularizingOn_lojasiewiczProfile hη (inv_pos.2 hc) hθ,
      fun y hy hybot hytop hpos hlt ξ hξ ↦ ?_⟩
    set t : ℝ := |(φ y).toReal - (φ x₀).toReal|
    have htθ_pos : 0 < t ^ θ := Real.rpow_pos_of_pos hpos θ
    rw [TauCeti.deriv_lojasiewiczProfile hθ.2 hpos, Real.rpow_neg hpos.le]
    have h1 := hkl y hy hybot hytop hpos hlt ξ hξ
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos (inv_pos.2 hc) (inv_pos.2 htθ_pos)).le
    have hcancel : c⁻¹ * (t ^ θ)⁻¹ * (c * t ^ θ) = 1 := by
      field_simp [hc.ne', htθ_pos.ne']
    linarith

/-- **Exponent monotonicity**: if `φ` has `HasTwoSidedLojasiewiczAt φ x₀ θ₁`, then it also has
`HasTwoSidedLojasiewiczAt φ x₀ θ₂` for every `θ₂ ∈ Set.Ico θ₁ 1`. -/
theorem HasTwoSidedLojasiewiczAt.mono_exponent {φ : E → EReal} {x₀ : E} {θ₁ θ₂ : ℝ}
    (h : HasTwoSidedLojasiewiczAt φ x₀ θ₁) (hle : θ₁ ≤ θ₂) (hlt : θ₂ < 1) :
    HasTwoSidedLojasiewiczAt φ x₀ θ₂ := by
  rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm] at h ⊢
  rcases h with ⟨hθ₁, hbot, htop, U, hU, η, hη, c, hc, hkl⟩
  refine ⟨⟨hθ₁.1.trans hle, hlt⟩, hbot, htop, U, hU, min η 1, lt_min hη zero_lt_one, c, hc,
    fun y hy hybot hytop hpos hlt' ξ hξ ↦ ?_⟩
  set t : ℝ := |(φ y).toReal - (φ x₀).toReal|
  have ht_le1 : t ≤ 1 := (hlt'.trans_le (min_le_right η 1)).le
  have ht_ltη : t < η := hlt'.trans_le (min_le_left η 1)
  calc c * t ^ θ₂ ≤ c * t ^ θ₁ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hpos ht_le1 hle) hc.le
    _ ≤ ‖ξ‖ := hkl y hy hybot hytop hpos ht_ltη ξ hξ

/-- Having `HasTwoSidedLojasiewiczAt φ x₀ θ` implies `HasLocalQuasiAdditiveTwoSidedKLAt φ x₀`
(with quasi-additivity constant `1`). -/
theorem HasTwoSidedLojasiewiczAt.hasLocalQuasiAdditiveTwoSidedKLAt {φ : E → EReal} {x₀ : E}
    {θ : ℝ} (h : HasTwoSidedLojasiewiczAt φ x₀ θ) :
    HasLocalQuasiAdditiveTwoSidedKLAt φ x₀ := by
  rcases h with ⟨hθ, hbot, htop, U, hU, η, c, hc, hsat⟩
  exact ⟨hbot, htop, U, hU, η, 1, TauCeti.lojasiewiczProfile c θ,
    isQuasiAdditiveDesingularizingOn_lojasiewiczProfile hsat.1.eta_pos hc hθ, hsat⟩

/-- Having `HasTwoSidedLojasiewiczAt φ x₀ θ` implies `HasLocalTwoSidedKLAt φ x₀`. -/
theorem HasTwoSidedLojasiewiczAt.hasLocalTwoSidedKLAt {φ : E → EReal} {x₀ : E} {θ : ℝ}
    (h : HasTwoSidedLojasiewiczAt φ x₀ θ) : HasLocalTwoSidedKLAt φ x₀ :=
  h.hasLocalQuasiAdditiveTwoSidedKLAt.hasLocalTwoSidedKLAt

/-- Having `HasTwoSidedLojasiewiczAt φ x₀ θ` implies one-sided `HasLocalSubdiffKLAt φ x₀`. -/
theorem HasTwoSidedLojasiewiczAt.hasLocalSubdiffKLAt {φ : E → EReal} {x₀ : E} {θ : ℝ}
    (h : HasTwoSidedLojasiewiczAt φ x₀ θ) : HasLocalSubdiffKLAt φ x₀ :=
  h.hasLocalTwoSidedKLAt.hasLocalSubdiffKLAt

/-- For any strictly positive exponent `0 < θ`, `HasTwoSidedLojasiewiczAt φ x₀ θ` implies one-sided
`HasSubdiffLojasiewiczAt φ x₀ θ`. -/
theorem HasTwoSidedLojasiewiczAt.hasSubdiffLojasiewiczAt {φ : E → EReal} {x₀ : E} {θ : ℝ}
    (h : HasTwoSidedLojasiewiczAt φ x₀ θ) (hθ_pos : 0 < θ) :
    HasSubdiffLojasiewiczAt φ x₀ θ := by
  rcases h with ⟨hθ, hbot, htop, U, hU, η, c, hc, hsat⟩
  exact hasSubdiffLojasiewiczAt_iff.2
    ⟨⟨hθ_pos, hθ.2⟩, hbot, htop, U, hU, η, c, hc, hsat.satisfiesSubdiffKLOn⟩

/-! ### Automatic Two-Sided KL at Noncritical Points -/

private lemma exists_pos_norm_lower_bound_twoSided_of_zero_notMem_limitingSubdiff
    {φ : E → EReal} {x₀ : E}
    (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤)
    (h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff φ x₀) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ m > (0 : ℝ),
      ∀ y ∈ Metric.ball x₀ r, φ y ≠ ⊥ → φ y ≠ ⊤ →
        0 < |(φ y).toReal - (φ x₀).toReal| → |(φ y).toReal - (φ x₀).toReal| < η →
        ∀ ξ ∈ limitingSubdiff φ y, m ≤ ‖ξ‖ := by
  by_contra! hfail
  have hex (n : ℕ) : ∃ y ξ, y ∈ Metric.ball x₀ (1 / ((n : ℝ) + 1)) ∧
      |(φ y).toReal - (φ x₀).toReal| < 1 / ((n : ℝ) + 1) ∧
      ξ ∈ limitingSubdiff φ y ∧ ‖ξ‖ < 1 / ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, hy_ball, _, _, _, hy_lt, ξ, hξ, hnorm⟩ := hfail _ hn _ hn _ hn
    exact ⟨y, ξ, hy_ball, hy_lt, hξ, hnorm⟩
  choose u ξ hu_ball hval hξ_mem hξ_norm using hex
  exact h0 (mem_limitingSubdiff_of_tendsto hbot htop hξ_mem
    (tendsto_of_dist_lt_inv_succ fun n ↦ hu_ball n)
    (tendsto_of_dist_lt_inv_succ fun n ↦ by simpa [Real.dist_eq] using hval n)
    (tendsto_of_dist_lt_inv_succ fun n ↦ by simpa [dist_zero_right] using hξ_norm n))

/-- **Automatic two-sided Łojasiewicz property at noncritical points**: if `φ x₀` is finite and
`0 ∉ limitingSubdiff φ x₀`, then `HasTwoSidedLojasiewiczAt φ x₀ θ` holds for every
`θ ∈ Set.Ico 0 1`. -/
theorem hasTwoSidedLojasiewiczAt_of_zero_notMem_limitingSubdiff {φ : E → EReal} {x₀ : E} {θ : ℝ}
    (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤)
    (h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff φ x₀) (hθ : θ ∈ Set.Ico 0 1) :
    HasTwoSidedLojasiewiczAt φ x₀ θ := by
  have hzero : HasTwoSidedLojasiewiczAt φ x₀ 0 := by
    obtain ⟨r, hr, η, hη, m, hm, hbound⟩ :=
      exists_pos_norm_lower_bound_twoSided_of_zero_notMem_limitingSubdiff hbot htop h0
    rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨le_rfl, zero_lt_one⟩, hbot, htop, Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr,
      η, hη, m, hm, fun y hy hybot hytop hpos hlt ξ hξ ↦ ?_⟩
    rw [Real.rpow_zero, mul_one]
    exact hbound y hy hybot hytop hpos hlt ξ hξ
  exact hzero.mono_exponent hθ.1 hθ.2

/-- **Automatic quasi-additive two-sided KL at noncritical points**: if `φ x₀` is finite and
`0 ∉ limitingSubdiff φ x₀`, then `HasLocalQuasiAdditiveTwoSidedKLAt φ x₀`. -/
theorem hasLocalQuasiAdditiveTwoSidedKLAt_of_zero_notMem_limitingSubdiff {φ : E → EReal} {x₀ : E}
    (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤)
    (h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff φ x₀) :
    HasLocalQuasiAdditiveTwoSidedKLAt φ x₀ :=
  (hasTwoSidedLojasiewiczAt_of_zero_notMem_limitingSubdiff hbot htop h0
    ⟨le_rfl, zero_lt_one⟩).hasLocalQuasiAdditiveTwoSidedKLAt

/-- **Automatic two-sided KL at noncritical points**: if `φ x₀` is finite and
`0 ∉ limitingSubdiff φ x₀`, then `HasLocalTwoSidedKLAt φ x₀`. -/
theorem hasLocalTwoSidedKLAt_of_zero_notMem_limitingSubdiff {φ : E → EReal} {x₀ : E}
    (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤)
    (h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff φ x₀) :
    HasLocalTwoSidedKLAt φ x₀ :=
  (hasLocalQuasiAdditiveTwoSidedKLAt_of_zero_notMem_limitingSubdiff
    hbot htop h0).hasLocalTwoSidedKLAt

/-! ### Uniformized Two-Sided KL Lemmas on Compact Constant-Level Sets -/

private lemma satisfiesTwoSidedKLOn_finset_sum_of_tube {φ : E → EReal} {Ω : Set E}
    {c_star ε : ℝ} {s : Finset Ω} (hs : s.Nonempty)
    {r η : Ω → ℝ} {ψ : Ω → ℝ → ℝ}
    (htube : ∀ y, Metric.infDist y Ω < ε → ∃ x ∈ s, y ∈ Metric.ball x.val (r x))
    (hsat : ∀ x : Ω, SatisfiesTwoSidedKLOn φ (Metric.ball x.val (r x)) c_star (η x) (ψ x)) :
    SatisfiesTwoSidedKLOn φ {x : E | Metric.infDist x Ω < ε} c_star
      (s.inf' hs fun x ↦ η x) (fun t ↦ ∑ x ∈ s, ψ x t) := by
  let η₀ : ℝ := s.inf' hs fun x ↦ η x
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs).2 fun x _ ↦ (hsat x).1.eta_pos
  have hdes : TauCeti.IsDesingularizingOn η₀ (fun t ↦ ∑ x ∈ s, ψ x t) :=
    isDesingularizingOn_finset_sum' hs hη₀_pos fun x hx ↦
      (hsat x).1.mono hη₀_pos (Finset.inf'_le (f := fun z ↦ η z) hx)
  refine ⟨hdes, fun y hy hbot htop hpos hlt ξ hξ ↦ ?_⟩
  obtain ⟨x, hxs, hyx⟩ := htube y hy
  have hη_le : η₀ ≤ η x := Finset.inf'_le (f := fun z ↦ η z) hxs
  have h1 := (hsat x).2 y hyx hbot htop hpos (hlt.trans_le hη_le) ξ hξ
  set t : ℝ := |(φ y).toReal - c_star|
  have ht : t ∈ Set.Ioo 0 η₀ := ⟨hpos, hlt⟩
  have hderiv_eq : deriv (fun u ↦ ∑ z ∈ s, ψ z u) t = ∑ z ∈ s, deriv (ψ z) t :=
    (HasDerivAt.fun_sum fun z hz ↦
      (((hsat z).1.mono hη₀_pos
        (Finset.inf'_le (f := fun u ↦ η u) hz)).differentiableAt ht).hasDerivAt).deriv
  have hderiv_le : deriv (ψ x) t ≤ deriv (fun u ↦ ∑ z ∈ s, ψ z u) t := by
    rw [hderiv_eq]
    exact Finset.single_le_sum (fun z hz ↦
      (((hsat z).1.mono hη₀_pos (Finset.inf'_le (f := fun u ↦ η u) hz)).deriv_pos ht).le) hxs
  exact h1.trans (mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg ξ))

/-- **Uniformized two-sided Kurdyka–Łojasiewicz lemma**: if `Ω` is a nonempty compact subset of `E`
on which `φ` takes the constant finite value `c_star` and `HasLocalTwoSidedKLAt φ x` holds at every
`x ∈ Ω`, then there exist `ε > 0`, `η > 0`, and a single concave desingularizing function `ψ` such
that `SatisfiesTwoSidedKLOn φ {x | Metric.infDist x Ω < ε} c_star η ψ`. -/
theorem exists_uniform_twoSidedKL_of_isCompact {φ : E → EReal} {Ω : Set E} {c_star : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hconst : ∀ x ∈ Ω, φ x = (c_star : EReal))
    (hkl : ∀ x ∈ Ω, HasLocalTwoSidedKLAt φ x) :
    ∃ ε > (0 : ℝ), ∃ η ψ,
      SatisfiesTwoSidedKLOn φ {x : E | Metric.infDist x Ω < ε} c_star η ψ := by
  have hex : ∀ x : Ω, ∃ (r η : ℝ) (ψ : ℝ → ℝ),
      0 < r ∧ SatisfiesTwoSidedKLOn φ (Metric.ball x.val r) c_star η ψ := by
    intro x
    obtain ⟨_, _, U, hU, η, ψ, hsat⟩ := hkl x.val x.property
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    have htr : (φ x.val).toReal = c_star := by rw [hconst x.val x.property, EReal.toReal_coe]
    rw [htr] at hsat
    exact ⟨r, η, ψ, hr, hsat.mono_set hball⟩
  choose r η ψ hr_pos hsat using hex
  obtain ⟨s, hs, hε_pos, htube⟩ := exists_tube_subcover_of_isCompact hΩ_comp hΩ_ne hr_pos
  exact ⟨s.inf' hs (fun x ↦ r x / 2), hε_pos, s.inf' hs (fun x ↦ η x),
    fun t ↦ ∑ x ∈ s, ψ x t, satisfiesTwoSidedKLOn_finset_sum_of_tube hs htube hsat⟩

/-- **Uniformized quasi-additive two-sided Kurdyka–Łojasiewicz lemma**: if `Ω` is a nonempty
compact subset of `E` on which `φ` takes the constant finite value `c_star` and
`HasLocalQuasiAdditiveTwoSidedKLAt φ x` holds at every `x ∈ Ω`, then there exist `ε > 0`, `η > 0`,
`c > 0`, and a single quasi-additive concave desingularizing function `ψ` such that
`IsQuasiAdditiveDesingularizingOn η c ψ` and
`SatisfiesTwoSidedKLOn φ {x | Metric.infDist x Ω < ε} c_star η ψ`. -/
theorem exists_uniform_quasiAdditiveTwoSidedKL_of_isCompact {φ : E → EReal} {Ω : Set E}
    {c_star : ℝ} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hconst : ∀ x ∈ Ω, φ x = (c_star : EReal))
    (hkl : ∀ x ∈ Ω, HasLocalQuasiAdditiveTwoSidedKLAt φ x) :
    ∃ ε > (0 : ℝ), ∃ η c ψ,
      IsQuasiAdditiveDesingularizingOn η c ψ ∧
        SatisfiesTwoSidedKLOn φ {x : E | Metric.infDist x Ω < ε} c_star η ψ := by
  have hex : ∀ x : Ω, ∃ (r η c : ℝ) (ψ : ℝ → ℝ),
      0 < r ∧ IsQuasiAdditiveDesingularizingOn η c ψ ∧
        SatisfiesTwoSidedKLOn φ (Metric.ball x.val r) c_star η ψ := by
    intro x
    obtain ⟨_, _, U, hU, η, c, ψ, hqa, hsat⟩ := hkl x.val x.property
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    have htr : (φ x.val).toReal = c_star := by rw [hconst x.val x.property, EReal.toReal_coe]
    rw [htr] at hsat
    exact ⟨r, η, c, ψ, hr, hqa, hsat.mono_set hball⟩
  choose r η c ψ hr_pos hqa hsat using hex
  obtain ⟨s, hs, hε_pos, htube⟩ := exists_tube_subcover_of_isCompact hΩ_comp hΩ_ne hr_pos
  let η₀ : ℝ := s.inf' hs fun x ↦ η x
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs).2 fun x _ ↦ (hsat x).1.eta_pos
  refine ⟨s.inf' hs (fun x ↦ r x / 2), hε_pos, η₀, 2 * (s.card : ℝ) * s.sup' hs c,
    fun t ↦ ∑ x ∈ s, ψ x t, ?_, satisfiesTwoSidedKLOn_finset_sum_of_tube hs htube hsat⟩
  exact isQuasiAdditiveDesingularizingOn_finset_sum hs hη₀_pos fun x hx ↦
    (hqa x).mono_eta hη₀_pos (Finset.inf'_le (f := fun z ↦ η z) hx)

/-- **Uniformized two-sided Łojasiewicz lemma (exponent-preserving)**: if `Ω` is a nonempty
compact subset of `E` on which `φ` takes the constant finite value `c_star` and
`HasTwoSidedLojasiewiczAt φ x θ` holds at every `x ∈ Ω` for a fixed exponent `θ`, then there exist
`ε > 0`, `η > 0`, and `c > 0` such that `SatisfiesTwoSidedKLOn` holds on
`{x | Metric.infDist x Ω < ε}` with the single power profile `TauCeti.lojasiewiczProfile c θ`. -/
theorem exists_uniform_twoSidedLojasiewicz_of_isCompact {φ : E → EReal} {Ω : Set E}
    {c_star θ : ℝ} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hconst : ∀ x ∈ Ω, φ x = (c_star : EReal))
    (hkl : ∀ x ∈ Ω, HasTwoSidedLojasiewiczAt φ x θ) :
    ∃ ε > (0 : ℝ), ∃ η c : ℝ, 0 < c ∧
      SatisfiesTwoSidedKLOn φ {x : E | Metric.infDist x Ω < ε} c_star η
        (TauCeti.lojasiewiczProfile c θ) := by
  have ⟨w₀, hw₀⟩ := hΩ_ne
  have hθ : θ ∈ Set.Ico 0 1 := (hkl w₀ hw₀).1
  have hex : ∀ x : Ω, ∃ (r η c : ℝ),
      0 < r ∧ 0 < c ∧
        SatisfiesTwoSidedKLOn φ (Metric.ball x.val r) c_star η
          (TauCeti.lojasiewiczProfile c θ) := by
    intro x
    obtain ⟨_, _, _, U, hU, η, c, hc, hsat⟩ := hkl x.val x.property
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    have htr : (φ x.val).toReal = c_star := by rw [hconst x.val x.property, EReal.toReal_coe]
    rw [htr] at hsat
    exact ⟨r, η, c, hr, hc, hsat.mono_set hball⟩
  choose r η c hr_pos hc_pos hsat using hex
  obtain ⟨s, hs, hε_pos, htube⟩ := exists_tube_subcover_of_isCompact hΩ_comp hΩ_ne hr_pos
  let η₀ : ℝ := s.inf' hs fun x ↦ η x
  let c₀ : ℝ := s.sup' hs fun x ↦ c x
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs).2 fun x _ ↦ (hsat x).1.eta_pos
  have ⟨x₀, hx₀⟩ := hs
  have hc₀_pos : 0 < c₀ := (hc_pos x₀).trans_le (Finset.le_sup' (f := c) hx₀)
  refine ⟨s.inf' hs (fun x ↦ r x / 2), hε_pos, η₀, c₀, hc₀_pos,
    TauCeti.isDesingularizingOn_lojasiewiczProfile hη₀_pos hc₀_pos hθ,
    fun y hy hbot htop hpos hlt ξ hξ ↦ ?_⟩
  obtain ⟨x, hxs, hyx⟩ := htube y hy
  have hη_le : η₀ ≤ η x := Finset.inf'_le (f := fun z ↦ η z) hxs
  have hc_le : c x ≤ c₀ := Finset.le_sup' (f := c) hxs
  have h1 := (hsat x).2 y hyx hbot htop hpos (hlt.trans_le hη_le) ξ hξ
  rw [TauCeti.deriv_lojasiewiczProfile hθ.2 hpos] at h1 ⊢
  have hle : c x * |(φ y).toReal - c_star| ^ (-θ) ≤ c₀ * |(φ y).toReal - c_star| ^ (-θ) :=
    mul_le_mul_of_nonneg_right hc_le (Real.rpow_pos_of_pos hpos _).le
  exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg ξ))

end TwoSidedKL

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness for `IsQuasiAdditiveDesingularizingOn`: the square-root
Łojasiewicz profile `TauCeti.lojasiewiczProfile 1 (1 / 2)` is quasi-additive on `[0, 1)` with
constant `1`. -/
theorem exists_nontrivial_isQuasiAdditiveDesingularizingOn :
    ∃ (η c : ℝ) (ψ : ℝ → ℝ), IsQuasiAdditiveDesingularizingOn η c ψ :=
  ⟨1, 1, TauCeti.lojasiewiczProfile 1 (1 / 2),
    isQuasiAdditiveDesingularizingOn_lojasiewiczProfile zero_lt_one zero_lt_one
      ⟨by norm_num, by norm_num⟩⟩

/-- `[Nontrivial]` negative witness showing `IsQuasiAdditiveDesingularizingOn` is strictly
stronger than `TauCeti.IsDesingularizingOn`: the concave polynomial `t ↦ 2 * t - t ^ 2` is a
desingularizing function on `[0, 1)` whose derivative vanishes at `1`, so it fails
`IsQuasiAdditiveDesingularizingOn 1 c` for every `c : ℝ`. -/
theorem exists_nontrivial_isDesingularizingOn_not_isQuasiAdditive :
    ∃ (η : ℝ) (ψ : ℝ → ℝ),
      TauCeti.IsDesingularizingOn η ψ ∧ ∀ c : ℝ, ¬ IsQuasiAdditiveDesingularizingOn η c ψ := by
  let ψ : ℝ → ℝ := fun t ↦ 2 * t - t ^ 2
  have hderiv : ∀ r : ℝ, HasDerivAt ψ (2 - 2 * r) r := fun r ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) r := (hasDerivAt_id r).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
    simpa [ψ] using h1.fun_sub h2
  have hconc : ConcaveOn ℝ (Ico (0 : ℝ) 1) ψ := by
    refine ⟨convex_Ico 0 1, fun a _ b _ s t hs ht hst ↦ ?_⟩
    dsimp [ψ, smul_eq_mul]
    nlinarith [sq_nonneg (a - b), mul_nonneg hs ht]
  have hdes : TauCeti.IsDesingularizingOn 1 ψ := by
    refine (TauCeti.isDesingularizingOn_iff).2 ⟨zero_lt_one, by simp [ψ],
      (continuous_const.mul continuous_id |>.sub (continuous_id.pow 2)).continuousOn, hconc,
      fun r hr ↦ ⟨(hderiv r).differentiableAt, by rw [(hderiv r).deriv]; linarith [hr.2]⟩⟩
  refine ⟨1, ψ, hdes, fun c hqa ↦ ?_⟩
  have hc : 0 < c := hqa.const_pos
  let ε : ℝ := 1 / (4 * c + 2)
  have hden_pos : 0 < 4 * c + 2 := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt_half : ε < 1 / 2 := by
    dsimp [ε]; rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  let s : ℝ := (1 - ε) / 2
  have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hss_eq : s + s = 1 - ε := by dsimp [s]; ring
  have hineq := hqa.inv_deriv_add_le hs_mem hs_mem (by linarith)
  rw [(hderiv (s + s)).deriv, (hderiv s).deriv, hss_eq,
    show 2 - 2 * (1 - ε) = 2 * ε by ring, show 2 - 2 * s = 1 + ε by dsimp [s]; ring] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq (mul_pos (by linarith : 0 < 2 * ε)
    (by linarith : 0 < 1 + ε)).le
  rw [show 2 * ε * (1 + ε) * (2 * ε)⁻¹ = 1 + ε by field_simp [hε_pos.ne'],
    show 2 * ε * (1 + ε) * (c * ((1 + ε)⁻¹ + (1 + ε)⁻¹)) = 4 * c * ε by
      field_simp [(by linarith : 0 < 1 + ε).ne']; ring] at hmul
  have h4cε : 4 * c * ε < 1 := by dsimp [ε]; rw [mul_one_div, div_lt_one hden_pos]; linarith
  linarith

/-- `[Nontrivial]` positive witness for `HasTwoSidedLojasiewiczAt`,
`HasLocalQuasiAdditiveTwoSidedKLAt`, and `IsTwoSidedKLFun`: the quadratic `t ↦ (t ^ 2 : EReal)` on
`ℝ` has critical point `0`, satisfies `HasTwoSidedLojasiewiczAt` at `0` with exponent `1 / 2`, and
is a two-sided KL function everywhere. -/
theorem exists_nontrivial_hasTwoSidedLojasiewiczAt :
    ∃ (φ : ℝ → EReal) (x₀ : ℝ),
      (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff φ x₀ ∧
        HasTwoSidedLojasiewiczAt φ x₀ (1 / 2) ∧
        HasLocalQuasiAdditiveTwoSidedKLAt φ x₀ ∧
        IsTwoSidedKLFun φ := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2
  let φ : ℝ → EReal := fun t ↦ (g t : EReal)
  have hg_cd : ∀ y : ℝ, ContDiffAt ℝ 1 g y := fun y ↦ (contDiff_id.pow 2).contDiffAt
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (2 * y) y := fun y ↦ by
    simpa [g] using hasDerivAt_pow 2 y
  have h0_mem : (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff φ 0 := by
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd 0), Set.mem_singleton_iff,
      (hg_deriv 0).hasFDerivAt.fderiv]
    ext; simp
  have hloj : HasTwoSidedLojasiewiczAt φ 0 (1 / 2) := by
    rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 2, by norm_num, fun y _ _ _ _ _ ξ hξ ↦ ?_⟩
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd y), Set.mem_singleton_iff] at hξ
    have hξ1 : ξ 1 = 2 * y := by rw [hξ, (hg_deriv y).hasFDerivAt.fderiv]; simp
    have hnorm : 2 * |y| ≤ ‖ξ‖ := by
      have h1 : ‖ξ 1‖ ≤ ‖ξ‖ * ‖(1 : ℝ)‖ := ξ.le_opNorm 1
      rw [hξ1, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      exact h1
    have hrpow : |(φ y).toReal - (φ 0).toReal| ^ (1 / 2 : ℝ) = |y| := by
      simp only [φ, g, EReal.toReal_coe, zero_pow two_ne_zero, sub_zero,
        abs_of_nonneg (sq_nonneg y), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [hrpow]; exact hnorm
  have hfun : IsTwoSidedKLFun φ := by
    intro x _
    by_cases hx : x = 0
    · subst hx; exact hloj.hasLocalTwoSidedKLAt
    · refine hasLocalTwoSidedKLAt_of_zero_notMem_limitingSubdiff
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _) ?_
      rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd x), Set.mem_singleton_iff,
        (hg_deriv x).hasFDerivAt.fderiv]
      intro hzero
      have h1 : 2 * x = 0 := by simpa using congrArg (· (1 : ℝ)) hzero
      exact hx (by linarith)
  exact ⟨φ, 0, h0_mem, hloj, hloj.hasLocalQuasiAdditiveTwoSidedKLAt, hfun⟩

/-- `[Nontrivial]` negative witness for `HasLocalTwoSidedKLAt`, `HasLocalQuasiAdditiveTwoSidedKLAt`,
`IsTwoSidedKLFun`, and `HasTwoSidedLojasiewiczAt`: there exists `φ : ℝ → EReal` with nonempty
`limitingSubdiff φ 0` that fails all four predicates at `0`. -/
theorem exists_nontrivial_not_isTwoSidedKLFun :
    ∃ φ : ℝ → EReal,
      (limitingSubdiff φ 0).Nonempty ∧
        ¬ HasLocalTwoSidedKLAt φ 0 ∧
        ¬ HasLocalQuasiAdditiveTwoSidedKLAt φ 0 ∧
        ¬ IsTwoSidedKLFun φ ∧
        ∀ θ : ℝ, ¬ HasTwoSidedLojasiewiczAt φ 0 θ := by
  obtain ⟨φ, hne, hnot_loc, hnot_fun⟩ := exists_nontrivial_not_isSubdiffKLFun
  exact ⟨φ, hne,
    fun h ↦ hnot_loc h.hasLocalSubdiffKLAt,
    fun h ↦ hnot_loc h.hasLocalSubdiffKLAt,
    fun h ↦ hnot_fun h.isSubdiffKLFun,
    fun _ h ↦ hnot_loc h.hasLocalSubdiffKLAt⟩

end Witnesses

end VariationalAnalysis
