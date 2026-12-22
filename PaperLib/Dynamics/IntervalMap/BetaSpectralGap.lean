/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IntervalMap.BetaTransformation

import PaperLib.Dynamics.IntervalMap.RuellePerronFrobenius
import Mathlib.Analysis.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Transfer Operator, Bounded Variation Norm, and Spectral Gap for $\beta$-Transformations

Perron–Frobenius transfer operator $P_\beta$ on $[0, 1)$, bounded variation norm
$\|f\|_{\mathrm{BV}([0, 1))} = V_{[0, 1)}(f) + \int_{[0, 1)} |f(x)|\,dx$, adjointness duality
with `betaMap β`, base-case exponential convergence at $\beta = 2$, sharpness failure at
$\beta = 1$, the Hofbauer–Keller (1982) spectral gap theorem for all real $\beta > 1$ derived
from the general Ruelle–Perron–Frobenius theorem on $BV([0, 1))$, and exponential two-point and
four-point correlation decay corollaries for `parryMeasure β`.

All declarations in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.perronFrobeniusBeta`: Perron–Frobenius transfer operator $P_\beta$ of
  `betaMap β` on $[0, 1)$.
* `PaperLib.Dynamics.bvNormIco`: bounded variation norm
  $\|f\|_{\mathrm{BV}([0, 1))} = V_{[0, 1)}(f) + \int_{[0, 1)} |f|$.

## Main results

* `PaperLib.Dynamics.perronFrobeniusBeta_parryDensity`,
  `PaperLib.Dynamics.setIntegral_mul_comp_betaMap`,
  `PaperLib.Dynamics.setIntegral_mul_comp_betaMap_iterate`,
  `PaperLib.Dynamics.integral_parryMeasure_eq_setIntegral`: Parry eigenfunction invariance,
  transfer-operator duality, and `parryMeasure` integration.
* `PaperLib.Dynamics.integrableOn_of_boundedVariationOn_Ico`,
  `PaperLib.Dynamics.abs_le_bvNormIco`, `PaperLib.Dynamics.bvNormIco_mul_le`,
  `PaperLib.Dynamics.boundedVariationOn_perronFrobeniusBeta_iterate`: integrability, uniform
  bound, Banach-algebra product bound, and BV invariance under $P_\beta$.
* `PaperLib.Dynamics.bvNormIco_perronFrobeniusBeta_two_iterate_sub_le`,
  `PaperLib.Dynamics.not_spectralGap_perronFrobeniusBeta_one`: elementary spectral gap at
  $\beta = 2$ and failure of the spectral gap at $\beta = 1$.
* `PaperLib.Dynamics.hofbauerKeller_betaMap_spectralGap`: Hofbauer–Keller exponential spectral
  gap on $\mathrm{BV}([0, 1))$ for all real $\beta > 1$.
* `PaperLib.Dynamics.exists_betaMap_bv_powerBound`,
  `PaperLib.Dynamics.exists_betaMap_twoPoint_corrDecay`,
  `PaperLib.Dynamics.exists_betaMap_fourPoint_corrDecay`: uniform BV power bound and exponential
  two-point and four-point correlation decay for `parryMeasure`.

## References

* Franz Hofbauer and Gerhard Keller, *Ergodic properties of invariant measures for piecewise
  monotonic transformations*, Math. Z. **180** (1982), 119–140, `doi:10.1007/BF01215004`.
* Andrzej Lasota and James A. Yorke, *On the existence of invariant measures for piecewise
  monotonic transformations*, Trans. Amer. Math. Soc. **186** (1973), 481–488,
  `doi:10.1090/S0002-9947-1973-0335758-1`.
* Carlangelo Liverani, *Decay of correlations for piecewise expanding maps*, J. Stat. Phys. **78**
  (1995), 1111–1129, `doi:10.1007/BF02183704`.
* Abraham Boyarsky and Paweł Góra, *Laws of Chaos: Invariant Measures and Dynamical Systems in
  One Dimension*, Birkhäuser Boston, 1997, `doi:10.1007/978-1-4612-2024-4`.
* David Ruelle, *Dynamical Zeta Functions for Piecewise Monotone Maps of the Interval*, CRM
  Monogr. Ser. **4**, Amer. Math. Soc., 2004, `doi:10.1090/crmm/004`.
* I. Dey, I. Cherkaoui, *Deterministic Johnson--Lindenstrauss Projections from Pisot
  $β$-Transformations for Zero-Knowledge Private Routing*, arXiv:2608.13078 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics PaperLib.Analysis.BoundedVariation MeasureTheory Set
open scoped ENNReal

/-- The Perron–Frobenius transfer operator $P_\beta$ of `betaMap β` on $[0, 1)$. -/
noncomputable def perronFrobeniusBeta (β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (Nat.ceil β),
    if (x + (k : ℝ)) / β < 1 then (1 / β) * f ((x + (k : ℝ)) / β) else 0

theorem perronFrobeniusBeta_def (β : ℝ) (f : ℝ → ℝ) :
    perronFrobeniusBeta β f = fun x ↦ ∑ k : Fin (Nat.ceil β),
      if (x + (k : ℝ)) / β < 1 then (1 / β) * f ((x + (k : ℝ)) / β) else 0 := (rfl)

theorem perronFrobeniusBeta_apply (β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    perronFrobeniusBeta β f x = ∑ k : Fin (Nat.ceil β),
      if (x + (k : ℝ)) / β < 1 then (1 / β) * f ((x + (k : ℝ)) / β) else 0 := (rfl)

/-- `perronFrobeniusBeta β` sends the zero function to zero. -/
theorem perronFrobeniusBeta_zero (β x : ℝ) :
    perronFrobeniusBeta β (fun _ ↦ 0) x = 0 := by
  simp only [perronFrobeniusBeta_apply, mul_zero, ite_self, Finset.sum_const_zero]

/-- Additivity of `perronFrobeniusBeta β`. -/
theorem perronFrobeniusBeta_add (β : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    perronFrobeniusBeta β (fun y ↦ f y + g y) x =
      perronFrobeniusBeta β f x + perronFrobeniusBeta β g x := by
  simp only [perronFrobeniusBeta_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Scalar homogeneity of `perronFrobeniusBeta β`. -/
theorem perronFrobeniusBeta_smul (β c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    perronFrobeniusBeta β (fun y ↦ c * f y) x = c * perronFrobeniusBeta β f x := by
  simp only [perronFrobeniusBeta_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Subtractivity of `perronFrobeniusBeta β`. -/
theorem perronFrobeniusBeta_sub (β : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    perronFrobeniusBeta β (fun y ↦ f y - g y) x =
      perronFrobeniusBeta β f x - perronFrobeniusBeta β g x := by
  simp only [perronFrobeniusBeta_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Positivity of `perronFrobeniusBeta β` on functions nonnegative on $[0, 1)$. -/
theorem perronFrobeniusBeta_nonneg {β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ f y) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ perronFrobeniusBeta β f x :=
  Finset.sum_nonneg fun _ _ ↦ by
    split_ifs with hlt
    · exact mul_nonneg (by positivity)
        (hf _ ⟨div_nonneg (add_nonneg hx (Nat.cast_nonneg _)) hβ.le, hlt⟩)
    · exact le_rfl

/-- `perronFrobeniusBeta β` depends on $f$ only through its values on $[0, 1)$. -/
theorem perronFrobeniusBeta_congr_Ico {β : ℝ} (hβ : 1 < β) {f g : ℝ → ℝ}
    (hfg : EqOn f g (Ico (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    perronFrobeniusBeta β f x = perronFrobeniusBeta β g x :=
  Finset.sum_congr rfl fun _ _ ↦ by
    split_ifs with hlt
    · rw [hfg ⟨div_nonneg (add_nonneg hx.1 (Nat.cast_nonneg _)) (zero_lt_one.trans hβ).le, hlt⟩]
    · rfl

/-- Iterates of `perronFrobeniusBeta β` depend on $f$ only through its values on $[0, 1)$. -/
theorem perronFrobeniusBeta_iterate_congr_Ico {β : ℝ} (hβ : 1 < β) {f g : ℝ → ℝ}
    (hfg : EqOn f g (Ico (0 : ℝ) 1)) (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (perronFrobeniusBeta β)^[n] f x = (perronFrobeniusBeta β)^[n] g x := by
  induction n generalizing x with
  | zero => exact hfg hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact perronFrobeniusBeta_congr_Ico hβ (fun _ hy ↦ ih hy) hx

/-- Parry's normalized density is a fixed point of `perronFrobeniusBeta β` on $[0, 1)$. -/
theorem perronFrobeniusBeta_parryDensity {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    perronFrobeniusBeta β (parryDensity β) x = parryDensity β x :=
  perronFrobenius_parryDensity hβ hx

/-- Every iterate of `perronFrobeniusBeta β` fixes `parryDensity β` on $[0, 1)$. -/
theorem perronFrobeniusBeta_iterate_parryDensity {β : ℝ} (hβ : 1 < β) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    (perronFrobeniusBeta β)^[n] (parryDensity β) x = parryDensity β x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', perronFrobeniusBeta_congr_Ico hβ (fun _ hy ↦ ih hy) hx,
      perronFrobeniusBeta_parryDensity hβ hx]

/-- `perronFrobeniusBeta β` preserves Borel measurability. -/
@[fun_prop]
theorem measurable_perronFrobeniusBeta (β : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (perronFrobeniusBeta β f) := by
  rw [perronFrobeniusBeta_def]; refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hlin : Measurable fun x : ℝ ↦ (x + (k : ℝ)) / β :=
    (measurable_id.add measurable_const).div_const β
  exact Measurable.ite (measurableSet_lt hlin measurable_const)
    (measurable_const.mul (hf.comp hlin)) measurable_const

/-- Multiplicative pullback identity $P_\beta(f \cdot (g \circ T_\beta)) = (P_\beta f) \cdot g$. -/
theorem perronFrobeniusBeta_mul_comp {β : ℝ} (hβ : 1 < β) (f g : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    perronFrobeniusBeta β (fun y ↦ f y * g (betaMap β y)) x = perronFrobeniusBeta β f x * g x := by
  simp only [perronFrobeniusBeta_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs with hlt
  · rw [betaMap_apply, mul_div_cancel₀ _ (zero_lt_one.trans hβ).ne', Int.fract_add_natCast,
      Int.fract_eq_self.mpr hx, mul_assoc]
  · rw [zero_mul]

/-- Iterated multiplicative pullback identity on $[0, 1)$. -/
theorem perronFrobeniusBeta_iterate_mul_comp {β : ℝ} (hβ : 1 < β) (f g : ℝ → ℝ) (n : ℕ)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (perronFrobeniusBeta β)^[n] (fun y ↦ f y * g ((betaMap β)^[n] y)) x =
      (perronFrobeniusBeta β)^[n] f x * g x := by
  induction n generalizing g x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      perronFrobeniusBeta_congr_Ico hβ (fun _ hz ↦ by
        simpa only [Function.comp_apply, Function.iterate_succ_apply'] using ih (g ∘ betaMap β) hz)
        hx, perronFrobeniusBeta_mul_comp hβ ((perronFrobeniusBeta β)^[n] f) g hx]

private lemma branch_upper_mul_sub {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    β * min (((k : ℝ) + 1) / β) 1 - (k : ℝ) = min 1 (β - (k : ℝ)) := by
  rcases le_total (1 : ℝ) (β - (k : ℝ)) with h | h
  · rw [min_eq_left h, min_eq_left ((div_le_one hβ).mpr (by linarith))]; field_simp [hβ.ne']; ring
  · rw [min_eq_right h, min_eq_right ((one_le_div hβ).mpr (by linarith))]; ring

private lemma div_lt_one_of_mem_Ico_min {β : ℝ} (hβ : 0 < β) (k : ℕ) {y : ℝ}
    (hy : y ∈ Ico (0 : ℝ) (min 1 (β - (k : ℝ)))) : (y + (k : ℝ)) / β < 1 :=
  (div_lt_one hβ).mpr (by linarith [hy.2.trans_le (min_le_right 1 (β - (k : ℝ)))])

private lemma not_div_lt_one_of_mem_Ico_min {β : ℝ} (hβ : 0 < β) (k : ℕ) {y : ℝ}
    (hy : y ∈ Ico (min 1 (β - (k : ℝ))) 1) : ¬ (y + (k : ℝ)) / β < 1 := by
  rw [not_lt, one_le_div hβ]; rcases le_total (1 : ℝ) (β - (k : ℝ)) with h | h
  · have hy1 := hy.1; rw [min_eq_left h] at hy1; linarith [hy.2]
  · have hy1 := hy.1; rw [min_eq_right h] at hy1; linarith

private lemma integrableOn_branchTerm {β : ℝ} (hβ : 1 < β) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) (k : Fin (Nat.ceil β)) :
    IntegrableOn
      (fun x ↦ if (x + (k : ℝ)) / β < 1 then (1 / β) * f ((x + (k : ℝ)) / β) else 0)
      (Ico (0 : ℝ) 1) volume := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; have hklt : (k : ℝ) < β := Nat.lt_ceil.mp k.isLt
  let a : ℝ := (k : ℝ) / β; let b : ℝ := min (((k : ℝ) + 1) / β) 1; let c : ℝ := min 1 (β - (k : ℝ))
  have hab : a ≤ b :=
    le_min (div_le_div_of_nonneg_right (by linarith) hβ0.le) ((div_lt_one hβ0).mpr hklt).le
  have hc0 : 0 ≤ c := le_min zero_le_one (by linarith)
  have hcomp : IntervalIntegrable (fun x ↦ f (β⁻¹ * (x + (k : ℝ)))) volume 0 c := by
    have h1 := (((intervalIntegrable_iff_integrableOn_Ico_of_le hab).mpr
      (hf.mono_set (betaBranch_of_pos hβ0 k.val ▸ betaBranch_subset_Ico β k.val))).comp_mul_left
        (c := β⁻¹)).comp_add_right (k : ℝ)
    rwa [show a / β⁻¹ - (k : ℝ) = 0 by dsimp only [a]; field_simp [hβ0.ne']; ring,
      show b / β⁻¹ - (k : ℝ) = c by
        rw [div_inv_eq_mul, mul_comm]; exact branch_upper_mul_sub hβ0 k.val] at h1
  have h' : IntegrableOn (fun x ↦ (1 / β) * f (β⁻¹ * (x + (k : ℝ)))) (Ico (0 : ℝ) c) volume :=
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hc0).mp hcomp).const_mul (1 / β)
  rw [(Ico_union_Ico_eq_Ico hc0 (min_le_left _ _)).symm, integrableOn_union]
  exact ⟨h'.congr_fun (fun x hx ↦ by
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ (h (div_lt_one_of_mem_Ico_min hβ0 k.val hx)).elim,
        div_eq_inv_mul (x + (k : ℝ)) β]) measurableSet_Ico,
    (integrableOn_zero (s := Ico c 1)).congr_fun
      (fun _ hx ↦ by simp [not_div_lt_one_of_mem_Ico_min hβ0 k.val hx]) measurableSet_Ico⟩

/-- `perronFrobeniusBeta β` preserves Lebesgue integrability on $[0, 1)$. -/
theorem integrableOn_perronFrobeniusBeta {β : ℝ} (hβ : 1 < β) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) :
    IntegrableOn (perronFrobeniusBeta β f) (Ico (0 : ℝ) 1) volume :=
  perronFrobeniusBeta_def β f ▸ integrable_finsetSum _ fun k _ ↦ integrableOn_branchTerm hβ hf k

/-- Iterates of `perronFrobeniusBeta β` preserve Lebesgue integrability on $[0, 1)$. -/
theorem integrableOn_perronFrobeniusBeta_iterate {β : ℝ} (hβ : 1 < β) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) (n : ℕ) :
    IntegrableOn ((perronFrobeniusBeta β)^[n] f) (Ico (0 : ℝ) 1) volume := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ']; exact integrableOn_perronFrobeniusBeta hβ ih

private lemma integrableOn_mul_bounded {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s volume) (hg : Measurable g) {M : ℝ} (hM : ∀ x ∈ s, |g x| ≤ M) :
    IntegrableOn (fun x ↦ f x * g x) s volume := by
  refine Integrable.mono' (hf.norm.const_mul (max M 0))
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) (abs_nonneg _)

private lemma setIntegral_betaBranch_mul_comp {β : ℝ} (hβ : 1 < β) {f g : ℝ → ℝ}
    (k : Fin (Nat.ceil β)) :
    (∫ x in betaBranch β k.val, f x * g (betaMap β x)) =
      ∫ y in Ico (0 : ℝ) 1,
        (if (y + (k : ℝ)) / β < 1 then (1 / β) * f ((y + (k : ℝ)) / β) else 0) * g y := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; have hklt : (k : ℝ) < β := Nat.lt_ceil.mp k.isLt
  let a : ℝ := (k : ℝ) / β; let b : ℝ := min (((k : ℝ) + 1) / β) 1; let c : ℝ := min 1 (β - (k : ℝ))
  have hab : a ≤ b :=
    le_min (div_le_div_of_nonneg_right (by linarith) hβ0.le) ((div_lt_one hβ0).mpr hklt).le
  have hc0 : 0 ≤ c := le_min zero_le_one (by linarith)
  have hstep1 : (∫ x in betaBranch β k.val, f x * g (betaMap β x)) =
      ∫ x in Ico a b, f (((β * x - (k : ℝ)) + (k : ℝ)) / β) * g (β * x - (k : ℝ)) := by
    rw [betaBranch_of_pos hβ0]; exact setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
      rw [betaMap_eq_on_betaBranch β k.val (betaBranch_of_pos hβ0 k.val ▸ hx),
        sub_add_cancel, mul_div_cancel_left₀ x hβ0.ne']
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun y : ℝ ↦ f ((y + (k : ℝ)) / β) * g y) (a := a) (b := b) hβ0.ne' (k : ℝ)
  rw [show β * a - (k : ℝ) = 0 by dsimp only [a]; field_simp [hβ0.ne']; ring,
    branch_upper_mul_sub hβ0 k.val] at hsub
  rw [hstep1, MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    hsub, intervalIntegral.integral_of_le hc0, ← MeasureTheory.integral_Ico_eq_integral_Ioc,
    smul_eq_mul, ← integral_const_mul, (Ico_union_Ico_eq_Ico hc0 (min_le_left _ _)).symm]
  let F : ℝ → ℝ := fun y ↦
    (if (y + (k : ℝ)) / β < 1 then (1 / β) * f ((y + (k : ℝ)) / β) else 0) * g y
  have hIc_eq : (∫ y in Ico (0 : ℝ) c, β⁻¹ * (f ((y + (k : ℝ)) / β) * g y)) =
      ∫ y in Ico (0 : ℝ) c, F y := setIntegral_congr_fun measurableSet_Ico fun _ hy ↦ by
    simp [F, div_lt_one_of_mem_Ico_min hβ0 k.val hy, one_div, mul_assoc]
  have hzero : ∀ y ∈ Ico c 1, F y = 0 := fun _ hy ↦ by
    simp [F, not_div_lt_one_of_mem_Ico_min hβ0 k.val hy]
  by_cases hint : IntegrableOn F (Ico (0 : ℝ) c) volume
  · rw [setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico hint
      ((integrableOn_zero (s := Ico c 1) (μ := volume)).congr_fun
        (fun y hy ↦ (hzero y hy).symm) measurableSet_Ico),
      setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero, hIc_eq]
  · have hnot : ¬ IntegrableOn F (Ico (0 : ℝ) c ∪ Ico c 1) volume :=
      fun h ↦ hint (h.mono_set subset_union_left)
    rw [hIc_eq, integral_undef hint, integral_undef hnot]

/-- Transfer operator duality: `perronFrobeniusBeta β` is adjoint to `betaMap β` on $[0, 1)$. -/
theorem setIntegral_mul_comp_betaMap {β : ℝ} (hβ : 1 < β) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) (hg : Measurable g) {M : ℝ}
    (hM : ∀ x ∈ Ico (0 : ℝ) 1, |g x| ≤ M) :
    (∫ x in Ico (0 : ℝ) 1, f x * g (betaMap β x)) =
      ∫ x in Ico (0 : ℝ) 1, perronFrobeniusBeta β f x * g x := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hfg := integrableOn_mul_bounded measurableSet_Ico hf (hg.comp (measurable_betaMap β))
    fun x _ ↦ hM _ (betaMap_mem_Ico β x)
  have hsplit : (∫ x in Ico (0 : ℝ) 1, f x * g (betaMap β x)) =
      ∑ k : Fin (Nat.ceil β), ∫ x in betaBranch β k.val, f x * g (betaMap β x) := by
    conv_lhs => rw [show Ico (0 : ℝ) 1 = ⋃ k ∈ (Finset.univ : Finset (Fin (Nat.ceil β))),
      betaBranch β k.val by rw [← iUnion_fin_betaBranch hβ0]; simp]
    exact integral_biUnion_finset _ (fun k _ ↦ betaBranch_of_pos hβ0 k.val ▸ measurableSet_Ico)
      (fun _ _ _ _ hk ↦ pairwise_disjoint_betaBranch β (Fin.val_ne_of_ne hk))
      fun k _ ↦ hfg.mono_set (betaBranch_subset_Ico β k.val)
  rw [hsplit, Finset.sum_congr rfl fun k _ ↦ setIntegral_betaBranch_mul_comp hβ k,
    ← integral_finsetSum _ fun k _ ↦ integrableOn_mul_bounded measurableSet_Ico
      (integrableOn_branchTerm hβ hf k) hg hM]
  exact setIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
    rw [perronFrobeniusBeta_apply, Finset.sum_mul]

/-- Iterated transfer operator duality on $[0, 1)$. -/
theorem setIntegral_mul_comp_betaMap_iterate {β : ℝ} (hβ : 1 < β) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) (hg : Measurable g) {M : ℝ}
    (hM : ∀ x ∈ Ico (0 : ℝ) 1, |g x| ≤ M) (n : ℕ) :
    (∫ x in Ico (0 : ℝ) 1, f x * g ((betaMap β)^[n] x)) =
      ∫ x in Ico (0 : ℝ) 1, (perronFrobeniusBeta β)^[n] f x * g x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [setIntegral_congr_fun measurableSet_Ico fun x _ ↦
        (by simp only [Function.comp_apply, Function.iterate_succ_apply] :
          f x * g ((betaMap β)^[n + 1] x) = f x * (g ∘ (betaMap β)^[n]) (betaMap β x)),
      setIntegral_mul_comp_betaMap hβ hf (hg.comp ((measurable_betaMap β).iterate n))
        (fun _ hx ↦ hM _ (((mapsTo_betaMap_Ico β).iterate n) hx))]
    simpa only [Function.comp_apply, Function.iterate_succ_apply] using
      ih (integrableOn_perronFrobeniusBeta hβ hf)

/-- Iterates of `perronFrobeniusBeta β` preserve the Lebesgue integral on $[0, 1)$. -/
theorem setIntegral_perronFrobeniusBeta_iterate {β : ℝ} (hβ : 1 < β) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) (n : ℕ) :
    (∫ x in Ico (0 : ℝ) 1, (perronFrobeniusBeta β)^[n] f x) = ∫ x in Ico (0 : ℝ) 1, f x := by
  simpa only [mul_one] using (setIntegral_mul_comp_betaMap_iterate hβ hf (g := fun _ ↦ (1 : ℝ))
    measurable_const (M := 1) (fun _ _ ↦ by norm_num) n).symm

/-- Integration with respect to `parryMeasure β` equals the Lebesgue integral weighted by
`parryDensity β`. -/
theorem integral_parryMeasure_eq_setIntegral {β : ℝ} (hβ : 1 < β) (f : ℝ → ℝ) :
    ∫ x, f x ∂(parryMeasure β) = ∫ x in Ico (0 : ℝ) 1, parryDensity β x * f x := by
  rw [parryMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (antitone_parryDensity hβ).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ico fun _ hx ↦ by
    rw [ENNReal.toReal_ofReal (parryDensity_pos_of_mem_Ico hβ hx).le, smul_eq_mul]

/-- The bounded variation norm $\|f\|_{\mathrm{BV}([0, 1))} = V_{[0, 1)}(f) + \int_{[0, 1)} |f|$. -/
noncomputable def bvNormIco (f : ℝ → ℝ) : ℝ :=
  (eVariationOn f (Ico (0 : ℝ) 1)).toReal + ∫ x in Ico (0 : ℝ) 1, |f x|

theorem bvNormIco_def (f : ℝ → ℝ) :
    bvNormIco f = (eVariationOn f (Ico (0 : ℝ) 1)).toReal + ∫ x in Ico (0 : ℝ) 1, |f x| := (rfl)

/-- `bvNormIco f` is always nonnegative. -/
theorem bvNormIco_nonneg (f : ℝ → ℝ) : 0 ≤ bvNormIco f :=
  add_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Total variation on $[0, 1)$ is bounded above by `bvNormIco`. -/
theorem eVariationOn_toReal_le_bvNormIco (f : ℝ → ℝ) :
    (eVariationOn f (Ico (0 : ℝ) 1)).toReal ≤ bvNormIco f :=
  le_add_of_nonneg_right (integral_nonneg fun _ ↦ abs_nonneg _)

/-- The $L^1([0, 1))$ norm is bounded above by `bvNormIco`. -/
theorem integral_abs_le_bvNormIco (f : ℝ → ℝ) : (∫ x in Ico (0 : ℝ) 1, |f x|) ≤ bvNormIco f :=
  le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- `bvNormIco` depends only on the values of $f$ on $[0, 1)$. -/
theorem bvNormIco_congr {f g : ℝ → ℝ} (h : EqOn f g (Ico (0 : ℝ) 1)) :
    bvNormIco f = bvNormIco g := by
  rw [bvNormIco_def, bvNormIco_def, eVariationOn.congr h,
    setIntegral_congr_fun measurableSet_Ico fun _ hx ↦ by rw [h hx]]

private lemma eVariationOn_const_zero (c : ℝ) (s : Set ℝ) : eVariationOn (fun _ : ℝ ↦ c) s = 0 :=
  eVariationOn.constant_on (fun _ ⟨_, _, h⟩ _ ⟨_, _, h'⟩ ↦ h.symm.trans h')

private lemma eVariationOn_const_mul (c : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x ↦ c * f x) s = ENNReal.ofReal |c| * eVariationOn f s := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_mul, abs_zero, ENNReal.ofReal_zero, eVariationOn_const_zero]
  · have hlip : ∀ (a : ℝ) (g : ℝ → ℝ),
        eVariationOn (fun x ↦ a * g x) s ≤ ENNReal.ofReal |a| * eVariationOn g s := fun a g ↦ by
      have hK : LipschitzWith ⟨|a|, abs_nonneg a⟩ (fun y : ℝ ↦ a * y) :=
        LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp only [Real.dist_eq, ← mul_sub, abs_mul]; rfl
      rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg a)]
      exact (hK.lipschitzOnWith (s := univ)).comp_eVariationOn_le (mapsTo_univ _ _)
    refine le_antisymm (hlip c f) ?_
    have hinv := hlip c⁻¹ (fun x ↦ c * f x)
    rw [show (fun x ↦ c⁻¹ * (c * f x)) = f from
      funext fun x ↦ inv_mul_cancel_left₀ hc (f x)] at hinv
    exact (mul_le_mul_right hinv (ENNReal.ofReal |c|)).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c), ← abs_mul,
        mul_inv_cancel₀ hc, abs_one, ENNReal.ofReal_one, one_mul])

private lemma boundedVariationOn_const_mul (c : ℝ) {f : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) : BoundedVariationOn (fun x ↦ c * f x) s := by
  rw [BoundedVariationOn, eVariationOn_const_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf

private lemma eVariationOn_ite_lt_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    eVariationOn (fun y ↦ if y < b then f y else 0) (Ici a) ≤
      2 * eVariationOn f (Ico a b) + edist (f a) 0 := by
  classical
  let h : ℝ → ℝ := fun y ↦ if y < b then f y else 0
  have heq : eVariationOn h (Ico a b) = eVariationOn f (Ico a b) :=
    eVariationOn.congr fun _ hy ↦ by simp [h, hy.2]
  rw [eVariationOn]; refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  by_cases hall : ∀ i ≤ n, u i < b
  · exact (heq ▸ eVariationOn.sum_le_of_monotoneOn_Iic (f := h) (s := Ico a b) (hu.monotoneOn _)
      fun i hi ↦ ⟨hus i, hall i hi⟩).trans
        (le_trans (by rw [two_mul]; exact le_self_add) le_self_add)
  · push Not at hall; let m := Nat.find hall
    have hm_spec : m ≤ n ∧ b ≤ u m := Nat.find_spec hall
    have hm_min : ∀ i < m, u i < b := fun i hi ↦ by
      have hnot := Nat.find_min hall hi; push Not at hnot; exact hnot (hi.le.trans hm_spec.1)
    by_cases hm0 : m = 0
    · rw [hm0] at hm_spec
      rw [Finset.sum_eq_zero fun i _ ↦ by
        simp only [not_lt.mpr (hm_spec.2.trans (hu (Nat.zero_le i))),
          not_lt.mpr (hm_spec.2.trans (hu (Nat.zero_le (i + 1)))), ↓reduceIte, edist_self]]
      exact bot_le
    · have hsplit : ∑ i ∈ Finset.range n, edist (h (u (i + 1))) (h (u i)) =
          ∑ i ∈ Finset.range m, edist (h (u (i + 1))) (h (u i)) :=
        (Finset.sum_subset (Finset.range_mono hm_spec.1) fun i _ hi ↦ by
          rw [Finset.mem_range, not_lt] at hi
          simp [h, not_lt.mpr (hm_spec.2.trans (hu hi)),
            not_lt.mpr (hm_spec.2.trans (hu (hi.trans (Nat.le_succ i))))]).symm
      rw [hsplit, show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
      have hpre := heq ▸ eVariationOn.sum_le_of_monotoneOn_Iic (f := h) (s := Ico a b)
        (hu.monotoneOn _) (n := m - 1) fun i hi ↦ ⟨hus i, hm_min i (by omega)⟩
      have hu1 : b ≤ u ((m - 1) + 1) := by rw [show (m - 1) + 1 = m by omega]; exact hm_spec.2
      have hu0 : u (m - 1) ∈ Ico a b := ⟨hus (m - 1), hm_min (m - 1) (by omega)⟩
      have hcross : edist (h (u ((m - 1) + 1))) (h (u (m - 1))) ≤
          eVariationOn f (Ico a b) + edist (f a) 0 := by
        simp only [h, not_lt.mpr hu1, ↓reduceIte, hu0.2]; rw [edist_comm]
        exact (edist_triangle (f (u (m - 1))) (f a) 0).trans
          (add_le_add_left (eVariationOn.edist_le f hu0 ⟨le_rfl, hab⟩) _)
      exact (add_le_add hpre hcross).trans (by rw [two_mul, add_assoc])

private lemma boundedVariationOn_ite_lt_Ici {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Ico (0 : ℝ) 1)) :
    BoundedVariationOn (fun y ↦ if y < 1 then f y else 0) (Ici (0 : ℝ)) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hf,
    edist_ne_top _ _⟩) (eVariationOn_ite_lt_le zero_lt_one)

/-- Every function of bounded variation on $[0, 1)$ is Lebesgue integrable on $[0, 1)$. -/
theorem integrableOn_of_boundedVariationOn_Ico {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Ico (0 : ℝ) 1)) : IntegrableOn f (Ico (0 : ℝ) 1) volume := by
  let g : ℝ → ℝ := fun x ↦ if max 0 x < 1 then f (max 0 x) else 0
  have hg_bv : BoundedVariationOn g univ :=
    ne_top_of_le_ne_top (boundedVariationOn_ite_lt_Ici hf)
      (eVariationOn.comp_le_of_monotoneOn (fun y ↦ if y < 1 then f y else 0) (s := Ici (0 : ℝ))
        (fun x : ℝ ↦ max 0 x) (fun _ _ _ _ h ↦ max_le_max_left 0 h) (fun _ _ ↦ le_max_left _ _))
  have hg_int : IntegrableOn g (Ico (0 : ℝ) 1) volume := hg_bv.integrable
  exact hg_int.congr_fun (fun _ hx ↦ by simp [g, max_eq_right hx.1, hx.2]) measurableSet_Ico

private lemma integrableOn_abs_of_bv {f : ℝ → ℝ} (hf : BoundedVariationOn f (Ico (0 : ℝ) 1)) :
    IntegrableOn (fun y ↦ |f y|) (Ico (0 : ℝ) 1) volume := by
  have h : Integrable (fun y ↦ |f y|) (volume.restrict (Ico (0 : ℝ) 1)) := by
    simpa only [Real.norm_eq_abs] using (integrableOn_of_boundedVariationOn_Ico hf).norm
  exact h

/-- Pointwise uniform bound $|f(x)| \le \|f\|_{\mathrm{BV}([0, 1))}$ for $x \in [0, 1)$. -/
theorem abs_le_bvNormIco {f : ℝ → ℝ} (hf : BoundedVariationOn f (Ico (0 : ℝ) 1)) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) : |f x| ≤ bvNormIco f := by
  have hfi := integrableOn_abs_of_bv hf
  have hmono : (∫ _ in Ico (0 : ℝ) 1, |f x|) ≤
      ∫ y in Ico (0 : ℝ) 1, (|f y| + (eVariationOn f (Ico (0 : ℝ) 1)).toReal) :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hfi.add (integrableOn_const (by simp)))
      measurableSet_Ico fun y hy ↦ by
        have hdist : |f x - f y| ≤ (eVariationOn f (Ico (0 : ℝ) 1)).toReal := by
          simpa only [Real.dist_eq] using hf.dist_le hx hy
        linarith [show |f x| ≤ |f y| + |f x - f y| by
          simpa only [add_sub_cancel] using abs_add_le (f y) (f x - f y)]
  rw [setIntegral_const, integral_add hfi (integrableOn_const (by simp)), setIntegral_const,
    smul_eq_mul, smul_eq_mul, Real.volume_real_Ico, sub_zero, max_eq_left zero_le_one, one_mul,
    one_mul, add_comm] at hmono
  exact hmono

/-- Triangle inequality for `bvNormIco`. -/
theorem bvNormIco_add_le {f g : ℝ → ℝ} (hf : BoundedVariationOn f (Ico (0 : ℝ) 1))
    (hg : BoundedVariationOn g (Ico (0 : ℝ) 1)) :
    bvNormIco (fun x ↦ f x + g x) ≤ bvNormIco f + bvNormIco g := by
  rw [bvNormIco_def, bvNormIco_def, bvNormIco_def]
  have hvar : (eVariationOn (fun x ↦ f x + g x) (Ico (0 : ℝ) 1)).toReal ≤
      (eVariationOn f (Ico (0 : ℝ) 1)).toReal + (eVariationOn g (Ico (0 : ℝ) 1)).toReal :=
    ENNReal.toReal_add hf hg ▸ ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
      eVariationOn.add_le
  have hL1 : (∫ x in Ico (0 : ℝ) 1, |f x + g x|) ≤
      (∫ x in Ico (0 : ℝ) 1, |f x|) + ∫ x in Ico (0 : ℝ) 1, |g x| :=
    (integral_add (integrableOn_abs_of_bv hf) (integrableOn_abs_of_bv hg)) ▸
      setIntegral_mono_on (integrableOn_abs_of_bv (hf.add hg))
        ((integrableOn_abs_of_bv hf).add (integrableOn_abs_of_bv hg))
        measurableSet_Ico fun _ _ ↦ abs_add_le _ _
  linarith

/-- Absolute homogeneity of `bvNormIco`. -/
theorem bvNormIco_smul (c : ℝ) (f : ℝ → ℝ) : bvNormIco (fun x ↦ c * f x) = |c| * bvNormIco f := by
  rw [bvNormIco_def, bvNormIco_def, eVariationOn_const_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]
  simp_rw [abs_mul]; rw [integral_const_mul, mul_add]

/-- Subtractive triangle inequality for `bvNormIco`. -/
theorem bvNormIco_sub_le {f g : ℝ → ℝ} (hf : BoundedVariationOn f (Ico (0 : ℝ) 1))
    (hg : BoundedVariationOn g (Ico (0 : ℝ) 1)) :
    bvNormIco (fun x ↦ f x - g x) ≤ bvNormIco f + bvNormIco g := by
  rw [show (fun x ↦ f x - g x) = (fun x ↦ f x + (-1 : ℝ) * g x) from funext fun _ ↦ by ring]
  simpa only [bvNormIco_smul, abs_neg, abs_one, one_mul] using
    bvNormIco_add_le hf (boundedVariationOn_const_mul (-1) hg)

/-- Banach-algebra product bound $\|f g\|_{\mathrm{BV}} \le 2 \|f\|_{\mathrm{BV}}
\|g\|_{\mathrm{BV}}$ on $[0, 1)$. -/
theorem bvNormIco_mul_le {f g : ℝ → ℝ} (hf : BoundedVariationOn f (Ico (0 : ℝ) 1))
    (hg : BoundedVariationOn g (Ico (0 : ℝ) 1)) :
    bvNormIco (fun x ↦ f x * g x) ≤ 2 * bvNormIco f * bvNormIco g := by
  have hfin1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := bvNormIco f)) hg
  have hfin2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := bvNormIco g)) hf
  have hvar : (eVariationOn (fun x ↦ f x * g x) (Ico (0 : ℝ) 1)).toReal ≤
      bvNormIco f * (eVariationOn g (Ico (0 : ℝ) 1)).toReal +
        bvNormIco g * (eVariationOn f (Ico (0 : ℝ) 1)).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (eVariation_mul_le
      (fun x hx ↦
        Real.eNorm_eq_ofReal_abs (f x) ▸ ENNReal.ofReal_le_ofReal (abs_le_bvNormIco hf hx))
      (fun x hx ↦
        Real.eNorm_eq_ofReal_abs (g x) ▸ ENNReal.ofReal_le_ofReal (abs_le_bvNormIco hg hx)))
    rwa [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (bvNormIco_nonneg f),
      ENNReal.toReal_ofReal (bvNormIco_nonneg g)] at hto
  have hL1 : (∫ x in Ico (0 : ℝ) 1, |f x * g x|) ≤ bvNormIco f * ∫ x in Ico (0 : ℝ) 1, |g x| := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_abs_of_bv (hf.mul hg))
      ((integrableOn_abs_of_bv hg).const_mul _) measurableSet_Ico fun _ hx ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le_bvNormIco hf hx) (abs_nonneg _)
  have hprod := mul_le_mul_of_nonneg_left (eVariationOn_toReal_le_bvNormIco f) (bvNormIco_nonneg g)
  have hvg : bvNormIco f * (eVariationOn g (Ico (0 : ℝ) 1)).toReal +
      bvNormIco f * ∫ x in Ico (0 : ℝ) 1, |g x| = bvNormIco f * bvNormIco g := by
    rw [← mul_add, ← bvNormIco_def]
  rw [bvNormIco_def]; linarith

private lemma boundedVariationOn_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    {t : Set ℝ} (hF : ∀ i ∈ s, BoundedVariationOn (F i) t) :
    BoundedVariationOn (fun x ↦ ∑ i ∈ s, F i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, BoundedVariationOn, eVariationOn_const_zero]
    exact ENNReal.zero_ne_top
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = (fun x ↦ F a x + ∑ i ∈ s, F i x) from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- `perronFrobeniusBeta β` preserves bounded variation on $[0, 1)$ for $\beta > 1$. -/
theorem boundedVariationOn_perronFrobeniusBeta {β : ℝ} (hβ : 1 < β) {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Ico (0 : ℝ) 1)) :
    BoundedVariationOn (perronFrobeniusBeta β f) (Ico (0 : ℝ) 1) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [perronFrobeniusBeta_def]; refine boundedVariationOn_finset_sum Finset.univ _ fun k _ ↦ ?_
  let h : ℝ → ℝ := fun y ↦ (1 / β) * (if y < 1 then f y else 0)
  have hcomp : BoundedVariationOn (h ∘ fun x : ℝ ↦ (x + (k : ℝ)) / β) (Ico (0 : ℝ) 1) :=
    ne_top_of_le_ne_top (boundedVariationOn_const_mul (1 / β) (boundedVariationOn_ite_lt_Ici hf))
      (eVariationOn.comp_le_of_monotoneOn h (s := Ici (0 : ℝ)) (fun x : ℝ ↦ (x + (k : ℝ)) / β)
        (fun _ _ _ _ hxy ↦ div_le_div_of_nonneg_right (by linarith) hβ0.le)
        (fun _ hx ↦ div_nonneg (add_nonneg hx.1 (Nat.cast_nonneg _)) hβ0.le))
  exact hcomp.congr fun _ _ ↦ by dsimp only [Function.comp_apply, h]; split_ifs <;> ring

/-- Iterates of `perronFrobeniusBeta β` preserve bounded variation on $[0, 1)$ for $\beta > 1$. -/
theorem boundedVariationOn_perronFrobeniusBeta_iterate {β : ℝ} (hβ : 1 < β) {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Ico (0 : ℝ) 1)) (n : ℕ) :
    BoundedVariationOn ((perronFrobeniusBeta β)^[n] f) (Ico (0 : ℝ) 1) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ']; exact boundedVariationOn_perronFrobeniusBeta hβ ih

private lemma perronFrobeniusBeta_two_apply (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    perronFrobeniusBeta 2 f x = (1 / 2 : ℝ) * (f (x / 2) + f ((x + 1) / 2)) := by
  rw [perronFrobeniusBeta_apply, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      if (x + (k : ℝ)) / 2 < 1 then (1 / 2 : ℝ) * f ((x + (k : ℝ)) / 2) else 0),
    show Nat.ceil (2 : ℝ) = 2 by exact_mod_cast Nat.ceil_natCast 2,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : x / 2 < 1 := by linarith [hx.2]
  have h1 : (x + (1 : ℝ)) / 2 < 1 := by linarith [hx.2]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, h0, h1, ↓reduceIte]; ring

private lemma perronFrobeniusBeta_two_iterate_apply (f : ℝ → ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    (perronFrobeniusBeta 2)^[n] f x =
      (1 / 2 : ℝ) ^ n * ∑ k ∈ Finset.range (2 ^ n), f ((x + (k : ℝ)) / (2 : ℝ) ^ n) := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (perronFrobeniusBeta 2 f) hx]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        perronFrobeniusBeta 2 f ((x + (k : ℝ)) / (2 : ℝ) ^ n) =
          (1 / 2 : ℝ) * (f ((x + (k : ℝ)) / (2 : ℝ) ^ (n + 1)) +
            f ((x + ((k + 2 ^ n : ℕ) : ℝ)) / (2 : ℝ) ^ (n + 1))) := fun k hk ↦ by
      rw [perronFrobeniusBeta_two_apply f ⟨div_nonneg (add_nonneg hx.1 (Nat.cast_nonneg _)) hpow.le,
        (div_lt_one hpow).mpr (by
          have : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Finset.mem_range.mp hk
          linarith [hx.2])⟩]; congr 2
      · rw [div_div, pow_succ]
      · congr 1; rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        field_simp [hpow.ne']; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ n),
      ← pow_succ', Finset.sum_add_distrib, show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring,
      Finset.sum_range_add]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm k (2 ^ n)]

private lemma sum_eVariationOn_dyadic_le (f : ℝ → ℝ) (n m : ℕ) :
    (∑ k ∈ Finset.range m,
        eVariationOn f (Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n))) ≤
      eVariationOn f (Ico (0 : ℝ) ((m : ℝ) / (2 : ℝ) ^ n)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]; have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hunion : Ico (0 : ℝ) ((m : ℝ) / (2 : ℝ) ^ n) ∪
        Ico ((m : ℝ) / (2 : ℝ) ^ n) (((m : ℝ) + 1) / (2 : ℝ) ^ n) =
        Ico (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      push_cast; exact Ico_union_Ico_eq_Ico (div_nonneg (Nat.cast_nonneg _) hpow.le)
        (div_le_div_of_nonneg_right (by linarith) hpow.le)
    exact (add_le_add_left ih _).trans
      (hunion ▸ eVariationOn.add_le_union f fun _ hx _ hy ↦ (hx.2.trans_le hy.1).le)

private lemma setIntegral_dyadic_split {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) (n : ℕ) :
    ∀ m : ℕ, m ≤ 2 ^ n →
      (∫ y in Ico (0 : ℝ) ((m : ℝ) / (2 : ℝ) ^ n), f y) =
        ∑ k ∈ Finset.range m,
          ∫ y in Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n), f y := by
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle1 : (0 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ n := div_nonneg (Nat.cast_nonneg _) hpow.le
    have hle2 : (m : ℝ) / (2 : ℝ) ^ n ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by linarith) hpow.le
    have hle3 : ((m : ℝ) + 1) / (2 : ℝ) ^ n ≤ 1 := (div_le_one hpow).mpr (by exact_mod_cast hm)
    have hunion : Ico (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) =
        Ico (0 : ℝ) ((m : ℝ) / (2 : ℝ) ^ n) ∪
          Ico ((m : ℝ) / (2 : ℝ) ^ n) (((m : ℝ) + 1) / (2 : ℝ) ^ n) := by
      push_cast; exact (Ico_union_Ico_eq_Ico hle1 hle2).symm
    rw [hunion, setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
      (hf.mono_set (Ico_subset_Ico_right (hle2.trans hle3)))
      (hf.mono_set (Ico_subset_Ico hle1 hle3)), ih (Nat.le_of_succ_le hm), Finset.sum_range_succ]

private lemma eVariationOn_finset_sum_le {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (t : Set ℝ) :
    eVariationOn (fun x ↦ ∑ i ∈ s, F i x) t ≤ ∑ i ∈ s, eVariationOn (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, eVariationOn_const_zero, le_rfl]
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = (fun x ↦ F a x + ∑ i ∈ s, F i x) from
      funext fun _ ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact (eVariationOn.add_le (f := F a) (g := fun x ↦ ∑ i ∈ s, F i x)).trans (by gcongr)

/-- Elementary base-case spectral gap at $\beta = 2$: the doubling-map transfer operator
contracts the BV norm of zero-mean deviations at exact geometric rate $2^{-n}$. -/
theorem bvNormIco_perronFrobeniusBeta_two_iterate_sub_le {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Ico (0 : ℝ) 1)) (n : ℕ) :
    bvNormIco (fun x ↦ (perronFrobeniusBeta 2)^[n] f x -
      (∫ y in Ico (0 : ℝ) 1, f y) * parryDensity 2 x) ≤
      2 * (1 / 2 : ℝ) ^ n * bvNormIco f := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let I : ℕ → Set ℝ := fun k ↦ Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)
  let c : ℝ := ∫ y in Ico (0 : ℝ) 1, f y
  let g : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) ^ n * (∑ k ∈ Finset.range (2 ^ n), f ((x + (k : ℝ)) / (2 : ℝ) ^ n)) - c
  rw [bvNormIco_congr (g := g) fun x hx ↦ by
    dsimp only [g]; rw [perronFrobeniusBeta_two_iterate_apply f n hx,
      show parryDensity 2 x = 1 by simpa using parryDensity_natCast_of_mem_Ico (m := 2) le_rfl hx,
      mul_one], bvNormIco_def]
  have hdyad : (∑ k ∈ Finset.range (2 ^ n), eVariationOn f (I k)) ≤
      eVariationOn f (Ico (0 : ℝ) 1) := by
    simpa [Nat.cast_pow, Nat.cast_ofNat, div_self hpow.ne'] using
      sum_eVariationOn_dyadic_le f n (2 ^ n)
  have hvar_e : eVariationOn g (Ico (0 : ℝ) 1) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * eVariationOn f (Ico (0 : ℝ) 1) := by
    have hsub_c : eVariationOn g (Ico (0 : ℝ) 1) =
        eVariationOn (fun x ↦ (1 / 2 : ℝ) ^ n *
          ∑ k ∈ Finset.range (2 ^ n), f ((x + (k : ℝ)) / (2 : ℝ) ^ n)) (Ico (0 : ℝ) 1) := by
      simpa only [Function.comp_def] using (eVariationOn.comp_eq_of_edist_eq
        (g := fun y : ℝ ↦ y - c) (f := fun x ↦ (1 / 2 : ℝ) ^ n *
          ∑ k ∈ Finset.range (2 ^ n), f ((x + (k : ℝ)) / (2 : ℝ) ^ n))
        (s := Ico (0 : ℝ) 1) fun _ _ _ _ ↦ by simp [edist_dist, Real.dist_eq])
    rw [hsub_c, eVariationOn_const_mul, abs_of_nonneg (by positivity)]; gcongr
    exact (eVariationOn_finset_sum_le _ _ _).trans ((Finset.sum_le_sum fun k _ ↦
      eVariationOn.comp_le_of_monotoneOn f (s := I k) (fun x : ℝ ↦ (x + (k : ℝ)) / (2 : ℝ) ^ n)
        (fun _ _ _ _ hxy ↦ div_le_div_of_nonneg_right (by linarith) hpow.le)
        (fun _ hx ↦ ⟨div_le_div_of_nonneg_right (by linarith [hx.1]) hpow.le,
          div_lt_div_of_pos_right (by linarith [hx.2]) hpow⟩)).trans hdyad)
  have hvar : (eVariationOn g (Ico (0 : ℝ) 1)).toReal ≤
      (1 / 2 : ℝ) ^ n * (eVariationOn f (Ico (0 : ℝ) 1)).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hvar_e
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
  have hfi := integrableOn_of_boundedVariationOn_Ico hf
  have hsubI : ∀ k < 2 ^ n, I k ⊆ Ico (0 : ℝ) 1 := fun k hk ↦
    Ico_subset_Ico (div_nonneg (Nat.cast_nonneg _) hpow.le)
      ((div_le_one hpow).mpr (by exact_mod_cast hk))
  have hvol : ∀ k : ℕ, volume.real (I k) = (1 / 2 : ℝ) ^ n := fun k ↦ by
    rw [Real.volume_real_Ico, show (((k : ℝ) + 1) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n) =
      (1 / 2 : ℝ) ^ n by rw [one_div_pow]; ring, max_eq_left (by positivity)]
  have hpt : ∀ x ∈ Ico (0 : ℝ) 1,
      |g x| ≤ (1 / 2 : ℝ) ^ n * (eVariationOn f (Ico (0 : ℝ) 1)).toReal := fun x hx ↦ by
    have hgx : g x = ∑ k ∈ Finset.range (2 ^ n),
        ∫ y in I k, (f ((x + (k : ℝ)) / (2 : ℝ) ^ n) - f y) := by
      have hc : c = ∑ k ∈ Finset.range (2 ^ n), ∫ y in I k, f y := by
        simpa [Nat.cast_pow, Nat.cast_ofNat, div_self hpow.ne'] using
          setIntegral_dyadic_split hfi n (2 ^ n) le_rfl
      dsimp only [g]; rw [hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [integral_sub (integrableOn_const (by simp [I]))
          (hfi.mono_set (hsubI k (Finset.mem_range.mp hk))), setIntegral_const, smul_eq_mul, hvol k]
    have hterm_bd : ∀ k ∈ Finset.range (2 ^ n),
        |∫ y in I k, (f ((x + (k : ℝ)) / (2 : ℝ) ^ n) - f y)| ≤
          (1 / 2 : ℝ) ^ n * (eVariationOn f (I k)).toReal := fun k hk ↦ by
      have hsub := hsubI k (Finset.mem_range.mp hk)
      have hxI : (x + (k : ℝ)) / (2 : ℝ) ^ n ∈ I k :=
        ⟨div_le_div_of_nonneg_right (by linarith [hx.1]) hpow.le,
          div_lt_div_of_pos_right (by linarith [hx.2]) hpow⟩
      have h_int : Integrable (fun y ↦ |f ((x + (k : ℝ)) / (2 : ℝ) ^ n) - f y|)
          (volume.restrict (I k)) := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          ((integrableOn_const (by simp [I])).sub (hfi.mono_set hsub)).norm
      have hconst : IntegrableOn (fun _ ↦ (eVariationOn f (I k)).toReal) (I k) volume :=
        integrableOn_const (by simp [I])
      exact abs_integral_le_integral_abs.trans ((setIntegral_mono_on h_int hconst measurableSet_Ico
        fun _ hy ↦ by simpa only [Real.dist_eq] using (hf.mono hsub).dist_le hxI hy).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, hvol k]))
    exact (hgx ▸ Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_bd).trans
      ((by rw [← Finset.mul_sum, ENNReal.toReal_sum fun k hk ↦
        hf.mono (hsubI k (Finset.mem_range.mp hk))] : _ = _).trans_le
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf hdyad) (by positivity))))
  have hL1 : (∫ x in Ico (0 : ℝ) 1, |g x|) ≤
      (1 / 2 : ℝ) ^ n * (eVariationOn f (Ico (0 : ℝ) 1)).toReal := by
    have hg_bv : BoundedVariationOn g (Ico (0 : ℝ) 1) :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hvar_e
    simpa only [setIntegral_const, smul_eq_mul, Real.volume_real_Ico, sub_zero,
      max_eq_left zero_le_one, one_mul] using
      setIntegral_mono_on (integrableOn_abs_of_bv hg_bv) (integrableOn_const (by simp))
        measurableSet_Ico hpt
  have hle_v := mul_le_mul_of_nonneg_left (eVariationOn_toReal_le_bvNormIco f)
    (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity)
  linarith

/-- Sharpness counterexample at $\beta = 1$: the identity map on $[0, 1)$ has no spectral gap
in `bvNormIco`, showing that the strict expansion hypothesis $1 < \beta$ is essential. -/
theorem not_spectralGap_perronFrobeniusBeta_one :
    ¬ ∃ C θ : ℝ, 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (f : ℝ → ℝ), BoundedVariationOn f (Ico (0 : ℝ) 1) → ∀ n : ℕ,
        bvNormIco (fun x ↦ (perronFrobeniusBeta 1)^[n] f x -
          (∫ y in Ico (0 : ℝ) 1, f y)) ≤ C * θ ^ n * bvNormIco f := by
  rintro ⟨C, θ, _, hθ0, hθ1, hgap⟩
  have hone : ∀ (g : ℝ → ℝ) (n : ℕ) {x : ℝ}, x ∈ Ico (0 : ℝ) 1 →
      (perronFrobeniusBeta 1)^[n] g x = g x := fun g n ↦ by
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply', perronFrobeniusBeta_apply, Fin.sum_univ_eq_sum_range
          (fun k : ℕ ↦ if (x + (k : ℝ)) / 1 < 1 then
            (1 / 1 : ℝ) * (perronFrobeniusBeta 1)^[n] g ((x + (k : ℝ)) / 1) else 0),
        show Nat.ceil (1 : ℝ) = 1 by exact_mod_cast Nat.ceil_natCast 1, Finset.sum_range_one]
      simp only [Nat.cast_zero, add_zero, div_one, hx.2, ↓reduceIte, one_mul]; exact ih hx
  let f : ℝ → ℝ := fun x ↦ x - 1 / 2
  have hf_bv : BoundedVariationOn f (Ico (0 : ℝ) 1) :=
    ((BoundedVariationOn.id_Icc (0 : ℝ) 1).mono Ico_subset_Icc_self).sub (by
      rw [BoundedVariationOn, eVariationOn_const_zero]; exact ENNReal.zero_ne_top)
  have hf_int : (∫ y in Ico (0 : ℝ) 1, f y) = 0 := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hsym := intervalIntegral.integral_comp_sub_left (f := f) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at hsym
    have hneg : (∫ x in (0 : ℝ)..1, f (1 - x)) = -∫ x in (0 : ℝ)..1, f x := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [f]; ring
    linarith
  have hf_pos : 0 < bvNormIco f := by
    have hed : ENNReal.ofReal (1 / 2 : ℝ) ≤ eVariationOn f (Ico (0 : ℝ) 1) := by
      have h := eVariationOn.edist_le f (s := Ico (0 : ℝ) 1) (x := (0 : ℝ)) (y := (1 / 2 : ℝ))
        ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
      rwa [show edist (f 0) (f (1 / 2)) = ENNReal.ofReal (1 / 2 : ℝ) by
        rw [edist_dist, Real.dist_eq]; dsimp only [f]; norm_num] at h
    have hv : (1 / 2 : ℝ) ≤ (eVariationOn f (Ico (0 : ℝ) 1)).toReal := by
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        ENNReal.toReal_mono hf_bv hed
    linarith [eVariationOn_toReal_le_bvNormIco f]
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * θ ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul C
  obtain ⟨n, hnlt⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  have hn := hgap f hf_bv n
  have hcongr : EqOn (fun x ↦ (perronFrobeniusBeta 1)^[n] f x - ∫ y in Ico (0 : ℝ) 1, f y) f
      (Ico (0 : ℝ) 1) := fun x hx ↦ by dsimp only; rw [hone f n hx, hf_int, sub_zero]
  rw [bvNormIco_congr hcongr] at hn; nlinarith

private lemma intervalTransferOp_betaMap_eq {β : ℝ} (hβ : 1 < β) (w : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    intervalTransferOp (betaMap β) 0 w x = β * perronFrobeniusBeta β w x := by
  classical
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  let g : Fin (Nat.ceil β) → ℝ := fun k ↦ (x + (k : ℝ)) / β
  let S : Finset (Fin (Nat.ceil β)) := Finset.univ.filter fun k ↦ g k < 1
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    dsimp only [g] at h
    have h1 : x + (k₁ : ℝ) = x + (k₂ : ℝ) := by
      have := congrArg (· * β) h
      simpa [div_mul_cancel₀ _ hβ0.ne'] using this
    exact Fin.ext (by exact_mod_cast add_left_cancel h1)
  have hpre : {y ∈ Ico (0 : ℝ) 1 | betaMap β y = x} = (S.image g : Set ℝ) := by
    ext y
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_ofPred_eq, betaMap_def, S]
    refine ⟨fun ⟨⟨hy0, hy1⟩, hyx⟩ ↦ ?_, fun ⟨k, hklt, hky⟩ ↦ ?_⟩
    · have hby_nn : 0 ≤ β * y := mul_nonneg hβ0.le hy0
      have hby_lt : β * y < β := by nlinarith
      have hk_lt : ⌊β * y⌋₊ < Nat.ceil β :=
        Nat.lt_ceil.mpr ((Nat.floor_le hby_nn).trans_lt hby_lt)
      have hfl : (⌊β * y⌋ : ℝ) = (⌊β * y⌋₊ : ℝ) := by
        rw [← Int.cast_natCast]
        exact congrArg Int.cast (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hby_nn,
          by exact_mod_cast Nat.lt_floor_add_one (β * y)⟩)
      have hfr : β * y - (⌊β * y⌋₊ : ℝ) = x := by
        change β * y - (⌊β * y⌋ : ℝ) = x at hyx
        rwa [← hfl]
      have hgy : g ⟨⌊β * y⌋₊, hk_lt⟩ = y := by
        dsimp only [g]; field_simp [hβ0.ne']; linarith
      exact ⟨⟨⌊β * y⌋₊, hk_lt⟩, hgy.symm ▸ hy1, hgy⟩
    · subst hky
      refine ⟨⟨div_nonneg (add_nonneg hx.1 (Nat.cast_nonneg _)) hβ0.le, hklt⟩, ?_⟩
      dsimp only [g]
      rw [mul_div_cancel₀ _ hβ0.ne', Int.fract_add_natCast, Int.fract_eq_self.mpr hx]
  rw [intervalTransferOp_def, hpre, finsum_mem_coe_finset,
    Finset.sum_image (fun a _ b _ h ↦ hg_inj h), perronFrobeniusBeta_apply, Finset.mul_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [S, g]; split_ifs
  · change Real.exp 0 * w ((x + (k : ℝ)) / β) = β * ((1 / β) * w ((x + (k : ℝ)) / β))
    rw [Real.exp_zero, one_mul, ← mul_assoc, mul_one_div_cancel hβ0.ne', one_mul]
  · rw [mul_zero]

private lemma iterate_intervalTransferOp_betaMap_eq {β : ℝ} (hβ : 1 < β) (w : ℝ → ℝ) (n : ℕ)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (intervalTransferOp (betaMap β) 0)^[n] w x = β ^ n * (perronFrobeniusBeta β)^[n] w x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      intervalTransferOp_betaMap_eq hβ _ hx,
      perronFrobeniusBeta_congr_Ico hβ (fun _ hy ↦ ih hy) hx,
      perronFrobeniusBeta_smul, ← mul_assoc, ← pow_succ']

private lemma potentialTopRate_betaMap_zero (β : ℝ) :
    potentialTopRate (betaMap β) 0 = 1 := by
  have hne : (Ico (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_lt_one⟩
  simp [potentialTopRate_def, show ∀ n, potentialTopGrowth (betaMap β) 0 n = 1 from
    fun _ ↦ by simp [potentialTopGrowth_def, hne]]

private lemma transferVolRate_betaMap_zero {β : ℝ} (hβ : 1 < β) :
    transferVolRate (betaMap β) 0 = β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hg : ∀ n : ℕ, transferVolGrowth (betaMap β) 0 n = β ^ n := fun n ↦ by
    have hcons := setIntegral_perronFrobeniusBeta_iterate hβ (f := (1 : ℝ → ℝ))
      (integrableOn_const (by simp)) n
    rw [transferVolGrowth_def,
      setIntegral_congr_fun measurableSet_Ico fun x hx ↦
        iterate_intervalTransferOp_betaMap_eq hβ 1 n hx,
      integral_const_mul, hcons,
      show (∫ x in Ico (0 : ℝ) 1, (1 : ℝ → ℝ) x) = 1 by
        simp [Real.volume_real_Ico], mul_one]
  rw [transferVolRate_def]
  have htend : Filter.Tendsto (fun n : ℕ ↦ (transferVolGrowth (betaMap β) 0 n) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds β) :=
    (tendsto_const_nhds (x := β)).congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only
      rw [hg n, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]⟩)
  exact htend.limsup_eq

private lemma liftIcoMeasure_restrictIcoMeasure_volume :
    liftIcoMeasure (restrictIcoMeasure (volume : Measure ℝ)) =
      (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := by
  ext A hA
  rw [liftIcoMeasure_apply _ hA, restrictIcoMeasure_apply _ (hA.preimage measurable_subtypeVal),
    Subtype.image_preimage_coe, Measure.restrict_apply hA, inter_comm]

private lemma integral_restrictIcoMeasure_volume_eq {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x : Set.Ico (0 : ℝ) 1, g x.val ∂(restrictIcoMeasure (volume : Measure ℝ))) =
      ∫ x in Ico (0 : ℝ) 1, g x := by
  rw [← integral_liftIcoMeasure (hg.indicator measurableSet_Ico),
    liftIcoMeasure_restrictIcoMeasure_volume]

private lemma integral_bv_restrictIcoMeasure_eq
    (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    (∫ x, w x ∂(restrictIcoMeasure (volume : Measure ℝ))) =
      ∫ x in Ico (0 : ℝ) 1, extendIco w x := by
  rw [← integral_restrictIcoMeasure_volume_eq
    (measurable_extendIco (measurable_boundedVariationFun w))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (extendIco_coe w x).symm)

private lemma bvL1Norm_eq_bvNormIco_extendIco
    (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    bvL1Norm w = bvNormIco (extendIco w) := by
  have hvar : w.variation = (eVariationOn (extendIco w) (Ico (0 : ℝ) 1)).toReal := by
    rw [BoundedVariationFun.variation_def, ← eVariationOn_subtype_eq (extendIco w) _]
    congr 2; exact funext fun x ↦ (extendIco_coe w x).symm
  have habs : (∫ x : Set.Ico (0 : ℝ) 1, |w x| ∂(restrictIcoMeasure (volume : Measure ℝ))) =
      ∫ x in Ico (0 : ℝ) 1, |extendIco w x| := by
    rw [← integral_restrictIcoMeasure_volume_eq (g := fun x ↦ |extendIco w x|)
      (continuous_abs.measurable.comp
        (measurable_extendIco (measurable_boundedVariationFun w)))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [extendIco_coe])
  rw [bvL1Norm_def, bvNormIco_def, hvar, habs]

private lemma measure_eq_of_forall_bv_integral_eq'
    {μ₁ μ₂ : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ f : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ, ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) :
    μ₁ = μ₂ := by
  have hlift : liftIcoMeasure μ₁ = liftIcoMeasure μ₂ := by
    have _ := isProbabilityMeasure_liftIcoMeasure_iff.mpr (inferInstance : IsProbabilityMeasure μ₁)
    have _ := isProbabilityMeasure_liftIcoMeasure_iff.mpr (inferInstance : IsProbabilityMeasure μ₂)
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    let χ : Set.Ico (0 : ℝ) 1 → ℝ := (Subtype.val ⁻¹' Iic t).indicator 1
    have hanti : Antitone χ := fun x y hxy ↦ by
      dsimp only [χ]; by_cases hy : y ∈ Subtype.val ⁻¹' Iic t
      · simp [hy, show x ∈ Subtype.val ⁻¹' Iic t from
          le_trans (Subtype.coe_le_coe.mpr hxy) hy]
      · rw [indicator_of_notMem hy]; by_cases hx : x ∈ Subtype.val ⁻¹' Iic t <;> simp [hx]
    have hχ_mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
      dsimp only [χ]; by_cases hx : x ∈ Subtype.val ⁻¹' Iic t <;> simp [hx]
    have hbv : BoundedVariationOn χ univ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_)
      have hstep : ∀ i ∈ Finset.range n,
          edist (χ (u (i + 1))) (χ (u i)) = ENNReal.ofReal (χ (u i) - χ (u (i + 1))) :=
        fun i _ ↦ by
          rw [edist_dist, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (hanti (hu (Nat.le_succ i))))]
      rw [Finset.sum_congr rfl hstep, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        sub_nonneg.mpr (hanti (hu (Nat.le_succ i))), Finset.sum_range_sub' (fun i ↦ χ (u i)),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hχ_mem (u 0)).2, (hχ_mem (u n)).1])
    have heq := h ⟨χ, hbv⟩
    change ∫ x, (Subtype.val ⁻¹' Iic t).indicator (1 : Set.Ico (0 : ℝ) 1 → ℝ) x ∂μ₁ =
      ∫ x, (Subtype.val ⁻¹' Iic t).indicator (1 : Set.Ico (0 : ℝ) 1 → ℝ) x ∂μ₂ at heq
    rw [integral_indicator_one (measurableSet_Iic.preimage measurable_subtypeVal),
      integral_indicator_one (measurableSet_Iic.preimage measurable_subtypeVal),
      Measure.real, Measure.real] at heq
    rw [liftIcoMeasure_apply _ measurableSet_Iic, liftIcoMeasure_apply _ measurableSet_Iic]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp heq
  rw [← restrictIcoMeasure_liftIcoMeasure μ₁, ← restrictIcoMeasure_liftIcoMeasure μ₂, hlift]

/-- **Hofbauer–Keller spectral gap for $\beta$-transformations**:
for every real $\beta > 1$, the Perron–Frobenius transfer operator `perronFrobeniusBeta β` acting
on functions of bounded variation on $[0, 1)$ converges exponentially in `bvNormIco` to the
rank-one projection $f \mapsto (\int_{[0, 1)} f)\, \rho_\beta$ onto Parry's invariant density. -/
theorem hofbauerKeller_betaMap_spectralGap
    {β : ℝ} (hβ : 1 < β) :
    ∃ C θ : ℝ, 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (f : ℝ → ℝ), BoundedVariationOn f (Ico (0 : ℝ) 1) → ∀ n : ℕ,
        bvNormIco (fun x ↦ (perronFrobeniusBeta β)^[n] f x -
          (∫ y in Ico (0 : ℝ) 1, f y) * parryDensity β x) ≤
          C * θ ^ n * bvNormIco f := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  let hd := isPiecewiseMonotoneWith_betaMap hβ0
  let leb : Measure (Set.Ico (0 : ℝ) 1) := restrictIcoMeasure (volume : Measure ℝ)
  have _ : IsProbabilityMeasure leb := isProbabilityMeasure_restrictIcoMeasure_volume
  let hbv0 : BoundedVariationOn (0 : ℝ → ℝ) (Ico (0 : ℝ) 1) := by
    change eVariationOn (fun _ : ℝ ↦ (0 : ℝ)) (Ico (0 : ℝ) 1) ≠ ⊤
    rw [eVariationOn_const_zero]; exact ENNReal.zero_ne_top
  let parryBV : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ :=
    ⟨fun x ↦ parryDensity β x.val, by
      rw [BoundedVariationOn, eVariationOn_subtype_eq]
      exact boundedVariationOn_parryDensity_Ico hβ⟩
  have hgap_rate : potentialTopRate (betaMap β) 0 < transferVolRate (betaMap β) 0 := by
    rw [potentialTopRate_betaMap_zero, transferVolRate_betaMap_zero hβ]; exact hβ
  -- Step 1: Apply the general Ruelle–Perron–Frobenius theorem on BV([0, 1)) at φ = 0.
  obtain ⟨_, ν, h, hν_prob, _, _, _, hCLM_h, _, hνh, _, huniq, ⟨C, hC_pos, ρ, hρ_mem, hgap⟩, _⟩ :=
    hd.exists_ruellePerronFrobenius_bv (isTopologicallyExactOn_betaMap hβ)
      (φ := 0) continuousOn_const hbv0 hgap_rate
  rw [transferVolRate_betaMap_zero hβ] at hCLM_h hgap huniq
  -- Step 2: Identify normalized transfer iterates with perronFrobeniusBeta and volume conservation.
  have hpow_apply : ∀ (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (n : ℕ)
      (x : Set.Ico (0 : ℝ) 1),
      (((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w) x =
        (perronFrobeniusBeta β)^[n] (extendIco w) x.val := fun w n x ↦ by
    rw [pow_smul_intervalTransferCLM_apply,
      iterate_intervalTransferOp_betaMap_eq hβ _ n x.property, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n hβ0.ne'), one_mul]
    exact perronFrobeniusBeta_iterate_congr_Ico hβ (fun y hy ↦ by simp [hy]) n x.property
  have hleb_cons : ∀ (n : ℕ) (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ),
      ∫ x, (((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w) x ∂leb = ∫ x, w x ∂leb := fun n w ↦ by
    have hw_bv : BoundedVariationOn (extendIco w) (Ico (0 : ℝ) 1) := by
      rw [BoundedVariationOn, ← eVariationOn_subtype_eq]
      have hfun : (fun x : Set.Ico (0 : ℝ) 1 ↦ extendIco w x.val) = (w : Set.Ico (0 : ℝ) 1 → ℝ) :=
        funext fun x ↦ extendIco_coe w x
      rw [hfun]
      exact w.boundedVariationOn
    rw [integral_bv_restrictIcoMeasure_eq, integral_bv_restrictIcoMeasure_eq,
      setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
        rw [extendIco_of_mem _ hx, hpow_apply w n ⟨x, hx⟩],
      setIntegral_perronFrobeniusBeta_iterate hβ (integrableOn_of_boundedVariationOn_Ico hw_bv) n]
  -- Step 3: Identify the eigenmeasure ν = leb and eigenfunction h = parryBV.
  have hint_eq : ∀ w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
      ∫ x, w x ∂leb = (∫ y, w y ∂ν) * ∫ x, h x ∂leb := fun w ↦ by
    have hbound : ∀ n : ℕ, |∫ x, w x ∂leb - (∫ y, w y ∂ν) * ∫ x, h x ∂leb| ≤
        C * ρ ^ n * ‖w‖ := fun n ↦ by
      have hdiff : ∫ x, w x ∂leb - (∫ y, w y ∂ν) * ∫ x, h x ∂leb =
          ∫ x, ((((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w) - (∫ y, w y ∂ν) • h) x ∂leb := by
        rw [← hleb_cons n w, ← integral_const_mul, ← integral_sub
          (integrable_boundedVariationFun (((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w))
          ((integrable_boundedVariationFun h).const_mul _)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp only [BoundedVariationFun.sub_apply, BoundedVariationFun.smul_apply, smul_eq_mul])
      rw [hdiff]
      calc |∫ x, ((((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w) - (∫ y, w y ∂ν) • h) x ∂leb|
          ≤ ∫ x, |((((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w) - (∫ y, w y ∂ν) • h) x| ∂leb :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _, ‖(((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w) - (∫ y, w y ∂ν) • h‖ ∂leb :=
            integral_mono (integrable_boundedVariationFun
              ((((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w) -
                (∫ y, w y ∂ν) • h)).abs (integrable_const _) fun x ↦ by
              simpa only [Real.norm_eq_abs] using
                ((((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w) -
                  (∫ y, w y ∂ν) • h).norm_apply_le_norm x
        _ = ‖(((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) w) - (∫ y, w y ∂ν) • h‖ := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ C * ρ ^ n * ‖w‖ := hgap w n
    have htend : Filter.Tendsto (fun n : ℕ ↦ C * ρ ^ n * ‖w‖) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2)).mul_const ‖w‖
    exact sub_eq_zero.mp (abs_nonpos_iff.mp
      (ge_of_tendsto htend (Filter.Eventually.of_forall hbound)))
  have hleb_h : ∫ x, h x ∂leb = 1 := by
    have h1 := hint_eq (BoundedVariationFun.const 1)
    have h_one_leb : ∫ x : Set.Ico (0 : ℝ) 1, (BoundedVariationFun.const (1 : ℝ)) x ∂leb = 1 := by
      simp [integral_const, probReal_univ]
    have h_one_ν : ∫ x : Set.Ico (0 : ℝ) 1, (BoundedVariationFun.const (1 : ℝ)) x ∂ν = 1 := by
      simp [integral_const, probReal_univ]
    rw [h_one_leb, h_one_ν, one_mul] at h1; exact h1.symm
  have hν_eq : ν = leb := measure_eq_of_forall_bv_integral_eq' fun w ↦ by
    have hw := hint_eq w; rw [hleb_h, mul_one] at hw; exact hw.symm
  have hCLM_parry : intervalTransferCLM hd hbv0 parryBV = β • parryBV := by
    ext x
    rw [intervalTransferCLM_apply_eq_of_eqOn hd hbv0 parryBV (g := parryDensity β) (fun _ ↦ rfl) x,
      intervalTransferOp_betaMap_eq hβ (parryDensity β) x.property,
      perronFrobeniusBeta_parryDensity hβ x.property]
    rfl
  have hparry_int : ∫ x, parryBV x ∂ν = 1 := by
    rw [hν_eq, integral_bv_restrictIcoMeasure_eq,
      setIntegral_congr_fun (g := parryDensity β) measurableSet_Ico fun x hx ↦
        extendIco_of_mem _ hx,
      setIntegral_parryDensity_Ico hβ]
  have hh_eq : h = parryBV := (huniq parryBV hCLM_parry hparry_int).symm
  -- Step 4: Convert the RPF spectral gap bound from ‖·‖ to bvNormIco.
  refine ⟨2 * C, ρ, by linarith, hρ_mem.1.le, hρ_mem.2, fun f hf n ↦ ?_⟩
  let wf : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ :=
    ⟨fun x ↦ f x.val, by rw [BoundedVariationOn, eVariationOn_subtype_eq]; exact hf⟩
  have hwf_eq : EqOn (extendIco wf) f (Ico (0 : ℝ) 1) := fun x hx ↦ extendIco_of_mem _ hx
  have hwf_int : ∫ y, wf y ∂leb = ∫ y in Ico (0 : ℝ) 1, f y := by
    rw [integral_bv_restrictIcoMeasure_eq]
    exact setIntegral_congr_fun measurableSet_Ico hwf_eq
  let d : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ :=
    (((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) wf) - (∫ y, wf y ∂leb) • parryBV
  have hd_eq : EqOn (fun x ↦ (perronFrobeniusBeta β)^[n] f x -
      (∫ y in Ico (0 : ℝ) 1, f y) * parryDensity β x) (extendIco d) (Ico (0 : ℝ) 1) :=
    fun x hx ↦ by
      rw [extendIco_of_mem _ hx]
      change (perronFrobeniusBeta β)^[n] f x - (∫ y in Ico (0 : ℝ) 1, f y) * parryDensity β x =
        (((β⁻¹ • intervalTransferCLM hd hbv0) ^ n) wf) ⟨x, hx⟩ -
          (∫ y, wf y ∂leb) * parryDensity β x
      rw [hpow_apply wf n ⟨x, hx⟩, perronFrobeniusBeta_iterate_congr_Ico hβ hwf_eq.symm n hx,
        hwf_int]
  have hgap_wf : ‖d‖ ≤ C * ρ ^ n * ‖wf‖ := by simpa only [d, hν_eq, hh_eq] using hgap wf n
  calc bvNormIco (fun x ↦ (perronFrobeniusBeta β)^[n] f x -
        (∫ y in Ico (0 : ℝ) 1, f y) * parryDensity β x)
      = bvNormIco (extendIco d) := bvNormIco_congr hd_eq
    _ = bvL1Norm d := (bvL1Norm_eq_bvNormIco_extendIco d).symm
    _ ≤ ‖d‖ := bvL1Norm_le_norm d
    _ ≤ C * ρ ^ n * ‖wf‖ := hgap_wf
    _ ≤ C * ρ ^ n * (2 * bvL1Norm wf) :=
        mul_le_mul_of_nonneg_left (norm_le_two_mul_bvL1Norm wf)
          (mul_nonneg hC_pos.le (pow_nonneg hρ_mem.1.le n))
    _ = 2 * C * ρ ^ n * bvNormIco f := by
        rw [bvL1Norm_eq_bvNormIco_extendIco wf, bvNormIco_congr hwf_eq]; ring

private lemma one_le_bvNormIco_parryDensity {β : ℝ} (hβ : 1 < β) :
    1 ≤ bvNormIco (parryDensity β) := by
  have hint : (∫ x in Ico (0 : ℝ) 1, |parryDensity β x|) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ico
      (fun _ hx ↦ abs_of_pos (parryDensity_pos_of_mem_Ico hβ hx)), setIntegral_parryDensity_Ico hβ]
  linarith [integral_abs_le_bvNormIco (parryDensity β)]

/-- Uniform BV power boundedness of iterates of `perronFrobeniusBeta β` for $\beta > 1$. -/
theorem exists_betaMap_bv_powerBound {β : ℝ} (hβ : 1 < β) :
    ∃ M : ℝ, 0 < M ∧ ∀ (f : ℝ → ℝ), BoundedVariationOn f (Ico (0 : ℝ) 1) → ∀ n : ℕ,
      bvNormIco ((perronFrobeniusBeta β)^[n] f) ≤ M * bvNormIco f := by
  obtain ⟨C, θ, hC, hθ0, hθ1, hgap⟩ := hofbauerKeller_betaMap_spectralGap hβ
  refine ⟨C + bvNormIco (parryDensity β), by linarith [bvNormIco_nonneg (parryDensity β)],
    fun f hf n ↦ ?_⟩
  let c : ℝ := ∫ y in Ico (0 : ℝ) 1, f y
  have hch_bv := boundedVariationOn_const_mul c (boundedVariationOn_parryDensity_Ico hβ)
  have htri : bvNormIco ((perronFrobeniusBeta β)^[n] f) ≤
      bvNormIco (fun x ↦ (perronFrobeniusBeta β)^[n] f x - c * parryDensity β x) +
        bvNormIco (fun x ↦ c * parryDensity β x) := by
    conv_lhs => rw [show ((perronFrobeniusBeta β)^[n] f) =
      fun x ↦ ((perronFrobeniusBeta β)^[n] f x - c * parryDensity β x) +
        c * parryDensity β x from funext fun _ ↦ by ring]
    exact bvNormIco_add_le ((boundedVariationOn_perronFrobeniusBeta_iterate hβ hf n).sub hch_bv)
      hch_bv
  have h1 := (hgap f hf n).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC.le (pow_le_one₀ hθ0 hθ1.le)) (bvNormIco_nonneg f))
  have h2 : bvNormIco (fun x ↦ c * parryDensity β x) ≤ bvNormIco (parryDensity β) * bvNormIco f :=
    (bvNormIco_smul c _).trans_le ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
      (abs_integral_le_integral_abs.trans (integral_abs_le_bvNormIco f)) (bvNormIco_nonneg _)))
  linarith

private lemma abs_setIntegral_pf_sub_mul_le {β : ℝ} (hβ : 1 < β) {F G : ℝ → ℝ}
    (hF : BoundedVariationOn F (Ico (0 : ℝ) 1)) (hG : Measurable G) {M : ℝ}
    (hM : ∀ x ∈ Ico (0 : ℝ) 1, |G x| ≤ M) (n : ℕ) :
    |(∫ x in Ico (0 : ℝ) 1, (perronFrobeniusBeta β)^[n] F x * G x) -
      (∫ y in Ico (0 : ℝ) 1, F y) * (∫ x in Ico (0 : ℝ) 1, parryDensity β x * G x)| ≤
      bvNormIco (fun x ↦ (perronFrobeniusBeta β)^[n] F x -
        (∫ y in Ico (0 : ℝ) 1, F y) * parryDensity β x) * M := by
  let c : ℝ := ∫ y in Ico (0 : ℝ) 1, F y
  have hM0 : 0 ≤ M := (abs_nonneg (G 0)).trans (hM 0 ⟨le_rfl, zero_lt_one⟩)
  have hPF_bv := boundedVariationOn_perronFrobeniusBeta_iterate hβ hF n
  have hdiff_bv :=
    hPF_bv.sub (boundedVariationOn_const_mul c (boundedVariationOn_parryDensity_Ico hβ))
  have hdiff_eq : (∫ x in Ico (0 : ℝ) 1, (perronFrobeniusBeta β)^[n] F x * G x) -
      c * (∫ x in Ico (0 : ℝ) 1, parryDensity β x * G x) =
      ∫ x in Ico (0 : ℝ) 1, ((perronFrobeniusBeta β)^[n] F x - c * parryDensity β x) * G x := by
    rw [← integral_const_mul, ← integral_sub
      (integrableOn_mul_bounded measurableSet_Ico (integrableOn_of_boundedVariationOn_Ico hPF_bv)
        hG hM)
      ((integrableOn_mul_bounded measurableSet_Ico (integrableOn_parryDensity_Ico hβ)
        hG hM).const_mul c)]
    exact setIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by ring
  have hprod : Integrable (fun x ↦ |((perronFrobeniusBeta β)^[n] F x - c * parryDensity β x) * G x|)
      (volume.restrict (Ico (0 : ℝ) 1)) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (integrableOn_mul_bounded measurableSet_Ico
      (integrableOn_of_boundedVariationOn_Ico hdiff_bv) hG hM).norm
  rw [hdiff_eq]
  exact abs_integral_le_integral_abs.trans ((setIntegral_mono_on hprod
    ((integrableOn_abs_of_bv hdiff_bv).mul_const M) measurableSet_Ico fun x hx ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)).trans
    ((integral_mul_const M _).trans_le
      (mul_le_mul_of_nonneg_right (integral_abs_le_bvNormIco _) hM0)))

private lemma integral_parryMeasure_mul_comp_iterate {β : ℝ} (hβ : 1 < β) {f g : ℝ → ℝ}
    (hf : BoundedVariationOn f (Ico (0 : ℝ) 1)) (hg : Measurable g) {M : ℝ}
    (hM : ∀ x ∈ Ico (0 : ℝ) 1, |g x| ≤ M) (n : ℕ) :
    (∫ x, f x * g ((betaMap β)^[n] x) ∂(parryMeasure β)) =
      ∫ x in Ico (0 : ℝ) 1,
        (perronFrobeniusBeta β)^[n] (fun y ↦ f y * parryDensity β y) x * g x := by
  have hF_bv : BoundedVariationOn (fun y ↦ f y * parryDensity β y) (Ico (0 : ℝ) 1) :=
    hf.mul (boundedVariationOn_parryDensity_Ico hβ)
  rw [integral_parryMeasure_eq_setIntegral hβ,
    setIntegral_congr_fun measurableSet_Ico fun x _ ↦ (by ring :
      parryDensity β x * (f x * g ((betaMap β)^[n] x)) =
        (f x * parryDensity β x) * g ((betaMap β)^[n] x)),
    setIntegral_mul_comp_betaMap_iterate hβ (integrableOn_of_boundedVariationOn_Ico hF_bv) hg hM n]

/-- Exponential decay of two-point correlations for `betaMap β` with respect to `parryMeasure β`
for $\mathrm{BV} \times L^\infty$ observables. -/
theorem exists_betaMap_twoPoint_corrDecay {β : ℝ} (hβ : 1 < β) :
    ∃ C θ : ℝ, 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (f g : ℝ → ℝ) (Mg : ℝ),
        BoundedVariationOn f (Ico (0 : ℝ) 1) → Measurable g →
        (∀ x ∈ Ico (0 : ℝ) 1, |g x| ≤ Mg) → ∀ n : ℕ,
          |(∫ x, f x * g ((betaMap β)^[n] x) ∂(parryMeasure β)) -
            (∫ x, f x ∂(parryMeasure β)) * (∫ x, g x ∂(parryMeasure β))| ≤
            C * θ ^ n * bvNormIco f * Mg := by
  obtain ⟨C₀, θ, hC₀, hθ0, hθ1, hgap⟩ := hofbauerKeller_betaMap_spectralGap hβ
  have hbv_h := one_le_bvNormIco_parryDensity hβ
  refine ⟨2 * C₀ * bvNormIco (parryDensity β), θ, by nlinarith, hθ0, hθ1,
    fun f g Mg hf hg hMg n ↦ ?_⟩
  have hMg0 : 0 ≤ Mg := (abs_nonneg (g 0)).trans (hMg 0 ⟨le_rfl, zero_lt_one⟩)
  let F : ℝ → ℝ := fun x ↦ f x * parryDensity β x
  have hF_bv : BoundedVariationOn F (Ico (0 : ℝ) 1) :=
    hf.mul (boundedVariationOn_parryDensity_Ico hβ)
  have h2 : (∫ x, f x ∂(parryMeasure β)) = ∫ y in Ico (0 : ℝ) 1, F y := by
    rw [integral_parryMeasure_eq_setIntegral hβ]
    exact setIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by dsimp only [F]; ring
  rw [integral_parryMeasure_mul_comp_iterate hβ hf hg hMg n, h2,
    integral_parryMeasure_eq_setIntegral hβ g]
  exact (abs_setIntegral_pf_sub_mul_le hβ hF_bv hg hMg n).trans
    ((mul_le_mul_of_nonneg_right ((hgap F hF_bv n).trans (mul_le_mul_of_nonneg_left
      (bvNormIco_mul_le hf (boundedVariationOn_parryDensity_Ico hβ))
      (mul_nonneg hC₀.le (pow_nonneg hθ0 n)))) hMg0).trans_eq (by ring))

/-- Exponential decay of four-point correlations for `betaMap β` with respect to `parryMeasure β`
for bounded measurable $\mathrm{BV}$ observables. -/
theorem exists_betaMap_fourPoint_corrDecay {β : ℝ} (hβ : 1 < β) :
    ∃ C θ : ℝ, 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (ψ : ℝ → ℝ) (B : ℝ),
        BoundedVariationOn ψ (Ico (0 : ℝ) 1) → Measurable ψ →
        (∀ x ∈ Ico (0 : ℝ) 1, |ψ x| ≤ B) → ∀ a b c : ℕ, a ≤ b → b ≤ c →
          |(∫ x, (ψ x * ψ ((betaMap β)^[a] x)) *
              (ψ ((betaMap β)^[b] x) * ψ ((betaMap β)^[c] x)) ∂(parryMeasure β)) -
            (∫ x, ψ x * ψ ((betaMap β)^[a] x) ∂(parryMeasure β)) *
              (∫ x, ψ ((betaMap β)^[b] x) * ψ ((betaMap β)^[c] x) ∂(parryMeasure β))| ≤
            C * θ ^ (b - a) * (bvNormIco ψ) ^ 2 * B ^ 2 := by
  obtain ⟨C₀, θ, hC₀, hθ0, hθ1, hgap⟩ := hofbauerKeller_betaMap_spectralGap hβ
  obtain ⟨M, hM, hpow⟩ := exists_betaMap_bv_powerBound hβ
  have hbv_h := one_le_bvNormIco_parryDensity hβ
  have hh_bv := boundedVariationOn_parryDensity_Ico hβ
  refine ⟨4 * C₀ * M * bvNormIco (parryDensity β), θ,
    by have : 0 < C₀ * M := mul_pos hC₀ hM; nlinarith, hθ0, hθ1,
    fun ψ B hψ_bv hψ_meas hB a b c hab hbc ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg (ψ 0)).trans (hB 0 ⟨le_rfl, zero_lt_one⟩)
  let G : ℝ → ℝ := fun y ↦ ψ y * ψ ((betaMap β)^[c - b] y)
  have hG_meas : Measurable G := hψ_meas.mul (hψ_meas.comp ((measurable_betaMap β).iterate (c - b)))
  have hG_bd : ∀ y ∈ Ico (0 : ℝ) 1, |G y| ≤ B ^ 2 := fun y hy ↦ by
    dsimp only [G]; rw [abs_mul, sq]
    exact mul_le_mul (hB y hy) (hB _ (((mapsTo_betaMap_Ico β).iterate (c - b)) hy))
      (abs_nonneg _) hB0
  have hGb : ∀ x, ψ ((betaMap β)^[b] x) * ψ ((betaMap β)^[c] x) = G ((betaMap β)^[b] x) :=
    fun x ↦ by dsimp only [G]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hbc]
  let F₀ : ℝ → ℝ := fun x ↦ ψ x * parryDensity β x
  have hF₀_bv : BoundedVariationOn F₀ (Ico (0 : ℝ) 1) := hψ_bv.mul hh_bv
  let F₁ : ℝ → ℝ := fun x ↦ (perronFrobeniusBeta β)^[a] F₀ x * ψ x
  have hF₁_bv : BoundedVariationOn F₁ (Ico (0 : ℝ) 1) :=
    (boundedVariationOn_perronFrobeniusBeta_iterate hβ hF₀_bv a).mul hψ_bv
  have h1 : (∫ x, (ψ x * ψ ((betaMap β)^[a] x)) *
      (ψ ((betaMap β)^[b] x) * ψ ((betaMap β)^[c] x)) ∂(parryMeasure β)) =
      ∫ x in Ico (0 : ℝ) 1, (perronFrobeniusBeta β)^[b - a] F₁ x * G x := by
    let g₁ : ℝ → ℝ := fun z ↦ ψ z * G ((betaMap β)^[b - a] z)
    have hg₁_meas : Measurable g₁ :=
      hψ_meas.mul (hG_meas.comp ((measurable_betaMap β).iterate (b - a)))
    have hg₁_bd : ∀ z ∈ Ico (0 : ℝ) 1, |g₁ z| ≤ B * B ^ 2 := fun z hz ↦ by
      dsimp only [g₁]; rw [abs_mul]
      exact mul_le_mul (hB z hz) (hG_bd _ (((mapsTo_betaMap_Ico β).iterate (b - a)) hz))
        (abs_nonneg _) hB0
    have hrew : (fun x ↦ (ψ x * ψ ((betaMap β)^[a] x)) *
        (ψ ((betaMap β)^[b] x) * ψ ((betaMap β)^[c] x))) =
        fun x ↦ ψ x * g₁ ((betaMap β)^[a] x) := funext fun x ↦ by
      dsimp only [g₁]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab, ← hGb x]; ring
    rw [hrew, integral_parryMeasure_mul_comp_iterate hβ hψ_bv hg₁_meas hg₁_bd a,
      setIntegral_congr_fun measurableSet_Ico fun x _ ↦ (by dsimp only [F₁, F₀, g₁]; ring :
        (perronFrobeniusBeta β)^[a] F₀ x * g₁ x = F₁ x * G ((betaMap β)^[b - a] x)),
      setIntegral_mul_comp_betaMap_iterate hβ (integrableOn_of_boundedVariationOn_Ico hF₁_bv)
        hG_meas hG_bd (b - a)]
  have h3 : (∫ x, ψ ((betaMap β)^[b] x) * ψ ((betaMap β)^[c] x) ∂(parryMeasure β)) =
      ∫ x in Ico (0 : ℝ) 1, parryDensity β x * G x := by
    rw [integral_parryMeasure_eq_setIntegral hβ,
      setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by rw [hGb x],
      setIntegral_mul_comp_betaMap_iterate hβ (integrableOn_parryDensity_Ico hβ) hG_meas hG_bd b]
    exact setIntegral_congr_fun measurableSet_Ico fun _ hx ↦ by
      rw [perronFrobeniusBeta_iterate_parryDensity hβ b hx]
  have hF₁_norm : bvNormIco F₁ ≤ 4 * M * bvNormIco (parryDensity β) * (bvNormIco ψ) ^ 2 :=
    (bvNormIco_mul_le (boundedVariationOn_perronFrobeniusBeta_iterate hβ hF₀_bv a) hψ_bv).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hpow F₀ hF₀_bv a).trans (mul_le_mul_of_nonneg_left (bvNormIco_mul_le hψ_bv hh_bv) hM.le))
        (by norm_num)) (bvNormIco_nonneg ψ)).trans_eq (by ring))
  rw [h1, integral_parryMeasure_mul_comp_iterate hβ hψ_bv hψ_meas hB a, h3]
  exact (abs_setIntegral_pf_sub_mul_le hβ hF₁_bv hG_meas hG_bd (b - a)).trans
    ((mul_le_mul_of_nonneg_right ((hgap F₁ hF₁_bv (b - a)).trans (mul_le_mul_of_nonneg_left hF₁_norm
      (mul_nonneg hC₀.le (pow_nonneg hθ0 (b - a))))) (sq_nonneg B)).trans_eq (by ring))

end PaperLib.Dynamics
