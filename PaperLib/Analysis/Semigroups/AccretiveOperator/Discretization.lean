/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.AccretiveOperator.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Time Discretizations, Implicit Euler Chains, and Kobayashi's Double-Index Estimate

This module develops discrete time partitions, $L^1$ sampling, implicit Euler chains, and
Kobayashi's double-index comparison inequalities for evolution inclusions `u'(t) + A u(t) ∋ f(t)`
in general real normed spaces `E`, including bounded Lipschitz $L^1$ approximation
(`exists_lipschitzWith_integral_sub_le`), Evans's sampling lemma avoiding any null set
(`exists_sampledEpsDiscretization_avoiding`), implicit Euler chains (`IsImplicitEulerChain`), and
Kobayashi's discrete and integral double-index bounds (`kobayashi_double_index_estimate`,
`kobayashi_double_index_integral_bound`).

## Main declarations

* `stepSize`, `IsPartition`, `IsEpsDiscretization`, `IsSampledEpsDiscretization`:
  time partitions, step sizes, and (sampled) $\varepsilon$-discretizations.
* `exists_lipschitzWith_integral_sub_le`, `exists_sampledEpsDiscretization_avoiding`,
  `exists_sampledEpsDiscretization`, `exists_sampledEpsDiscretization_Icc`: Lipschitz $L^1$
  approximation and Evans's sampling lemma avoiding any null set.
* `piecewiseConstApprox`, `IsImplicitEulerChain`, `exists_eulerChain_of_hasRangeConditionOn`,
  `existsUnique_eulerChain_of_hasRangeConditionOn`: piecewise-constant approximations and chains.
* `kobayashi_double_index_estimate`, `kobayashi_double_index_estimate_zero`,
  `kobayashi_double_index_integral_bound`: Kobayashi–Crandall–Evans double-index inequalities.
* `exists_sampledEpsDiscretization_real`, `exists_eulerChain_realSignum`,
  `not_isEpsDiscretization_step_too_large`, `not_isImplicitEulerChain_realSignum`: `ℝ` witnesses.

## References

* V. Barbu, *Nonlinear Differential Equations of Monotone Types in Banach Spaces*, Springer, 2010.
* M. G. Crandall and T. M. Liggett, *Generation of semi-groups of nonlinear transformations on
  general Banach spaces*, Amer. J. Math. 93 (1971), 265–298.
* L. C. Evans, *Nonlinear evolution equations in an arbitrary Banach space*, Israel J. Math. 26
  (1977), 1–42.
* Y. Kobayashi, *Difference approximation of Cauchy problems for quasi-dissipative operators and
  generation of nonlinear semigroups*, J. Math. Soc. Japan 27 (1975), 640–665.
* Davide Bianchi, Alberto G. Setti, Radosław K. Wojciechowski, *The generalized porous medium
  equation on graphs: existence and uniqueness of solutions with ℓ^1 data*, arXiv:2112.01733
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace AccretiveOperator

/-! ### Time partitions and discretizations -/

section Partitions

/-- The step size `t i.succ - t i.castSucc` of a partition map `t : Fin (n + 1) → ℝ` at index
`i : Fin n`. -/
def stepSize {n : ℕ} (t : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  t i.succ - t i.castSucc

/-- Defining formula for `stepSize`. -/
theorem stepSize_def {n : ℕ} (t : Fin (n + 1) → ℝ) :
    stepSize t = fun i ↦ t i.succ - t i.castSucc := rfl

/-- Pointwise evaluation of `stepSize`. -/
@[simp, grind =]
theorem stepSize_apply {n : ℕ} (t : Fin (n + 1) → ℝ) (i : Fin n) :
    stepSize t i = t i.succ - t i.castSucc := rfl

/-- Strictly monotone partitions have strictly positive step sizes. -/
theorem stepSize_pos {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (i : Fin n) :
    0 < stepSize t i :=
  sub_pos.mpr (ht (Fin.castSucc_lt_succ (i := i)))

/-- Telescoping sum of step sizes across all indices `Fin n`. -/
theorem sum_stepSize {n : ℕ} (t : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, stepSize t i = t (Fin.last n) - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun k : Fin (n + 1) ↦ t k.castSucc)
    have hstep :
        (∑ i : Fin n, stepSize (fun k : Fin (n + 1) ↦ t k.castSucc) i) =
          ∑ i : Fin n, stepSize t i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [stepSize_apply, Fin.castSucc_succ]
    rw [hstep, Fin.castSucc_zero] at hih
    simp only [stepSize_apply] at hih ⊢
    rw [Fin.succ_last]; linarith

private lemma filter_Ico_self_eq_empty {n : ℕ} (i₀ : Fin (n + 1)) :
    Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < i₀.val) Finset.univ = ∅ := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

private lemma sum_filter_Ico_succ {n : ℕ} (g : Fin n → ℝ) {i₀ : Fin (n + 1)}
    {p : Fin n} (hp : i₀ ≤ p.castSucc) :
    (∑ k ∈ Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < p.succ.val) Finset.univ, g k) =
      g p +
        ∑ k ∈ Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < p.castSucc.val) Finset.univ,
          g k := by
  have hp0 : i₀.val ≤ p.val := hp
  have hfilter :
      Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < p.succ.val) Finset.univ =
        insert p
          (Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧
            k.val < p.castSucc.val) Finset.univ) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  have hp_notMem :
      p ∉ Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < p.castSucc.val) Finset.univ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, not_and, not_lt]
    exact fun _ ↦ le_rfl
  rw [hfilter, Finset.sum_insert hp_notMem]

private lemma sum_stepSize_filter {n : ℕ} (t : Fin (n + 1) → ℝ) {i₀ i : Fin (n + 1)}
    (h : i₀ ≤ i) :
    ∑ k ∈ Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < i.val) Finset.univ, stepSize t k =
      t i - t i₀ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i₀.val ≤ i.val from h)
  induction d generalizing i with
  | zero =>
    have hi_eq : i = i₀ := Fin.ext (by omega)
    rw [hi_eq, filter_Ico_self_eq_empty, Finset.sum_empty, sub_self]
  | succ d ih =>
    let p : Fin n := ⟨i.val - 1, by omega⟩
    have hp_succ : p.succ = i := Fin.ext (by dsimp [p]; omega)
    have hp_ge : i₀ ≤ p.castSucc := Fin.le_def.mpr (by dsimp [p]; omega)
    rw [← hp_succ, sum_filter_Ico_succ (stepSize t) hp_ge, ih hp_ge (by dsimp [p]; omega),
      stepSize_apply]
    ring

/-- Predicate asserting that `t : Fin (n + 1) → ℝ` is a strictly increasing time partition of a
subinterval of `[0, T]` starting at `t 0 = 0` and ending at `t (Fin.last n) ≤ T`. -/
def IsPartition (T : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) : Prop :=
  t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ T

/-- Defining characterization of `IsPartition`. -/
theorem isPartition_def {T : ℝ} {n : ℕ} {t : Fin (n + 1) → ℝ} :
    IsPartition T t ↔ t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ T := Iff.rfl

/-- Unfolding equivalence for `IsPartition`. -/
@[simp, grind =]
theorem isPartition_iff {T : ℝ} {n : ℕ} {t : Fin (n + 1) → ℝ} :
    IsPartition T t ↔ t 0 = 0 ∧ StrictMono t ∧ t (Fin.last n) ≤ T := Iff.rfl

/-- Every node of a partition `IsPartition T t` lies in `Set.Icc 0 T`. -/
theorem IsPartition.mem_Icc {T : ℝ} {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : IsPartition T t) (k : Fin (n + 1)) : t k ∈ Set.Icc 0 T :=
  ⟨ht.1 ▸ ht.2.1.monotone (Fin.zero_le k), (ht.2.1.monotone (Fin.le_last k)).trans ht.2.2⟩

/-- Every node of a partition `IsPartition T t` is nonnegative. -/
theorem IsPartition.nonneg {T : ℝ} {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : IsPartition T t) (k : Fin (n + 1)) : 0 ≤ t k := (ht.mem_Icc k).1

/-- Every step size of a partition `IsPartition T t` is strictly positive. -/
theorem IsPartition.stepSize_pos {T : ℝ} {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : IsPartition T t) (i : Fin n) : 0 < stepSize t i :=
  AccretiveOperator.stepSize_pos ht.2.1 i

/-- The step sizes of `IsPartition T t` sum to `t (Fin.last n)`. -/
theorem IsPartition.sum_stepSize {T : ℝ} {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : IsPartition T t) : ∑ i : Fin n, stepSize t i = t (Fin.last n) := by
  rw [AccretiveOperator.sum_stepSize, ht.1, sub_zero]

end Partitions

section Discretizations

variable {E : Type*} [NormedAddCommGroup E]

/-- A pair `(t, f_disc)` is an **$\varepsilon$-discretization** of `f : ℝ → E` on `[0, T]` if `t`
is a partition of `[0, T]` with step sizes `≤ ε`, final gap `T - t (Fin.last n) ≤ ε`, and total
step-wise $L^1$ approximation error `∑ i, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖ ≤ ε`. -/
def IsEpsDiscretization (f : ℝ → E) (T ε : ℝ) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) : Prop :=
  IsPartition T t ∧ (∀ i : Fin n, stepSize t i ≤ ε) ∧ T - t (Fin.last n) ≤ ε ∧
    (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) ≤ ε

/-- Defining characterization of `IsEpsDiscretization`. -/
theorem isEpsDiscretization_def {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} :
    IsEpsDiscretization f T ε t f_disc ↔
      IsPartition T t ∧ (∀ i : Fin n, stepSize t i ≤ ε) ∧ T - t (Fin.last n) ≤ ε ∧
        (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) ≤ ε := Iff.rfl

/-- Unfolding equivalence for `IsEpsDiscretization`. -/
@[simp, grind =]
theorem isEpsDiscretization_iff {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} :
    IsEpsDiscretization f T ε t f_disc ↔
      IsPartition T t ∧ (∀ i : Fin n, stepSize t i ≤ ε) ∧ T - t (Fin.last n) ≤ ε ∧
        (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) ≤ ε := Iff.rfl

/-- Monotonicity of `IsEpsDiscretization` in the tolerance parameter `ε`. -/
theorem IsEpsDiscretization.mono_eps {f : ℝ → E} {T ε ε' : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsEpsDiscretization f T ε t f_disc) (hε : ε ≤ ε') :
    IsEpsDiscretization f T ε' t f_disc :=
  ⟨h.1, fun i ↦ (h.2.1 i).trans hε, h.2.2.1.trans hε, h.2.2.2.trans hε⟩

/-- A **sampled $\varepsilon$-discretization** of `f : ℝ → E` on `[0, T]` is an
$\varepsilon$-discretization `(t, f_disc)` whose discrete values are obtained by right-endpoint
sampling `f_disc i = f (t i.succ)`. -/
def IsSampledEpsDiscretization (f : ℝ → E) (T ε : ℝ) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E) : Prop :=
  IsEpsDiscretization f T ε t f_disc ∧ ∀ i : Fin n, f_disc i = f (t i.succ)

/-- Defining characterization of `IsSampledEpsDiscretization`. -/
theorem isSampledEpsDiscretization_def {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} :
    IsSampledEpsDiscretization f T ε t f_disc ↔
      IsEpsDiscretization f T ε t f_disc ∧ ∀ i : Fin n, f_disc i = f (t i.succ) := Iff.rfl

/-- Unfolding equivalence for `IsSampledEpsDiscretization`. -/
@[simp, grind =]
theorem isSampledEpsDiscretization_iff {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} :
    IsSampledEpsDiscretization f T ε t f_disc ↔
      IsEpsDiscretization f T ε t f_disc ∧ ∀ i : Fin n, f_disc i = f (t i.succ) := Iff.rfl

/-- Extracts `IsEpsDiscretization` from `IsSampledEpsDiscretization`. -/
theorem IsSampledEpsDiscretization.isEpsDiscretization {f : ℝ → E} {T ε : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsSampledEpsDiscretization f T ε t f_disc) :
    IsEpsDiscretization f T ε t f_disc := h.1

/-- Monotonicity of `IsSampledEpsDiscretization` in the tolerance parameter `ε`. -/
theorem IsSampledEpsDiscretization.mono_eps {f : ℝ → E} {T ε ε' : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E}
    (h : IsSampledEpsDiscretization f T ε t f_disc) (hε : ε ≤ ε') :
    IsSampledEpsDiscretization f T ε' t f_disc := ⟨h.1.mono_eps hε, h.2⟩

end Discretizations

/-! ### Telescoping ramp Lipschitz $L^1$ approximation and Evans's Lemma 4.1 -/

section Approximation

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def ramp (c w r : ℝ) : ℝ := max 0 (min 1 ((r - c) / w))

private lemma ramp_nonneg (c w r : ℝ) : 0 ≤ ramp c w r := le_max_left _ _

private lemma ramp_le_one (c w r : ℝ) : ramp c w r ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma ramp_eq_zero {c w r : ℝ} (hw : 0 < w) (hr : r ≤ c) : ramp c w r = 0 := by
  have hle : (r - c) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hw.le
  rw [ramp, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

private lemma ramp_eq_one {c w r : ℝ} (hw : 0 < w) (hr : c + w ≤ r) : ramp c w r = 1 := by
  rw [ramp, min_eq_left ((one_le_div hw).mpr (by linarith)), max_eq_right zero_le_one]

private lemma lipschitzWith_ramp (c : ℝ) {w : ℝ} (hw : 0 < w) :
    LipschitzWith (⟨w⁻¹, inv_nonneg.mpr hw.le⟩ : ℝ≥0) (ramp c w) := by
  have hlin : LipschitzWith (⟨w⁻¹, inv_nonneg.mpr hw.le⟩ : ℝ≥0) (fun r : ℝ ↦ (r - c) / w) :=
    LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, show (r₁ - c) / w - (r₂ - c) / w = w⁻¹ * (r₁ - r₂) by
        field_simp [hw.ne']; ring, abs_mul, abs_of_nonneg (inv_nonneg.mpr hw.le)]; rfl
  exact (hlin.const_min 1).const_max 0

private lemma uIcc_step_subset_uIcc {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {i₀ i : Fin (n + 1)} (hi : i₀ ≤ i) {k : Fin n} (hk1 : i₀.val ≤ k.val) (hk2 : k.val < i.val) :
    Set.uIcc (t k.castSucc) (t k.succ) ⊆ Set.uIcc (t i₀) (t i) := by
  rw [Set.uIcc_of_le (ht (Fin.castSucc_lt_succ (i := k))).le, Set.uIcc_of_le (ht.monotone hi)]
  exact Set.Icc_subset_Icc (ht.monotone (Fin.le_def.mpr hk1)) (ht.monotone (Fin.le_def.mpr hk2))

private lemma sum_adjacent_intervalIntegrals {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {φ : ℝ → ℝ} {i₀ i : Fin (n + 1)} (hi : i₀ ≤ i)
    (hφ : IntervalIntegrable φ volume (t i₀) (t i)) :
    ∑ k ∈ Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < i.val) Finset.univ,
        ∫ r in t k.castSucc..t k.succ, φ r =
      ∫ r in t i₀..t i, φ r := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i₀.val ≤ i.val from hi)
  induction d generalizing i with
  | zero =>
    have hi_eq : i = i₀ := Fin.ext (by omega)
    rw [hi_eq, filter_Ico_self_eq_empty, Finset.sum_empty, intervalIntegral.integral_same]
  | succ d ih =>
    let p : Fin n := ⟨i.val - 1, by omega⟩
    have hp_succ : p.succ = i := Fin.ext (by dsimp [p]; omega)
    have hp_ge : i₀ ≤ p.castSucc := Fin.le_def.mpr (by dsimp [p]; omega)
    have hle0 : t i₀ ≤ t p.castSucc := ht.monotone hp_ge
    have hle1 : t p.castSucc ≤ t i := hp_succ ▸ (ht (Fin.castSucc_lt_succ (i := p))).le
    have hφ1 := hφ.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (.inl ⟨le_rfl, hle0.trans hle1⟩)) (Set.mem_uIcc.mpr (.inl ⟨hle0, hle1⟩)))
    have hφ2 : IntervalIntegrable φ volume (t p.castSucc) (t p.succ) := by
      rw [hp_succ]
      exact hφ.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (.inl ⟨hle0, hle1⟩))
        (Set.mem_uIcc.mpr (.inl ⟨hle0.trans hle1, le_rfl⟩)))
    rw [← hp_succ, sum_filter_Ico_succ _ hp_ge, ih hp_ge hφ1 (by dsimp [p]; omega), add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hφ1 hφ2

private lemma lipschitz_sub_succ_le {L : ℝ≥0} {F : ℝ → E} (hF : LipschitzWith L F)
    {n : ℕ} {t : Fin (n + 1) → ℝ} {ε : ℝ} (ht_step : ∀ k : Fin n, stepSize t k ≤ ε)
    {k : Fin n} {r : ℝ} (hr : r ∈ Set.Icc (t k.castSucc) (t k.succ)) :
    ‖F r - F (t k.succ)‖ ≤ (L : ℝ) * ε := by
  have hd := hF.dist_le_mul r (t k.succ)
  rw [dist_eq_norm, Real.dist_eq] at hd
  have hrad : |r - t k.succ| ≤ ε := by
    rw [abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
    exact (by rw [stepSize_apply]; linarith [hr.1] : t k.succ - r ≤ stepSize t k).trans
      (ht_step k)
  exact hd.trans (mul_le_mul_of_nonneg_left hrad L.coe_nonneg)

private lemma sum_stepSize_norm_disc_sub_lip {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {ε : ℝ} (ht_step : ∀ k : Fin n, stepSize t k ≤ ε)
    {f : ℝ → E} {f_disc : Fin n → E}
    (ht_err : (∑ k : Fin n, ∫ r in t k.castSucc..t k.succ, ‖f r - f_disc k‖) ≤ ε)
    {L : ℝ≥0} {F : ℝ → E} (hF_lip : LipschitzWith L F)
    {i₀ i : Fin (n + 1)} (hi : i₀ ≤ i) (hf : IntervalIntegrable f volume (t i₀) (t i)) :
    (∑ k ∈ Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < i.val) Finset.univ,
        stepSize t k * ‖f_disc k - F (t k.succ)‖) ≤
      ε + (∫ r in t i₀..t i, ‖f r - F r‖) + (L : ℝ) * ε * (t i - t i₀) := by
  let I := Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < i.val) Finset.univ
  have hstep :
      ∀ k ∈ I,
        stepSize t k * ‖f_disc k - F (t k.succ)‖ ≤
          (∫ r in t k.castSucc..t k.succ, ‖f r - f_disc k‖) +
            (∫ r in t k.castSucc..t k.succ, ‖f r - F r‖) +
            (L : ℝ) * ε * stepSize t k := fun k hk ↦ by
    have hk_mem := Finset.mem_filter.mp hk
    have hk_le : t k.castSucc ≤ t k.succ := (ht (Fin.castSucc_lt_succ (i := k))).le
    have hf_k := hf.mono_set (uIcc_step_subset_uIcc ht hi hk_mem.2.1 hk_mem.2.2)
    have hF_k : IntervalIntegrable F volume (t k.castSucc) (t k.succ) :=
      hF_lip.continuous.intervalIntegrable _ _
    have hpt : ∀ r ∈ Set.Icc (t k.castSucc) (t k.succ),
        ‖f_disc k - F (t k.succ)‖ ≤ ‖f r - f_disc k‖ + (‖f r - F r‖ + (L : ℝ) * ε) :=
      fun r hr ↦ by
        have hdist := lipschitz_sub_succ_le hF_lip ht_step hr
        have h1 := norm_sub_le_norm_sub_add_norm_sub (f_disc k) (f r) (F (t k.succ))
        have h2 := norm_sub_le_norm_sub_add_norm_sub (f r) (F r) (F (t k.succ))
        rw [norm_sub_rev (f_disc k) (f r)] at h1; linarith
    have hmono := intervalIntegral.integral_mono_on hk_le intervalIntegrable_const
      ((hf_k.sub intervalIntegrable_const).norm.add
        ((hf_k.sub hF_k).norm.add intervalIntegrable_const)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, ← stepSize_apply,
      intervalIntegral.integral_add (hf_k.sub intervalIntegrable_const).norm
        ((hf_k.sub hF_k).norm.add intervalIntegrable_const),
      intervalIntegral.integral_add (hf_k.sub hF_k).norm intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ← stepSize_apply] at hmono
    linarith
  have hsum_err : (∑ k ∈ I, ∫ r in t k.castSucc..t k.succ, ‖f r - f_disc k‖) ≤ ε :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
      intervalIntegral.integral_nonneg (ht (Fin.castSucc_lt_succ (i := k))).le
        fun _ _ ↦ norm_nonneg _).trans ht_err
  have hsum_fF := sum_adjacent_intervalIntegrals ht hi
    (hf.sub (hF_lip.continuous.intervalIntegrable _ _)).norm
  have hsum_step : ∑ k ∈ I, (L : ℝ) * ε * stepSize t k = (L : ℝ) * ε * (t i - t i₀) := by
    rw [← Finset.mul_sum, sum_stepSize_filter t hi]
  calc ∑ k ∈ I, stepSize t k * ‖f_disc k - F (t k.succ)‖
      ≤ (∑ k ∈ I, ∫ r in t k.castSucc..t k.succ, ‖f r - f_disc k‖) +
          (∑ k ∈ I, ∫ r in t k.castSucc..t k.succ, ‖f r - F r‖) +
          (∑ k ∈ I, (L : ℝ) * ε * stepSize t k) :=
        (Finset.sum_le_sum hstep).trans_eq (by simp only [Finset.sum_add_distrib])
    _ ≤ ε + (∫ r in t i₀..t i, ‖f r - F r‖) + (L : ℝ) * ε * (t i - t i₀) := by
        rw [hsum_fF, hsum_step]; linarith

private lemma kobayashi_boundary_mul_le {M : ℝ} (w_x : E) (L : ℝ≥0) {a b r d : ℝ}
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 ≤ r) (hab : d = |a - b|) :
    (M + ‖w_x‖) * d ≤
      (M + M + ‖w_x‖ + (L : ℝ) * (a + b)) * Real.sqrt ((a - b) ^ 2 + r) := by
  have h1 : M + ‖w_x‖ ≤ M + M + ‖w_x‖ + (L : ℝ) * (a + b) := by
    nlinarith [mul_nonneg L.coe_nonneg (add_nonneg ha hb)]
  have hnonneg : 0 ≤ M + M + ‖w_x‖ + (L : ℝ) * (a + b) := by
    linarith [hM, norm_nonneg w_x, mul_nonneg L.coe_nonneg (add_nonneg ha hb)]
  exact mul_le_mul h1 (hab ▸ (Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith))) hd hnonneg

variable [NormedSpace ℝ E]

private noncomputable def rampApprox (h : ℝ → E) (a δ : ℝ) (m : ℕ) (r : ℝ) : E :=
  h a + ∑ k : Fin m, ramp (a + (k.val : ℝ) * δ) δ r •
    (h (a + ((k.val + 1 : ℕ) : ℝ) * δ) - h (a + (k.val : ℝ) * δ))

private lemma uniform_ramp_approx {a b : ℝ} (hab_lt : a < b) {h : ℝ → E} {η' ρ : ℝ}
    (hρ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, dist x y < ρ → dist (h x) (h y) < η')
    {m : ℕ} (hm_pos : 0 < m) (hδ_lt_ρ : (b - a) / m < ρ) :
    ∀ r ∈ Set.Ico a b, ‖h r - rampApprox h a ((b - a) / m) m r‖ ≤ η' := by
  intro r hr
  let δ : ℝ := (b - a) / m
  let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * δ
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hab_lt) hm_real
  have hmδ : (m : ℝ) * δ = b - a := by dsimp [δ]; field_simp [hm_real.ne']
  have hx_mem : ∀ k ≤ m, x k ∈ Set.Icc a b := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ m := by exact_mod_cast hk
    exact ⟨by dsimp [x]; nlinarith [hδ_pos.le],
      by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_right hk_le hδ_pos.le]⟩
  have hq_nonneg : 0 ≤ (r - a) / δ := div_nonneg (sub_nonneg.mpr hr.1) hδ_pos.le
  let j : ℕ := Nat.floor ((r - a) / δ)
  have hj_lt : j < m :=
    (Nat.floor_lt hq_nonneg).mpr ((div_lt_iff₀ hδ_pos).mpr (by linarith [hr.2, hmδ]))
  have hxj_le : x j ≤ r := by
    have h1 : (j : ℝ) * δ ≤ r - a := (le_div_iff₀ hδ_pos).mp (Nat.floor_le hq_nonneg)
    dsimp [x]; linarith
  have hr_lt_xj1 : r < x (j + 1) := by
    have h1 : r - a < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
    dsimp [x]; push_cast; linarith
  let θ : ℝ := ramp (x j) δ r
  have hF_eq : rampApprox h a δ m r = (1 - θ) • h (x j) + θ • h (x (j + 1)) := by
    dsimp [rampApprox]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ramp (x k) δ r • (h (x (k + 1)) - h (x k))),
      ← Finset.sum_range_add_sum_Ico _ hj_lt.le, Finset.sum_Ico_eq_sum_range]
    have hleft :
        (∑ k ∈ Finset.range j, ramp (x k) δ r • (h (x (k + 1)) - h (x k))) = h (x j) - h a := by
      rw [Finset.sum_congr rfl fun k hk ↦ by
        have hk_lt : (k + 1 : ℝ) ≤ j := by exact_mod_cast Finset.mem_range.mp hk
        have hle : x (k + 1) ≤ x j := by dsimp [x]; push_cast; nlinarith [hδ_pos.le]
        have hstep : x k + δ = x (k + 1) := by dsimp [x]; push_cast; ring
        rw [ramp_eq_one hδ_pos (by linarith), one_smul], Finset.sum_range_sub (fun k ↦ h (x k)) j]
      simp [x]
    have hright :
        (∑ k ∈ Finset.range (m - j), ramp (x (j + k)) δ r • (h (x (j + k + 1)) - h (x (j + k)))) =
          θ • (h (x (j + 1)) - h (x j)) := by
      rw [← Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hj_lt), Finset.sum_range_succ']
      simp only [Nat.pred_eq_sub_one, add_zero]
      rw [Finset.sum_eq_zero fun k _ ↦ by
        have hge : (j + 1 : ℝ) ≤ j + (k + 1) := by linarith
        have hle : x (j + 1) ≤ x (j + (k + 1)) := by dsimp [x]; push_cast; nlinarith [hδ_pos.le]
        rw [ramp_eq_zero hδ_pos (by linarith), zero_smul], zero_add]
    rw [hleft, hright, sub_smul, one_smul, smul_sub]; abel
  have h_sub_eq :
      h r - rampApprox h a δ m r = (1 - θ) • (h r - h (x j)) + θ • (h r - h (x (j + 1))) := by
    rw [hF_eq]; simp only [sub_smul, one_smul, smul_sub]; abel
  have hstep : x (j + 1) = x j + δ := by dsimp [x]; push_cast; ring
  have hnj : ‖h r - h (x j)‖ < η' := by
    have hd : dist r (x j) < ρ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxj_le)]; linarith [hr_lt_xj1, hδ_lt_ρ]
    simpa [dist_eq_norm] using hρ r (Set.Ico_subset_Icc_self hr) (x j) (hx_mem j hj_lt.le) hd
  have hnj1 : ‖h r - h (x (j + 1))‖ < η' := by
    have hd : dist r (x (j + 1)) < ρ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt_xj1)]; linarith [hxj_le, hδ_lt_ρ]
    simpa [dist_eq_norm] using hρ r (Set.Ico_subset_Icc_self hr) (x (j + 1))
      (hx_mem (j + 1) hj_lt) hd
  rw [h_sub_eq]
  calc ‖(1 - θ) • (h r - h (x j)) + θ • (h r - h (x (j + 1)))‖
      ≤ (1 - θ) * ‖h r - h (x j)‖ + θ * ‖h r - h (x (j + 1))‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ramp_le_one _ _ _)),
            Real.norm_of_nonneg (ramp_nonneg _ _ _)])
    _ ≤ (1 - θ) * η' + θ * η' := by
        gcongr
        · exact sub_nonneg.mpr (ramp_le_one _ _ _)
        · exact ramp_nonneg _ _ _
    _ = η' := by ring

/-- **Telescoping ramp Lipschitz $L^1$ approximation**: any function `f : ℝ → E` integrable on a
compact interval `Set.Icc a b` (`a ≤ b`) can be approximated within any `η > 0` in `L^1(a, b)` by
a bounded globally Lipschitz map `F : ℝ → E`. -/
theorem exists_lipschitzWith_integral_sub_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf : IntegrableOn f (Set.Icc a b)) {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℝ≥0) (M : ℝ) (F : ℝ → E),
      LipschitzWith L F ∧ (∀ r : ℝ, ‖F r‖ ≤ M) ∧ ∫ r in Set.Icc a b, ‖f r - F r‖ ≤ η := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact ⟨0, 0, fun _ ↦ 0, LipschitzWith.const 0, fun _ ↦ by simp, by simp [Set.Icc_self, hη.le]⟩
  have hf_ind := (integrable_indicator_iff measurableSet_Icc).mpr hf
  obtain ⟨h, _, hh_int, hh_cont, hh_integrable⟩ :=
    hf_ind.exists_hasCompactSupport_integral_sub_le (half_pos hη)
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  let η' : ℝ := η / (2 * (b - a))
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh_cont.continuousOn) η' (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((b - a) / ρ)
  let m : ℕ := m₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos m₀
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let δ : ℝ := (b - a) / m
  have hδ_pos : 0 < δ := div_pos hba_pos hm_real
  have hδ_lt_ρ : δ < ρ := by
    have hm_gt : (b - a) / ρ < (m : ℝ) := hm₀.trans (by exact_mod_cast Nat.lt_succ_self m₀)
    exact (div_lt_iff₀ hm_real).mpr (by linarith [(div_lt_iff₀ hρ_pos).mp hm_gt])
  let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * δ
  let F : ℝ → E := rampApprox h a δ m
  let L : ℝ≥0 := ⟨∑ k : Fin m, δ⁻¹ * ‖h (x (k.val + 1)) - h (x k.val)‖,
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr hδ_pos.le) (norm_nonneg _)⟩
  let M : ℝ := ‖h a‖ + ∑ k : Fin m, ‖h (x (k.val + 1)) - h (x k.val)‖
  have hF_lip : LipschitzWith L F := LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
    rw [dist_eq_norm, Real.dist_eq, show F r₁ - F r₂ = ∑ k : Fin m,
      (ramp (x k.val) δ r₁ - ramp (x k.val) δ r₂) • (h (x (k.val + 1)) - h (x k.val)) by
        dsimp [F, rampApprox]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm]
    calc ‖∑ k : Fin m, (ramp (x k.val) δ r₁ - ramp (x k.val) δ r₂) • (h (x (k.val +
      1)) - h (x k.val))‖
        ≤ ∑ k : Fin m, |ramp (x k.val) δ r₁ - ramp (x k.val) δ r₂| * ‖h (x (k.val +
          1)) - h (x k.val)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ k : Fin m, (δ⁻¹ * |r₁ - r₂|) * ‖h (x (k.val + 1)) - h (x k.val)‖ :=
          Finset.sum_le_sum fun k _ ↦ by
            have hlk := (lipschitzWith_ramp (x k.val) hδ_pos).dist_le_mul r₁ r₂
            rw [Real.dist_eq, Real.dist_eq] at hlk
            exact mul_le_mul_of_nonneg_right hlk (norm_nonneg _)
      _ = (L : ℝ) * |r₁ - r₂| := by
          change (∑ k : Fin m, δ⁻¹ * |r₁ - r₂| * ‖h (x (k.val + 1)) - h (x k.val)‖) =
            (∑ k : Fin m, δ⁻¹ * ‖h (x (k.val + 1)) - h (x k.val)‖) * |r₁ - r₂|
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨L, M, F, hF_lip, fun r ↦ ?_, ?_⟩
  · dsimp [F, rampApprox, M]
    calc ‖h a + ∑ k : Fin m, ramp (x k.val) δ r • (h (x (k.val + 1)) - h (x k.val))‖
        ≤ ‖h a‖ + ∑ k : Fin m, |ramp (x k.val) δ r| * ‖h (x (k.val + 1)) - h (x k.val)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs])))
      _ ≤ ‖h a‖ + ∑ k : Fin m, ‖h (x (k.val + 1)) - h (x k.val)‖ := by
          gcongr with k; rw [abs_of_nonneg (ramp_nonneg _ _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (ramp_le_one _ _ _)
  · have h_int_fh : ∫ r in Set.Icc a b, ‖f r - h r‖ ≤ η / 2 := by
      have h_eq : ∫ r in Set.Icc a b, ‖f r - h r‖ =
          ∫ r in Set.Icc a b, ‖((Set.Icc a b).indicator f - h) r‖ :=
        setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by simp [Set.indicator_of_mem hr]
      exact h_eq.trans_le ((setIntegral_le_integral (hf_ind.sub hh_integrable).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)).trans hh_int)
    have hint_hF : IntegrableOn (fun r ↦ ‖h r - F r‖) (Set.Icc a b) :=
      ((hh_cont.sub hF_lip.continuous).norm).continuousOn.integrableOn_Icc
    have h_int_hF : ∫ r in Set.Icc a b, ‖h r - F r‖ ≤ η / 2 := by
      have hae : (fun r ↦ ‖h r - F r‖) ≤ᵐ[volume.restrict (Set.Icc a b)] (fun _ ↦ η') :=
        ae_restrict_of_ae_eq_of_ae_restrict Ico_ae_eq_Icc (by
          rw [ae_restrict_iff' measurableSet_Ico]
          exact ae_of_all _ (uniform_ramp_approx hab_lt hρ hm_pos hδ_lt_ρ))
      calc ∫ r in Set.Icc a b, ‖h r - F r‖
          ≤ ∫ _ in Set.Icc a b, η' := setIntegral_mono_ae_restrict hint_hF
            (integrableOn_const (hs := (measure_Icc_lt_top (a := a) (b := b)).ne)) hae
        _ = η / 2 := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_comm]
            dsimp [η']; field_simp [hba_pos.ne']
    have hint_fh := (hf.sub hh_integrable.integrableOn).norm
    have hint_fF := (hf.sub hF_lip.continuous.continuousOn.integrableOn_Icc).norm
    calc ∫ r in Set.Icc a b, ‖f r - F r‖
        ≤ ∫ r in Set.Icc a b, (‖f r - h r‖ + ‖h r - F r‖) :=
          setIntegral_mono_on hint_fF (hint_fh.add hint_hF) measurableSet_Icc fun r _ ↦
            norm_sub_le_norm_sub_add_norm_sub (f r) (h r) (F r)
      _ = (∫ r in Set.Icc a b, ‖f r - h r‖) + ∫ r in Set.Icc a b, ‖h r - F r‖ :=
          integral_add hint_fh hint_hF
      _ ≤ η := by linarith

private lemma exists_good_sampling_offset {g : ℝ → ℝ} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hg_int : IntervalIntegrable g volume 0 T) (hg_le : ∫ r in Set.Icc 0 T, g r ≤ ε / 4)
    {n : ℕ} (hn_pos : 0 < n) {S' : Set ℝ} (hS'_null : volume S' = 0) :
    let ℓ : ℝ := T / n
    ∃ τ ∈ Set.Ioo 0 ℓ, τ ∉ S' ∧ ∑ i : Fin n, ℓ * g (τ + (i.val : ℝ) * ℓ) ≤ ε / 3 := by
  intro ℓ
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hℓ_pos : 0 < ℓ := div_pos hT hn_real
  have hnℓ : (n : ℝ) * ℓ = T := by dsimp [ℓ]; field_simp [hn_real.ne']
  by_contra hnone; push Not at hnone
  have hint_g_shift : ∀ i : Fin n, IntervalIntegrable (fun τ ↦ g (τ +
    (i.val : ℝ) * ℓ)) volume 0 ℓ :=
    fun i ↦ by
      rw [IntervalIntegrable.comp_add_right_iff]
      have hi_lt : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      exact hg_int.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (.inl ⟨by positivity, by nlinarith [hℓ_pos.le]⟩))
        (Set.mem_uIcc.mpr (.inl ⟨by positivity, by nlinarith [hℓ_pos.le]⟩)))
  have hint_sum :
      IntervalIntegrable (fun τ ↦ ∑ i : Fin n, ℓ * g (τ + (i.val : ℝ) * ℓ)) volume 0 ℓ := by
    rw [show (fun τ ↦ ∑ i : Fin n, ℓ * g (τ + (i.val : ℝ) * ℓ)) =
        ∑ i : Fin n, fun τ ↦ ℓ * g (τ + (i.val : ℝ) * ℓ) by ext; simp]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ (hint_g_shift i).const_mul ℓ
  have hae_S' : ∀ᵐ τ ∂volume, τ ∉ S' := ae_iff.mpr (by simpa using hS'_null)
  have hae_le :
      (fun _ : ℝ ↦ ε / 3) ≤ᵐ[volume.restrict (Set.Icc 0 ℓ)]
        (fun τ ↦ ∑ i : Fin n, ℓ * g (τ + (i.val : ℝ) * ℓ)) := by
    filter_upwards [ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc
      (ae_restrict_mem measurableSet_Ioo), ae_restrict_of_ae hae_S'] with τ hτIoo hτS'
    exact (hnone τ hτIoo hτS').le
  have h_mono := intervalIntegral.integral_mono_ae_restrict hℓ_pos.le
    intervalIntegrable_const hint_sum hae_le
  have h_lhs : (∫ _ in (0 : ℝ)..ℓ, ε / 3) = (ε / 3) * ℓ := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have h_rhs : (∫ τ in (0 : ℝ)..ℓ, ∑ i : Fin n, ℓ * g (τ + (i.val : ℝ) * ℓ)) ≤ ℓ * (ε / 4) := by
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hint_g_shift i).const_mul ℓ]
    simp_rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right, zero_add]
    rw [← Finset.mul_sum]
    have h_adj :
        (∑ i : Fin n, ∫ u in (i.val : ℝ) * ℓ..(ℓ + (i.val : ℝ) * ℓ), g u) =
          ∫ u in (0 : ℝ)..T, g u := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ u in (k : ℝ) * ℓ..(ℓ + (k : ℝ) * ℓ), g u),
        Finset.sum_congr rfl fun k _ ↦ by rw [show ℓ + (k : ℝ) * ℓ = ((k + 1 : ℕ) : ℝ) * ℓ by
          push_cast; ring],
        intervalIntegral.sum_integral_adjacent_intervals]
      · simp [hnℓ]
      · intro k hk
        have hk_lt : (k + 1 : ℝ) ≤ n := by exact_mod_cast hk
        exact hg_int.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (.inl ⟨by positivity, by nlinarith [hℓ_pos.le]⟩))
          (Set.mem_uIcc.mpr (.inl ⟨by positivity, by push_cast; nlinarith [hℓ_pos.le]⟩)))
    rw [h_adj, intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    exact mul_le_mul_of_nonneg_left hg_le hℓ_pos.le
  linarith [h_lhs.symm.trans_le (h_mono.trans h_rhs), mul_pos hℓ_pos hε]

/-- **Evans's Lemma 4.1 (sampling avoiding a null set)**: given `0 < T`, `0 < ε`,
`IntegrableOn f (Set.Icc 0 T)`, and any measure-zero set `S : Set ℝ` (`volume S = 0`), there
exist `n > 0`, a partition `t : Fin (n + 1) → ℝ` with `t (Fin.last n) < T`, and sampled values
`f_disc : Fin n → E` forming a sampled $\varepsilon$-discretization of `f` on `[0, T]` with
`t i.succ ∉ S` for every `i : Fin n`. -/
theorem exists_sampledEpsDiscretization_avoiding {f : ℝ → E} {T ε : ℝ} (hT : 0 < T)
    (hε : 0 < ε) (hf : IntegrableOn f (Set.Icc 0 T)) {S : Set ℝ} (hS : volume S = 0) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E),
      0 < n ∧ IsSampledEpsDiscretization f T ε t f_disc ∧ t (Fin.last n) < T ∧
        ∀ i : Fin n, t i.succ ∉ S := by
  obtain ⟨L, _, F, hF_lip, _, hF_int⟩ :=
    exists_lipschitzWith_integral_sub_le hT.le hf (div_pos hε zero_lt_four)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (T / ε) (3 * (L : ℝ) * T ^ 2 / ε))
  let n : ℕ := n₀ + 1
  have hn_pos : 0 < n := Nat.succ_pos n₀
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let ℓ : ℝ := T / n
  have hℓ_pos : 0 < ℓ := div_pos hT hn_real
  have hnℓ : (n : ℝ) * ℓ = T := by dsimp [ℓ]; field_simp [hn_real.ne']
  have hℓ_le_ε : ℓ ≤ ε := by
    have h1 : T / ε < (n : ℝ) :=
      (le_max_left _ _).trans_lt (hn₀.trans (by exact_mod_cast Nat.lt_succ_self n₀))
    exact (div_le_iff₀ hn_real).mpr (by linarith [(div_lt_iff₀ hε).mp h1])
  have hL_bd : (L : ℝ) * ℓ * T ≤ ε / 3 := by
    have h1 : 3 * (L : ℝ) * T ^ 2 / ε < (n : ℝ) :=
      (le_max_right _ _).trans_lt (hn₀.trans (by exact_mod_cast Nat.lt_succ_self n₀))
    rw [show (L : ℝ) * ℓ * T = (L : ℝ) * T ^ 2 / n by dsimp [ℓ]; ring, div_le_iff₀ hn_real]
    linarith [(div_lt_iff₀ hε).mp h1]
  let g : ℝ → ℝ := fun r ↦ ‖F r - f r‖
  have hg_int_full : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (hF_lip.continuous.continuousOn.integrableOn_Icc.sub hf).norm
  let S' : Set ℝ := ⋃ i : Fin n, (fun τ : ℝ ↦ τ + (i.val : ℝ) * ℓ) ⁻¹' S
  have hS'_null : volume S' = 0 := measure_iUnion_null fun i ↦ by
    have hpre : (fun τ : ℝ ↦ τ + (i.val : ℝ) * ℓ) ⁻¹' S = (((i.val : ℝ) * ℓ) +ᵥ ·) ⁻¹' S := by
      ext τ; simp [add_comm]
    rw [hpre, measure_preimage_vadd, hS]
  obtain ⟨τ, hτ_mem, hτ_avoid, hτ_sum⟩ := exists_good_sampling_offset hT hε hg_int_full
    (by simpa [g, norm_sub_rev] using hF_int) hn_pos hS'_null
  let t : Fin (n + 1) → ℝ := fun k ↦ if k.val = 0 then 0 else τ + ((k.val - 1 : ℕ) : ℝ) * ℓ
  let f_disc : Fin n → E := fun i ↦ f (t i.succ)
  have ht_zero : t 0 = 0 := by simp [t]
  have ht_succ : ∀ i : Fin n, t i.succ = τ + (i.val : ℝ) * ℓ := fun i ↦ by simp [t, Fin.succ]
  have ht_strict : StrictMono t := fun j k hjk ↦ by
    have hj_lt : j.val < k.val := hjk
    by_cases hj0 : j.val = 0
    · simp only [t, hj0, ↓reduceIte, show k.val ≠ 0 by omega]
      linarith [hτ_mem.1, show (0 : ℝ) ≤ ((k.val - 1 : ℕ) : ℝ) * ℓ by positivity]
    · simp only [t, hj0, ↓reduceIte, show k.val ≠ 0 by omega]
      have hj_lt_k : ((j.val - 1 : ℕ) : ℝ) < ((k.val - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j.val - 1 < k.val - 1)
      nlinarith [hℓ_pos]
  have ht_last_eq : t (Fin.last n) = τ + ((n - 1 : ℕ) : ℝ) * ℓ := by simp [t, hn_pos.ne']
  have hn_sub : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn_pos
  have ht_last_lt : t (Fin.last n) < T := by
    rw [ht_last_eq, ← hnℓ, ← hn_sub]; linarith [hτ_mem.2]
  have ht_step_le : ∀ i : Fin n, stepSize t i ≤ ℓ := fun i ↦ by
    rw [stepSize_apply, ht_succ i]
    by_cases hi0 : i.val = 0
    · have hi0_eq : i.castSucc = 0 := Fin.ext (by simp [hi0])
      rw [hi0_eq, ht_zero, hi0]
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero]
      exact hτ_mem.2.le
    · have hcast : t i.castSucc = τ + ((i.val - 1 : ℕ) : ℝ) * ℓ := by
        simp only [t, Fin.val_castSucc, hi0, ↓reduceIte]
      have hi_sub : ((i.val - 1 : ℕ) : ℝ) + 1 = (i.val : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)
      rw [hcast]; nlinarith
  have ht_part : IsPartition T t := ⟨ht_zero, ht_strict, ht_last_lt.le⟩
  refine ⟨n, t, f_disc, hn_pos, ⟨⟨ht_part, fun i ↦ (ht_step_le i).trans hℓ_le_ε, ?_, ?_⟩,
    fun _ ↦ rfl⟩, ht_last_lt,
    fun i hiS ↦ hτ_avoid (Set.mem_iUnion.mpr ⟨i, by simpa [← ht_succ i] using hiS⟩)⟩
  · rw [ht_last_eq, ← hnℓ, ← hn_sub]; linarith [hτ_mem.1, hℓ_le_ε]
  · have hfF_Icc := (hf.sub hF_lip.continuous.continuousOn.integrableOn_Icc).norm
    have hf_full : IntervalIntegrable f volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf
    have hstep_int :
        ∀ i : Fin n,
          ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖ ≤
            (∫ r in t i.castSucc..t i.succ, ‖f r - F r‖) +
              (L : ℝ) * ℓ * stepSize t i + stepSize t i * g (t i.succ) := fun i ↦ by
      have hf_i := hf_full.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (.inl (ht_part.mem_Icc i.castSucc)))
        (Set.mem_uIcc.mpr (.inl (ht_part.mem_Icc i.succ))))
      have hint_fF_i := (hf_i.sub (hF_lip.continuous.intervalIntegrable _ _)).norm
      have hpt :
          ∀ r ∈ Set.Icc (t i.castSucc) (t i.succ),
            ‖f r - f_disc i‖ ≤ ‖f r - F r‖ + ((L : ℝ) * ℓ + g (t i.succ)) := fun r hr ↦ by
        have hdist := lipschitz_sub_succ_le hF_lip ht_step_le hr
        have h1 := norm_sub_le_norm_sub_add_norm_sub (f r) (F (t i.succ)) (f (t i.succ))
        have h2 := norm_sub_le_norm_sub_add_norm_sub (f r) (F r) (F (t i.succ))
        dsimp [f_disc, g]; linarith
      have hmono := intervalIntegral.integral_mono_on
        (ht_strict (Fin.castSucc_lt_succ (i := i))).le
        (hf_i.sub intervalIntegrable_const).norm (hint_fF_i.add intervalIntegrable_const) hpt
      rw [intervalIntegral.integral_add hint_fF_i intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, ← stepSize_apply] at hmono
      linarith
    have hsum_fF : (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - F r‖) ≤ ε / 4 := by
      have hfF_full : IntervalIntegrable (fun r ↦ ‖f r - F r‖) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hfF_Icc
      have hfF_sub := hfF_full.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (.inl (ht_part.mem_Icc 0)))
        (Set.mem_uIcc.mpr (.inl (ht_part.mem_Icc (Fin.last n)))))
      have hfilter_univ : Finset.filter (fun k : Fin n ↦ (0 : Fin (n + 1)).val ≤ k.val ∧
          k.val < (Fin.last n).val) Finset.univ = Finset.univ := by ext k; simp
      rw [← hfilter_univ,
        sum_adjacent_intervalIntegrals ht_strict (Fin.zero_le (Fin.last n)) hfF_sub]
      have hle_full := intervalIntegral.integral_mono_interval (by rw [ht_zero])
        (ht_strict.monotone (Fin.zero_le _)) ht_last_lt.le
        (ae_of_all _ fun _ ↦ norm_nonneg _) hfF_full
      rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc] at hle_full
      exact hle_full.trans hF_int
    have hsum_lip : (∑ i : Fin n, (L : ℝ) * ℓ * stepSize t i) ≤ ε / 3 := by
      rw [← Finset.mul_sum, ht_part.sum_stepSize]
      exact (mul_le_mul_of_nonneg_left ht_last_lt.le (by positivity)).trans hL_bd
    have hsum_g : (∑ i : Fin n, stepSize t i * g (t i.succ)) ≤ ε / 3 :=
      (Finset.sum_le_sum fun i _ ↦ by
        rw [ht_succ i]
        exact mul_le_mul_of_nonneg_right (ht_step_le i) (norm_nonneg _)).trans hτ_sum
    calc ∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖
        ≤ (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - F r‖) +
            (∑ i : Fin n, (L : ℝ) * ℓ * stepSize t i) +
            (∑ i : Fin n, stepSize t i * g (t i.succ)) :=
          (Finset.sum_le_sum fun i _ ↦ hstep_int i).trans_eq (by simp only [Finset.sum_add_distrib])
      _ ≤ ε := by linarith

/-- **Evans's Lemma 4.1**: any integrable function `f : ℝ → E` on `Set.Icc 0 T` (`0 < T`) admits
a sampled $\varepsilon$-discretization for every `ε > 0`. -/
theorem exists_sampledEpsDiscretization {f : ℝ → E} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hf : IntegrableOn f (Set.Icc 0 T)) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E),
      0 < n ∧ IsSampledEpsDiscretization f T ε t f_disc := by
  obtain ⟨n, t, f_disc, hn, hdisc, _⟩ :=
    exists_sampledEpsDiscretization_avoiding hT hε hf (S := (∅ : Set ℝ)) measure_empty
  exact ⟨n, t, f_disc, hn, hdisc⟩

/-- **Shifted Evans's Lemma 4.1 on `[a, b]`**: for any `a < b`, `ε > 0`,
`IntegrableOn f (Set.Icc a b)`, and null set `S : Set ℝ` (`volume S = 0`), there exists a
sampled $\varepsilon$-discretization `(t, f_disc)` on `[a, b]` with `t 0 = a`,
`t (Fin.last n) ≤ b`, `b - t (Fin.last n) ≤ ε`, and `t i.succ ∉ S` for every `i : Fin n`. -/
theorem exists_sampledEpsDiscretization_Icc {a b : ℝ} (hab : a < b) {f : ℝ → E} {ε : ℝ}
    (hε : 0 < ε) (hf : IntegrableOn f (Set.Icc a b)) {S : Set ℝ} (hS : volume S = 0) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E),
      0 < n ∧ t 0 = a ∧ StrictMono t ∧ t (Fin.last n) ≤ b ∧
        (∀ k : Fin (n + 1), t k ∈ Set.Icc a b) ∧ (∀ i : Fin n, stepSize t i ≤ ε) ∧
        b - t (Fin.last n) ≤ ε ∧ (∀ i : Fin n, f_disc i = f (t i.succ)) ∧
        (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) ≤ ε ∧
        ∀ i : Fin n, t i.succ ∉ S := by
  let f₀ : ℝ → E := fun r ↦ f (r + a)
  let S₀ : Set ℝ := (fun r : ℝ ↦ r + a) ⁻¹' S
  have hf₀ : IntegrableOn f₀ (Set.Icc 0 (b - a)) := by
    have hA : MeasurableEmbedding (fun r : ℝ ↦ r + a) :=
      (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
    have hpre : (fun r : ℝ ↦ r + a) ⁻¹' Set.Icc a b = Set.Icc 0 (b - a) := by
      ext r; simp only [Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hf_map : IntegrableOn f (Set.Icc a b) (Measure.map (fun r : ℝ ↦ r + a) volume) := by
      rwa [map_add_right_eq_self]
    exact hpre ▸ hA.integrableOn_map_iff.mp hf_map
  have hS₀ : volume S₀ = 0 := by
    have hpre : S₀ = (a +ᵥ ·) ⁻¹' S := by ext r; simp [S₀, add_comm]
    rw [hpre, measure_preimage_vadd, hS]
  obtain ⟨n, t₀, f_disc, hn, hdisc, _, havoid⟩ :=
    exists_sampledEpsDiscretization_avoiding (sub_pos.mpr hab) hε hf₀ hS₀
  let t : Fin (n + 1) → ℝ := fun k ↦ t₀ k + a
  have ht_zero : t 0 = a := by simp [t, hdisc.1.1.1]
  have ht_strict : StrictMono t := fun j k hjk ↦ by dsimp [t]; linarith [hdisc.1.1.2.1 hjk]
  have ht_last : t (Fin.last n) ≤ b := by dsimp [t]; linarith [hdisc.1.1.2.2]
  have hint_eq :
      (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) ≤ ε := by
    have hcongr :
        (∑ i : Fin n, ∫ r in t i.castSucc..t i.succ, ‖f r - f_disc i‖) =
          ∑ i : Fin n, ∫ r in t₀ i.castSucc..t₀ i.succ, ‖f₀ r - f_disc i‖ :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp [t, f₀]; rw [← intervalIntegral.integral_comp_add_right]
    rw [hcongr]; exact hdisc.1.2.2.2
  refine ⟨n, t, f_disc, hn, ht_zero, ht_strict, ht_last,
    fun k ↦ ⟨ht_zero ▸ ht_strict.monotone (Fin.zero_le k),
      (ht_strict.monotone (Fin.le_last k)).trans ht_last⟩,
    fun i ↦ by simpa [stepSize_apply, t] using hdisc.1.2.1 i,
    by dsimp [t]; linarith [hdisc.1.2.2.1],
    fun i ↦ by simpa [f₀, t] using hdisc.2 i, hint_eq, havoid⟩

end Approximation

/-! ### Piecewise-constant $\varepsilon$-approximations and implicit Euler chains -/

section PiecewiseConst

variable {E : Type*} [Zero E]

/-- Piecewise-constant $\varepsilon$-approximation associated with a partition `t : Fin (n + 1) → ℝ`
and node values `u : Fin (n + 1) → E`: equals `u 0` at `r = t 0`, `u i.succ` on
`Set.Ioc (t i.castSucc) (t i.succ)`, and `0` elsewhere. -/
noncomputable def piecewiseConstApprox {n : ℕ} (t : Fin (n + 1) → ℝ)
    (u : Fin (n + 1) → E) (r : ℝ) : E :=
  if r = t 0 then u 0
  else if h : ∃ i : Fin n, r ∈ Set.Ioc (t i.castSucc) (t i.succ) then u h.choose.succ
  else 0

/-- Defining formula for `piecewiseConstApprox`. -/
theorem piecewiseConstApprox_def {n : ℕ} (t : Fin (n + 1) → ℝ) (u : Fin (n + 1) → E) (r : ℝ) :
    piecewiseConstApprox t u r =
      if r = t 0 then u 0
      else if h : ∃ i : Fin n, r ∈ Set.Ioc (t i.castSucc) (t i.succ) then u h.choose.succ
      else 0 := rfl

/-- Evaluation of `piecewiseConstApprox` at the initial node `t 0`. -/
@[simp, grind =]
theorem piecewiseConstApprox_zero {n : ℕ} (t : Fin (n + 1) → ℝ) (u : Fin (n + 1) → E) :
    piecewiseConstApprox t u (t 0) = u 0 := by simp [piecewiseConstApprox_def]

/-- Evaluation of `piecewiseConstApprox` on each half-open subinterval `(t i.castSucc, t i.succ]`
for a strictly monotone partition `t`. -/
theorem piecewiseConstApprox_of_mem_Ioc {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (u : Fin (n + 1) → E) {i : Fin n} {r : ℝ} (hr : r ∈ Set.Ioc (t i.castSucc) (t i.succ)) :
    piecewiseConstApprox t u r = u i.succ := by
  have hne : r ≠ t 0 := by have := ht.monotone (Fin.zero_le i.castSucc); linarith [hr.1]
  have hex : ∃ j : Fin n, r ∈ Set.Ioc (t j.castSucc) (t j.succ) := ⟨i, hr⟩
  rw [piecewiseConstApprox_def]; simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
  have hchoose : hex.choose = i := by
    have hj := hex.choose_spec; by_contra hneq
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have := ht.monotone (Fin.succ_le_castSucc_iff.mpr hlt); linarith [hj.2, hr.1]
    · have := ht.monotone (Fin.succ_le_castSucc_iff.mpr hgt); linarith [hr.2, hj.1]
  rw [hchoose]

private lemma mem_Ioc_subinterval_of_Ioc {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {r : ℝ} (hr : r ∈ Set.Ioc (t 0) (t (Fin.last n))) :
    ∃ i : Fin n, r ∈ Set.Ioc (t i.castSucc) (t i.succ) := by
  induction n with
  | zero => simp only [Fin.last_zero] at hr; linarith [hr.1, hr.2]
  | succ n ih =>
    rcases le_or_gt r (t (Fin.last n).castSucc) with hle | hlt
    · obtain ⟨i, hi⟩ := ih (fun j k hjk ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hjk))
        ⟨by simpa using hr.1, hle⟩
      exact ⟨i.castSucc, by simpa [Fin.castSucc_succ] using hi⟩
    · exact ⟨Fin.last n, hlt, by simpa [Fin.succ_last] using hr.2⟩

/-- On `Set.Icc (t 0) (t (Fin.last n))`, `piecewiseConstApprox t u r` takes values in
`Set.range u`. -/
theorem piecewiseConstApprox_mem_range {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (u : Fin (n + 1) → E) {r : ℝ} (hr : r ∈ Set.Icc (t 0) (t (Fin.last n))) :
    piecewiseConstApprox t u r ∈ Set.range u := by
  rcases eq_or_lt_of_le hr.1 with rfl | hgt
  · exact ⟨0, (piecewiseConstApprox_zero t u).symm⟩
  · obtain ⟨i, hi⟩ := mem_Ioc_subinterval_of_Ioc ht ⟨hgt, hr.2⟩
    exact ⟨i.succ, (piecewiseConstApprox_of_mem_Ioc ht u hi).symm⟩

/-- If every node value `u k` lies in `C`, then `piecewiseConstApprox t u r ∈ C` for every
`r ∈ Set.Icc (t 0) (t (Fin.last n))`. -/
theorem piecewiseConstApprox_mem {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {u : Fin (n + 1) → E} {C : Set E} (hu : ∀ k : Fin (n + 1), u k ∈ C) {r : ℝ}
    (hr : r ∈ Set.Icc (t 0) (t (Fin.last n))) :
    piecewiseConstApprox t u r ∈ C := by
  obtain ⟨k, hk⟩ := piecewiseConstApprox_mem_range ht u hr
  exact hk ▸ hu k

/-- Outside `Set.Icc (t 0) (t (Fin.last n))`, `piecewiseConstApprox t u r = 0`. -/
theorem piecewiseConstApprox_of_notMem_Icc {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (u : Fin (n + 1) → E) {r : ℝ} (hr : r ∉ Set.Icc (t 0) (t (Fin.last n))) :
    piecewiseConstApprox t u r = 0 := by
  have hne : r ≠ t 0 := fun heq ↦ hr ⟨heq ▸ le_rfl, heq ▸ ht.monotone (Fin.zero_le _)⟩
  have hno : ¬ ∃ i : Fin n, r ∈ Set.Ioc (t i.castSucc) (t i.succ) := fun ⟨i, hi⟩ ↦
    hr ⟨(ht.monotone (Fin.zero_le _)).trans hi.1.le, hi.2.trans (ht.monotone (Fin.le_last _))⟩
  rw [piecewiseConstApprox_def]; simp only [hne, ↓reduceIte, hno, ↓reduceDIte]

end PiecewiseConst

section EulerChains

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An **implicit Euler chain** for `A : E → Set E`, discrete forcing `f_disc : Fin n → E`, and
partition `t : Fin (n + 1) → ℝ` is a sequence `u : Fin (n + 1) → E` satisfying
`u i.succ - u i.castSucc + stepSize t i • v = stepSize t i • f_disc i` with `v ∈ A (u i.succ)`
at every step `i : Fin n`. -/
def IsImplicitEulerChain (A : E → Set E) {n : ℕ} (f_disc : Fin n → E)
    (t : Fin (n + 1) → ℝ) (u : Fin (n + 1) → E) : Prop :=
  ∀ i : Fin n,
    ∃ v ∈ A (u i.succ), (u i.succ - u i.castSucc) + stepSize t i • v = stepSize t i • f_disc i

/-- Defining characterization of `IsImplicitEulerChain`. -/
theorem isImplicitEulerChain_def {A : E → Set E} {n : ℕ} {f_disc : Fin n → E}
    {t : Fin (n + 1) → ℝ} {u : Fin (n + 1) → E} :
    IsImplicitEulerChain A f_disc t u ↔
      ∀ i : Fin n,
        ∃ v ∈ A (u i.succ),
          (u i.succ - u i.castSucc) + stepSize t i • v = stepSize t i • f_disc i := Iff.rfl

/-- Unfolding equivalence for `IsImplicitEulerChain`. -/
@[simp, grind =]
theorem isImplicitEulerChain_iff {A : E → Set E} {n : ℕ} {f_disc : Fin n → E}
    {t : Fin (n + 1) → ℝ} {u : Fin (n + 1) → E} :
    IsImplicitEulerChain A f_disc t u ↔
      ∀ i : Fin n,
        ∃ v ∈ A (u i.succ),
          (u i.succ - u i.castSucc) + stepSize t i • v = stepSize t i • f_disc i := Iff.rfl

/-- Backward-difference quotient characterization of `IsImplicitEulerChain` for a strictly
monotone partition `t`. -/
theorem isImplicitEulerChain_iff_div {A : E → Set E} {n : ℕ} {f_disc : Fin n → E}
    {t : Fin (n + 1) → ℝ} (ht : StrictMono t) {u : Fin (n + 1) → E} :
    IsImplicitEulerChain A f_disc t u ↔
      ∀ i : Fin n, f_disc i - (stepSize t i)⁻¹ • (u i.succ - u i.castSucc) ∈ A (u i.succ) := by
  rw [isImplicitEulerChain_iff]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < stepSize t i := stepSize_pos ht i
  constructor
  · rintro ⟨v, hv, hstep⟩
    have h1 : stepSize t i • v = stepSize t i • f_disc i - (u i.succ - u i.castSucc) :=
      eq_sub_of_add_eq' hstep
    have hv_eq : v = f_disc i - (stepSize t i)⁻¹ • (u i.succ - u i.castSucc) := by
      calc
        v = (stepSize t i)⁻¹ • (stepSize t i • v) := (inv_smul_smul₀ hpos.ne' v).symm
        _ = f_disc i - (stepSize t i)⁻¹ • (u i.succ - u i.castSucc) := by
          rw [h1, smul_sub, inv_smul_smul₀ hpos.ne']
    rwa [← hv_eq]
  · intro hmem
    refine ⟨f_disc i - (stepSize t i)⁻¹ • (u i.succ - u i.castSucc), hmem, ?_⟩
    rw [smul_sub, smul_inv_smul₀ hpos.ne']; abel

/-- Every step node `u i.succ` of an implicit Euler chain lies in `dom A`. -/
theorem IsImplicitEulerChain.mem_dom {A : E → Set E} {n : ℕ} {f_disc : Fin n → E}
    {t : Fin (n + 1) → ℝ} {u : Fin (n + 1) → E}
    (hu : IsImplicitEulerChain A f_disc t u) (i : Fin n) : u i.succ ∈ dom A :=
  let ⟨v, hv, _⟩ := hu i; ⟨v, hv⟩

end EulerChains

section EulerExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Existence of implicit Euler chains under a subset-invariant range condition**: if `A`
satisfies `HasRangeConditionOn A C`, `C` is closed under positive scalar additions
`x + r • y ∈ C`, `t` is strictly increasing, `u₀ ∈ C`, and every `f_disc i ∈ C`, then there
exists an implicit Euler chain `u` starting at `u₀` with every `u k ∈ C`. -/
theorem exists_eulerChain_of_hasRangeConditionOn {A : E → Set E} {C : Set E}
    (hRC : HasRangeConditionOn A C)
    (hC : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → x + r • y ∈ C)
    {n : ℕ} {f_disc : Fin n → E} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {u₀ : E} (hu₀ : u₀ ∈ C) (hf : ∀ i : Fin n, f_disc i ∈ C) :
    ∃ u : Fin (n + 1) → E, u 0 = u₀ ∧ (∀ k : Fin (n + 1), u k ∈ C) ∧
      IsImplicitEulerChain A f_disc t u := by
  induction n with
  | zero => exact ⟨fun _ ↦ u₀, rfl, fun _ ↦ hu₀, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    let t_init : Fin (n + 1) → ℝ := fun k ↦ t k.castSucc
    obtain ⟨u_init, hu_zero, hu_mem, hu_chain⟩ :=
      ih (fun j k hjk ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hjk)) (fun i ↦ hf i.castSucc)
    have hlast_pos : 0 < stepSize t (Fin.last n) := stepSize_pos ht (Fin.last n)
    obtain ⟨x_last, hx_mem, v_last, hv_mem, hv_eq⟩ :=
      hRC hlast_pos (u_init (Fin.last n) + stepSize t (Fin.last n) • f_disc (Fin.last n))
        (hC (hu_mem (Fin.last n)) (hf (Fin.last n)) hlast_pos)
    let u : Fin (n + 2) → E := Fin.snoc u_init x_last
    refine ⟨u, ?_, fun k ↦ Fin.lastCases ?_ (fun j ↦ ?_) k, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
    · dsimp [u]; rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hu_zero]
    · dsimp [u]; rw [Fin.snoc_last]; exact hx_mem
    · dsimp [u]; rw [Fin.snoc_castSucc]; exact hu_mem j
    · have hcast : u (Fin.last n).castSucc = u_init (Fin.last n) := by
        dsimp [u]; rw [Fin.snoc_castSucc]
      have hsucc : u (Fin.last n).succ = x_last := by dsimp [u]; rw [Fin.snoc_last]
      rw [hcast, hsucc]
      refine ⟨v_last, hv_mem, ?_⟩
      calc x_last - u_init (Fin.last n) + stepSize t (Fin.last n) • v_last
          = (x_last + stepSize t (Fin.last n) • v_last) - u_init (Fin.last n) := by abel
        _ = stepSize t (Fin.last n) • f_disc (Fin.last n) := by rw [hv_eq]; abel
    · obtain ⟨v, hv, hstep⟩ := hu_chain j
      have hcast : u j.castSucc.castSucc = u_init j.castSucc := by dsimp [u]; rw [Fin.snoc_castSucc]
      have hsucc : u j.castSucc.succ = u_init j.succ := by
        dsimp [u]; rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
      rw [hcast, hsucc, show stepSize t j.castSucc = stepSize t_init j by
        simp only [stepSize_apply, t_init, Fin.castSucc_succ]]
      exact ⟨v, hv, hstep⟩

/-- Uniqueness of implicit Euler chains for an accretive operator with the same initial state
`u₁ 0 = u₂ 0`. -/
theorem IsImplicitEulerChain.eq_of_isAccretive {A : E → Set E} (hA : IsAccretive A)
    {n : ℕ} {f_disc : Fin n → E} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {u₁ u₂ : Fin (n + 1) → E} (h₁ : IsImplicitEulerChain A f_disc t u₁)
    (h₂ : IsImplicitEulerChain A f_disc t u₂) (h0 : u₁ 0 = u₂ 0) : u₁ = u₂ := by
  ext k
  induction k using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    obtain ⟨v₁, hv₁, hstep₁⟩ := h₁ i
    obtain ⟨v₂, hv₂, hstep₂⟩ := h₂ i
    have hres₁ : u₁ i.succ + stepSize t i • v₁ = u₁ i.castSucc + stepSize t i • f_disc i := by
      calc u₁ i.succ + stepSize t i • v₁
          = u₁ i.castSucc + ((u₁ i.succ - u₁ i.castSucc) + stepSize t i • v₁) := by abel
        _ = u₁ i.castSucc + stepSize t i • f_disc i := by rw [hstep₁]
    have hres₂ : u₂ i.succ + stepSize t i • v₂ = u₁ i.castSucc + stepSize t i • f_disc i := by
      calc u₂ i.succ + stepSize t i • v₂
          = u₂ i.castSucc + ((u₂ i.succ - u₂ i.castSucc) + stepSize t i • v₂) := by abel
        _ = u₁ i.castSucc + stepSize t i • f_disc i := by rw [hstep₂, ih]
    exact hA.resolvent_unique (stepSize_pos ht i).le hv₁ hv₂ hres₁ hres₂

/-- **Unique existence of implicit Euler chains** for an accretive operator satisfying
`HasRangeConditionOn A C`. -/
theorem existsUnique_eulerChain_of_hasRangeConditionOn {A : E → Set E} (hA : IsAccretive A)
    {C : Set E} (hRC : HasRangeConditionOn A C)
    (hC : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → x + r • y ∈ C)
    {n : ℕ} {f_disc : Fin n → E} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {u₀ : E} (hu₀ : u₀ ∈ C) (hf : ∀ i : Fin n, f_disc i ∈ C) :
    ∃! u : Fin (n + 1) → E, u 0 = u₀ ∧ (∀ k : Fin (n + 1), u k ∈ C) ∧
      IsImplicitEulerChain A f_disc t u := by
  obtain ⟨u, h0, hmem, hchain⟩ := exists_eulerChain_of_hasRangeConditionOn hRC hC ht hu₀ hf
  exact ⟨u, ⟨h0, hmem, hchain⟩, fun u' ⟨h0', _, hchain'⟩ ↦
    hchain'.eq_of_isAccretive hA ht hchain (h0'.trans h0.symm)⟩

/-- **Unique existence of implicit Euler chains** for an $m$-accretive operator on `E`. -/
theorem existsUnique_eulerChain_of_isMAccretive {A : E → Set E} (hA : IsMAccretive A)
    {n : ℕ} (f_disc : Fin n → E) {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (u₀ : E) :
    ∃! u : Fin (n + 1) → E, u 0 = u₀ ∧ IsImplicitEulerChain A f_disc t u := by
  obtain ⟨u, ⟨h0, _, hchain⟩, huniq⟩ :=
    existsUnique_eulerChain_of_hasRangeConditionOn hA.isAccretive hA.hasRangeConditionOn_univ
      (fun _ _ _ _ _ _ ↦ Set.mem_univ _) ht (Set.mem_univ u₀) (fun _ ↦ Set.mem_univ _)
  exact ⟨u, ⟨h0, hchain⟩, fun u' ⟨h0', hchain'⟩ ↦
    huniq u' ⟨h0', fun _ ↦ Set.mem_univ _, hchain'⟩⟩

end EulerExistence

/-! ### Kobayashi–Crandall–Evans discrete double-index estimate -/

section KobayashiEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma kobayashi_delta_step {h k a₁ b₁ ε₁ ε₂ : ℝ}
    (hh : 0 ≤ h) (hk : 0 ≤ k) (ha : h ≤ a₁) (hb : k ≤ b₁)
    (hε₁ : h ≤ ε₁) (hε₂ : k ≤ ε₂)
    (h1_nonneg : 0 ≤ ((a₁ - h) - b₁) ^ 2 + ε₁ * (a₁ - h) + ε₂ * b₁)
    (h2_nonneg : 0 ≤ (a₁ - (b₁ - k)) ^ 2 + ε₁ * a₁ + ε₂ * (b₁ - k))
    (h3_nonneg : 0 ≤ (a₁ - b₁) ^ 2 + ε₁ * a₁ + ε₂ * b₁) :
    let δ₁ := Real.sqrt (((a₁ - h) - b₁) ^ 2 + ε₁ * (a₁ - h) + ε₂ * b₁)
    let δ₂ := Real.sqrt ((a₁ - (b₁ - k)) ^ 2 + ε₁ * a₁ + ε₂ * (b₁ - k))
    let δ₃ := Real.sqrt ((a₁ - b₁) ^ 2 + ε₁ * a₁ + ε₂ * b₁)
    k * δ₁ + h * δ₂ ≤ (h + k) * δ₃ ∧
      k * (a₁ - h + b₁) * δ₁ + h * (a₁ + b₁ - k) * δ₂ + h * k * |a₁ - b₁| ≤
        (h + k) * (a₁ + b₁) * δ₃ := by
  intro δ₁ δ₂ δ₃
  have hδ₁_sq := Real.sq_sqrt h1_nonneg
  have hδ₂_sq := Real.sq_sqrt h2_nonneg
  have hδ₃_sq := Real.sq_sqrt h3_nonneg
  have hsq_sum : k * δ₁ ^ 2 + h * δ₂ ^ 2 ≤ (h + k) * δ₃ ^ 2 := by nlinarith [mul_nonneg hh hk]
  have hcs : (k * δ₁ + h * δ₂) ^ 2 ≤ (h + k) * (k * δ₁ ^ 2 + h * δ₂ ^ 2) := by
    nlinarith [sq_nonneg (δ₁ - δ₂), mul_nonneg hh hk]
  have hdelta : k * δ₁ + h * δ₂ ≤ (h + k) * δ₃ :=
    le_of_sq_le_sq (by nlinarith [mul_nonneg hh hk])
      (mul_nonneg (add_nonneg hh hk) (Real.sqrt_nonneg _))
  have habs : |a₁ - b₁| ≤ δ₁ + δ₂ := by
    have habs1 : |(a₁ - h) - b₁| ≤ δ₁ := by
      have hr : 0 ≤ ε₁ * (a₁ - h) + ε₂ * b₁ := add_nonneg
        (mul_nonneg (hh.trans hε₁) (sub_nonneg.mpr ha)) (mul_nonneg (hk.trans hε₂) (hk.trans hb))
      simpa [δ₁, add_assoc] using (Real.sqrt_sq_eq_abs ((a₁ - h) - b₁)).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith))
    have habs2 : |a₁ - (b₁ - k)| ≤ δ₂ := by
      have hr : 0 ≤ ε₁ * a₁ + ε₂ * (b₁ - k) := add_nonneg
        (mul_nonneg (hh.trans hε₁) (hh.trans ha)) (mul_nonneg (hk.trans hε₂) (sub_nonneg.mpr hb))
      simpa [δ₂, add_assoc] using (Real.sqrt_sq_eq_abs (a₁ - (b₁ - k))).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith))
    rcases le_total a₁ b₁ with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      calc b₁ - a₁ ≤ b₁ - (a₁ - h) := by linarith
        _ = |(a₁ - h) - b₁| := by rw [abs_of_nonpos (by linarith), neg_sub]
        _ ≤ δ₁ + δ₂ := habs1.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      calc a₁ - b₁ ≤ a₁ - (b₁ - k) := by linarith
        _ = |a₁ - (b₁ - k)| := (abs_of_nonneg (by linarith)).symm
        _ ≤ δ₁ + δ₂ := habs2.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hab_nonneg : 0 ≤ a₁ + b₁ := by linarith
  exact ⟨hdelta, by nlinarith [mul_nonneg hh hk]⟩

private lemma eulerChain_anchor_bound {A : E → Set E} (hA : IsAccretive A)
    {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t) {f_disc : Fin n → E}
    {u : Fin (n + 1) → E} (hu : IsImplicitEulerChain A f_disc t u)
    {x w_x : E} (hwx : w_x ∈ A x) {M : ℝ} {F : ℝ → E} (hF_bd : ∀ r : ℝ, ‖F r‖ ≤ M)
    {i₀ i : Fin (n + 1)} (hi : i₀ ≤ i) :
    ‖u i - x‖ ≤ ‖u i₀ - x‖ +
      (∑ k ∈ Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < i.val) Finset.univ,
        stepSize t k * ‖f_disc k - F (t k.succ)‖) + (M + ‖w_x‖) * (t i - t i₀) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i₀.val ≤ i.val from hi)
  induction d generalizing i with
  | zero =>
    have hi_eq : i = i₀ := Fin.ext (by omega)
    rw [hi_eq, filter_Ico_self_eq_empty, Finset.sum_empty, sub_self, mul_zero, add_zero, add_zero]
  | succ d ih =>
    let p : Fin n := ⟨i.val - 1, by omega⟩
    have hp_succ : p.succ = i := Fin.ext (by dsimp [p]; omega)
    have hp_ge : i₀ ≤ p.castSucc := Fin.le_def.mpr (by dsimp [p]; omega)
    have hih := ih hp_ge (by dsimp [p]; omega)
    obtain ⟨v, hv, hstep⟩ := hu p
    have hpos : 0 < stepSize t p := stepSize_pos ht p
    have hres_u : u p.succ + stepSize t p • v = u p.castSucc + stepSize t p • f_disc p := by
      calc u p.succ + stepSize t p • v
          = u p.castSucc + ((u p.succ - u p.castSucc) + stepSize t p • v) := by abel
        _ = u p.castSucc + stepSize t p • f_disc p := by rw [hstep]
    have hres := hA.norm_sub_le_of_resolvent hpos.le hv hwx hres_u rfl
    rw [show (u p.castSucc + stepSize t p • f_disc p) - (x + stepSize t p • w_x) =
      (u p.castSucc - x) + stepSize t p • (f_disc p - w_x) by rw [smul_sub]; abel] at hres
    have htri : ‖f_disc p - w_x‖ ≤ ‖f_disc p - F (t p.succ)‖ + (M + ‖w_x‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (F (t p.succ)) _).trans
        (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add (hF_bd _) le_rfl)))
    have h_step_norm : ‖u p.succ - x‖ ≤
        ‖u p.castSucc - x‖ + stepSize t p * ‖f_disc p - F (t p.succ)‖ +
          (M + ‖w_x‖) * stepSize t p := by
      have h1 := hres.trans ((norm_add_le _ _).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg hpos.le]))
      nlinarith [hpos.le]
    rw [← hp_succ, sum_filter_Ico_succ (fun k ↦ stepSize t k * ‖f_disc k - F (t k.succ)‖) hp_ge,
      show t p.succ - t i₀ = (t p.castSucc - t i₀) + stepSize t p by rw [stepSize_apply]; ring]
    linarith

/-- **Kobayashi–Crandall–Evans discrete double-index estimate**: compares two implicit Euler
chains `u` and `v` for an accretive operator `A` across distinct partitions `t` (step bound `ε₁`)
and `s` (step bound `ε₂`), relative to base indices `i₀ ≤ i` and `j₀ ≤ j`, an anchor
`w_x ∈ A x`, and bounded comparison maps `F, G` with `G` being `L`-Lipschitz. -/
theorem kobayashi_double_index_estimate {A : E → Set E} (hA : IsAccretive A)
    {n m : ℕ} {t : Fin (n + 1) → ℝ} {s : Fin (m + 1) → ℝ}
    (ht : StrictMono t) (hs : StrictMono s)
    {ε₁ ε₂ : ℝ} (ht_step : ∀ k : Fin n, stepSize t k ≤ ε₁)
    (hs_step : ∀ l : Fin m, stepSize s l ≤ ε₂)
    {f_disc : Fin n → E} {g_disc : Fin m → E}
    {u : Fin (n + 1) → E} {v : Fin (m + 1) → E}
    (hu : IsImplicitEulerChain A f_disc t u) (hv : IsImplicitEulerChain A g_disc s v)
    {i₀ i : Fin (n + 1)} {j₀ j : Fin (m + 1)} (hi : i₀ ≤ i) (hj : j₀ ≤ j)
    {x w_x : E} (hwx : w_x ∈ A x) {L : ℝ≥0} {M : ℝ} {F G : ℝ → E}
    (hG_lip : LipschitzWith L G)
    (hF_bd : ∀ r : ℝ, ‖F r‖ ≤ M) (hG_bd : ∀ r : ℝ, ‖G r‖ ≤ M) :
    ‖u i - v j‖ ≤ ‖u i₀ - v j₀‖ + 2 * ‖u i₀ - x‖ +
      (∑ k ∈ Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < i.val) Finset.univ,
        stepSize t k * ‖f_disc k - F (t k.succ)‖) +
      (∑ l ∈ Finset.filter (fun l : Fin m ↦ j₀.val ≤ l.val ∧ l.val < j.val) Finset.univ,
        stepSize s l * ‖g_disc l - G (s l.succ)‖) +
      (∑ k ∈ Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < i.val) Finset.univ,
        stepSize t k * ‖F (t k.succ) - G (t k.succ)‖) +
      (L : ℝ) * |t i₀ - s j₀| * (t i - t i₀) +
      (M + M + ‖w_x‖ + (L : ℝ) * ((t i - t i₀) + (s j - s j₀))) *
        Real.sqrt (((t i - t i₀) - (s j - s j₀)) ^ 2 + ε₁ * (t i - t i₀) + ε₂ * (s j - s j₀)) := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg (F 0)).trans (hF_bd 0)
  have heps_t : ∀ i' : Fin (n + 1), i₀ ≤ i' → 0 ≤ ε₁ * (t i' - t i₀) := fun i' hi' ↦ by
    rcases eq_or_lt_of_le hi' with rfl | hlt
    · simp
    · let k₀ : Fin n := ⟨i₀.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ i'.isLt)⟩
      exact mul_nonneg ((stepSize_pos ht k₀).trans_le (ht_step k₀)).le
        (sub_nonneg.mpr (ht.monotone hi'))
  have heps_s : ∀ j' : Fin (m + 1), j₀ ≤ j' → 0 ≤ ε₂ * (s j' - s j₀) := fun j' hj' ↦ by
    rcases eq_or_lt_of_le hj' with rfl | hlt
    · simp
    · let l₀ : Fin m := ⟨j₀.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ j'.isLt)⟩
      exact mul_nonneg ((stepSize_pos hs l₀).trans_le (hs_step l₀)).le
        (sub_nonneg.mpr (hs.monotone hj'))
  obtain ⟨dx, hdx⟩ := Nat.exists_eq_add_of_le (show i₀.val ≤ i.val from hi)
  obtain ⟨dy, hdy⟩ := Nat.exists_eq_add_of_le (show j₀.val ≤ j.val from hj)
  induction dx generalizing i j dy with
  | zero =>
    have hi_eq : i = i₀ := Fin.ext (by omega)
    rw [hi_eq]
    simp only [filter_Ico_self_eq_empty, Finset.sum_empty, sub_self, mul_zero, zero_add, add_zero]
    have hv_bd := eulerChain_anchor_bound hA hs hv hwx hG_bd hj
    have hv₀_bd : ‖v j₀ - x‖ ≤ ‖u i₀ - v j₀‖ + ‖u i₀ - x‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (v j₀) (u i₀) x
      rw [norm_sub_rev (v j₀) (u i₀)] at h1; exact h1
    have htri : ‖u i₀ - v j‖ ≤ ‖u i₀ - x‖ + ‖v j - x‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (u i₀) x (v j)
      rw [norm_sub_rev x (v j)] at h1; exact h1
    have hb_nonneg : 0 ≤ s j - s j₀ := sub_nonneg.mpr (hs.monotone hj)
    have hC_ge := kobayashi_boundary_mul_le w_x L hM_nonneg le_rfl hb_nonneg hb_nonneg
      (heps_s j hj) (by rw [zero_sub, abs_neg, abs_of_nonneg hb_nonneg])
    rw [zero_add] at hC_ge; linarith
  | succ dx ihx =>
    induction dy generalizing j with
    | zero =>
      have hj_eq : j = j₀ := Fin.ext (by omega)
      rw [hj_eq]
      simp only [filter_Ico_self_eq_empty, Finset.sum_empty, sub_self, mul_zero, add_zero]
      have hu_bd := eulerChain_anchor_bound hA ht hu hwx hF_bd hi
      have htri := norm_sub_le_norm_sub_add_norm_sub (u i) x (v j₀)
      have hx_v0 : ‖x - v j₀‖ ≤ ‖u i₀ - x‖ + ‖u i₀ - v j₀‖ := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub x (u i₀) (v j₀)
        rw [norm_sub_rev x (u i₀)] at h1; exact h1
      have ha_nonneg : 0 ≤ t i - t i₀ := sub_nonneg.mpr (ht.monotone hi)
      have hC_ge := kobayashi_boundary_mul_le w_x L hM_nonneg ha_nonneg le_rfl ha_nonneg
        (heps_t i hi) (by rw [sub_zero, abs_of_nonneg ha_nonneg])
      rw [add_zero] at hC_ge
      linarith [Finset.sum_nonneg (s :=
        Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < i.val)
          Finset.univ) (f := fun k ↦ stepSize t k * ‖F (t k.succ) - G (t k.succ)‖)
          fun k _ ↦ mul_nonneg (stepSize_pos ht k).le (norm_nonneg _),
        mul_nonneg (mul_nonneg L.coe_nonneg (abs_nonneg (t i₀ - s j₀))) ha_nonneg]
    | succ dy ihy =>
      let p : Fin n := ⟨i.val - 1, by omega⟩
      let q : Fin m := ⟨j.val - 1, by omega⟩
      have hp_succ : p.succ = i := Fin.ext (by dsimp [p]; omega)
      have hq_succ : q.succ = j := Fin.ext (by dsimp [q]; omega)
      have hp_ge : i₀ ≤ p.castSucc := Fin.le_def.mpr (by dsimp [p]; omega)
      have hq_ge : j₀ ≤ q.castSucc := Fin.le_def.mpr (by dsimp [q]; omega)
      have hih_left := ihx hp_ge hj (by dsimp [p]; omega) (dy + 1) hdy
      have hih_down := ihy hq_ge (by dsimp [q]; omega)
      rw [← hq_succ] at hih_left
      rw [← hp_succ] at hih_down
      rw [← hp_succ, ← hq_succ]
      obtain ⟨wp, hwp, hstep_p⟩ := hu p
      obtain ⟨wq, hwq, hstep_q⟩ := hv q
      let hp : ℝ := stepSize t p
      let kq : ℝ := stepSize s q
      have hhp_pos : 0 < hp := stepSize_pos ht p
      have hkq_pos : 0 < kq := stepSize_pos hs q
      have hkob := hA.kobayashi_step hwp hwq hhp_pos hkq_pos hstep_p hstep_q
      have hp_le : i₀ ≤ p.succ := hp_ge.trans (Fin.castSucc_lt_succ (i := p)).le
      have hq_le : j₀ ≤ q.succ := hq_ge.trans (Fin.castSucc_lt_succ (i := q)).le
      have hfg_bound :
          ‖f_disc p - g_disc q‖ ≤ ‖f_disc p - F (t p.succ)‖ + ‖F (t p.succ) - G (t p.succ)‖ +
            (L : ℝ) * |t i₀ - s j₀| + (L : ℝ) * |(t p.succ - t i₀) - (s q.succ - s j₀)| +
            ‖g_disc q - G (s q.succ)‖ := by
        have hG_lip_step : ‖G (t p.succ) - G (s q.succ)‖ ≤
            (L : ℝ) * |t i₀ - s j₀| + (L : ℝ) * |(t p.succ - t i₀) - (s q.succ - s j₀)| := by
          have hdist := hG_lip.dist_le_mul (t p.succ) (s q.succ)
          rw [dist_eq_norm, Real.dist_eq] at hdist
          have htri_r : |t p.succ - s q.succ| ≤
              |t i₀ - s j₀| + |(t p.succ - t i₀) - (s q.succ - s j₀)| :=
            (show t p.succ - s q.succ = (t i₀ - s j₀) + ((t p.succ - t i₀) - (s q.succ - s j₀)) by
              ring) ▸ abs_add_le _ _
          exact hdist.trans ((mul_le_mul_of_nonneg_left htri_r L.coe_nonneg).trans_eq (by ring))
        have h1 := norm_sub_le_norm_sub_add_norm_sub (f_disc p) (F (t p.succ)) (g_disc q)
        have h2 := norm_sub_le_norm_sub_add_norm_sub (F (t p.succ)) (G (t p.succ)) (g_disc q)
        have h3 := norm_sub_le_norm_sub_add_norm_sub (G (t p.succ)) (G (s q.succ)) (g_disc q)
        rw [norm_sub_rev (G (s q.succ)) (g_disc q)] at h3; linarith
      let a₁ : ℝ := t p.succ - t i₀
      let b₁ : ℝ := s q.succ - s j₀
      have ha₁_sub : t p.castSucc - t i₀ = a₁ - hp := by dsimp [a₁, hp, stepSize]; ring
      have hb₁_sub : s q.castSucc - s j₀ = b₁ - kq := by dsimp [b₁, kq, stepSize]; ring
      have ha_ge : hp ≤ a₁ := by dsimp [a₁, hp, stepSize]; linarith [ht.monotone hp_ge]
      have hb_ge : kq ≤ b₁ := by dsimp [b₁, kq, stepSize]; linarith [hs.monotone hq_ge]
      have hδ := kobayashi_delta_step hhp_pos.le hkq_pos.le ha_ge hb_ge (ht_step p) (hs_step q)
        (by have he1 := heps_t p.castSucc hp_ge; rw [ha₁_sub] at he1
            nlinarith [heps_s q.succ hq_le, sq_nonneg ((a₁ - hp) - b₁)])
        (by have he2 := heps_s q.castSucc hq_ge; rw [hb₁_sub] at he2
            nlinarith [heps_t p.succ hp_le, sq_nonneg (a₁ - (b₁ - kq))])
        (by nlinarith [heps_t p.succ hp_le, heps_s q.succ hq_le, sq_nonneg (a₁ - b₁)])
      dsimp only at hδ
      rw [ha₁_sub, sum_filter_Ico_succ (fun l ↦ stepSize s l * ‖g_disc l - G (s l.succ)‖) hq_ge]
        at hih_left
      rw [hb₁_sub, sum_filter_Ico_succ (fun k ↦ stepSize t k * ‖f_disc k - F (t k.succ)‖) hp_ge,
        sum_filter_Ico_succ (fun k ↦ stepSize t k * ‖F (t k.succ) - G (t k.succ)‖) hp_ge]
        at hih_down
      have hmul_left := mul_le_mul_of_nonneg_left hih_left hkq_pos.le
      have hmul_down := mul_le_mul_of_nonneg_left hih_down hhp_pos.le
      have hmul_fg := mul_le_mul_of_nonneg_left hfg_bound (mul_pos hhp_pos hkq_pos).le
      have hδ1 := mul_le_mul_of_nonneg_left hδ.1
        (add_nonneg (add_nonneg hM_nonneg hM_nonneg) (norm_nonneg w_x))
      have hδ2 := mul_le_mul_of_nonneg_left hδ.2 L.coe_nonneg
      dsimp only [a₁, b₁] at hδ1 hδ2 hmul_left hmul_down
      refine le_of_mul_le_mul_left ?_ (add_pos hhp_pos hkq_pos)
      rw [sum_filter_Ico_succ (fun k ↦ stepSize t k * ‖f_disc k - F (t k.succ)‖) hp_ge,
        sum_filter_Ico_succ (fun l ↦ stepSize s l * ‖g_disc l - G (s l.succ)‖) hq_ge,
        sum_filter_Ico_succ (fun k ↦ stepSize t k * ‖F (t k.succ) - G (t k.succ)‖) hp_ge]
      change hp * kq * ‖f_disc p - g_disc q‖ ≤ _ at hmul_fg
      have hsp : stepSize t p = hp := rfl
      have hsq : stepSize s q = kq := rfl
      rw [hsp, hsq]; linarith

/-- Specialization of `kobayashi_double_index_estimate` at base indices `i₀ = 0`, `j₀ = 0` when
`t 0 = 0` and `s 0 = 0`. -/
theorem kobayashi_double_index_estimate_zero {A : E → Set E} (hA : IsAccretive A)
    {n m : ℕ} {t : Fin (n + 1) → ℝ} {s : Fin (m + 1) → ℝ}
    (ht₀ : t 0 = 0) (hs₀ : s 0 = 0) (ht : StrictMono t) (hs : StrictMono s)
    {ε₁ ε₂ : ℝ} (ht_step : ∀ k : Fin n, stepSize t k ≤ ε₁)
    (hs_step : ∀ l : Fin m, stepSize s l ≤ ε₂)
    {f_disc : Fin n → E} {g_disc : Fin m → E}
    {u : Fin (n + 1) → E} {v : Fin (m + 1) → E}
    (hu : IsImplicitEulerChain A f_disc t u) (hv : IsImplicitEulerChain A g_disc s v)
    (i : Fin (n + 1)) (j : Fin (m + 1))
    {x w_x : E} (hwx : w_x ∈ A x) {L : ℝ≥0} {M : ℝ} {F G : ℝ → E}
    (hG_lip : LipschitzWith L G)
    (hF_bd : ∀ r : ℝ, ‖F r‖ ≤ M) (hG_bd : ∀ r : ℝ, ‖G r‖ ≤ M) :
    ‖u i - v j‖ ≤ ‖u 0 - v 0‖ + 2 * ‖u 0 - x‖ +
      (∑ k ∈ Finset.filter (fun k : Fin n ↦ k.val < i.val) Finset.univ,
        stepSize t k * ‖f_disc k - F (t k.succ)‖) +
      (∑ l ∈ Finset.filter (fun l : Fin m ↦ l.val < j.val) Finset.univ,
        stepSize s l * ‖g_disc l - G (s l.succ)‖) +
      (∑ k ∈ Finset.filter (fun k : Fin n ↦ k.val < i.val) Finset.univ,
        stepSize t k * ‖F (t k.succ) - G (t k.succ)‖) +
      (M + M + ‖w_x‖ + (L : ℝ) * (t i + s j)) *
        Real.sqrt ((t i - s j) ^ 2 + ε₁ * t i + ε₂ * s j) := by
  simpa [ht₀, hs₀] using kobayashi_double_index_estimate hA ht hs ht_step hs_step hu hv
    (Fin.zero_le i) (Fin.zero_le j) hwx hG_lip hF_bd hG_bd

/-- **Integrated Kobayashi–Crandall–Evans double-index estimate**: combines
`kobayashi_double_index_estimate` with $L^1$ discretization bounds on `f` and `g` to replace the
discrete forcing-comparison sums by interval integrals of `‖f - F‖`, `‖g - G‖`, and `‖f - g‖`. -/
theorem kobayashi_double_index_integral_bound {A : E → Set E} (hA : IsAccretive A)
    {n m : ℕ} {t : Fin (n + 1) → ℝ} {s : Fin (m + 1) → ℝ}
    (ht : StrictMono t) (hs : StrictMono s)
    {ε₁ ε₂ : ℝ} (ht_step : ∀ k : Fin n, stepSize t k ≤ ε₁)
    (hs_step : ∀ l : Fin m, stepSize s l ≤ ε₂)
    {f g : ℝ → E} {f_disc : Fin n → E} {g_disc : Fin m → E}
    (ht_err : (∑ k : Fin n, ∫ r in t k.castSucc..t k.succ, ‖f r - f_disc k‖) ≤ ε₁)
    (hs_err : (∑ l : Fin m, ∫ r in s l.castSucc..s l.succ, ‖g r - g_disc l‖) ≤ ε₂)
    {u : Fin (n + 1) → E} {v : Fin (m + 1) → E}
    (hu : IsImplicitEulerChain A f_disc t u) (hv : IsImplicitEulerChain A g_disc s v)
    {i₀ i : Fin (n + 1)} {j₀ j : Fin (m + 1)} (hi : i₀ ≤ i) (hj : j₀ ≤ j)
    (hf : IntervalIntegrable f volume (t i₀) (t i))
    (hg_t : IntervalIntegrable g volume (t i₀) (t i))
    (hg_s : IntervalIntegrable g volume (s j₀) (s j))
    {x w_x : E} (hwx : w_x ∈ A x) {L : ℝ≥0} {M : ℝ} {F G : ℝ → E}
    (hF_lip : LipschitzWith L F) (hG_lip : LipschitzWith L G)
    (hF_bd : ∀ r : ℝ, ‖F r‖ ≤ M) (hG_bd : ∀ r : ℝ, ‖G r‖ ≤ M) :
    ‖u i - v j‖ ≤ ‖u i₀ - v j₀‖ + 2 * ‖u i₀ - x‖ + ε₁ + ε₂ +
      2 * (∫ r in t i₀..t i, ‖f r - F r‖) + (∫ r in s j₀..s j, ‖g r - G r‖) +
      (∫ r in t i₀..t i, ‖g r - G r‖) + (∫ r in t i₀..t i, ‖f r - g r‖) +
      (L : ℝ) * |t i₀ - s j₀| * (t i - t i₀) +
      3 * (L : ℝ) * ε₁ * (t i - t i₀) + (L : ℝ) * ε₂ * (s j - s j₀) +
      (M + M + ‖w_x‖ + (L : ℝ) * ((t i - t i₀) + (s j - s j₀))) *
        Real.sqrt (((t i - t i₀) - (s j - s j₀)) ^ 2 + ε₁ * (t i - t i₀) + ε₂ * (s j - s j₀)) := by
  have hmain := kobayashi_double_index_estimate hA ht hs ht_step hs_step hu hv hi hj
    hwx hG_lip hF_bd hG_bd
  have hsum1 := sum_stepSize_norm_disc_sub_lip ht ht_step ht_err hF_lip hi hf
  have hsum2 := sum_stepSize_norm_disc_sub_lip hs hs_step hs_err hG_lip hj hg_s
  let I := Finset.filter (fun k : Fin n ↦ i₀.val ≤ k.val ∧ k.val < i.val) Finset.univ
  have hsum3 : (∑ k ∈ I, stepSize t k * ‖F (t k.succ) - G (t k.succ)‖) ≤
      (∫ r in t i₀..t i, ‖f r - F r‖) + (∫ r in t i₀..t i, ‖f r - g r‖) +
        (∫ r in t i₀..t i, ‖g r - G r‖) + 2 * (L : ℝ) * ε₁ * (t i - t i₀) := by
    have hstep : ∀ k ∈ I, stepSize t k * ‖F (t k.succ) - G (t k.succ)‖ ≤
        (∫ r in t k.castSucc..t k.succ, ‖f r - F r‖) +
          (∫ r in t k.castSucc..t k.succ, ‖f r - g r‖) +
          (∫ r in t k.castSucc..t k.succ, ‖g r - G r‖) + 2 * (L : ℝ) * ε₁ * stepSize t k :=
      fun k hk ↦ by
        have hk_mem := Finset.mem_filter.mp hk
        have hsub := uIcc_step_subset_uIcc ht hi hk_mem.2.1 hk_mem.2.2
        have hint_fF := ((hf.mono_set hsub).sub (hF_lip.continuous.intervalIntegrable _ _)).norm
        have hint_fg := ((hf.mono_set hsub).sub (hg_t.mono_set hsub)).norm
        have hint_gG := ((hg_t.mono_set hsub).sub (hG_lip.continuous.intervalIntegrable _ _)).norm
        have hmono := intervalIntegral.integral_mono_on (ht (Fin.castSucc_lt_succ (i := k))).le
          (intervalIntegrable_const (c := ‖F (t k.succ) - G (t k.succ)‖))
          ((hint_fF.add hint_fg).add
            (hint_gG.add (intervalIntegrable_const (c := 2 * (L : ℝ) * ε₁)))) fun r hr ↦ by
            have hdF := lipschitz_sub_succ_le hF_lip ht_step hr
            have hdG := lipschitz_sub_succ_le hG_lip ht_step hr
            rw [norm_sub_rev (F r) (F (t k.succ))] at hdF
            have h1 := norm_sub_le_norm_sub_add_norm_sub (F (t k.succ)) (F r) (G (t k.succ))
            have h2 := norm_sub_le_norm_sub_add_norm_sub (F r) (f r) (G (t k.succ))
            have h3 := norm_sub_le_norm_sub_add_norm_sub (f r) (g r) (G (t k.succ))
            have h4 := norm_sub_le_norm_sub_add_norm_sub (g r) (G r) (G (t k.succ))
            rw [norm_sub_rev (F r) (f r)] at h2; linarith
        rw [intervalIntegral.integral_const, smul_eq_mul, ← stepSize_apply,
          intervalIntegral.integral_add (hint_fF.add hint_fg)
            (hint_gG.add (intervalIntegrable_const (c := 2 * (L : ℝ) * ε₁))),
          intervalIntegral.integral_add hint_fF hint_fg,
          intervalIntegral.integral_add hint_gG (intervalIntegrable_const (c := 2 * (L : ℝ) * ε₁)),
          intervalIntegral.integral_const, smul_eq_mul, ← stepSize_apply] at hmono
        linarith
    have h_fF := sum_adjacent_intervalIntegrals ht hi
      (hf.sub (hF_lip.continuous.intervalIntegrable _ _)).norm
    have h_fg := sum_adjacent_intervalIntegrals ht hi (hf.sub hg_t).norm
    have h_gG := sum_adjacent_intervalIntegrals ht hi
      (hg_t.sub (hG_lip.continuous.intervalIntegrable _ _)).norm
    have h_step_sum :
        ∑ k ∈ I, 2 * (L : ℝ) * ε₁ * stepSize t k = 2 * (L : ℝ) * ε₁ * (t i - t i₀) := by
      rw [← Finset.mul_sum, sum_stepSize_filter t hi]
    calc ∑ k ∈ I, stepSize t k * ‖F (t k.succ) - G (t k.succ)‖
        ≤ (∑ k ∈ I, ∫ r in t k.castSucc..t k.succ, ‖f r - F r‖) +
            (∑ k ∈ I, ∫ r in t k.castSucc..t k.succ, ‖f r - g r‖) +
            (∑ k ∈ I, ∫ r in t k.castSucc..t k.succ, ‖g r - G r‖) +
            (∑ k ∈ I, 2 * (L : ℝ) * ε₁ * stepSize t k) :=
          (Finset.sum_le_sum hstep).trans_eq (by simp only [Finset.sum_add_distrib])
      _ = _ := by rw [h_fF, h_fg, h_gG, h_step_sum]
  linarith

end KobayashiEstimate

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section RealWitnesses

/-- Non-vacuity witness: for every `ε > 0`, the identity map `r ↦ r` admits a sampled
$\varepsilon$-discretization on `[0, 1]` with `n > 0` steps. -/
theorem exists_sampledEpsDiscretization_real {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → ℝ),
      0 < n ∧ IsSampledEpsDiscretization (fun r : ℝ ↦ r) 1 ε t f_disc :=
  exists_sampledEpsDiscretization zero_lt_one hε continuousOn_id.integrableOn_Icc

/-- Explicit sampled `(1 / 2)`-discretization witness for `r ↦ r` on `[0, 1]` with two uniform
steps `![0, 1 / 2, 1]`. -/
theorem isSampledEpsDiscretization_id_half :
    IsSampledEpsDiscretization (fun r : ℝ ↦ r) 1 (1 / 2)
      ![(0 : ℝ), 1 / 2, 1] ![1 / 2, 1] := by
  have ht_strict : StrictMono ![(0 : ℝ), 1 / 2, 1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have hpart : IsPartition 1 ![(0 : ℝ), 1 / 2, 1] := ⟨rfl, ht_strict, by norm_num [Fin.last]⟩
  refine ⟨⟨hpart, fun i ↦ ?_, by norm_num [Fin.last], ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [stepSize_apply]
  · have hbound :
        ∀ i : Fin 2,
          ∫ r in (![(0 : ℝ), 1 / 2, 1] i.castSucc)..(![(0 : ℝ), 1 / 2, 1] i.succ),
              ‖r - ![1 / 2, 1] i‖ ≤ (1 / 4 : ℝ) := fun i ↦ by
      fin_cases i
      · have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
          ((continuous_id.sub (continuous_const (y := (1 / 2 : ℝ)))).norm.intervalIntegrable
            (μ := volume) _ _)
          (intervalIntegrable_const (c := (1 / 2 : ℝ))) fun r hr ↦ by
            simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_le]
            constructor <;> linarith [hr.1, hr.2]
        simpa [intervalIntegral.integral_const] using hmono.trans (by norm_num)
      · have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
          ((continuous_id.sub (continuous_const (y := (1 : ℝ)))).norm.intervalIntegrable
            (μ := volume) _ _)
          (intervalIntegrable_const (c := (1 / 2 : ℝ))) fun r hr ↦ by
            simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_le]
            constructor <;> linarith [hr.1, hr.2]
        simpa [intervalIntegral.integral_const] using hmono.trans (by norm_num)
    rw [Fin.sum_univ_two]; linarith [hbound 0, hbound 1]
  · fin_cases i <;> rfl

/-- Non-vacuity witness: for any strictly monotone partition `t` and forcing `f_disc`, the
multivalued $m$-accretive signum relation `realSignum` admits a unique implicit Euler chain from
any initial value `u₀ : ℝ`. -/
theorem exists_eulerChain_realSignum {n : ℕ} (f_disc : Fin n → ℝ)
    {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (u₀ : ℝ) :
    ∃! u : Fin (n + 1) → ℝ, u 0 = u₀ ∧ IsImplicitEulerChain realSignum f_disc t u :=
  existsUnique_eulerChain_of_isMAccretive isMAccretive_realSignum f_disc ht u₀

/-- Explicit two-step implicit Euler chain witness for `realSignum` hitting the multivalued branch
`0 ∈ dom realSignum`. -/
theorem isImplicitEulerChain_realSignum_witness :
    IsImplicitEulerChain realSignum ![(0 : ℝ), 1 / 2] ![(0 : ℝ), 1, 2] ![(1 : ℝ), 0, 0] := by
  intro i; fin_cases i
  · exact ⟨1, (mem_realSignum_iff).mpr (by norm_num), by norm_num [stepSize_apply]⟩
  · exact ⟨1 / 2, (mem_realSignum_iff).mpr (by norm_num), by norm_num [stepSize_apply]⟩

/-- Negative witness: `![0, 1 / 2, 1]` fails `IsEpsDiscretization` at tolerance `1 / 4` because
its step size `1 / 2` exceeds `1 / 4`. -/
theorem not_isEpsDiscretization_step_too_large :
    ¬ IsEpsDiscretization (fun _ : ℝ ↦ (0 : ℝ)) 1 (1 / 4)
      ![(0 : ℝ), 1 / 2, 1] ![(0 : ℝ), 0] := fun h ↦ by
  have h0 := h.2.1 0; norm_num [stepSize_apply] at h0

/-- Negative witness: `![1, 1]` is not an implicit Euler chain for `realSignum` with zero
forcing on `![0, 1]`. -/
theorem not_isImplicitEulerChain_realSignum :
    ¬ IsImplicitEulerChain realSignum ![(0 : ℝ)] ![(0 : ℝ), 1] ![(1 : ℝ), 1] := by
  intro h; obtain ⟨v, hv, hstep⟩ := h 0
  have hv_one : v = 1 := ((mem_realSignum_iff).mp hv).2.1 (by norm_num)
  subst hv_one; norm_num [stepSize_apply] at hstep

/-- Non-tautology witness: there exists a partition and forcing failing `IsEpsDiscretization`. -/
theorem exists_not_isEpsDiscretization_real :
    ∃ (f : ℝ → ℝ) (T ε : ℝ) (t : Fin 3 → ℝ) (f_disc : Fin 2 → ℝ),
      0 < T ∧ 0 < ε ∧ ¬ IsEpsDiscretization f T ε t f_disc :=
  ⟨fun _ ↦ 0, 1, 1 / 4, ![0, 1 / 2, 1], ![0, 0], zero_lt_one, by norm_num,
    not_isEpsDiscretization_step_too_large⟩

/-- Non-tautology witness: there exists a partition, forcing, and node sequence failing
`IsImplicitEulerChain` for `realSignum`. -/
theorem exists_not_isImplicitEulerChain_real :
    ∃ (f_disc : Fin 1 → ℝ) (t : Fin 2 → ℝ) (u : Fin 2 → ℝ),
      StrictMono t ∧ ¬ IsImplicitEulerChain realSignum f_disc t u :=
  ⟨![0], ![0, 1], ![1, 1], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    not_isImplicitEulerChain_realSignum⟩

end RealWitnesses

end AccretiveOperator
