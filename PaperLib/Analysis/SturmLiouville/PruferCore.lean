/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integral Prüfer Polar Coordinates: Core ODE Uniqueness and Phase Representation

This module develops finite interior root-counting predicates, $L^1$ Carathéodory Sturm–Liouville
ODE Cauchy uniqueness and eigenvalue simplicity under separated boundary conditions, and integral
Prüfer polar coordinates with upward unit-speed transversality at zeros.

## Main declarations

* `SturmLiouville.HasExactRoots`, `SturmLiouville.HasAtMostRoots`,
  `SturmLiouville.HasAtLeastRoots`: finite root-counting predicates on an open interval `(a, b)`.
* `SturmLiouville.IsSlOdeSolOn`, `SturmLiouville.isSlOdeSolOn_of_wkp_two`: Carathéodory
  Sturm–Liouville equation `-u'' + q u = λ u` for $L^1$ potentials and its bridge from
  `TauCeti.Wkp` weak solutions.
* `SturmLiouville.eqOn_zero_of_isSlOdeSolOn_left`,
  `SturmLiouville.eqOn_zero_of_isSlOdeSolOn_right`,
  `SturmLiouville.eq_smul_of_isSlOdeSolOn_leftBC`: forward and backward $L^1$ Cauchy uniqueness and
  eigenvalue simplicity under separated boundary conditions.
* `SturmLiouville.pruferRadius`, `SturmLiouville.pruferAngle`,
  `SturmLiouville.continuousOn_pruferAngle`, `SturmLiouville.pruferAngle_polar_eq`,
  `SturmLiouville.hasDerivWithinAt_pruferAngle_of_sin_eq_zero`: integral Prüfer polar
  representation and upward unit-speed crossing at zeros.

## References

* Y. Sh. Ilyasov, N. F. Valeev, *On an inverse spectral problem and a generalized Sturm's nodal
  theorem for nonlinear boundary value problems*, arXiv:1809.00229 (2018) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace SturmLiouville

/-! ### 1. Finite Root-Counting API on `(a, b)` -/

section RootCounting

/-- `f` has finitely many zeros in `(a, b)` with exact cardinality `m`. -/
def HasExactRoots (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : Prop :=
  ∃ s : Finset ℝ, (s : Set ℝ) = {x ∈ Set.Ioo a b | f x = 0} ∧ s.card = m

/-- Definitional unfolding of `HasExactRoots`. -/
theorem hasExactRoots_def (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : HasExactRoots f a b m =
    (∃ s : Finset ℝ, (s : Set ℝ) = {x ∈ Set.Ioo a b | f x = 0} ∧ s.card = m) := rfl

/-- Characterization of `HasExactRoots` via a finite zero set on `(a, b)`. -/
@[grind =]
theorem hasExactRoots_iff (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : HasExactRoots f a b m ↔
    ∃ s : Finset ℝ, (s : Set ℝ) = {x ∈ Set.Ioo a b | f x = 0} ∧ s.card = m := Iff.rfl

/-- `f` has finitely many zeros in `(a, b)` with cardinality at most `m`. -/
def HasAtMostRoots (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : Prop := ∃ k ≤ m, HasExactRoots f a b k

/-- Definitional unfolding of `HasAtMostRoots`. -/
theorem hasAtMostRoots_def (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    HasAtMostRoots f a b m = (∃ k ≤ m, HasExactRoots f a b k) := rfl

/-- Characterization of `HasAtMostRoots`. -/
@[grind =]
theorem hasAtMostRoots_iff (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    HasAtMostRoots f a b m ↔ ∃ k ≤ m, HasExactRoots f a b k := Iff.rfl

/-- `f` has at least `m` distinct zeros in `(a, b)` (without requiring the total zero set to be
finite). -/
def HasAtLeastRoots (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : Prop :=
  ∃ s : Finset ℝ, (s : Set ℝ) ⊆ {x ∈ Set.Ioo a b | f x = 0} ∧ m ≤ s.card

/-- Definitional unfolding of `HasAtLeastRoots`. -/
theorem hasAtLeastRoots_def (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : HasAtLeastRoots f a b m =
    (∃ s : Finset ℝ, (s : Set ℝ) ⊆ {x ∈ Set.Ioo a b | f x = 0} ∧ m ≤ s.card) := rfl

/-- Characterization of `HasAtLeastRoots`. -/
@[grind =]
theorem hasAtLeastRoots_iff (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : HasAtLeastRoots f a b m ↔
    ∃ s : Finset ℝ, (s : Set ℝ) ⊆ {x ∈ Set.Ioo a b | f x = 0} ∧ m ≤ s.card := Iff.rfl

/-- Every function has at least `0` zeros in `(a, b)`. -/
@[simp]
theorem hasAtLeastRoots_zero (f : ℝ → ℝ) (a b : ℝ) : HasAtLeastRoots f a b 0 :=
  ⟨∅, by simp, le_rfl⟩

/-- Exact root count `m` implies at most `m` roots. -/
theorem HasExactRoots.hasAtMostRoots {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (h : HasExactRoots f a b m) : HasAtMostRoots f a b m := ⟨m, le_rfl, h⟩

/-- Exact root count `m` implies at least `m` roots. -/
theorem HasExactRoots.hasAtLeastRoots {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (h : HasExactRoots f a b m) : HasAtLeastRoots f a b m :=
  let ⟨s, hs, hcard⟩ := h; ⟨s, hs.le, hcard.ge⟩

/-- Exact root count is invariant under agreement on `(a, b)`. -/
theorem HasExactRoots.congr_of_eqOn {f g : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hf : HasExactRoots f a b m) (hfg : Set.EqOn f g (Set.Ioo a b)) : HasExactRoots g a b m := by
  obtain ⟨s, hs, hcard⟩ := hf; refine ⟨s, hs.trans ?_, hcard⟩
  ext x; exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, (hfg hx).symm.trans h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, (hfg hx).trans h⟩⟩

/-- Scaling by a nonzero constant preserves `HasExactRoots`. -/
theorem HasExactRoots.const_mul {f : ℝ → ℝ} {a b : ℝ} {m : ℕ} (h : HasExactRoots f a b m)
    {c : ℝ} (hc : c ≠ 0) : HasExactRoots (fun x ↦ c * f x) a b m := by
  obtain ⟨s, hs, hcard⟩ := h; refine ⟨s, hs.trans ?_, hcard⟩; ext x; simp [hc]

/-- Scaling by a nonzero constant preserves `HasAtMostRoots`. -/
theorem HasAtMostRoots.const_mul {f : ℝ → ℝ} {a b : ℝ} {m : ℕ} (h : HasAtMostRoots f a b m)
    {c : ℝ} (hc : c ≠ 0) : HasAtMostRoots (fun x ↦ c * f x) a b m :=
  let ⟨k, hkm, hk⟩ := h; ⟨k, hkm, hk.const_mul hc⟩

/-- Scaling by any constant preserves `HasAtLeastRoots`. -/
theorem HasAtLeastRoots.const_mul {f : ℝ → ℝ} {a b : ℝ} {m : ℕ} (h : HasAtLeastRoots f a b m)
    (c : ℝ) : HasAtLeastRoots (fun x ↦ c * f x) a b m := by
  obtain ⟨s, hs, hcard⟩ := h; refine ⟨s, fun x hx ↦ ?_, hcard⟩
  obtain ⟨hxI, hx0⟩ := hs hx
  exact ⟨hxI, mul_eq_zero_of_right c hx0⟩

/-- Uniqueness of the exact root count on `(a, b)`. -/
theorem hasExactRoots_unique {f : ℝ → ℝ} {a b : ℝ} {m₁ m₂ : ℕ}
    (h₁ : HasExactRoots f a b m₁) (h₂ : HasExactRoots f a b m₂) : m₁ = m₂ := by
  obtain ⟨s₁, hs₁, hc₁⟩ := h₁; obtain ⟨s₂, hs₂, hc₂⟩ := h₂
  have hcard := congrArg Finset.card (Finset.coe_injective (hs₁.trans hs₂.symm)); omega

/-- If `f` has exactly `m₁` roots and `m₂ < m₁`, then `f` does not have at most `m₂` roots. -/
theorem not_hasAtMostRoots_of_hasExactRoots_gt {f : ℝ → ℝ} {a b : ℝ} {m₁ m₂ : ℕ}
    (h₁ : HasExactRoots f a b m₁) (hgt : m₂ < m₁) : ¬ HasAtMostRoots f a b m₂ := by
  rintro ⟨k, hkm, hk⟩; have := hasExactRoots_unique hk h₁; omega

/-- If `f` has exactly `m₁` roots and `m₁ < m₂`, then `f` does not have at least `m₂` roots. -/
theorem not_hasAtLeastRoots_of_hasExactRoots_lt {f : ℝ → ℝ} {a b : ℝ} {m₁ m₂ : ℕ}
    (h₁ : HasExactRoots f a b m₁) (hlt : m₁ < m₂) : ¬ HasAtLeastRoots f a b m₂ := by
  obtain ⟨s₀, hs₀, hc₀⟩ := h₁
  rintro ⟨s, hs, hcard⟩
  have hsub : s ⊆ s₀ := Finset.coe_subset.mp (hs.trans_eq hs₀.symm)
  have hle := Finset.card_le_card hsub
  omega

end RootCounting

/-! ### 2. $L^1$ Sturm–Liouville ODE Predicate & Cauchy Uniqueness -/

section SlOde

/-- Carathéodory solution pair `(u, u')` to the Sturm–Liouville equation
`u'' = (q - lam) * u` on `[a, b]` with $L^1$ potential `q`. -/
def IsSlOdeSolOn (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn u (Set.Icc a b) ∧ ContinuousOn u' (Set.Icc a b) ∧
    MeasureTheory.IntegrableOn q (Set.Ioo a b) MeasureTheory.volume ∧
    (∀ t ∈ Set.Icc a b, HasDerivWithinAt u (u' t) (Set.Icc a b) t) ∧
    (∀ t ∈ Set.Icc a b, u' t - u' a = ∫ s in a..t, (q s - lam) * u s)

/-- Definitional unfolding of `IsSlOdeSolOn`. -/
theorem isSlOdeSolOn_def (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) (a b : ℝ) :
    IsSlOdeSolOn q lam u u' a b =
      (ContinuousOn u (Set.Icc a b) ∧ ContinuousOn u' (Set.Icc a b) ∧
        MeasureTheory.IntegrableOn q (Set.Ioo a b) MeasureTheory.volume ∧
        (∀ t ∈ Set.Icc a b, HasDerivWithinAt u (u' t) (Set.Icc a b) t) ∧
        (∀ t ∈ Set.Icc a b, u' t - u' a = ∫ s in a..t, (q s - lam) * u s)) := rfl

/-- Characterization of Carathéodory Sturm–Liouville ODE solutions on `[a, b]`. -/
@[simp, grind =]
theorem isSlOdeSolOn_iff (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) (a b : ℝ) :
    IsSlOdeSolOn q lam u u' a b ↔
      ContinuousOn u (Set.Icc a b) ∧ ContinuousOn u' (Set.Icc a b) ∧
        MeasureTheory.IntegrableOn q (Set.Ioo a b) MeasureTheory.volume ∧
        (∀ t ∈ Set.Icc a b, HasDerivWithinAt u (u' t) (Set.Icc a b) t) ∧
        (∀ t ∈ Set.Icc a b, u' t - u' a = ∫ s in a..t, (q s - lam) * u s) := Iff.rfl

/-- Product of an `IntegrableOn` function and a `ContinuousOn` function on `[a, b]` is
integrable on `[a, b]`. -/
theorem integrableOn_mul_continuousOn_Icc {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (abs_nonneg (k s))

private lemma integrableOn_sub_mul_Icc {q u : ℝ → ℝ} {lam a b : ℝ}
    (hq : IntegrableOn q (Ioo a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ (q s - lam) * u s) (Icc a b) :=
  integrableOn_mul_continuousOn_Icc (((integrableOn_Icc_iff_integrableOn_Ioo).mpr hq).sub
    (integrableOn_const (hs := measure_Icc_lt_top.ne))) hu

/-- Restriction of an `IntegrableOn` function on `[a, b]` to any subinterval `c..d`. -/
theorem intervalIntegrable_of_integrableOn_Icc {g : ℝ → ℝ} {a b c d : ℝ}
    (hg : IntegrableOn g (Icc a b)) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable g volume c d := by
  rcases le_total c d with h | h
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr
      (hg.mono_set (Icc_subset_Icc hc.1 hd.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr
      (hg.mono_set (Icc_subset_Icc hd.1 hc.2))).symm

private lemma abs_intervalIntegral_le_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    |∫ s in a..b, f s| ≤ ∫ s in a..b, |f s| := by
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm hab : ‖∫ s in a..b, f s‖ ≤ ∫ s in a..b, ‖f s‖)

private lemma sub_eq_intervalIntegral_of_isSlOdeSolOn {q : ℝ → ℝ} {lam : ℝ}
    {u u' : ℝ → ℝ} {a b c d : ℝ} (h : IsSlOdeSolOn q lam u u' a b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) : u d - u c = ∫ s in c..d, u' s := by
  have hu' : IntegrableOn u' (Icc a b) := h.2.1.integrableOn_Icc
  have hderiv : ∀ x ∈ Ioo (min c d) (max c d), HasDerivAt u (u' x) x := fun x hx ↦ by
    have hmin : min c d ∈ Icc a b :=
      le_total c d |>.elim (fun hcd ↦ by simpa [hcd] using hc) (fun hdc ↦ by simpa [hdc] using hd)
    have hmax : max c d ∈ Icc a b :=
      le_total c d |>.elim (fun hcd ↦ by simpa [hcd] using hd) (fun hdc ↦ by simpa [hdc] using hc)
    have hxab : x ∈ Ioo a b := ⟨hmin.1.trans_lt hx.1, hx.2.trans_le hmax.2⟩
    exact (h.2.2.2.1 x (Ioo_subset_Icc_self hxab)).hasDerivAt (Icc_mem_nhds hxab.1 hxab.2)
  rcases le_total c d with hcd | hdc
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
      (h.1.mono (Icc_subset_Icc hc.1 hd.2)) (fun x hx ↦ hderiv x (by simpa [hcd] using hx))
      (intervalIntegrable_of_integrableOn_Icc hu' hc hd)).symm
  · have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hdc
      (h.1.mono (Icc_subset_Icc hd.1 hc.2)) (fun x hx ↦ hderiv x (by simpa [hdc] using hx))
      (intervalIntegrable_of_integrableOn_Icc hu' hd hc)
    rw [intervalIntegral.integral_symm, hi, neg_sub]

private lemma deriv_sub_eq_intervalIntegral_of_isSlOdeSolOn {q : ℝ → ℝ} {lam : ℝ}
    {u u' : ℝ → ℝ} {a b c d : ℝ} (h : IsSlOdeSolOn q lam u u' a b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) : u' d - u' c = ∫ s in c..d, (q s - lam) * u s := by
  have hint := integrableOn_sub_mul_Icc (lam := lam) h.2.2.1 h.1
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_Icc hint ⟨le_rfl, hc.1.trans hc.2⟩ hc)
    (intervalIntegrable_of_integrableOn_Icc hint hc hd)
  rw [← h.2.2.2.2 c hc, ← h.2.2.2.2 d hd] at hadj; linarith

/-- Absolute continuity and a.e. differentiability of `u` for an `IsSlOdeSolOn` pair. -/
theorem isSlOdeSolOn_ac_u {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : IsSlOdeSolOn q lam u u' a b) :
    AbsolutelyContinuousOnInterval u a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (u' t) t :=
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := u) hab h.2.1.integrableOn_Icc).mpr fun t ht ↦ by
      linarith [sub_eq_intervalIntegral_of_isSlOdeSolOn h (left_mem_Icc.mpr hab) ht]

/-- Absolute continuity and a.e. differentiability of `u'` for an `IsSlOdeSolOn` pair. -/
theorem isSlOdeSolOn_ac_u' {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : IsSlOdeSolOn q lam u u' a b) :
    AbsolutelyContinuousOnInterval u' a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u' ((q t - lam) * u t) t :=
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := u') hab (integrableOn_sub_mul_Icc (lam := lam) h.2.2.1 h.1)).mpr fun t ht ↦ by
      linarith [h.2.2.2.2 t ht]

private lemma IsSlOdeSolOn.mono {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {a b c d : ℝ}
    (h : IsSlOdeSolOn q lam u u' a b) (hac : a ≤ c) (hdb : d ≤ b) :
    IsSlOdeSolOn q lam u u' c d := by
  have hsub := Icc_subset_Icc hac hdb
  refine ⟨h.1.mono hsub, h.2.1.mono hsub, h.2.2.1.mono_set (Ioo_subset_Ioo hac hdb),
    fun t ht ↦ (h.2.2.2.1 t (hsub ht)).mono hsub, fun t ht ↦
      deriv_sub_eq_intervalIntegral_of_isSlOdeSolOn h (hsub ⟨le_rfl, ht.1.trans ht.2⟩) (hsub ht)⟩

/-- Scalar multiples of an `IsSlOdeSolOn` solution are `IsSlOdeSolOn` solutions. -/
theorem IsSlOdeSolOn.const_mul {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {a b : ℝ}
    (h : IsSlOdeSolOn q lam u u' a b) (c : ℝ) :
    IsSlOdeSolOn q lam (fun t ↦ c * u t) (fun t ↦ c * u' t) a b := by
  refine ⟨continuousOn_const.mul h.1, continuousOn_const.mul h.2.1, h.2.2.1,
    fun t ht ↦ (h.2.2.2.1 t ht).const_mul c, fun t ht ↦ ?_⟩
  rw [show (fun s ↦ (q s - lam) * (c * u s)) = fun s ↦ c * ((q s - lam) * u s) by ext; ring,
    intervalIntegral.integral_const_mul, ← h.2.2.2.2 t ht]; ring

/-- Sums of `IsSlOdeSolOn` solutions with the same potential and spectral parameter are
`IsSlOdeSolOn` solutions. -/
theorem IsSlOdeSolOn.add {q : ℝ → ℝ} {lam : ℝ} {u₁ u₁' u₂ u₂' : ℝ → ℝ} {a b : ℝ}
    (h₁ : IsSlOdeSolOn q lam u₁ u₁' a b) (h₂ : IsSlOdeSolOn q lam u₂ u₂' a b) :
    IsSlOdeSolOn q lam (fun t ↦ u₁ t + u₂ t) (fun t ↦ u₁' t + u₂' t) a b := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1,
    fun t ht ↦ (h₁.2.2.2.1 t ht).add (h₂.2.2.2.1 t ht), fun t ht ↦ ?_⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hi₁ := intervalIntegrable_of_integrableOn_Icc
    (integrableOn_sub_mul_Icc (lam := lam) h₁.2.2.1 h₁.1) ha ht
  have hi₂ := intervalIntegrable_of_integrableOn_Icc
    (integrableOn_sub_mul_Icc (lam := lam) h₂.2.2.1 h₂.1) ha ht
  rw [show (fun s ↦ (q s - lam) * (u₁ s + u₂ s)) =
      fun s ↦ (q s - lam) * u₁ s + (q s - lam) * u₂ s by ext; ring,
    intervalIntegral.integral_add hi₁ hi₂, ← h₁.2.2.2.2 t ht, ← h₂.2.2.2.2 t ht]; ring

/-- Differences of `IsSlOdeSolOn` solutions with the same potential and spectral parameter are
`IsSlOdeSolOn` solutions. -/
theorem IsSlOdeSolOn.sub {q : ℝ → ℝ} {lam : ℝ} {u₁ u₁' u₂ u₂' : ℝ → ℝ} {a b : ℝ}
    (h₁ : IsSlOdeSolOn q lam u₁ u₁' a b) (h₂ : IsSlOdeSolOn q lam u₂ u₂' a b) :
    IsSlOdeSolOn q lam (fun t ↦ u₁ t - u₂ t) (fun t ↦ u₁' t - u₂' t) a b := by
  simpa only [sub_eq_add_neg, neg_one_mul] using h₁.add (h₂.const_mul (-1))

/-- A weak Sobolev solution `w ∈ W^{2,2}(a, b)` of `-w'' + q w = lam * w` with `q ∈ L^1(a, b)`
yields a Carathéodory solution pair `(u, u')` via its canonical continuous representatives. -/
theorem isSlOdeSolOn_of_wkp_two {a b : ℝ} (hab : a < b) {q : ℝ → ℝ}
    (hq : MeasureTheory.IntegrableOn q (Set.Ioo a b) MeasureTheory.volume) {lam : ℝ}
    (w : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 2)
    (hw : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a b),
      -(TauCeti.Wkp.iteratedGradient 1 w x 1) + q x * TauCeti.Wkp.value 2 w x =
        lam * TauCeti.Wkp.value 2 w x) :
    IsSlOdeSolOn q lam
      (fun t ↦ TauCeti.W1p.intervalRepresentativeL hab
        (TauCeti.Wkp.lowerOrder 1 w) (projIcc a b hab.le t))
      (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab w (projIcc a b hab.le t)) a b := by
  set u : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hab
    (TauCeti.Wkp.lowerOrder 1 w) (projIcc a b hab.le t)
  set u' : ℝ → ℝ := fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab w (projIcc a b hab.le t)
  have hu_cont : Continuous u := (TauCeti.W1p.intervalRepresentativeL hab
    (TauCeti.Wkp.lowerOrder 1 w)).continuous.comp continuous_projIcc
  have hu'_cont : Continuous u' :=
    (TauCeti.Wkp.derivIntervalRepresentativeL hab w).continuous.comp continuous_projIcc
  have hu_int : ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, u' s := fun t ht ↦ by
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab
      (TauCeti.Wkp.lowerOrder 1 w) ⟨a, left_mem_Icc.mpr hab.le⟩ ⟨t, ht⟩
    have hae := TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab w
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, EventuallyEq,
      ae_restrict_iff' measurableSet_Ioc] at hae
    have hint : (∫ r in a..t, (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) r) =
        ∫ r in a..t, u' r := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with r hr hrt; rw [uIoc_of_le ht.1] at hrt
      exact hr ⟨hrt.1, hrt.2.trans ht.2⟩
    have hua : u a = TauCeti.W1p.intervalRepresentativeL hab
        (TauCeti.Wkp.lowerOrder 1 w) ⟨a, left_mem_Icc.mpr hab.le⟩ := by
      simp only [u, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)]
    have hut : u t = TauCeti.W1p.intervalRepresentativeL hab
        (TauCeti.Wkp.lowerOrder 1 w) ⟨t, ht⟩ := by simp only [u, projIcc_of_mem hab.le ht]
    linarith
  refine ⟨hu_cont.continuousOn, hu'_cont.continuousOn, hq, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hprim := (intervalIntegral.integral_hasDerivAt_right (hu'_cont.intervalIntegrable a t)
      (hu'_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hu'_cont.continuousAt).const_add (u a)
    exact hprim.hasDerivWithinAt.congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_of_eqOn hu_int) (hu_int t ht)
  · have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab
      (TauCeti.Wkp.derivW1pL a b 2 w) ⟨a, left_mem_Icc.mpr hab.le⟩ ⟨t, ht⟩
    have hae1 := TauCeti.Wkp.gradient_derivW1pL_ae w
    have hae2 := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 w)
    rw [TauCeti.Wkp.value_lowerOrder_one] at hae2; have hw_ioc := hw
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae1 hw_ioc hae2
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae1 hae2
    rw [ae_restrict_iff' measurableSet_Ioc] at hw_ioc
    have hint : (∫ s in a..t,
        (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 w) : ℝ → ℝ) s) =
        ∫ s in a..t, (q s - lam) * u s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae1, hw_ioc, hae2] with s hs1 hs2 hs3 hst
      rw [uIoc_of_le ht.1] at hst; have hsI : s ∈ Ioc a b := ⟨hst.1, hst.2.trans ht.2⟩
      rw [hs1 hsI]; dsimp only [u]; rw [← hs3 hsI]; linarith [hs2 hsI]
    have hu'a : u' a = TauCeti.Wkp.derivIntervalRepresentativeL hab w
        ⟨a, left_mem_Icc.mpr hab.le⟩ := by
      simp only [u', projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)]
    have hu't : u' t = TauCeti.Wkp.derivIntervalRepresentativeL hab w ⟨t, ht⟩ := by
      simp only [u', projIcc_of_mem hab.le ht]
    rw [← hint, hu'a, hu't, TauCeti.Wkp.derivIntervalRepresentativeL_def]; exact hftc.symm

private lemma sl_gronwall_integrand_le {q u u' : ℝ → ℝ} {lam a b c d : ℝ}
    (h : IsSlOdeSolOn q lam u u' a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    (∫ s in c..d, |u' s|) + (∫ s in c..d, |(q s - lam) * u s|) ≤
      ∫ s in c..d, (1 + |q s - lam|) * (|u s| + |u' s|) := by
  have hk_int : IntegrableOn (fun s ↦ 1 + |q s - lam|) (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (((integrableOn_Icc_iff_integrableOn_Ioo).mpr h.2.2.1).sub
        (integrableOn_const (hs := measure_Icc_lt_top.ne))).abs
  have hi1 := intervalIntegrable_of_integrableOn_Icc h.2.1.abs.integrableOn_Icc hc hd
  have hi2 := intervalIntegrable_of_integrableOn_Icc
    (integrableOn_sub_mul_Icc (lam := lam) h.2.2.1 h.1).abs hc hd
  have hik := intervalIntegrable_of_integrableOn_Icc
    (integrableOn_mul_continuousOn_Icc hk_int (h.1.abs.add h.2.1.abs)) hc hd
  rw [← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_mono_on hcd (hi1.add hi2) hik fun s _ ↦ ?_
  rw [abs_mul]; nlinarith [abs_nonneg (u s), abs_nonneg (u' s), abs_nonneg (q s - lam)]

/-- Forward $L^1$ Cauchy uniqueness for `IsSlOdeSolOn`: if `u a = 0` and `u' a = 0`, then both
`u` and `u'` vanish identically on `[a, b]`. -/
theorem eqOn_zero_of_isSlOdeSolOn_left {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : IsSlOdeSolOn q lam u u' a b) (ha : u a = 0) (ha' : u' a = 0) :
    Set.EqOn u 0 (Set.Icc a b) ∧ Set.EqOn u' 0 (Set.Icc a b) := by
  have hk_int : IntegrableOn (fun s ↦ 1 + |q s - lam|) (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (((integrableOn_Icc_iff_integrableOn_Ioo).mpr h.2.2.1).sub
        (integrableOn_const (hs := measure_Icc_lt_top.ne))).abs
  have hgr : ∀ t ∈ Icc a b, |u t| + |u' t| ≤
      0 + ∫ s in a..t, (1 + |q s - lam|) * (|u s| + |u' s|) := fun t ht ↦ by
    have h1 : |u t| ≤ ∫ s in a..t, |u' s| := by
      have hsub := sub_eq_intervalIntegral_of_isSlOdeSolOn h (left_mem_Icc.mpr hab) ht
      rw [ha, sub_zero] at hsub; rw [hsub]; exact abs_intervalIntegral_le_of_le ht.1
    have h2 : |u' t| ≤ ∫ s in a..t, |(q s - lam) * u s| := by
      have hsub := h.2.2.2.2 t ht
      rw [ha', sub_zero] at hsub; rw [hsub]; exact abs_intervalIntegral_le_of_le ht.1
    rw [zero_add]
    exact (add_le_add h1 h2).trans (sl_gronwall_integrand_le h (left_mem_Icc.mpr hab) ht ht.1)
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (h.1.abs.add h.2.1.abs) hk_int
    (Eventually.of_forall fun _ ↦ by positivity) hgr
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;>
    · have ht0 := hres t ht; dsimp at ht0; rw [zero_mul] at ht0
      exact abs_nonpos_iff.mp (by linarith [abs_nonneg (u t), abs_nonneg (u' t)])

/-- Backward $L^1$ Cauchy uniqueness for `IsSlOdeSolOn`: if `u b = 0` and `u' b = 0`, then both
`u` and `u'` vanish identically on `[a, b]`. -/
theorem eqOn_zero_of_isSlOdeSolOn_right {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : IsSlOdeSolOn q lam u u' a b) (hb : u b = 0) (hb' : u' b = 0) :
    Set.EqOn u 0 (Set.Icc a b) ∧ Set.EqOn u' 0 (Set.Icc a b) := by
  have hk_int : IntegrableOn (fun s ↦ 1 + |q s - lam|) (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (((integrableOn_Icc_iff_integrableOn_Ioo).mpr h.2.2.1).sub
        (integrableOn_const (hs := measure_Icc_lt_top.ne))).abs
  have hgr : ∀ t ∈ Icc a b, |u t| + |u' t| ≤
      0 + ∫ s in t..b, (1 + |q s - lam|) * (|u s| + |u' s|) := fun t ht ↦ by
    have h1 : |u t| ≤ ∫ s in t..b, |u' s| := by
      have hsub := sub_eq_intervalIntegral_of_isSlOdeSolOn h ht (right_mem_Icc.mpr hab)
      rw [hb, zero_sub] at hsub; rw [show |u t| = |∫ s in t..b, u' s| from by rw [← abs_neg, hsub]]
      exact abs_intervalIntegral_le_of_le ht.2
    have h2 : |u' t| ≤ ∫ s in t..b, |(q s - lam) * u s| := by
      have hsub := deriv_sub_eq_intervalIntegral_of_isSlOdeSolOn h ht (right_mem_Icc.mpr hab)
      rw [hb', zero_sub] at hsub
      rw [show |u' t| = |∫ s in t..b, (q s - lam) * u s| from by rw [← abs_neg, hsub]]
      exact abs_intervalIntegral_le_of_le ht.2
    rw [zero_add]
    exact (add_le_add h1 h2).trans (sl_gronwall_integrand_le h ht (right_mem_Icc.mpr hab) ht.2)
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right (h.1.abs.add h.2.1.abs)
    hk_int (Eventually.of_forall fun _ ↦ by positivity) hgr
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;>
    · have ht0 := hres t ht; dsimp at ht0; rw [zero_mul] at ht0
      exact abs_nonpos_iff.mp (by linarith [abs_nonneg (u t), abs_nonneg (u' t)])

/-- Nonvanishing of `u t ^ 2 + u' t ^ 2` across `[a, b]` whenever it holds at one point `t₀`. -/
theorem sq_add_sq_ne_zero_of_isSlOdeSolOn {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    {a b t₀ : ℝ} (hab : a ≤ b) (h : IsSlOdeSolOn q lam u u' a b) (ht₀ : t₀ ∈ Icc a b)
    (hne : u t₀ ^ 2 + u' t₀ ^ 2 ≠ 0) : ∀ t ∈ Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0 := by
  intro t ht hzero
  have hut : u t = 0 := by nlinarith [sq_nonneg (u t), sq_nonneg (u' t)]
  have hu't : u' t = 0 := by nlinarith [sq_nonneg (u t), sq_nonneg (u' t)]
  have hleft := eqOn_zero_of_isSlOdeSolOn_right ht.1 (h.mono le_rfl ht.2) hut hu't
  have hall := eqOn_zero_of_isSlOdeSolOn_left hab h
    (hleft.1 (left_mem_Icc.mpr ht.1)) (hleft.2 (left_mem_Icc.mpr ht.1))
  rw [hall.1 ht₀, hall.2 ht₀] at hne; exact hne (by norm_num)

/-- Vanishing of the Wronskian `u₁ u₂' - u₁' u₂` for two pairs sharing a separated boundary
condition at angle `α`. -/
theorem wronskian_eq_zero_of_bc {u₁ u₁' u₂ u₂' α : ℝ}
    (h₁ : u₁ * Real.cos α + u₁' * Real.sin α = 0)
    (h₂ : u₂ * Real.cos α + u₂' * Real.sin α = 0) : u₁ * u₂' - u₁' * u₂ = 0 := by
  have hcos : (u₁ * u₂' - u₁' * u₂) * Real.cos α = 0 := by linear_combination u₂' * h₁ - u₁' * h₂
  have hsin : (u₁ * u₂' - u₁' * u₂) * Real.sin α = 0 := by linear_combination -u₂ * h₁ + u₁ * h₂
  exact sq_eq_zero_iff.mp <| by
    linear_combination ((u₁ * u₂' - u₁' * u₂) * Real.cos α) * hcos +
      ((u₁ * u₂' - u₁' * u₂) * Real.sin α) * hsin +
      (u₁ * u₂' - u₁' * u₂) ^ 2 * (Real.cos_sq_add_sin_sq α).symm

/-- Simplicity of eigenvalues under a separated left boundary condition: any two `IsSlOdeSolOn`
solutions sharing the same left boundary condition (with the second nontrivial) are scalar
multiples on `[a, b]`. -/
theorem eq_smul_of_isSlOdeSolOn_leftBC {q : ℝ → ℝ} {lam : ℝ}
    {u₁ u₁' u₂ u₂' : ℝ → ℝ} {a b α : ℝ} (hab : a < b)
    (h₁ : IsSlOdeSolOn q lam u₁ u₁' a b) (h₂ : IsSlOdeSolOn q lam u₂ u₂' a b)
    (hbc₁ : u₁ a * Real.cos α + u₁' a * Real.sin α = 0)
    (hbc₂ : u₂ a * Real.cos α + u₂' a * Real.sin α = 0)
    (hne : u₂ a ^ 2 + u₂' a ^ 2 ≠ 0) :
    ∃ c : ℝ, Set.EqOn u₁ (fun t ↦ c * u₂ t) (Set.Icc a b) ∧
      Set.EqOn u₁' (fun t ↦ c * u₂' t) (Set.Icc a b) := by
  have hd_ne : u₂ a ^ 2 + u₂' a ^ 2 ≠ 0 := hne
  have hd_ne' : u₂' a ^ 2 + u₂ a ^ 2 ≠ 0 := by rw [add_comm]; exact hne
  set c : ℝ := (u₁ a * u₂ a + u₁' a * u₂' a) / (u₂ a ^ 2 + u₂' a ^ 2)
  have hW := wronskian_eq_zero_of_bc hbc₁ hbc₂
  have ha : u₁ a - c * u₂ a = 0 := by
    rw [show u₁ a - c * u₂ a =
      ((u₁ a * u₂' a - u₁' a * u₂ a) * u₂' a) / (u₂ a ^ 2 + u₂' a ^ 2) by
      dsimp [c]; field_simp [hd_ne, hd_ne']; ring, hW, zero_mul, zero_div]
  have ha' : u₁' a - c * u₂' a = 0 := by
    rw [show u₁' a - c * u₂' a =
      ((u₁ a * u₂' a - u₁' a * u₂ a) * (-u₂ a)) / (u₂ a ^ 2 + u₂' a ^ 2) by
      dsimp [c]; field_simp [hd_ne, hd_ne']; ring, hW, zero_mul, zero_div]
  have hzero := eqOn_zero_of_isSlOdeSolOn_left hab.le (h₁.sub (h₂.const_mul c)) ha ha'
  exact ⟨c, fun t ht ↦ sub_eq_zero.mp (hzero.1 ht), fun t ht ↦ sub_eq_zero.mp (hzero.2 ht)⟩

end SlOde

/-! ### 3. Integral Prüfer Polar Coordinates & Zero Transversality -/

section PruferPolar

/-- Prüfer radial amplitude `r(t) = √(u(t)² + u'(t)²)`. -/
noncomputable def pruferRadius (u u' : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (u t ^ 2 + u' t ^ 2)

/-- Definitional unfolding of `pruferRadius`. -/
theorem pruferRadius_def (u u' : ℝ → ℝ) (t : ℝ) :
    pruferRadius u u' t = Real.sqrt (u t ^ 2 + u' t ^ 2) := rfl

/-- Evaluation of `pruferRadius`. -/
@[simp, grind =]
theorem pruferRadius_apply (u u' : ℝ → ℝ) (t : ℝ) :
    pruferRadius u u' t = Real.sqrt (u t ^ 2 + u' t ^ 2) := rfl

/-- Positivity of `pruferRadius` wherever `u t ^ 2 + u' t ^ 2 ≠ 0`. -/
theorem pruferRadius_pos {u u' : ℝ → ℝ} {t : ℝ} (h : u t ^ 2 + u' t ^ 2 ≠ 0) :
    0 < pruferRadius u u' t := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) h.symm)

private lemma pruferRadius_sq {u u' : ℝ → ℝ} (t : ℝ) :
    pruferRadius u u' t ^ 2 = u t ^ 2 + u' t ^ 2 := Real.sq_sqrt (by positivity)

/-- Integral Prüfer phase angle `θ(t)` anchored at `θ(a) = θ₀`. -/
noncomputable def pruferAngle (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) (a θ₀ t : ℝ) : ℝ :=
  θ₀ + ∫ s in a..t,
    (u' s ^ 2 / (u s ^ 2 + u' s ^ 2) + (lam - q s) * u s ^ 2 / (u s ^ 2 + u' s ^ 2))

/-- Definitional unfolding of `pruferAngle`. -/
theorem pruferAngle_def (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) (a θ₀ t : ℝ) :
    pruferAngle q lam u u' a θ₀ t = θ₀ + ∫ s in a..t,
      (u' s ^ 2 / (u s ^ 2 + u' s ^ 2) + (lam - q s) * u s ^ 2 / (u s ^ 2 + u' s ^ 2)) := rfl

/-- Evaluation of `pruferAngle`. -/
@[simp, grind =]
theorem pruferAngle_apply (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) (a θ₀ t : ℝ) :
    pruferAngle q lam u u' a θ₀ t = θ₀ + ∫ s in a..t,
      (u' s ^ 2 / (u s ^ 2 + u' s ^ 2) + (lam - q s) * u s ^ 2 / (u s ^ 2 + u' s ^ 2)) := rfl

/-- Initial value `pruferAngle q lam u u' a θ₀ a = θ₀`. -/
@[grind =]
theorem pruferAngle_self (q : ℝ → ℝ) (lam : ℝ) (u u' : ℝ → ℝ) (a θ₀ : ℝ) :
    pruferAngle q lam u u' a θ₀ a = θ₀ := by simp [pruferAngle]

/-- Integrability of the two parts of the Prüfer angle integrand on `[a, b]`. -/
theorem prufer_integrand_parts_integrableOn {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    {a b : ℝ} (hsol : IsSlOdeSolOn q lam u u' a b)
    (hne : ∀ t ∈ Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0) :
    IntegrableOn (fun s ↦ u' s ^ 2 / (u s ^ 2 + u' s ^ 2)) (Icc a b) ∧
      IntegrableOn (fun s ↦ (lam - q s) * u s ^ 2 / (u s ^ 2 + u' s ^ 2)) (Icc a b) := by
  have hden := (hsol.1.pow 2).add (hsol.2.1.pow 2)
  have hf1 : ContinuousOn (fun s ↦ u' s ^ 2 / (u s ^ 2 + u' s ^ 2)) (Icc a b) :=
    (hsol.2.1.pow 2).div hden hne
  have hq_cont : ContinuousOn (fun s ↦ u s ^ 2 / (u s ^ 2 + u' s ^ 2)) (Icc a b) :=
    (hsol.1.pow 2).div hden hne
  have hlamq : IntegrableOn (fun s ↦ lam - q s) (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hsol.2.2.1)
  exact ⟨hf1.integrableOn_Icc, by
    simpa only [mul_div_assoc] using integrableOn_mul_continuousOn_Icc hlamq hq_cont⟩

/-- Continuity of `pruferAngle` on `[a, b]` for nontrivial `IsSlOdeSolOn` solutions. -/
theorem continuousOn_pruferAngle {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {a b θ₀ : ℝ}
    (hab : a ≤ b) (hsol : IsSlOdeSolOn q lam u u' a b)
    (hne : ∀ t ∈ Set.Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0) :
    ContinuousOn (pruferAngle q lam u u' a θ₀) (Set.Icc a b) := by
  obtain ⟨hf1, hf2⟩ := prufer_integrand_parts_integrableOn hsol hne
  have hprim := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hf1.add hf2)
  rw [uIcc_of_le hab] at hprim; exact continuousOn_const.add hprim

/-- Integral Prüfer polar representation: `u' = r cos θ`, `u = r sin θ`, and `θ` solves the
integral Prüfer angle equation `θ(t) = θ₀ + ∫ₐᵗ (cos² θ(s) + (λ - q(s)) sin² θ(s)) ds`. -/
theorem pruferAngle_polar_eq {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {a b θ₀ : ℝ}
    (hab : a ≤ b) (hsol : IsSlOdeSolOn q lam u u' a b)
    (hne : ∀ t ∈ Set.Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0)
    (ha_cos : u' a = pruferRadius u u' a * Real.cos θ₀)
    (ha_sin : u a = pruferRadius u u' a * Real.sin θ₀) :
    ∀ t ∈ Set.Icc a b,
      u' t = pruferRadius u u' t * Real.cos (pruferAngle q lam u u' a θ₀ t) ∧
      u t = pruferRadius u u' t * Real.sin (pruferAngle q lam u u' a θ₀ t) ∧
      pruferAngle q lam u u' a θ₀ t =
        θ₀ + ∫ s in a..t, (Real.cos (pruferAngle q lam u u' a θ₀ s) ^ 2 +
          (lam - q s) * Real.sin (pruferAngle q lam u u' a θ₀ s) ^ 2) := by
  let θ : ℝ → ℝ := pruferAngle q lam u u' a θ₀; let r : ℝ → ℝ := pruferRadius u u'
  let θ' : ℝ → ℝ := fun s ↦
    u' s ^ 2 / (u s ^ 2 + u' s ^ 2) + (lam - q s) * u s ^ 2 / (u s ^ 2 + u' s ^ 2)
  obtain ⟨hf1, hf2⟩ := prufer_integrand_parts_integrableOn hsol hne
  have hu_ac := isSlOdeSolOn_ac_u hab hsol; have hu'_ac := isSlOdeSolOn_ac_u' hab hsol
  have hθ'_int : IntegrableOn θ' (Icc a b) := hf1.add hf2
  have hθ_ac : AbsolutelyContinuousOnInterval θ a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt θ (θ' t) t :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := θ) (g := θ') hab hθ'_int).mpr fun t _ ↦ by
        dsimp only [θ, θ']; rw [pruferAngle_self, pruferAngle_apply]
  let A : ℝ → ℝ := fun t ↦ u' t * Real.sin (θ t) - u t * Real.cos (θ t)
  let k : ℝ → ℝ := fun s ↦ (1 + q s - lam) * u s * u' s / (u s ^ 2 + u' s ^ 2)
  have hA_ac : AbsolutelyContinuousOnInterval A a b :=
    (hu'_ac.1.mul (Real.lipschitzWith_sin.comp_absolutelyContinuousOnInterval hθ_ac.1)).sub
      (hu_ac.1.mul (Real.lipschitzWith_cos.comp_absolutelyContinuousOnInterval hθ_ac.1))
  have hk_int : IntegrableOn k (Icc a b) := by
    have hq1 : IntegrableOn (fun s ↦ 1 + q s - lam) (Icc a b) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hsol.2.2.1)).sub
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hu_rat : ContinuousOn (fun s ↦ u s * u' s / (u s ^ 2 + u' s ^ 2)) (Icc a b) :=
      (hsol.1.mul hsol.2.1).div ((hsol.1.pow 2).add (hsol.2.1.pow 2)) hne
    simpa only [k, mul_div_assoc, mul_assoc] using integrableOn_mul_continuousOn_Icc hq1 hu_rat
  have hkA_int := integrableOn_mul_continuousOn_Icc hk_int (uIcc_of_le hab ▸ hA_ac.continuousOn)
  have hA_deriv : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt A (k s * A s) s := by
    filter_upwards [hu_ac.2, hu'_ac.2, hθ_ac.2, ae_restrict_mem measurableSet_Icc]
      with s hdu hdu' hdθ hs
    have hsin_d : HasDerivAt (fun t ↦ Real.sin (θ t)) (Real.cos (θ s) * θ' s) s :=
      (Real.hasDerivAt_sin (θ s)).comp s hdθ
    have hcos_d : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ s) * θ' s) s :=
      (Real.hasDerivAt_cos (θ s)).comp s hdθ
    refine ((hdu'.mul hsin_d).sub (hdu.mul hcos_d)).congr_deriv ?_
    have hden := hne s hs; dsimp only [k, A, θ']; field_simp [hden]; ring
  have hA_int_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hkA_int).mp ⟨hA_ac, hA_deriv⟩
  have hAa : A a = 0 := by simp only [A, θ, pruferAngle_self, ha_cos, ha_sin]; ring
  have hA_gr : ∀ r ∈ Icc a b, |A r| ≤ 0 + ∫ s in a..r, |k s| * |A s| := fun r hr ↦ by
    rw [zero_add, hA_int_eq r hr, hAa, zero_add]
    exact (abs_intervalIntegral_le_of_le hr.1).trans <| intervalIntegral.integral_mono_on hr.1
      (intervalIntegrable_of_integrableOn_Icc hkA_int.abs (left_mem_Icc.mpr hab) hr)
      (intervalIntegrable_of_integrableOn_Icc
        (integrableOn_mul_continuousOn_Icc hk_int.abs (uIcc_of_le hab ▸ hA_ac.continuousOn.abs))
        (left_mem_Icc.mpr hab) hr) fun s _ ↦ (abs_mul (k s) (A s)).le
  have hA_zero : ∀ t ∈ Icc a b, A t = 0 := fun t ht ↦ by
    have h := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (uIcc_of_le hab ▸ hA_ac.continuousOn.abs) hk_int.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hA_gr t ht
    rw [zero_mul] at h; exact abs_nonpos_iff.mp h
  let ρ : ℝ → ℝ := fun t ↦ u' t * Real.cos (θ t) + u t * Real.sin (θ t)
  have hθ_cont_icc : ContinuousOn θ (Icc a b) := uIcc_of_le hab ▸ hθ_ac.1.continuousOn
  have hρ_cont : ContinuousOn ρ (Icc a b) :=
    (hsol.2.1.mul (Real.continuous_cos.comp_continuousOn hθ_cont_icc)).add
      (hsol.1.mul (Real.continuous_sin.comp_continuousOn hθ_cont_icc))
  have hρ_sq : ∀ t ∈ Icc a b, ρ t ^ 2 = r t ^ 2 := fun t ht ↦ by
    rw [pruferRadius_sq]
    calc ρ t ^ 2 = ρ t ^ 2 + A t ^ 2 := by rw [hA_zero t ht]; ring
      _ = (u t ^ 2 + u' t ^ 2) * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by
          dsimp only [ρ, A]; ring
      _ = u t ^ 2 + u' t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hρa : 0 < ρ a := by
    calc 0 < r a := pruferRadius_pos (hne a (left_mem_Icc.mpr hab))
      _ = r a * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = ρ a := by simp only [ρ, θ, pruferAngle_self, ha_cos, ha_sin]; ring
  have hρ_eq_r : ∀ t ∈ Icc a b, ρ t = r t := fun t ht ↦ by
    have hρ_pos : 0 < ρ t := by
      by_contra! hle
      obtain ⟨c, hc, hc0⟩ := isPreconnected_Icc.intermediate_value₂ ht (left_mem_Icc.mpr hab)
        hρ_cont continuousOn_const hle hρa.le
      have hsq := hρ_sq c hc; rw [hc0, zero_pow two_ne_zero] at hsq
      have hsq' : u c ^ 2 + u' c ^ 2 = 0 := by rw [← pruferRadius_sq c]; exact hsq.symm
      exact hne c hc hsq'
    nlinarith [hρ_sq t ht, hρ_pos.le, (pruferRadius_pos (hne t ht)).le]
  have hpolar : ∀ t ∈ Icc a b, u' t = r t * Real.cos (θ t) ∧ u t = r t * Real.sin (θ t) :=
    fun t ht ↦ by
      have hρt := hρ_eq_r t ht; have hAt := hA_zero t ht; have hsc := Real.cos_sq_add_sin_sq (θ t)
      exact ⟨by calc u' t = u' t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by rw [hsc, mul_one]
          _ = ρ t * Real.cos (θ t) + A t * Real.sin (θ t) := by dsimp only [ρ, A]; ring
          _ = r t * Real.cos (θ t) := by rw [hρt, hAt, zero_mul, add_zero],
        by calc u t = u t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by rw [hsc, mul_one]
          _ = ρ t * Real.sin (θ t) - A t * Real.cos (θ t) := by dsimp only [ρ, A]; ring
          _ = r t * Real.sin (θ t) := by rw [hρt, hAt, zero_mul, sub_zero]⟩
  intro t ht; refine ⟨(hpolar t ht).1, (hpolar t ht).2, ?_⟩
  change θ₀ + ∫ s in a..t, θ' s =
    θ₀ + ∫ s in a..t, (Real.cos (θ s) ^ 2 + (lam - q s) * Real.sin (θ s) ^ 2)
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsab := uIcc_subset_Icc (left_mem_Icc.mpr hab) ht hs
  obtain ⟨hu's, hus⟩ := hpolar s hsab
  have hrs := (pruferRadius_pos (hne s hsab)).ne'; dsimp only [θ']; rw [hu's, hus]
  have hsq : (r s * Real.sin (θ s)) ^ 2 + (r s * Real.cos (θ s)) ^ 2 = r s ^ 2 := by
    linear_combination r s ^ 2 * Real.sin_sq_add_cos_sq (θ s)
  rw [hsq]; field_simp [hrs]; exact mul_div_cancel_left₀ _ hrs

private lemma abs_integral_le_of_uIcc {f g : ℝ → ℝ} {u v : ℝ}
    (hf : IntervalIntegrable f volume u v) (hg : IntervalIntegrable g volume u v)
    (hfg : ∀ s ∈ uIcc u v, |f s| ≤ g s) : |∫ s in u..v, f s| ≤ ∫ s in min u v..max u v, g s := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact (abs_intervalIntegral_le_of_le h).trans
      (intervalIntegral.integral_mono_on h hf.norm hg fun s hs ↦ hfg s (uIcc_of_le h ▸ hs))
  · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, abs_neg]
    exact (abs_intervalIntegral_le_of_le h).trans
      (intervalIntegral.integral_mono_on h hf.symm.norm hg.symm fun s hs ↦
        hfg s (uIcc_of_ge h ▸ hs))

/-- At any zero of `sin ∘ pruferAngle` in `[a, b]`, `pruferAngle` has derivative `1` within
`[a, b]`. -/
theorem hasDerivWithinAt_pruferAngle_of_sin_eq_zero {q : ℝ → ℝ} {lam : ℝ}
    {u u' : ℝ → ℝ} {a b θ₀ t₀ : ℝ} (hab : a < b)
    (hsol : IsSlOdeSolOn q lam u u' a b)
    (hne : ∀ t ∈ Set.Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0)
    (ha_cos : u' a = pruferRadius u u' a * Real.cos θ₀)
    (ha_sin : u a = pruferRadius u u' a * Real.sin θ₀)
    (ht₀ : t₀ ∈ Set.Icc a b)
    (hsin : Real.sin (pruferAngle q lam u u' a θ₀ t₀) = 0) :
    HasDerivWithinAt (pruferAngle q lam u u' a θ₀) 1 (Set.Icc a b) t₀ := by
  have hut₀ : u t₀ = 0 := by
    rw [(pruferAngle_polar_eq hab.le hsol hne ha_cos ha_sin t₀ ht₀).2.1, hsin, mul_zero]
  have hu't₀ : u' t₀ ≠ 0 := fun h0 ↦ hne t₀ ht₀ (by rw [hut₀, h0]; norm_num)
  let f₁ : ℝ → ℝ := fun s ↦ u' s ^ 2 / (u s ^ 2 + u' s ^ 2)
  let f₂ : ℝ → ℝ := fun s ↦ (lam - q s) * u s ^ 2 / (u s ^ 2 + u' s ^ 2)
  obtain ⟨hf1_int, hf2_int⟩ := prufer_integrand_parts_integrableOn hsol hne
  have hf1_cont := (hsol.2.1.pow 2).div ((hsol.1.pow 2).add (hsol.2.1.pow 2)) hne
  let g₁ : ℝ → ℝ := fun s ↦ f₁ (projIcc a b hab.le s)
  have hg₁_cont : Continuous g₁ := hf1_cont.comp_continuous
    (continuous_subtypeVal.comp (continuous_projIcc (a := a) (b := b) (h := hab.le)))
    fun s ↦ (projIcc a b hab.le s).property
  have hF₁ : HasDerivWithinAt (fun t ↦ ∫ s in a..t, f₁ s) 1 (Icc a b) t₀ := by
    have hprim := intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable a t₀)
      (hg₁_cont.stronglyMeasurableAtFilter volume (𝓝 t₀)) hg₁_cont.continuousAt
    have hg₁_t₀ : g₁ t₀ = 1 := by
      simp only [g₁, projIcc_of_mem hab.le ht₀, f₁, hut₀, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, div_self (pow_ne_zero 2 hu't₀)]
    have heqOn : Set.EqOn (fun t ↦ ∫ s in a..t, f₁ s) (fun t ↦ ∫ s in a..t, g₁ s) (Icc a b) :=
      fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ by
        simp only [g₁, projIcc_of_mem hab.le (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht hs)]
    rw [hg₁_t₀] at hprim
    exact hprim.hasDerivWithinAt.congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_of_eqOn heqOn) (heqOn ht₀)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsol.2.1
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩
    ((hsol.1.pow 2).add (hsol.2.1.pow 2))
  set d : ℝ := u s_min ^ 2 + u' s_min ^ 2
  have hd_pos : 0 < d := lt_of_le_of_ne (by positivity) (hne s_min hs_min_mem).symm
  have hu_lip : ∀ s ∈ Icc a b, |u s| ≤ max M 0 * |s - t₀| := fun s hs ↦ by
    have hsub := sub_eq_intervalIntegral_of_isSlOdeSolOn hsol ht₀ hs
    rw [hut₀, sub_zero] at hsub; rw [hsub]
    have hle := abs_integral_le_of_uIcc (intervalIntegrable_of_integrableOn_Icc
      hsol.2.1.integrableOn_Icc ht₀ hs) intervalIntegrable_const fun r hr ↦
      (hM r (uIcc_subset_Icc ht₀ hs hr)).trans (le_max_left M 0)
    rw [intervalIntegral.integral_const, smul_eq_mul, max_sub_min_eq_abs] at hle; linarith
  have hlamq_int : IntegrableOn (fun s ↦ |lam - q s|) (Icc a b) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hsol.2.2.1)).abs
  set C : ℝ := (max M 0 ^ 2 / d) * ∫ s in a..b, |lam - q s|
  have hF₂ : HasDerivWithinAt (fun t ↦ ∫ s in a..t, f₂ s) 0 (Icc a b) t₀ := by
    rw [hasDerivWithinAt_iff_tendsto]
    refine squeeze_zero_norm' (a := fun t ↦ C * |t - t₀|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      by_cases ht_eq : t = t₀
      · subst ht_eq; simp
      · have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_integrableOn_Icc hf2_int (left_mem_Icc.mpr hab.le) ht₀)
          (intervalIntegrable_of_integrableOn_Icc hf2_int ht₀ ht)
        have hsub_eq : (∫ s in a..t, f₂ s) - ∫ s in a..t₀, f₂ s = ∫ s in t₀..t, f₂ s := by linarith
        have hpt_le : ∀ s ∈ uIcc t₀ t,
            |f₂ s| ≤ (max M 0 ^ 2 / d) * |t - t₀| ^ 2 * |lam - q s| := fun s hs ↦ by
          have hsab := uIcc_subset_Icc ht₀ ht hs
          have hden : d ≤ u s ^ 2 + u' s ^ 2 := hs_min hsab
          have hst : |s - t₀| ≤ |t - t₀| := by
            rw [abs_le]; rcases le_total t₀ t with hle | hle
            · rw [uIcc_of_le hle] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hle)]
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
            · rw [uIcc_of_ge hle] at hs; rw [abs_of_nonpos (sub_nonpos.mpr hle)]
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hus : u s ^ 2 ≤ max M 0 ^ 2 * |t - t₀| ^ 2 := by
            calc u s ^ 2 = |u s| ^ 2 := (sq_abs _).symm
              _ ≤ (max M 0 * |s - t₀|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hu_lip s hsab) 2
              _ ≤ (max M 0 * |t - t₀|) ^ 2 := by gcongr
              _ = max M 0 ^ 2 * |t - t₀| ^ 2 := by ring
          calc |f₂ s| = |lam - q s| * u s ^ 2 / (u s ^ 2 + u' s ^ 2) := by
                rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (u s)),
                  abs_of_nonneg (add_nonneg (sq_nonneg (u s)) (sq_nonneg (u' s)))]
            _ ≤ |lam - q s| * (max M 0 ^ 2 * |t - t₀| ^ 2) / d := by gcongr
            _ = (max M 0 ^ 2 / d) * |t - t₀| ^ 2 * |lam - q s| := by ring
        have hq_sub := intervalIntegrable_of_integrableOn_Icc hlamq_int ht₀ ht
        have hq_all := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hlamq_int
        have hbound : |∫ s in t₀..t, f₂ s| ≤ C * |t - t₀| ^ 2 := by
          have h1 := abs_integral_le_of_uIcc (f := f₂)
            (g := fun s ↦ (max M 0 ^ 2 / d) * |t - t₀| ^ 2 * |lam - q s|)
            (intervalIntegrable_of_integrableOn_Icc hf2_int ht₀ ht) (hq_sub.const_mul _) hpt_le
          rw [intervalIntegral.integral_const_mul] at h1
          have hmono := intervalIntegral.integral_mono_interval (le_min ht₀.1 ht.1) min_le_max
            (max_le ht₀.2 ht.2) (Eventually.of_forall fun _ ↦ abs_nonneg _) hq_all
          dsimp only [C]; nlinarith [show 0 ≤ (max M 0 ^ 2 / d) * |t - t₀| ^ 2 by positivity]
        have ha0 : |t - t₀| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr ht_eq)
        simp only [smul_eq_mul, sub_zero, mul_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
        rw [hsub_eq]
        calc |t - t₀|⁻¹ * |∫ s in t₀..t, f₂ s| ≤ |t - t₀|⁻¹ * (C * |t - t₀| ^ 2) := by gcongr
          _ = C * |t - t₀| := by field_simp [ha0]
    · have htend : Tendsto (fun t ↦ C * |t - t₀|) (𝓝[Icc a b] t₀) (𝓝 (C * |t₀ - t₀|)) :=
        (continuous_const.mul
          (continuous_abs.comp (continuous_id.sub continuous_const))).continuousWithinAt
      simpa only [sub_self, abs_zero, mul_zero] using htend
  have hsum : HasDerivWithinAt (fun t ↦ θ₀ + ((∫ s in a..t, f₁ s) + ∫ s in a..t, f₂ s))
      1 (Icc a b) t₀ :=
    ((hasDerivWithinAt_const t₀ (Icc a b) θ₀).add (hF₁.add hF₂)).congr_deriv (by ring)
  refine hsum.congr_of_eventuallyEq (eventuallyEq_nhdsWithin_of_eqOn fun t ht ↦ ?_) ?_
  · simp only [pruferAngle]; rw [intervalIntegral.integral_add
      (intervalIntegrable_of_integrableOn_Icc hf1_int (left_mem_Icc.mpr hab.le) ht)
      (intervalIntegrable_of_integrableOn_Icc hf2_int (left_mem_Icc.mpr hab.le) ht)]
  · simp only [pruferAngle]; rw [intervalIntegral.integral_add
      (intervalIntegrable_of_integrableOn_Icc hf1_int (left_mem_Icc.mpr hab.le) ht₀)
      (intervalIntegrable_of_integrableOn_Icc hf2_int (left_mem_Icc.mpr hab.le) ht₀)]

end PruferPolar

end SturmLiouville
