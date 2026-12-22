/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import PaperLib.Topology.JordanCurve.Enclosure
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# $C^{k,\alpha}$-Smooth Jordan Domains

This module introduces `Complex.IsCkHolderJordanDomain` for planar Jordan domains whose boundary
admits a $2\pi$-periodic $C^{k,\alpha}$ regular simple closed parametrization, and establishes its
structural properties: monotonicity in the regularity order $k$ and Hölder exponent $\alpha$,
invariance under translation, nonzero scaling, and inversion about an interior point, together with
positive and negative witnesses on `[Nontrivial]` carriers.

## Main declarations

* `Complex.IsCkHolderJordanDomain`, `Complex.isCkHolderJordanDomain_def`,
  `Complex.isCkHolderJordanDomain_iff`: $C^{k,\alpha}$ Jordan domain predicate and definitional API.
* `Complex.IsCkHolderJordanDomain.isJordanDomain`, `Complex.IsCkHolderJordanDomain.mono_order`,
  `Complex.IsCkHolderJordanDomain.mono_exponent`: projection and monotonicity in $k$ and $\alpha$.
* `Complex.IsCkHolderJordanDomain.translate`, `Complex.IsCkHolderJordanDomain.smul`,
  `Complex.IsCkHolderJordanDomain.invert`: invariance under affine maps and interior inversion.
* `Complex.isCkHolderJordanDomain_ball`, `Complex.not_isCkHolderJordanDomain_square`: positive
  witness (open unit disc) and negative witness (open unit square with corners).
-/

@[expose] public section

open Filter Metric Real Set Topology
open scoped Real

namespace Complex

/-! ### Section 1: $C^{k,\alpha}$-smooth Jordan domains and basic API -/

/-- A planar set `D ⊆ ℂ` is a **`C^{k,α}`-smooth Jordan domain** if `D` is a planar Jordan domain
(`TauCeti.IsJordanDomain D`) whose boundary `frontier D` is parametrized by a `2π`-periodic
`C^k` regular simple closed curve `γ : ℝ → ℂ` whose `k`-th derivative is globally `α`-Hölder. -/
def IsCkHolderJordanDomain (k : ℕ) (α : ℝ) (D : Set ℂ) : Prop :=
  TauCeti.IsJordanDomain D ∧
    ∃ γ : ℝ → ℂ,
      Function.Periodic γ (2 * Real.pi) ∧
      ContDiff ℝ k γ ∧
      (∀ t : ℝ, deriv γ t ≠ 0) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
        ‖iteratedDeriv k γ s - iteratedDeriv k γ t‖ ≤ C * |s - t| ^ α) ∧
      Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
      Set.range γ = frontier D

/-- Definitional unfolding of `Complex.IsCkHolderJordanDomain`. -/
theorem isCkHolderJordanDomain_def (k : ℕ) (α : ℝ) (D : Set ℂ) :
    IsCkHolderJordanDomain k α D ↔
      TauCeti.IsJordanDomain D ∧
        ∃ γ : ℝ → ℂ,
          Function.Periodic γ (2 * Real.pi) ∧
          ContDiff ℝ k γ ∧
          (∀ t : ℝ, deriv γ t ≠ 0) ∧
          (∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
            ‖iteratedDeriv k γ s - iteratedDeriv k γ t‖ ≤ C * |s - t| ^ α) ∧
          Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
          Set.range γ = frontier D := Iff.rfl

/-- Characterization of `Complex.IsCkHolderJordanDomain`. -/
@[simp, grind =]
theorem isCkHolderJordanDomain_iff {k : ℕ} {α : ℝ} {D : Set ℂ} :
    IsCkHolderJordanDomain k α D ↔
      TauCeti.IsJordanDomain D ∧
        ∃ γ : ℝ → ℂ,
          Function.Periodic γ (2 * Real.pi) ∧
          ContDiff ℝ k γ ∧
          (∀ t : ℝ, deriv γ t ≠ 0) ∧
          (∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
            ‖iteratedDeriv k γ s - iteratedDeriv k γ t‖ ≤ C * |s - t| ^ α) ∧
          Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
          Set.range γ = frontier D := Iff.rfl

/-- Any `C^{k,α}` Jordan domain is a planar Jordan domain. -/
theorem IsCkHolderJordanDomain.isJordanDomain {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hD : IsCkHolderJordanDomain k α D) : TauCeti.IsJordanDomain D := hD.1

/-! ### Section 2: Periodic Hölder helpers, monotonicity, and affine/inversion invariance -/

private lemma periodic_iteratedDeriv {f : ℝ → ℂ} {T : ℝ} (hf : Function.Periodic f T) (m : ℕ) :
    Function.Periodic (iteratedDeriv m f) T := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : (fun t ↦ iteratedDeriv m f (t + T)) = iteratedDeriv m f := funext ih
    simpa [hfun] using (deriv_comp_add_const (iteratedDeriv m f) T x).symm

private lemma periodic_bounded {f : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hf : Function.Periodic f T)
    (hc : Continuous f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  let q : ℤ := ⌊t / T⌋
  have ht0 : 0 ≤ t - q * T := by
    have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
  have ht1 : t - q * T ≤ T := by
    have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith
  have hper : f t = f (t - q * T) := by
    have := hf.int_mul (-q) t
    simpa [sub_eq_add_neg, mul_comm] using this.symm
  rw [hper]
  exact (hM _ ⟨ht0, ht1⟩).trans (le_max_left _ _)

private lemma global_holder_of_periodic_lipschitz {f : ℝ → ℂ} {T α : ℝ} (hT : 0 < T)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hf : Function.Periodic f T) (hc : Continuous f)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ s t : ℝ, ‖f s - f t‖ ≤ L * |s - t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, ‖f s - f t‖ ≤ C * |s - t| ^ α := by
  obtain ⟨M, hM0, hM⟩ := periodic_bounded hT hf hc
  refine ⟨max L (2 * M), by positivity, fun s t ↦ ?_⟩
  by_cases h1 : |s - t| ≤ 1
  · by_cases h0 : |s - t| = 0
    · rw [abs_eq_zero, sub_eq_zero] at h0; subst h0
      rw [sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hpos : 0 < |s - t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have hrp : |s - t| ≤ |s - t| ^ α := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos h1 hα1
      calc ‖f s - f t‖ ≤ L * |s - t| := hlip s t
        _ ≤ max L (2 * M) * |s - t| ^ α :=
            mul_le_mul (le_max_left _ _) hrp hpos.le (by positivity)
  · push Not at h1
    have hrp : (1 : ℝ) ≤ |s - t| ^ α := Real.one_le_rpow h1.le hα0
    calc ‖f s - f t‖ ≤ ‖f s‖ + ‖f t‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hM s, hM t]
      _ = (2 * M) * 1 := (mul_one _).symm
      _ ≤ max L (2 * M) * |s - t| ^ α :=
          mul_le_mul (le_max_right _ _) hrp zero_le_one (by positivity)

private lemma global_holder_mono_exp {f : ℝ → ℂ} {T α β : ℝ} (hT : 0 < T)
    (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hf : Function.Periodic f T) (hc : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hH : ∀ s t : ℝ, ‖f s - f t‖ ≤ C * |s - t| ^ α) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ s t : ℝ, ‖f s - f t‖ ≤ C' * |s - t| ^ β := by
  obtain ⟨M, hM0, hM⟩ := periodic_bounded hT hf hc
  refine ⟨max C (2 * M), by positivity, fun s t ↦ ?_⟩
  by_cases h1 : |s - t| ≤ 1
  · by_cases h0 : |s - t| = 0
    · rw [abs_eq_zero, sub_eq_zero] at h0; subst h0
      rw [sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hpos : 0 < |s - t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have hrp : |s - t| ^ α ≤ |s - t| ^ β := Real.rpow_le_rpow_of_exponent_ge hpos h1 hβα
      calc ‖f s - f t‖ ≤ C * |s - t| ^ α := hH s t
        _ ≤ max C (2 * M) * |s - t| ^ β :=
            mul_le_mul (le_max_left _ _) hrp (Real.rpow_nonneg hpos.le _) (by positivity)
  · push Not at h1
    have hrp : (1 : ℝ) ≤ |s - t| ^ β := Real.one_le_rpow h1.le hβ0
    calc ‖f s - f t‖ ≤ ‖f s‖ + ‖f t‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hM s, hM t]
      _ = (2 * M) * 1 := (mul_one _).symm
      _ ≤ max C (2 * M) * |s - t| ^ β :=
          mul_le_mul (le_max_right _ _) hrp zero_le_one (by positivity)

private lemma global_holder_mul {f g : ℝ → ℂ} {α Mf Mg Cf Cg : ℝ}
    (hMf : ∀ t, ‖f t‖ ≤ Mf) (hMg : ∀ t, ‖g t‖ ≤ Mg)
    (hMf0 : 0 ≤ Mf)
    (hf : ∀ s t : ℝ, ‖f s - f t‖ ≤ Cf * |s - t| ^ α)
    (hg : ∀ s t : ℝ, ‖g s - g t‖ ≤ Cg * |s - t| ^ α) :
    ∀ s t : ℝ, ‖f s * g s - f t * g t‖ ≤ (Mf * Cg + Mg * Cf) * |s - t| ^ α := fun s t ↦ by
  calc ‖f s * g s - f t * g t‖ = ‖f s * (g s - g t) + (f s - f t) * g t‖ := by ring_nf
    _ ≤ ‖f s‖ * ‖g s - g t‖ + ‖f s - f t‖ * ‖g t‖ := by
        simpa [norm_mul] using norm_add_le (f s * (g s - g t)) ((f s - f t) * g t)
    _ ≤ Mf * (Cg * |s - t| ^ α) + (Cf * |s - t| ^ α) * Mg :=
        add_le_add (mul_le_mul (hMf s) (hg s t) (norm_nonneg _) hMf0)
          (mul_le_mul (hf s t) (hMg t) (norm_nonneg _) (le_trans (norm_nonneg _) (hf s t)))
    _ = (Mf * Cg + Mg * Cf) * |s - t| ^ α := by ring

private lemma global_holder_inv {f : ℝ → ℂ} {α m Cf : ℝ} (hm : 0 < m)
    (hlow : ∀ t, m ≤ ‖f t‖) (hf : ∀ s t : ℝ, ‖f s - f t‖ ≤ Cf * |s - t| ^ α) :
    ∀ s t : ℝ, ‖(f s)⁻¹ - (f t)⁻¹‖ ≤ (Cf / m ^ 2) * |s - t| ^ α := fun s t ↦ by
  have hs0 : f s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm (hlow s))
  have ht0 : f t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm (hlow t))
  rw [show (f s)⁻¹ - (f t)⁻¹ = (f t - f s) / (f s * f t) by field_simp [hs0, ht0], norm_div,
    norm_mul, norm_sub_rev]
  calc ‖f s - f t‖ / (‖f s‖ * ‖f t‖)
      ≤ (Cf * |s - t| ^ α) / (m * m) :=
        div_le_div₀ (le_trans (norm_nonneg _) (hf s t)) (hf s t) (mul_pos hm hm)
          (mul_le_mul (hlow s) (hlow t) hm.le (le_trans hm.le (hlow s)))
    _ = (Cf / m ^ 2) * |s - t| ^ α := by ring

private lemma global_holder_of_contDiff_succ {f : ℝ → ℂ} {m : ℕ} {T α : ℝ} (hT : 0 < T)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hf : Function.Periodic f T)
    (hcd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, ‖iteratedDeriv m f s - iteratedDeriv m f t‖ ≤ C * |s - t| ^ α := by
  have h1 : ContDiff ℝ 1 (iteratedDeriv m f) := by
    rw [contDiff_nat_iff_iteratedDeriv] at hcd
    exact contDiff_one_iff_deriv.mpr ⟨hcd.2 m (by omega), by
      rw [← iteratedDeriv_succ]; exact hcd.1 (m + 1) le_rfl⟩
  have hper_m := periodic_iteratedDeriv hf m
  have hper_m1 := periodic_iteratedDeriv hf (m + 1)
  have hcont_m1 : Continuous (deriv (iteratedDeriv m f)) := (contDiff_one_iff_deriv.mp h1).2
  have hper_d : Function.Periodic (deriv (iteratedDeriv m f)) T := by
    simpa [iteratedDeriv_succ] using hper_m1
  obtain ⟨L, hL0, hL⟩ := periodic_bounded hT hper_d hcont_m1
  refine global_holder_of_periodic_lipschitz hT hα0 hα1 hper_m h1.continuous hL0 fun s t ↦ ?_
  simpa [Real.dist_eq, dist_eq_norm] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (contDiff_one_iff_deriv.mp h1).1 x) (fun x _ ↦ hL x) convex_univ (mem_univ t)
    (mem_univ s)

private lemma continuous_finset_sum_aux {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Monotonicity in regularity order: if `D` is `C^{k,α}` and `j ≤ k` with `0 ≤ α ≤ 1`, then `D`
is `C^{j,α}`. -/
theorem IsCkHolderJordanDomain.mono_order {j k : ℕ} {α : ℝ} {D : Set ℂ}
    (hD : IsCkHolderJordanDomain k α D) (hjk : j ≤ k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsCkHolderJordanDomain j α D := by
  obtain ⟨hJ, γ, hper, hcd, hreg, hH, hinj, hrange⟩ := hD
  refine ⟨hJ, γ, hper, hcd.of_le (Nat.cast_le.mpr hjk), hreg, ?_, hinj, hrange⟩
  rcases hjk.eq_or_lt with rfl | hlt
  · exact hH
  · exact global_holder_of_contDiff_succ Real.two_pi_pos hα0 hα1 hper
      (hcd.of_le (Nat.cast_le.mpr hlt))

/-- Monotonicity in Hölder exponent: if `D` is `C^{k,α}` and `0 ≤ β ≤ α`, then `D` is `C^{k,β}`. -/
theorem IsCkHolderJordanDomain.mono_exponent {k : ℕ} {α β : ℝ} {D : Set ℂ}
    (hD : IsCkHolderJordanDomain k α D) (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    IsCkHolderJordanDomain k β D := by
  obtain ⟨hJ, γ, hper, hcd, hreg, ⟨C, hC, hH⟩, hinj, hrange⟩ := hD
  refine ⟨hJ, γ, hper, hcd, hreg, ?_, hinj, hrange⟩
  exact global_holder_mono_exp Real.two_pi_pos hβ0 hβα (periodic_iteratedDeriv hper k)
    ((contDiff_nat_iff_iteratedDeriv.mp hcd).1 k le_rfl) hC hH

/-- Invariance of `Complex.IsCkHolderJordanDomain` under translation `z ↦ z + c`. -/
theorem IsCkHolderJordanDomain.translate {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hD : IsCkHolderJordanDomain k α D) (c : ℂ) :
    IsCkHolderJordanDomain k α ((fun z : ℂ ↦ z + c) '' D) := by
  obtain ⟨hJ, γ, hper, hcd, hreg, ⟨C, hC, hH⟩, hinj, hrange⟩ := hD
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight c
  have himg_eq : (fun z : ℂ ↦ z + c) '' D = e '' D := rfl
  have hfr : frontier (e '' D) = e '' frontier D := (e.image_frontier D).symm
  have hlip : LipschitzWith 1 (e : ℂ → ℂ) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [e, dist_eq_norm]
  have hJ' : TauCeti.IsJordanDomain (e '' D) :=
    ⟨e.isOpenMap D hJ.isOpen, hJ.isConnected.image e e.continuous.continuousOn,
      hlip.isBounded_image hJ.isBounded,
      hfr ▸ (TauCeti.isJordanCurve_image_homeomorph_iff e).mpr hJ.isJordanCurve_frontier⟩
  refine ⟨hJ', fun t ↦ γ t + c, fun t ↦ by simp [hper t], hcd.add contDiff_const, fun t ↦ ?_,
    ⟨C, hC, fun s t ↦ ?_⟩, fun s hs t ht h ↦ hinj hs ht (add_right_cancel h), ?_⟩
  · simpa [deriv_add_const] using hreg t
  · cases k with
    | zero => simpa [iteratedDeriv_zero] using hH s t
    | succ k =>
      have hid : ∀ x, iteratedDeriv (k + 1) (fun u ↦ γ u + c) x = iteratedDeriv (k + 1) γ x := by
        intro x
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        congr 1; ext u; exact deriv_add_const c
      rw [hid s, hid t]; exact hH s t
  · rw [himg_eq, hfr, ← hrange]
    ext w
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨γ t, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩

/-- Invariance of `Complex.IsCkHolderJordanDomain` under nonzero scaling `z ↦ a * z`. -/
theorem IsCkHolderJordanDomain.smul {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hD : IsCkHolderJordanDomain k α D) {a : ℂ} (ha : a ≠ 0) :
    IsCkHolderJordanDomain k α ((fun z : ℂ ↦ a * z) '' D) := by
  obtain ⟨hJ, γ, hper, hcd, hreg, ⟨C, hC, hH⟩, hinj, hrange⟩ := hD
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ a ha
  have hfr : frontier (e '' D) = e '' frontier D := (e.image_frontier D).symm
  have hlip : LipschitzWith ‖a‖₊ (e : ℂ → ℂ) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [e, dist_eq_norm, ← mul_sub]
  have hJ' : TauCeti.IsJordanDomain (e '' D) :=
    ⟨e.isOpenMap D hJ.isOpen, hJ.isConnected.image e e.continuous.continuousOn,
      hlip.isBounded_image hJ.isBounded,
      hfr ▸ (TauCeti.isJordanCurve_image_homeomorph_iff e).mpr hJ.isJordanCurve_frontier⟩
  refine ⟨hJ', fun t ↦ a * γ t, fun t ↦ by simp [hper t], contDiff_const.mul hcd, fun t ↦ ?_,
    ⟨‖a‖ * C, by positivity, fun s t ↦ ?_⟩,
    fun s hs t ht h ↦ hinj hs ht (mul_left_cancel₀ ha h), ?_⟩
  · rw [deriv_const_mul_field]; exact mul_ne_zero ha (hreg t)
  · have hid : ∀ m x, iteratedDeriv m (fun u ↦ a * γ u) x = a * iteratedDeriv m γ x := by
      intro m
      induction m with
      | zero => intro x; simp [iteratedDeriv_zero]
      | succ m ih =>
        intro x; rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih, deriv_const_mul_field]
    rw [hid k s, hid k t, ← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hH s t) (norm_nonneg a)
  · rw [show (fun z : ℂ ↦ a * z) '' D = e '' D from rfl, hfr, ← hrange]
    ext w
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨γ t, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩

private lemma global_holder_iteratedDeriv_inv_aux {γ : ℝ → ℂ} {k : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hper : Function.Periodic γ (2 * Real.pi))
    (hcd : ContDiff ℝ k γ)
    (hH : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      ‖iteratedDeriv k γ s - iteratedDeriv k γ t‖ ≤ C * |s - t| ^ α)
    (hne : ∀ t : ℝ, γ t ≠ 0) :
    ∀ m ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      ‖iteratedDeriv m (fun u ↦ (γ u)⁻¹) s - iteratedDeriv m (fun u ↦ (γ u)⁻¹) t‖ ≤
        C * |s - t| ^ α := by
  have hinv_cd : ContDiff ℝ k (fun u ↦ (γ u)⁻¹) := hcd.inv hne
  have hinv_per : Function.Periodic (fun u ↦ (γ u)⁻¹) (2 * Real.pi) := fun t ↦ by simp [hper t]
  have hlow_ex : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ t : ℝ, m₀ ≤ ‖γ t‖ := by
    have hcont : Continuous (fun t ↦ ‖γ t‖) := hcd.continuous.norm
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr Real.two_pi_pos.le) hcont.continuousOn
    refine ⟨‖γ t₀‖, norm_pos_iff.mpr (hne t₀), fun t ↦ ?_⟩
    let q : ℤ := ⌊t / (2 * Real.pi)⌋
    have h1 : 0 ≤ t - q * (2 * Real.pi) := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi))); linarith
    have h2 : t - q * (2 * Real.pi) ≤ 2 * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi))); linarith
    have hpt : γ t = γ (t - q * (2 * Real.pi)) := by
      simpa [sub_eq_add_neg, mul_comm] using (hper.int_mul (-q) t).symm
    rw [hpt]; exact ht₀ ⟨h1, h2⟩
  obtain ⟨m₀, hm₀, hlow⟩ := hlow_ex
  have hγ_hol : ∀ m ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      ‖iteratedDeriv m γ s - iteratedDeriv m γ t‖ ≤ C * |s - t| ^ α := fun m hm ↦ by
    rcases hm.eq_or_lt with rfl | hlt
    · exact hH
    · exact global_holder_of_contDiff_succ Real.two_pi_pos hα0 hα1 hper
        (hcd.of_le (Nat.cast_le.mpr hlt))
  have hγ_bdd : ∀ m ≤ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖iteratedDeriv m γ t‖ ≤ M := fun m hm ↦
    periodic_bounded Real.two_pi_pos (periodic_iteratedDeriv hper m)
      ((contDiff_nat_iff_iteratedDeriv.mp hcd).1 m hm)
  have hinv_bdd : ∀ m ≤ k, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t : ℝ, ‖iteratedDeriv m (fun u ↦ (γ u)⁻¹) t‖ ≤ M := fun m hm ↦
    periodic_bounded Real.two_pi_pos (periodic_iteratedDeriv hinv_per m)
      ((contDiff_nat_iff_iteratedDeriv.mp hinv_cd).1 m hm)
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      obtain ⟨C₀, hC₀, hH₀⟩ := hγ_hol 0 (Nat.zero_le k)
      refine ⟨C₀ / m₀ ^ 2, by positivity, fun s t ↦ ?_⟩
      simpa [iteratedDeriv_zero] using global_holder_inv hm₀ hlow
        (by simpa [iteratedDeriv_zero] using hH₀) s t
    | succ m =>
      have hprod_id : ∀ t : ℝ,
          iteratedDeriv (m + 1) (fun u ↦ (γ u)⁻¹) t =
            -(γ t)⁻¹ * ∑ j ∈ Finset.range (m + 1),
              ((m + 1).choose j : ℂ) * iteratedDeriv j (fun u ↦ (γ u)⁻¹) t *
                iteratedDeriv (m + 1 - j) γ t := by
        intro t
        have h1 : iteratedDeriv (m + 1) ((fun u ↦ (γ u)⁻¹) * γ) t = 0 := by
          have hconst : ((fun u ↦ (γ u)⁻¹) * γ) = fun _ ↦ (1 : ℂ) :=
            funext fun u ↦ inv_mul_cancel₀ (hne u)
          rw [hconst, iteratedDeriv_const]
          simp
        have hleib : iteratedDeriv (m + 1) ((fun u ↦ (γ u)⁻¹) * γ) t =
            ∑ j ∈ Finset.range (m + 2),
              ((m + 1).choose j : ℂ) * iteratedDeriv j (fun u ↦ (γ u)⁻¹) t *
                iteratedDeriv (m + 1 - j) γ t := by
          have := iteratedDeriv_mul (f := fun u ↦ (γ u)⁻¹) (g := γ) (n := m + 1) (x := t)
            ((hinv_cd.of_le (Nat.cast_le.mpr hm)).contDiffAt)
            ((hcd.of_le (Nat.cast_le.mpr hm)).contDiffAt)
          simpa [smul_eq_mul, mul_assoc] using this
        rw [hleib, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, iteratedDeriv_zero,
          Nat.cast_one, one_mul] at h1
        have hne_t : γ t ≠ 0 := hne t
        have hmul : iteratedDeriv (m + 1) (fun u ↦ (γ u)⁻¹) t * γ t =
            -(∑ j ∈ Finset.range (m + 1),
              ((m + 1).choose j : ℂ) * iteratedDeriv j (fun u ↦ (γ u)⁻¹) t *
                iteratedDeriv (m + 1 - j) γ t) := eq_neg_of_add_eq_zero_right h1
        calc iteratedDeriv (m + 1) (fun u ↦ (γ u)⁻¹) t
            = (γ t)⁻¹ * (iteratedDeriv (m + 1) (fun u ↦ (γ u)⁻¹) t * γ t) := by
              field_simp [hne_t]
          _ = -(γ t)⁻¹ * _ := by rw [hmul]; ring
      let S : ℝ → ℂ := fun t ↦ ∑ j ∈ Finset.range (m + 1),
        ((m + 1).choose j : ℂ) * iteratedDeriv j (fun u ↦ (γ u)⁻¹) t *
          iteratedDeriv (m + 1 - j) γ t
      have hS_hol : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ s t : ℝ, ‖S s - S t‖ ≤ CS * |s - t| ^ α := by
        have hterm : ∀ j ∈ Finset.range (m + 1), ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ s t : ℝ,
            ‖(((m + 1).choose j : ℂ) * iteratedDeriv j (fun u ↦ (γ u)⁻¹) s *
                iteratedDeriv (m + 1 - j) γ s) -
              (((m + 1).choose j : ℂ) * iteratedDeriv j (fun u ↦ (γ u)⁻¹) t *
                iteratedDeriv (m + 1 - j) γ t)‖ ≤ Cj * |s - t| ^ α := by
          intro j hj
          have hjm : j < m + 1 := Finset.mem_range.mp hj
          obtain ⟨C1, hC1, hH1⟩ := ih j hjm (by omega)
          obtain ⟨C2, hC2, hH2⟩ := hγ_hol (m + 1 - j) (by omega)
          obtain ⟨M1, hM1, hB1⟩ := hinv_bdd j (by omega)
          obtain ⟨M2, hM2, hB2⟩ := hγ_bdd (m + 1 - j) (by omega)
          let c : ℝ := ((m + 1).choose j : ℝ)
          refine ⟨c * (M1 * C2 + M2 * C1), by positivity, fun s t ↦ ?_⟩
          have hmul := global_holder_mul hB1 hB2 hM1 hH1 hH2 s t
          have hrew : ((m + 1).choose j : ℂ) * iteratedDeriv j (fun u ↦ (γ u)⁻¹) s *
                iteratedDeriv (m + 1 - j) γ s -
              ((m + 1).choose j : ℂ) * iteratedDeriv j (fun u ↦ (γ u)⁻¹) t *
                iteratedDeriv (m + 1 - j) γ t =
              ((m + 1).choose j : ℂ) * (iteratedDeriv j (fun u ↦ (γ u)⁻¹) s *
                iteratedDeriv (m + 1 - j) γ s -
                iteratedDeriv j (fun u ↦ (γ u)⁻¹) t * iteratedDeriv (m + 1 - j) γ t) := by ring
          rw [hrew, norm_mul, Complex.norm_natCast, mul_assoc]
          exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
        classical
        choose Cj hCj0 hCj using hterm
        refine ⟨∑ j ∈ (Finset.range (m + 1)).attach, Cj j.val j.property,
          Finset.sum_nonneg fun j _ ↦ hCj0 j.val j.property, fun s t ↦ ?_⟩
        simp only [S, ← Finset.sum_sub_distrib, Finset.sum_mul]
        calc ‖∑ j ∈ Finset.range (m + 1), _‖
            ≤ ∑ j ∈ Finset.range (m + 1), ‖_‖ := norm_sum_le _ _
          _ = ∑ j ∈ (Finset.range (m + 1)).attach, ‖_‖ := (Finset.sum_attach _ _).symm
          _ ≤ ∑ j ∈ (Finset.range (m + 1)).attach, Cj j.val j.property * |s - t| ^ α :=
              Finset.sum_le_sum fun j _ ↦ hCj j.val j.property s t
      have hS_bdd : ∃ MS : ℝ, 0 ≤ MS ∧ ∀ t : ℝ, ‖S t‖ ≤ MS := by
        have hSc : Continuous S := continuous_finset_sum_aux (Finset.range (m + 1)) fun j hj ↦
          (continuous_const.mul ((contDiff_nat_iff_iteratedDeriv.mp hinv_cd).1 j
            (by have := Finset.mem_range.mp hj; omega))).mul
            ((contDiff_nat_iff_iteratedDeriv.mp hcd).1 (m + 1 - j)
              (by have := Finset.mem_range.mp hj; omega))
        have hSper : Function.Periodic S (2 * Real.pi) := fun t ↦ by
          simp only [S]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [periodic_iteratedDeriv hinv_per j t, periodic_iteratedDeriv hper (m + 1 - j) t]
        exact periodic_bounded Real.two_pi_pos hSper hSc
      obtain ⟨CS, hCS0, hCS⟩ := hS_hol
      obtain ⟨MS, hMS0, hMS⟩ := hS_bdd
      obtain ⟨C0, hC0, hH0⟩ := ih 0 (Nat.zero_lt_succ m) (Nat.zero_le k)
      have hneg_hol : ∀ s t : ℝ, ‖(-(γ s)⁻¹) - (-(γ t)⁻¹)‖ ≤ C0 * |s - t| ^ α := fun s t ↦ by
        rw [show -(γ s)⁻¹ - -(γ t)⁻¹ = -((γ s)⁻¹ - (γ t)⁻¹) by ring, norm_neg]
        simpa [iteratedDeriv_zero] using hH0 s t
      have hneg_bdd : ∀ t : ℝ, ‖-(γ t)⁻¹‖ ≤ m₀⁻¹ := fun t ↦ by
        rw [norm_neg, norm_inv]
        exact inv_anti₀ hm₀ (hlow t)
      refine ⟨m₀⁻¹ * CS + MS * C0, by positivity, fun s t ↦ ?_⟩
      rw [hprod_id s, hprod_id t]
      exact global_holder_mul hneg_bdd hMS (inv_nonneg.mpr hm₀.le) hneg_hol hCS s t

/-- **Invariance under inversion about an interior point:** if `D` is a `C^{k,α}` Jordan domain
(`0 ≤ α ≤ 1`) and `p ∈ D`, then the inverted exterior domain
`insert 0 ((fun z ↦ (z - p)⁻¹) '' (closure D)ᶜ)` is also a `C^{k,α}` Jordan domain. -/
theorem IsCkHolderJordanDomain.invert {k : ℕ} {α : ℝ} {D : Set ℂ}
    (hD : IsCkHolderJordanDomain k α D) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {p : ℂ} (hp : p ∈ D) :
    IsCkHolderJordanDomain k α (insert 0 ((fun z : ℂ ↦ (z - p)⁻¹) '' (closure D)ᶜ)) := by
  obtain ⟨hJ, γ, hper, hcd, hreg, hH, hinj, hrange⟩ := hD
  have hFH : TauCeti.filledHull (frontier D) = closure D := by
    rw [← hJ.isJordanCurve_frontier.closure_jordanInside, hJ.jordanInside_frontier]
  have hp_in : p ∈ TauCeti.filledHull (frontier D) \ frontier D := by
    rwa [← TauCeti.jordanInside_def, hJ.jordanInside_frontier]
  have hJ' : TauCeti.IsJordanDomain (insert 0 ((fun z : ℂ ↦ (z - p)⁻¹) '' (closure D)ᶜ)) := by
    rw [← hFH]
    exact hJ.isJordanCurve_frontier.isJordanDomain_insert_zero_image_inv_sub_compl_filledHull hp_in
  have hfr : frontier (insert 0 ((fun z : ℂ ↦ (z - p)⁻¹) '' (closure D)ᶜ)) =
      (fun z : ℂ ↦ (z - p)⁻¹) '' frontier D := by
    rw [← hFH]
    exact hJ.isJordanCurve_frontier.frontier_insert_zero_image_inv_sub_compl_filledHull hp_in
  let δ : ℝ → ℂ := fun t ↦ γ t - p
  have hδ_ne : ∀ t : ℝ, δ t ≠ 0 := fun t h0 ↦ hp_in.2 (by
    rw [← hrange]; exact ⟨t, sub_eq_zero.mp h0⟩)
  have hδ_per : Function.Periodic δ (2 * Real.pi) := fun t ↦ by simp [δ, hper t]
  have hδ_cd : ContDiff ℝ k δ := hcd.sub contDiff_const
  have hδ_H : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      ‖iteratedDeriv k δ s - iteratedDeriv k δ t‖ ≤ C * |s - t| ^ α := by
    obtain ⟨C, hC, hH'⟩ := hH
    refine ⟨C, hC, fun s t ↦ ?_⟩
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, δ, sub_sub_sub_cancel_right]
      simpa [iteratedDeriv_zero] using hH' s t
    | succ k =>
      have hid : ∀ x, iteratedDeriv (k + 1) δ x = iteratedDeriv (k + 1) γ x := fun x ↦ by
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        congr 1; ext u; exact deriv_sub_const p
      rw [hid s, hid t]; exact hH' s t
  refine ⟨hJ', fun t ↦ (δ t)⁻¹, fun t ↦ by simp [hδ_per t], hδ_cd.inv hδ_ne, fun t ↦ ?_,
    global_holder_iteratedDeriv_inv_aux hα0 hα1 hδ_per hδ_cd hδ_H hδ_ne k le_rfl, ?_, ?_⟩
  · have hdt : HasDerivAt δ (deriv γ t) t := by
      have hdiff : DifferentiableAt ℝ γ t := by
        by_contra hnd; exact hreg t (deriv_zero_of_not_differentiableAt hnd)
      simpa [δ] using hdiff.hasDerivAt.sub_const p
    have hdinv : HasDerivAt (fun s ↦ (δ s)⁻¹) (-deriv γ t / (δ t) ^ 2) t := hdt.inv (hδ_ne t)
    rw [hdinv.deriv]
    exact div_ne_zero (neg_ne_zero.mpr (hreg t)) (pow_ne_zero 2 (hδ_ne t))
  · intro s hs t ht heq
    exact hinj hs ht (sub_left_injective (inv_injective heq))
  · rw [hfr, ← hrange]; ext w; simp [δ]

/-! ### Section 3: Non-vacuity positive and negative witnesses -/

/-- **Positive witness:** the open unit disc `Metric.ball (0 : ℂ) 1` is a `C^{k,α}` Jordan domain
for every `k : ℕ` and every `α ∈ [0, 1]`. -/
theorem isCkHolderJordanDomain_ball (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsCkHolderJordanDomain k α (ball (0 : ℂ) 1) := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  have hper : Function.Periodic γ (2 * Real.pi) := fun t ↦ by
    simp only [γ, Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have hcd_inf : ContDiff ℝ ⊤ γ :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  refine ⟨TauCeti.isJordanDomain_ball 0 one_pos, γ, hper, hcd_inf.of_le le_top, fun t ↦ ?_,
    global_holder_of_contDiff_succ Real.two_pi_pos hα0 hα1 hper (hcd_inf.of_le le_top), ?_, ?_⟩
  · have hd : HasDerivAt γ (Complex.I * γ t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul Complex.I
      simpa [γ, mul_comm] using h1.cexp
    rw [hd.deriv]; exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  · intro s hs t ht heq
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have him : s = t + m * (2 * Real.pi) := by
      have h := congrArg Complex.im hm
      have h1 : (Complex.I * (s : ℂ)).im = s := by simp
      have h2 : (Complex.I * (t : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I)).im =
          t + (m : ℝ) * (2 * Real.pi) := by
        rw [show Complex.I * (t : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) =
            (((t + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
        simp
      rwa [h1, h2] at h
    have hm0 : m = 0 := by
      have h1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos, hs.2, ht.1]
      have h2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos, hs.1, ht.2]
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    subst hm0; simpa using him
  · rw [frontier_ball (0 : ℂ) one_ne_zero]
    ext z
    simp only [Set.mem_range, mem_sphere_zero_iff_norm, γ]
    refine ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, mul_comm, Complex.norm_exp_ofReal_mul_I], fun hz ↦ ?_⟩
    refine ⟨Complex.arg z, ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul, mul_comm] at h

/-- **Negative witness on a nontrivial Jordan domain:** the open unit square
`{z : ℂ | |z.re| < 1 ∧ |z.im| < 1}` is a planar Jordan domain (bounded, convex, open, nonempty),
yet fails `Complex.IsCkHolderJordanDomain k α` for every `k ≥ 1` and every `α : ℝ` because its
boundary has a corner at `1 + I` admitting no regular `C¹` parametrization. -/
theorem not_isCkHolderJordanDomain_square {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    ¬ IsCkHolderJordanDomain k α {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} := by
  set Q : Set ℂ := {z : ℂ | |z.re| < 1 ∧ |z.im| < 1}
  have hQ_fr : frontier Q = {z : ℂ | max |z.re| |z.im| = 1} := by
    have hQ_eq : Q = {z : ℂ | max |z.re| |z.im| < 1} := by
      ext z; simp [Q, max_lt_iff]
    have hQ_open : IsOpen Q := by
      rw [hQ_eq]
      exact isOpen_lt ((continuous_abs.comp Complex.continuous_re).max
        (continuous_abs.comp Complex.continuous_im)) continuous_const
    have hQ_cl : closure Q = {z : ℂ | max |z.re| |z.im| ≤ 1} := by
      apply subset_antisymm
      · refine closure_minimal (fun z hz ↦ ?_)
          (isClosed_le ((continuous_abs.comp Complex.continuous_re).max
            (continuous_abs.comp Complex.continuous_im)) continuous_const)
        rw [hQ_eq] at hz
        exact (show max |z.re| |z.im| < 1 from hz).le
      · intro z hz
        have hz' : max |z.re| |z.im| ≤ 1 := hz
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ : ℝ := min (ε / 4) (1 / 2)
        have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
        have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        refine ⟨((1 - δ : ℝ) : ℂ) * z, ?_, ?_⟩
        · rw [hQ_eq]; simp only [Set.mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul, abs_mul,
            abs_of_pos (by linarith : 0 < 1 - δ)]
          have h1 : |z.re| ≤ 1 := (le_max_left _ _).trans hz'
          have h2 : |z.im| ≤ 1 := (le_max_right _ _).trans hz'
          rw [max_lt_iff]; constructor <;> nlinarith
        · rw [dist_eq_norm, show z - ((1 - δ : ℝ) : ℂ) * z = (δ : ℂ) * z by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
          have hzn : ‖z‖ ≤ 2 := by
            have h1 : |z.re| ≤ 1 := (le_max_left _ _).trans hz'
            have h2 : |z.im| ≤ 1 := (le_max_right _ _).trans hz'
            have h1s : z.re ^ 2 ≤ 1 := by
              have := mul_self_le_mul_self (abs_nonneg z.re) h1
              simpa [sq, sq_abs] using this
            have h2s : z.im ^ 2 ≤ 1 := by
              have := mul_self_le_mul_self (abs_nonneg z.im) h2
              simpa [sq, sq_abs] using this
            have hsq : ‖z‖ ^ 2 ≤ 4 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
            nlinarith [norm_nonneg z]
          have hδe : δ ≤ ε / 4 := min_le_left _ _
          nlinarith
    rw [frontier, hQ_open.interior_eq, hQ_cl, hQ_eq]
    ext z; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]; exact le_antisymm_iff.symm
  rintro ⟨_, γ, _, hcd, hreg, _, _, hrange⟩
  have h1I_mem : (1 : ℂ) + Complex.I ∈ frontier Q := by rw [hQ_fr]; simp
  rw [← hrange] at h1I_mem
  obtain ⟨t₀, ht₀⟩ := h1I_mem
  have hre_le : ∀ t : ℝ, (γ t).re ≤ 1 := fun t ↦ by
    have hm : γ t ∈ frontier Q := hrange ▸ mem_range_self t
    rw [hQ_fr] at hm
    have hm' : max |(γ t).re| |(γ t).im| = 1 := hm
    exact (le_abs_self _).trans ((le_max_left _ _).trans hm'.le)
  have him_le : ∀ t : ℝ, (γ t).im ≤ 1 := fun t ↦ by
    have hm : γ t ∈ frontier Q := hrange ▸ mem_range_self t
    rw [hQ_fr] at hm
    have hm' : max |(γ t).re| |(γ t).im| = 1 := hm
    exact (le_abs_self _).trans ((le_max_right _ _).trans hm'.le)
  have hdiff : DifferentiableAt ℝ γ t₀ :=
    (hcd.of_le (Nat.cast_le.mpr hk)).differentiable one_ne_zero t₀
  have hre_max : IsLocalMax (fun t ↦ (γ t).re) t₀ :=
    Filter.Eventually.of_forall fun t ↦ by simpa [ht₀] using hre_le t
  have him_max : IsLocalMax (fun t ↦ (γ t).im) t₀ :=
    Filter.Eventually.of_forall fun t ↦ by simpa [ht₀] using him_le t
  have hre0 : (deriv γ t₀).re = 0 := by
    have hd : HasDerivAt (fun t ↦ (γ t).re) (deriv γ t₀).re t₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hdiff.hasDerivAt
    rw [← hd.deriv]; exact hre_max.deriv_eq_zero
  have him0 : (deriv γ t₀).im = 0 := by
    have hd : HasDerivAt (fun t ↦ (γ t).im) (deriv γ t₀).im t₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hdiff.hasDerivAt
    rw [← hd.deriv]; exact him_max.deriv_eq_zero
  exact hreg t₀ (Complex.ext hre0 him0)

end Complex
