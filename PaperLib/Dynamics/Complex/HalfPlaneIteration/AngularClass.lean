/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.HalfPlaneIteration.Herglotz

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Angular Regularity Classes and First-Moment Herglotz Criterion

Boundary Taylor regularity classes `C_A^p(τ)` on the unit disc (`IsAngularClassAt`), first-order
regularity for non-elliptic self-maps and parabolic maps, second-order regularity under the `L^1`
first-moment Herglotz condition, and the sharp converse counterexample `f(z) = z + I`:

1. **Angular regularity class `C_A^p(τ)`**: `IsAngularClassAt`, specializations for `p = 0, 1, 2`,
   monotonicity `IsAngularClassAt.mono`, and recursive nontangential limit uniqueness of the
   Taylor coefficients (`IsAngularClassAt.coeff_eq_of_eq`, `IsAngularClassAt.coeff_unique`).
2. **First-order regularity**: `isAngularClassAt_one_of_hasAngularDerivAt`,
   `isAngularClassAt_one_of_not_isEllipticAut`, `isAngularClassAt_one_of_no_fixedPt`, and
   `IsParabolicDiscAt.isAngularClassAt_one`.
3. **First-moment `L^1` Herglotz criterion**: `uhpHerglotz_sub_eq_add_tail` and
   `IsParabolicAtInf.isAngularClassAt_two_uhpToDiscConj` with explicit coefficients `c₁ = 1` and
   `c₂ = -I * τ⁻¹ * (β - ∫ t, t ∂μ)`.
4. **Converse counterexample**: `f(z) = z + I` (`uhpToDiscConj 1 f w = (1 + w) / (3 - w)`) belongs
   to `C_A^2(1)` despite having Cauchy Herglotz measure `dt / (π (1 + t^2))` with infinite
   first moment.

## Main declarations

- `Complex.IsAngularClassAt`, `Complex.isAngularClassAt_def`, `Complex.isAngularClassAt_iff`,
  `Complex.isAngularClassAt_zero_iff`, `Complex.isAngularClassAt_one_iff_hasAngularDerivAt`,
  `Complex.isAngularClassAt_two_iff`, `Complex.IsAngularClassAt.mono`,
  `Complex.hasNontangentialLimit_coeff_of_isAngularClassAt`,
  `Complex.IsAngularClassAt.coeff_eq_of_eq`, `Complex.IsAngularClassAt.coeff_unique`
- `Complex.isAngularClassAt_one_of_hasAngularDerivAt`,
  `Complex.isAngularClassAt_one_of_not_isEllipticAut`,
  `Complex.isAngularClassAt_one_of_no_fixedPt`, `Complex.IsParabolicDiscAt.isAngularClassAt_one`
- `Complex.uhpHerglotz_sub_eq_add_tail`,
  `Complex.IsParabolicAtInf.isAngularClassAt_two_uhpToDiscConj`
- `Complex.uhpToDiscConj_one_add_I_eq`, `Complex.isAngularClassAt_two_uhpToDiscConj_add_I`,
  `Complex.uhpHerglotz_add_I`, `Complex.not_integrable_abs_uhpHerglotzMeasure_add_I`,
  `Complex.isAngularClassAt_two_uhpToDiscConj_add_real`

## References

* Francisco J. Cruz-Zamorano, *Characterization of finite shift via Herglotz's representation*,
  arXiv:2407.10664 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate OnePoint

namespace Complex

/-! ### Section 1: Angular Regularity Class `C_A^p(τ)` -/

section AngularClass

/-- The **angular regularity class** `C_A^p(τ)`: a holomorphic map `g : ℂ → ℂ` on `ball 0 1`
with boundary fixed point `∠lim_{w→τ} g w = τ` (`‖τ‖ = 1`) admits a Taylor expansion at `τ` of
order `p` with holomorphic remainder `γ` satisfying `∠lim_{w→τ} γ w / (w - τ) ^ p = 0`. -/
@[expose] def IsAngularClassAt (p : ℕ) (g : ℂ → ℂ) (τ : ℂ) : Prop :=
  ‖τ‖ = 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧ HasNontangentialLimit g τ τ ∧
    ∃ (c : Fin p → ℂ) (γ : ℂ → ℂ), DifferentiableOn ℂ γ (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, g w = τ +
        (∑ k : Fin p, (c k / (Nat.factorial (k.val + 1) : ℂ)) * (w - τ) ^ (k.val + 1)) + γ w) ∧
      HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ p) τ 0

/-- Definitional formula for `Complex.IsAngularClassAt`. -/
theorem isAngularClassAt_def (p : ℕ) (g : ℂ → ℂ) (τ : ℂ) :
    IsAngularClassAt p g τ ↔ ‖τ‖ = 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      HasNontangentialLimit g τ τ ∧ ∃ (c : Fin p → ℂ) (γ : ℂ → ℂ),
        DifferentiableOn ℂ γ (ball 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1, g w = τ +
          (∑ k : Fin p, (c k / (Nat.factorial (k.val + 1) : ℂ)) * (w - τ) ^ (k.val + 1)) +
          γ w) ∧
        HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ p) τ 0 := Iff.rfl

/-- Characterization of `Complex.IsAngularClassAt`. -/
@[simp, grind =]
theorem isAngularClassAt_iff {p : ℕ} {g : ℂ → ℂ} {τ : ℂ} :
    IsAngularClassAt p g τ ↔ ‖τ‖ = 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      HasNontangentialLimit g τ τ ∧ ∃ (c : Fin p → ℂ) (γ : ℂ → ℂ),
        DifferentiableOn ℂ γ (ball 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1, g w = τ +
          (∑ k : Fin p, (c k / (Nat.factorial (k.val + 1) : ℂ)) * (w - τ) ^ (k.val + 1)) +
          γ w) ∧
        HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ p) τ 0 := Iff.rfl

private lemma sub_ne_zero_of_ball {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) :
    w - τ ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ (mem_ball_zero_iff.mp hw).ne (by rw [h, hτ])

private lemma rev_sub_ne_zero_of_ball {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) :
    τ - w ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (sub_ne_zero_of_ball hτ hw)))

private lemma tendsto_stolz_sub_zero_left (τ : ℂ) (M : ℝ) :
    Tendsto (fun w : ℂ ↦ w - τ) (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
  simpa using ((tendsto_id (x := 𝓝 τ)).mono_left nhdsWithin_le_nhds).sub
    (tendsto_const_nhds (x := τ))

/-- Specialization of `IsAngularClassAt` at order `0`: `IsAngularClassAt 0 g τ` holds iff
`‖τ‖ = 1`, `g` is holomorphic on `ball 0 1`, and `g` has nontangential limit `τ` at `τ`. -/
theorem isAngularClassAt_zero_iff {g : ℂ → ℂ} {τ : ℂ} :
    IsAngularClassAt 0 g τ ↔
      ‖τ‖ = 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧ HasNontangentialLimit g τ τ := by
  rw [isAngularClassAt_iff]
  refine ⟨fun ⟨hτ, hg, hlim, _⟩ ↦ ⟨hτ, hg, hlim⟩, fun ⟨hτ, hg, hlim⟩ ↦
    ⟨hτ, hg, hlim, Fin.elim0, fun w ↦ g w - τ, hg.sub (differentiableOn_const τ),
      fun _ _ ↦ by simp, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩⟩
  simpa using (hasNontangentialLimit_iff.mp hlim M hM).sub (tendsto_const_nhds (x := τ))

/-- Specialization of `IsAngularClassAt` at order `1`: `IsAngularClassAt 1 g τ` holds iff
`‖τ‖ = 1`, `g` is holomorphic on `ball 0 1`, and `g` has an angular derivative at `τ` with
boundary value `τ`. -/
theorem isAngularClassAt_one_iff_hasAngularDerivAt {g : ℂ → ℂ} {τ : ℂ} :
    IsAngularClassAt 1 g τ ↔
      ‖τ‖ = 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧ ∃ c : ℂ, HasAngularDerivAt g τ τ c := by
  rw [isAngularClassAt_iff]
  constructor
  · rintro ⟨hτ, hg, _, c, γ, _, hrep, hγ_lim⟩
    refine ⟨hτ, hg, c 0, hasAngularDerivAt_iff.mpr
      ⟨hτ, hτ, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩⟩
    have h0 := (tendsto_const_nhds (x := c 0)).add (hasNontangentialLimit_iff.mp hγ_lim M hM)
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_ball := (mem_stolzRegion_iff.mp hw).1
    have hw_eq := hrep w hw_ball
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Nat.factorial_one, Nat.cast_one,
      div_one, pow_one] at hw_eq
    rw [hw_eq]; field_simp [sub_ne_zero_of_ball hτ hw_ball, rev_sub_ne_zero_of_ball hτ hw_ball]
    ring
  · rintro ⟨hτ, hg, c₀, hang⟩
    refine ⟨hτ, hg, hang.hasNontangentialLimit, fun _ ↦ c₀, fun w ↦ g w - τ - c₀ * (w - τ),
      (hg.sub (differentiableOn_const τ)).sub
        ((differentiableOn_const c₀).mul (differentiableOn_id.sub (differentiableOn_const τ))),
      fun _ _ ↦ by simp, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
    have hq := (hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp hang).2.2 M hM).sub
      (tendsto_const_nhds (x := c₀))
    rw [sub_self] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_ball := (mem_stolzRegion_iff.mp hw).1
    rw [pow_one]
    field_simp [sub_ne_zero_of_ball hτ hw_ball, rev_sub_ne_zero_of_ball hτ hw_ball]; ring

/-- Explicit second-order characterization of `IsAngularClassAt 2 g τ`. -/
theorem isAngularClassAt_two_iff {g : ℂ → ℂ} {τ : ℂ} :
    IsAngularClassAt 2 g τ ↔
      ‖τ‖ = 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧ HasNontangentialLimit g τ τ ∧
      ∃ (c₁ c₂ : ℂ) (γ : ℂ → ℂ), DifferentiableOn ℂ γ (ball 0 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, g w = τ + c₁ * (w - τ) + (c₂ / 2) * (w - τ) ^ 2 + γ w) ∧
        HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ 2) τ 0 := by
  rw [isAngularClassAt_iff]
  constructor
  · rintro ⟨hτ, hg, hlim, c, γ, hγ, hrep, hγ_lim⟩
    refine ⟨hτ, hg, hlim, c 0, c 1, γ, hγ, fun w hw ↦ ?_, hγ_lim⟩
    have hw_eq := hrep w hw
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at hw_eq
    rw [hw_eq]; ring
  · rintro ⟨hτ, hg, hlim, c₁, c₂, γ, hγ, hrep, hγ_lim⟩
    refine ⟨hτ, hg, hlim, ![c₁, c₂], γ, hγ, fun w hw ↦ ?_, hγ_lim⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Fin.val_zero, zero_add, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_one,
      Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat]
    rw [hrep w hw]; ring

private lemma sum_fin_castLE_add_filter {p q : ℕ} (hqp : q ≤ p) (a : Fin p → ℂ) :
    ∑ k : Fin p, a k =
      (∑ j : Fin q, a (Fin.castLE hqp j)) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ q ≤ k.val), a k := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin p ↦ k.val < q) a]
  congr 1
  · refine (Finset.sum_bij (fun (j : Fin q) _ ↦ Fin.castLE hqp j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hqp h)
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k; simp [not_lt]

private lemma tendsto_stolz_rem_div_pow {τ : ℂ} (hτ : ‖τ‖ = 1) {p m : ℕ} (hmp : m ≤ p)
    {γ : ℂ → ℂ} (hγ : HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ p) τ 0) {M : ℝ}
    (hM : 1 < M) :
    Tendsto (fun w ↦ γ w / (w - τ) ^ m) (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
  have h1 := (hasNontangentialLimit_iff.mp hγ M hM).mul
    ((tendsto_stolz_sub_zero_left τ M).pow (p - m))
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hne := sub_ne_zero_of_ball hτ (mem_stolzRegion_iff.mp hw).1
  have hpow : (w - τ) ^ p = (w - τ) ^ m * (w - τ) ^ (p - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmp]
  rw [hpow, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero _ hne)]

private lemma tendsto_stolz_tail_sum {p : ℕ} {τ : ℂ} (hτ : ‖τ‖ = 1) (s : Finset (Fin p))
    (a : Fin p → ℂ) {m : ℕ} (hm : ∀ k ∈ s, m < k.val + 1) (M : ℝ) :
    Tendsto (fun w ↦ (∑ k ∈ s, a k * (w - τ) ^ (k.val + 1)) / (w - τ) ^ m)
      (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
  have hsum_lim : Tendsto (fun w ↦ ∑ k ∈ s, a k * (w - τ) ^ (k.val + 1 - m))
      (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := s)]
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hpos : 0 < k.val + 1 - m := Nat.sub_pos_of_lt (hm k hk)
    have hpow : Tendsto (fun w : ℂ ↦ (w - τ) ^ (k.val + 1 - m))
        (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
      simpa [zero_pow hpos.ne'] using (tendsto_stolz_sub_zero_left τ M).pow (k.val + 1 - m)
    simpa using (tendsto_const_nhds (x := a k)).mul hpow
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hne := sub_ne_zero_of_ball hτ (mem_stolzRegion_iff.mp hw).1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : (w - τ) ^ (k.val + 1) = (w - τ) ^ m * (w - τ) ^ (k.val + 1 - m) := by
    rw [← pow_add, Nat.add_sub_of_le (hm k hk).le]
  rw [mul_div_assoc, hpow, mul_div_cancel_left₀ _ (pow_ne_zero _ hne)]

/-- Monotonicity of angular regularity classes: if `q ≤ p`, then `C_A^p(τ) ⊆ C_A^q(τ)`. -/
theorem IsAngularClassAt.mono {p q : ℕ} {g : ℂ → ℂ} {τ : ℂ} (hqp : q ≤ p)
    (hp : IsAngularClassAt p g τ) : IsAngularClassAt q g τ := by
  obtain ⟨hτ, hg, hlim, c, γ, hγ, hrep, hγ_lim⟩ := isAngularClassAt_iff.mp hp
  let s : Finset (Fin p) := Finset.univ.filter (fun k : Fin p ↦ q ≤ k.val)
  let a : Fin p → ℂ := fun k ↦ c k / (Nat.factorial (k.val + 1) : ℂ)
  let tail : ℂ → ℂ := fun w ↦ ∑ k ∈ s, a k * (w - τ) ^ (k.val + 1)
  have htail_diff : DifferentiableOn ℂ tail (ball 0 1) :=
    DifferentiableOn.fun_sum fun _ _ ↦ (differentiableOn_const _).mul
      ((differentiableOn_id.sub (differentiableOn_const τ)).pow _)
  refine isAngularClassAt_iff.mpr ⟨hτ, hg, hlim, fun j ↦ c (Fin.castLE hqp j),
    fun w ↦ tail w + γ w, htail_diff.add hγ, fun w hw ↦ ?_, ?_⟩
  · have hsum := sum_fin_castLE_add_filter hqp (fun k : Fin p ↦ a k * (w - τ) ^ (k.val + 1))
    dsimp only [a] at hsum; simp only [Fin.val_castLE] at hsum
    rw [hrep w hw, hsum]; dsimp only [tail, a]; ring
  · rw [hasNontangentialLimit_iff]; intro M hM
    have ht := tendsto_stolz_tail_sum hτ s a
      (fun k hk ↦ Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2) M
    simpa [tail, add_div] using ht.add (tendsto_stolz_rem_div_pow hτ hqp hγ_lim hM)

/-- Recursive nontangential limit formula for the Taylor coefficients of a `C_A^p(τ)` map:
each coefficient `c k` equals
`(k.val + 1)! * ∠lim_{w → τ} (g w - τ - ∑ j < k, ...) / (w - τ) ^ (k.val + 1)`. -/
theorem hasNontangentialLimit_coeff_of_isAngularClassAt {p : ℕ} {g : ℂ → ℂ} {τ : ℂ}
    (hτ : ‖τ‖ = 1) {c : Fin p → ℂ} {γ : ℂ → ℂ}
    (hrep : ∀ w ∈ ball (0 : ℂ) 1, g w = τ +
      (∑ k : Fin p, (c k / (Nat.factorial (k.val + 1) : ℂ)) * (w - τ) ^ (k.val + 1)) + γ w)
    (hγ : HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ p) τ 0) (k : Fin p) :
    HasNontangentialLimit
      (fun w ↦ (Nat.factorial (k.val + 1) : ℂ) * ((g w - τ - ∑ j : Fin k.val,
        (c ⟨j.val, lt_trans j.isLt k.isLt⟩ / (Nat.factorial (j.val + 1) : ℂ)) *
          (w - τ) ^ (j.val + 1)) /
        (w - τ) ^ (k.val + 1))) τ (c k) := by
  rw [hasNontangentialLimit_iff]; intro M hM
  let s : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ k.val + 1 ≤ j.val)
  let a : Fin p → ℂ := fun j ↦ c j / (Nat.factorial (j.val + 1) : ℂ)
  have htail := tendsto_stolz_tail_sum hτ s a (m := k.val + 1)
    (fun j hj ↦ Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2) M
  have hquot := (tendsto_const_nhds (x := a k)).add
    (htail.add (tendsto_stolz_rem_div_pow hτ k.isLt hγ hM))
  rw [add_zero, add_zero] at hquot
  have hmul := (tendsto_const_nhds (x := (Nat.factorial (k.val + 1) : ℂ))).mul hquot
  dsimp only [a] at hmul
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw_ball := (mem_stolzRegion_iff.mp hw).1
  have hsplit1 := sum_fin_castLE_add_filter (Nat.le_of_lt k.isLt)
    (fun j : Fin p ↦ a j * (w - τ) ^ (j.val + 1))
  have hcast_eq : (∑ j : Fin k.val,
      a (Fin.castLE k.isLt.le j) * (w - τ) ^ ((Fin.castLE k.isLt.le j).val + 1)) =
      ∑ j : Fin k.val, a ⟨j.val, lt_trans j.isLt k.isLt⟩ * (w - τ) ^ (j.val + 1) := rfl
  have hk_mem : k ∈ Finset.univ.filter (fun j : Fin p ↦ k.val ≤ j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
  have hstep : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ k.val ≤ j.val),
      a j * (w - τ) ^ (j.val + 1)) =
      a k * (w - τ) ^ (k.val + 1) + ∑ j ∈ s, a j * (w - τ) ^ (j.val + 1) := by
    rw [← Finset.add_sum_erase _ _ hk_mem]
    refine congrArg (a k * (w - τ) ^ (k.val + 1) + ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext j; simp only [s, Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]; omega
  have hsub : g w - τ - ∑ j : Fin k.val,
        a ⟨j.val, lt_trans j.isLt k.isLt⟩ * (w - τ) ^ (j.val + 1) =
      a k * (w - τ) ^ (k.val + 1) + ((∑ j ∈ s, a j * (w - τ) ^ (j.val + 1)) + γ w) := by
    rw [hrep w hw_ball, hsplit1, hcast_eq, hstep]; ring
  rw [hsub, add_div, add_div, mul_div_cancel_right₀ _
    (pow_ne_zero _ (sub_ne_zero_of_ball hτ hw_ball))]

/-- Coefficient uniqueness on equal maps: if `g₁` and `g₂` agree on `ball 0 1` and admit
`C_A^p(τ)` expansions `(c₁, γ₁)` and `(c₂, γ₂)`, then `c₁ = c₂` and `EqOn γ₁ γ₂ (ball 0 1)`. -/
theorem IsAngularClassAt.coeff_eq_of_eq {p : ℕ} {g₁ g₂ : ℂ → ℂ} {τ : ℂ}
    (hg₁ : IsAngularClassAt p g₁ τ) (heq : EqOn g₁ g₂ (ball (0 : ℂ) 1))
    {c₁ c₂ : Fin p → ℂ} {γ₁ γ₂ : ℂ → ℂ}
    (h₁ : ∀ w ∈ ball (0 : ℂ) 1, g₁ w = τ +
      (∑ k : Fin p, (c₁ k / (Nat.factorial (k.val + 1) : ℂ)) * (w - τ) ^ (k.val + 1)) + γ₁ w)
    (hγ₁ : HasNontangentialLimit (fun w ↦ γ₁ w / (w - τ) ^ p) τ 0)
    (h₂ : ∀ w ∈ ball (0 : ℂ) 1, g₂ w = τ +
      (∑ k : Fin p, (c₂ k / (Nat.factorial (k.val + 1) : ℂ)) * (w - τ) ^ (k.val + 1)) + γ₂ w)
    (hγ₂ : HasNontangentialLimit (fun w ↦ γ₂ w / (w - τ) ^ p) τ 0) :
    c₁ = c₂ ∧ EqOn γ₁ γ₂ (ball (0 : ℂ) 1) := by
  have hτ : ‖τ‖ = 1 := (isAngularClassAt_iff.mp hg₁).1
  have hcoeff : ∀ i : ℕ, ∀ hi : i < p, c₁ ⟨i, hi⟩ = c₂ ⟨i, hi⟩ := fun i ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hl₁ := hasNontangentialLimit_coeff_of_isAngularClassAt hτ h₁ hγ₁ ⟨i, hi⟩
      have hl₂ := hasNontangentialLimit_coeff_of_isAngularClassAt hτ h₂ hγ₂ ⟨i, hi⟩
      have hl₁' : HasNontangentialLimit
          (fun w ↦ (Nat.factorial (i + 1) : ℂ) * ((g₂ w - τ - ∑ j : Fin i,
            (c₂ ⟨j.val, lt_trans j.isLt hi⟩ / (Nat.factorial (j.val + 1) : ℂ)) *
              (w - τ) ^ (j.val + 1)) /
            (w - τ) ^ (i + 1))) τ (c₁ ⟨i, hi⟩) := by
        rw [hasNontangentialLimit_iff]; intro M hM
        refine (hasNontangentialLimit_iff.mp hl₁ M hM).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hsum_eq : (∑ j : Fin i,
            (c₁ ⟨j.val, lt_trans j.isLt hi⟩ / (Nat.factorial (j.val + 1) : ℂ)) *
              (w - τ) ^ (j.val + 1)) =
            ∑ j : Fin i, (c₂ ⟨j.val, lt_trans j.isLt hi⟩ / (Nat.factorial (j.val + 1) : ℂ)) *
              (w - τ) ^ (j.val + 1) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [ih j.val j.isLt (lt_trans j.isLt hi)]
        rw [heq (mem_stolzRegion_iff.mp hw).1, hsum_eq]
      exact hl₁'.unique hτ hl₂
  have hc : c₁ = c₂ := funext fun k ↦ hcoeff k.val k.isLt
  refine ⟨hc, fun w hw ↦ ?_⟩
  have h1w := h₁ w hw; have h2w := h₂ w hw; rw [hc] at h1w
  linear_combination -h1w + h2w + heq hw

/-- Uniqueness of the Taylor coefficients in `Complex.IsAngularClassAt`: every `g ∈ C_A^p(τ)`
admits a unique coefficient tuple `c : Fin p → ℂ`, characterized recursively by the nontangential
difference-quotient limits. -/
theorem IsAngularClassAt.coeff_unique {p : ℕ} {g : ℂ → ℂ} {τ : ℂ} (hg : IsAngularClassAt p g τ) :
    ∃! c : Fin p → ℂ, ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, g w = τ +
        (∑ k : Fin p, (c k / (Nat.factorial (k.val + 1) : ℂ)) * (w - τ) ^ (k.val + 1)) + γ w) ∧
      HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ p) τ 0 ∧
      ∀ k : Fin p, HasNontangentialLimit
        (fun w ↦ (Nat.factorial (k.val + 1) : ℂ) * ((g w - τ - ∑ j : Fin k.val,
          (c ⟨j.val, lt_trans j.isLt k.isLt⟩ / (Nat.factorial (j.val + 1) : ℂ)) *
            (w - τ) ^ (j.val + 1)) /
          (w - τ) ^ (k.val + 1))) τ (c k) := by
  obtain ⟨hτ, _, _, c, γ, hγ, hrep, hγ_lim⟩ := isAngularClassAt_iff.mp hg
  refine ⟨c, ⟨γ, hγ, hrep, hγ_lim,
    hasNontangentialLimit_coeff_of_isAngularClassAt hτ hrep hγ_lim⟩, ?_⟩
  rintro c' ⟨γ', _, hrep', hγ'_lim, _⟩
  exact (hg.coeff_eq_of_eq (fun _ _ ↦ rfl) hrep' hγ'_lim hrep hγ_lim).1

end AngularClass

/-! ### Section 2: First-Order Angular Regularity -/

section FirstOrder

/-- Every holomorphic function on `ball 0 1` possessing an angular derivative `c` at `τ` with
boundary value `τ` belongs to `C_A^1(τ)`. -/
theorem isAngularClassAt_one_of_hasAngularDerivAt {g : ℂ → ℂ} {τ c : ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (h : HasAngularDerivAt g τ τ c) :
    IsAngularClassAt 1 g τ :=
  isAngularClassAt_one_iff_hasAngularDerivAt.mpr ⟨(hasAngularDerivAt_iff.mp h).1, hg, c, h⟩

private lemma hasNontangentialLimit_rem_one_of_hasAngularDerivAt {g : ℂ → ℂ} {τ c : ℂ}
    (h : HasAngularDerivAt g τ τ c) :
    HasNontangentialLimit (fun w ↦ (g w - τ - c * (w - τ)) / (w - τ)) τ 0 := by
  have hτ : ‖τ‖ = 1 := (hasAngularDerivAt_iff.mp h).1
  rw [hasNontangentialLimit_iff]; intro M hM
  have hq := (hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp h).2.2 M hM).sub
    (tendsto_const_nhds (x := c))
  rw [sub_self] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw_ball := (mem_stolzRegion_iff.mp hw).1
  field_simp [sub_ne_zero_of_ball hτ hw_ball, rev_sub_ne_zero_of_ball hτ hw_ball]; ring

/-- Every non-elliptic holomorphic self-map `g` of `ball 0 1` whose Denjoy–Wolff point `τ` lies on
`sphere 0 1` belongs to `C_A^1(τ)`, with real angular derivative `c₁ = δ ∈ (0, 1]`. -/
theorem isAngularClassAt_one_of_not_isEllipticAut {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hnot : ¬ IsEllipticAut g) {τ : ℂ} (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hconv : TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ τ) atTop (ball 0 1)) :
    IsAngularClassAt 1 g τ ∧
      ∃ (δ : ℝ) (γ : ℂ → ℂ), 0 < δ ∧ δ ≤ 1 ∧ HasAngularDerivAt g τ τ (δ : ℂ) ∧
        DifferentiableOn ℂ γ (ball 0 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, g w = τ + (δ : ℂ) * (w - τ) + γ w) ∧
        HasNontangentialLimit (fun w ↦ γ w / (w - τ)) τ 0 := by
  obtain ⟨w, ⟨_, hw_conv, _, hw_sph⟩, _⟩ := denjoy_wolff hg hmaps hnot
  have hw_eq : w = τ := tendsto_nhds_unique
    (hw_conv.tendsto_at (mem_ball_self one_pos)) (hconv.tendsto_at (mem_ball_self one_pos))
  subst hw_eq
  obtain ⟨_, δ, hδ0, hδ1, hang⟩ := hw_sph hτ
  let γ : ℂ → ℂ := fun z ↦ g z - w - (δ : ℂ) * (z - w)
  have hγ_diff : DifferentiableOn ℂ γ (ball 0 1) :=
    (hg.sub (differentiableOn_const w)).sub
      ((differentiableOn_const (δ : ℂ)).mul (differentiableOn_id.sub (differentiableOn_const w)))
  exact ⟨isAngularClassAt_one_of_hasAngularDerivAt hg hang, δ, γ, hδ0, hδ1, hang, hγ_diff,
    fun _ _ ↦ by dsimp only [γ]; ring, hasNontangentialLimit_rem_one_of_hasAngularDerivAt hang⟩

/-- Every holomorphic self-map `g` of `ball 0 1` without fixed points in `ball 0 1` has a unique
boundary Denjoy–Wolff point `τ ∈ sphere 0 1` and belongs to `C_A^1(τ)` with `c₁ ∈ (0, 1]`. -/
theorem isAngularClassAt_one_of_no_fixedPt {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hnofix : ∀ w ∈ ball (0 : ℂ) 1, g w ≠ w) :
    ∃! τ ∈ sphere (0 : ℂ) 1,
      TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ τ) atTop (ball 0 1) ∧
      IsAngularClassAt 1 g τ ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ HasAngularDerivAt g τ τ (δ : ℂ) := by
  have hnot : ¬ IsEllipticAut g := fun h ↦ by
    obtain ⟨_, _, w, hw, hgw⟩ := isEllipticAut_iff.mp h; exact hnofix w hw hgw
  obtain ⟨w, ⟨hw_cl, hw_conv, hw_ball, _⟩, _⟩ := denjoy_wolff hg hmaps hnot
  have hw_sph : w ∈ sphere (0 : ℂ) 1 := by
    by_contra hns
    have hlt : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp hw_cl).lt_of_ne
      fun h ↦ hns (mem_sphere_zero_iff_norm.mpr h)
    exact hnofix w (mem_ball_zero_iff.mpr hlt) (hw_ball (mem_ball_zero_iff.mpr hlt)).1
  obtain ⟨h1, δ, _, hδ0, hδ1, hang, _⟩ :=
    isAngularClassAt_one_of_not_isEllipticAut hg hmaps hnot hw_sph hw_conv
  refine ⟨w, ⟨hw_sph, hw_conv, h1, δ, hδ0, hδ1, hang⟩, ?_⟩
  rintro w' ⟨_, hw'_conv, _⟩
  exact tendsto_nhds_unique
    (hw'_conv.tendsto_at (mem_ball_self one_pos)) (hw_conv.tendsto_at (mem_ball_self one_pos))

/-- Every parabolic self-map of `ball 0 1` at `τ` belongs to `C_A^1(τ)` with coefficient
`c₁ = 1`. -/
theorem IsParabolicDiscAt.isAngularClassAt_one {g : ℂ → ℂ} {τ : ℂ} (hg : IsParabolicDiscAt g τ) :
    IsAngularClassAt 1 g τ ∧
      ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, g w = τ + (1 : ℂ) * (w - τ) + γ w) ∧
        HasNontangentialLimit (fun w ↦ γ w / (w - τ)) τ 0 := by
  obtain ⟨hg_d, _, _, hang⟩ := isParabolicDiscAt_iff.mp hg
  let γ : ℂ → ℂ := fun w ↦ g w - τ - (1 : ℂ) * (w - τ)
  have hγ_diff : DifferentiableOn ℂ γ (ball 0 1) :=
    (hg_d.sub (differentiableOn_const τ)).sub
      ((differentiableOn_const (1 : ℂ)).mul (differentiableOn_id.sub (differentiableOn_const τ)))
  exact ⟨isAngularClassAt_one_of_hasAngularDerivAt hg_d hang, γ, hγ_diff,
    fun _ _ ↦ by dsimp only [γ]; ring, hasNontangentialLimit_rem_one_of_hasAngularDerivAt hang⟩

end FirstOrder

/-! ### Section 3: First-Moment Herglotz Criterion for `C_A^2(τ)` -/

section FirstMomentHerglotz

private lemma nevanlinnaKernel_eq_neg_add_one_add_sq_div {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (t : ℝ) :
    TauCeti.nevanlinnaKernel z t = -(t : ℂ) + ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) := by
  have hzim : 0 < z.im := hz
  have htz : (t : ℂ) - z ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at him; exact hzim.ne' him
  rw [TauCeti.nevanlinnaKernel_def]; push_cast; field_simp [htz]; ring

private lemma uhpInfCone_tail_integrand_bound {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ uhpInfCone δ) (hz1 : 1 ≤ z.im) (t : ℝ) :
    ((t : ℂ) - z ≠ 0) ∧ ‖((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z)‖ ≤ 1 + (δ + 1) * |t| := by
  obtain ⟨hz_uhp, hz_re⟩ := mem_uhpInfCone_iff.mp hz
  have hzim : 0 < z.im := hz_uhp
  have htz_ge_im : z.im ≤ ‖(t : ℂ) - z‖ := by
    calc z.im = |((t : ℂ) - z).im| := by simp [abs_of_nonneg hzim.le]
      _ ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _
  have htz_ge_one : 1 ≤ ‖(t : ℂ) - z‖ := hz1.trans htz_ge_im
  have htz_pos : 0 < ‖(t : ℂ) - z‖ := zero_lt_one.trans_le htz_ge_one
  have htz_ne : (t : ℂ) - z ≠ 0 := norm_pos_iff.mp htz_pos
  have ht_bd : |t| ≤ (δ + 1) * ‖(t : ℂ) - z‖ := by
    have htre : |t - z.re| ≤ ‖(t : ℂ) - z‖ := by simpa using Complex.abs_re_le_norm ((t : ℂ) - z)
    have htri : |t| ≤ |t - z.re| + |z.re| := by simpa using abs_add_le (t - z.re) z.re
    linarith [mul_le_mul_of_nonneg_left htz_ge_im hδ.le]
  have hsplit : ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) =
      1 / ((t : ℂ) - z) + (t : ℂ) * ((t : ℂ) / ((t : ℂ) - z)) := by push_cast; field_simp [htz_ne]
  have h1 : ‖1 / ((t : ℂ) - z)‖ ≤ 1 := by
    rw [norm_div, norm_one]; exact div_le_one_of_le₀ htz_ge_one htz_pos.le
  have h2 : ‖(t : ℂ) * ((t : ℂ) / ((t : ℂ) - z))‖ ≤ (δ + 1) * |t| := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_comm (δ + 1) |t|]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ htz_pos).mpr ht_bd) (abs_nonneg t)
  refine ⟨htz_ne, ?_⟩
  calc ‖((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z)‖
      = ‖1 / ((t : ℂ) - z) + (t : ℂ) * ((t : ℂ) / ((t : ℂ) - z))‖ := by rw [hsplit]
    _ ≤ ‖1 / ((t : ℂ) - z)‖ + ‖(t : ℂ) * ((t : ℂ) / ((t : ℂ) - z))‖ := norm_add_le _ _
    _ ≤ 1 + (δ + 1) * |t| := add_le_add h1 h2

/-- If `f` is parabolic at `∞` with finite first-moment Herglotz measure
`Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f)`, then `f` decomposes on `upperHalfPlaneSet`
as `f z = z + (β - ∫ t, t ∂μ) + ∫ t, (1 + t^2) / (t - z) ∂μ`, and the integral tail vanishes
nontangentially at `∞`. -/
theorem uhpHerglotz_sub_eq_add_tail {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    (hmom : Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f)) :
    (∀ z ∈ upperHalfPlaneSet,
      f z = z + ((uhpHerglotzShift f - ∫ t : ℝ, t ∂(uhpHerglotzMeasure f) : ℝ) : ℂ) +
        ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ∂(uhpHerglotzMeasure f)) ∧
      HasUHPInfNontangentialLimit
        (fun z ↦ ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ∂(uhpHerglotzMeasure f)) 0 := by
  let μ : Measure ℝ := uhpHerglotzMeasure f
  have ht_int : Integrable (fun t : ℝ ↦ t) μ :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).mp
      (by simpa [Real.norm_eq_abs] using hmom)
  have htc_int : Integrable (fun t : ℝ ↦ (t : ℂ)) μ := Complex.ofRealCLM.integrable_comp ht_int
  refine ⟨fun z hz ↦ ?_, fun δ hδ ↦ ?_⟩
  · have htail_eq : (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z)) =
        fun t : ℝ ↦ TauCeti.nevanlinnaKernel z t + (t : ℂ) := by
      ext t; rw [nevanlinnaKernel_eq_neg_add_one_add_sq_div hz t]; ring
    have htail_int : Integrable (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z)) μ := by
      rw [htail_eq]; exact (TauCeti.integrable_nevanlinnaKernel hz μ).add htc_int
    have hsub := integral_sub htail_int htc_int
    have hker : (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) - (t : ℂ)) =
        TauCeti.nevanlinnaKernel z := by
      ext t; rw [nevanlinnaKernel_eq_neg_add_one_add_sq_div hz t]; ring
    rw [hker, integral_complex_ofReal] at hsub
    rw [hf.eq_add_uhpHerglotz hz, Complex.ofReal_sub]; linear_combination hsub
  · have hev : ∀ᶠ z in comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ),
        1 ≤ z.im ∧ z ∈ uhpInfCone δ :=
      eventually_inf_principal.mpr (Filter.eventually_comap.mpr
        (eventually_atTop.mpr ⟨1, fun y hy z hzim hz_cone ↦ ⟨hzim ▸ hy, hz_cone⟩⟩))
    have hdom : Tendsto (fun z : ℂ ↦ ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ∂μ)
        (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 (∫ _ : ℝ, (0 : ℂ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ 1 + (δ + 1) * |t|)
        ?_ ?_ ((integrable_const (1 : ℝ)).add (hmom.const_mul (δ + 1))) ?_
      · filter_upwards [hev] with z ⟨hz1, hz_cone⟩
        exact (Continuous.div (by fun_prop) (Complex.continuous_ofReal.sub continuous_const)
          fun t ↦ (uhpInfCone_tail_integrand_bound hδ hz_cone hz1 t).1).aestronglyMeasurable
      · filter_upwards [hev] with z ⟨hz1, hz_cone⟩
        exact ae_of_all _ fun t ↦ (uhpInfCone_tail_integrand_bound hδ hz_cone hz1 t).2
      · refine ae_of_all _ fun t ↦ tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            ((tendsto_const_nhds (x := 1 + t ^ 2)).div_atTop
              (tendsto_comap.mono_left inf_le_left))
        filter_upwards [hev] with z ⟨_, hz_cone⟩
        have hzim : 0 < z.im := (mem_uhpInfCone_iff.mp hz_cone).1
        have htz_ge : z.im ≤ ‖(t : ℂ) - z‖ := by
          calc z.im = |((t : ℂ) - z).im| := by simp [abs_of_nonneg hzim.le]
            _ ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t ^ 2)]
        exact div_le_div_of_nonneg_left (by positivity) hzim htz_ge
    simpa only [integral_zero] using hdom

/-- **First-moment `L^1` Herglotz criterion**:
if `f` is parabolic at `∞` with `Integrable (fun t: ℝ ↦ |t|) (uhpHerglotzMeasure f)` and
`‖τ‖ = 1`, then `uhpToDiscConj τ f ∈ C_A^2(τ)` with coefficients `c₁ = 1` and
`c₂ = -I * τ⁻¹ * (uhpHerglotzShift f - ∫ t, t ∂(uhpHerglotzMeasure f))`. -/
theorem IsParabolicAtInf.isAngularClassAt_two_uhpToDiscConj {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) (hmom : Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f))
    {τ : ℂ} (hτ : ‖τ‖ = 1) :
    let c : ℝ := uhpHerglotzShift f - ∫ t : ℝ, t ∂(uhpHerglotzMeasure f)
    IsAngularClassAt 2 (uhpToDiscConj τ f) τ ∧
      ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, uhpToDiscConj τ f w =
          τ + (1 : ℂ) * (w - τ) + ((-I * τ⁻¹ * (c : ℂ)) / 2) * (w - τ) ^ 2 + γ w) ∧
        HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ 2) τ 0 := by
  intro c
  let g := uhpToDiscConj τ f
  let c₂ : ℂ := -I * τ⁻¹ * (c : ℂ)
  let γ : ℂ → ℂ := fun w ↦ g w - τ - (1 : ℂ) * (w - τ) - (c₂ / 2) * (w - τ) ^ 2
  let tail : ℂ → ℂ := fun z ↦
    ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ∂(uhpHerglotzMeasure f)
  let H : ℂ → ℂ := fun z ↦
    (1 / (2 * I * τ)) *
      (((z + I) / (f z + I)) * tail z - ((c : ℂ) * ((c : ℂ) + tail z)) / (f z + I))
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    differentiableOn_uhpToDiscConj hτ hf.1.1 hf.1.2.1
  have hg_lim : HasNontangentialLimit g τ τ :=
    (isParabolicDiscAt_iff.mp ((isParabolicAtInf_iff_isParabolicDiscAt hτ hf.1.1 hf.1.2.1).mp
      hf)).2.2.2.hasNontangentialLimit
  have hγ_diff : DifferentiableOn ℂ γ (ball 0 1) := by
    have hpoly : DifferentiableOn ℂ
        (fun w : ℂ ↦ τ + (1 : ℂ) * (w - τ) + (c₂ / 2) * (w - τ) ^ 2) (ball 0 1) :=
      ((differentiableOn_const τ).add ((differentiableOn_const (1 : ℂ)).mul
        (differentiableOn_id.sub (differentiableOn_const τ)))).add
        ((differentiableOn_const (c₂ / 2)).mul
          ((differentiableOn_id.sub (differentiableOn_const τ)).pow 2))
    exact (hg_diff.sub hpoly).congr fun _ _ ↦ by simp only [Pi.sub_apply]; ring
  obtain ⟨htail_rep, htail_lim⟩ := uhpHerglotz_sub_eq_add_tail hf hmom
  have hH_lim : HasUHPInfNontangentialLimit H 0 := by
    intro δ hδ
    have hI_div : Tendsto (fun z : ℂ ↦ I / z) (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        ((tendsto_const_nhds.div_atTop (tendsto_norm_uhpInfCone δ)).congr
          fun z ↦ (norm_div I z).symm)
    have hratio : Tendsto (fun z : ℂ ↦ (z + I) / (f z + I))
        (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 1) := by
      have h1 : Tendsto (fun z : ℂ ↦ (1 + I / z) / (f z / z + I / z))
          (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 ((1 + 0) / (1 + 0))) :=
        ((tendsto_const_nhds (x := (1 : ℂ))).add hI_div).div
          ((hf.2.2 δ hδ).add hI_div) (by norm_num)
      rw [add_zero, div_self one_ne_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun z hz ↦
        (mem_uhpInfCone_iff.mp hz).1)] with z hz
      have hzim : 0 < z.im := hz
      have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hzim
      field_simp [hz0, TauCeti.add_I_ne_zero_of_im_nonneg (hf.1.2.1 hz).le]
    have hnorm_fI : Tendsto (fun z : ℂ ↦ ‖f z + I‖)
        (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) atTop := by
      rw [Filter.tendsto_atTop]; intro M
      filter_upwards [Filter.tendsto_atTop.mp (hf.1.tendsto_infty_nontangential hf.2.1 δ hδ)
        (M + 1)] with z hz
      have htri : ‖f z‖ ≤ ‖f z + I‖ + ‖I‖ := by simpa using norm_sub_le (f z + I) I
      rw [Complex.norm_I] at htri; linarith
    have hinv_fI : Tendsto (fun z : ℂ ↦ ((c : ℂ) * ((c : ℂ) + tail z)) / (f z + I))
        (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 0) := by
      have hnum := (tendsto_const_nhds (x := (c : ℂ))).mul
        ((tendsto_const_nhds (x := (c : ℂ))).add (htail_lim δ hδ))
      have hinv : Tendsto (fun z : ℂ ↦ (1 : ℂ) / (f z + I))
          (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          ((tendsto_const_nhds.div_atTop hnorm_fI).congr fun z ↦ (norm_div (1 : ℂ) (f z + I)).symm)
      have hmul := hnum.mul hinv; rw [mul_zero] at hmul; exact hmul.congr fun _ ↦ by ring
    have hfull := (tendsto_const_nhds (x := 1 / (2 * I * τ))).mul
      ((hratio.mul (htail_lim δ hδ)).sub hinv_fI)
    rw [mul_zero, sub_zero, mul_zero] at hfull; exact hfull.congr fun _ ↦ rfl
  have hc2_eq : c₂ / 2 = (c : ℂ) / (2 * I * τ) := by
    dsimp only [c₂]; field_simp [hτ0, Complex.I_ne_zero]; rw [I_sq]; ring
  have hγ_lim : HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ 2) τ 0 := by
    have hcomp_lim := (hasUHPInfNontangentialLimit_comp_cayleyToUHP_iff hτ H 0).mp hH_lim
    rw [hasNontangentialLimit_iff]; intro M hM
    refine (hasNontangentialLimit_iff.mp hcomp_lim M hM).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_ball := (mem_stolzRegion_iff.mp hw).1
    set z : ℂ := cayleyToUHP τ w
    have hz_uhp : z ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP hτ).mapsTo hw_ball
    have hzI_ne : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz_uhp.le
    have hfzI_ne : f z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (hf.1.2.1 hz_uhp).le
    have hw_sub : w - τ = -2 * I * τ / (z + I) := by
      rw [← uhpToDisc_cayleyToUHP hτ0 (sub_ne_zero.mp (sub_ne_zero_of_ball hτ hw_ball))]
      exact uhpToDisc_sub_eq hzI_ne
    have hgw_sub : g w - τ = -2 * I * τ / (f z + I) := by
      dsimp only [g]; rw [uhpToDiscConj_def]; exact uhpToDisc_sub_eq hfzI_ne
    have hfz_eq : f z = z + ((c : ℂ) + tail z) := by
      have hr := htail_rep z hz_uhp; dsimp only [c, tail] at hr ⊢; linear_combination hr
    rw [hfz_eq] at hfzI_ne; dsimp only [γ, H]; rw [hc2_eq, hgw_sub, hw_sub, hfz_eq]
    field_simp [hzI_ne, hfzI_ne, hτ0, Complex.I_ne_zero]; ring
  refine ⟨isAngularClassAt_two_iff.mpr ⟨hτ, hg_diff, hg_lim, 1, c₂, γ, hγ_diff, ?_, hγ_lim⟩,
    γ, hγ_diff, ?_, hγ_lim⟩ <;> exact fun _ _ ↦ by dsimp only [γ, c₂]; ring

end FirstMomentHerglotz

/-! ### Section 4: Converse Counterexample `f(z) = z + I` -/

section Counterexample

private noncomputable def cauchyDensity (t : ℝ) : ℝ := (Real.pi * (1 + t ^ 2))⁻¹

private noncomputable def cauchyMeasure : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (cauchyDensity t))

private lemma cauchyDensity_nonneg (t : ℝ) : 0 ≤ cauchyDensity t := by
  dsimp [cauchyDensity]; positivity

private lemma measurable_ofReal_cauchyDensity :
    Measurable (fun t : ℝ ↦ ENNReal.ofReal (cauchyDensity t)) := by
  dsimp [cauchyDensity]; fun_prop

private lemma isFiniteMeasure_cauchyMeasure : IsFiniteMeasure cauchyMeasure := by
  have hρ_int : Integrable cauchyDensity volume := by
    have heq : cauchyDensity = fun t : ℝ ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
      ext t; dsimp [cauchyDensity]; rw [mul_inv]
    rw [heq]; exact integrable_inv_one_add_sq.const_mul Real.pi⁻¹
  exact isFiniteMeasure_withDensity_ofReal hρ_int.hasFiniteIntegral

private lemma cauchyMeasure_ne_zero : cauchyMeasure ≠ 0 := fun h0 ↦ by
  have hlt : ∀ᵐ t ∂(volume : Measure ℝ), ENNReal.ofReal (cauchyDensity t) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint1 : ∫ _t : ℝ, (1 : ℝ) ∂cauchyMeasure = 1 := by
    rw [cauchyMeasure, integral_withDensity_eq_integral_toReal_smul measurable_ofReal_cauchyDensity
      hlt]
    have heq : (fun t : ℝ ↦ (ENNReal.ofReal (cauchyDensity t)).toReal • (1 : ℝ)) =
        fun t : ℝ ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
      ext t; rw [smul_eq_mul, mul_one, ENNReal.toReal_ofReal (cauchyDensity_nonneg t)]
      dsimp [cauchyDensity]; rw [mul_inv]
    rw [heq, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]
  rw [h0, integral_zero_measure] at hint1; exact zero_ne_one hint1

/-- Explicit Cayley conjugate at `τ = 1` of `f(z) = z + I`:
`uhpToDiscConj 1 (fun z ↦ z + I) w = (1 + w) / (3 - w)` on `ball 0 1`. -/
theorem uhpToDiscConj_one_add_I_eq :
    ∀ w ∈ ball (0 : ℂ) 1, uhpToDiscConj 1 (fun z ↦ z + I) w = (1 + w) / (3 - w) := by
  intro w hw
  have hw1 := rev_sub_ne_zero_of_ball norm_one hw
  have hw3 : (3 : ℂ) - w ≠ 0 := fun h ↦ by
    have hlt := mem_ball_zero_iff.mp hw; have heq : w = 3 := (sub_eq_zero.mp h).symm
    rw [heq] at hlt; norm_num at hlt
  have hsum : I * (1 + w) / (1 - w) + (I + I) = I * (3 - w) / (1 - w) := by
    field_simp [hw1]; ring
  have hnum : I * (1 + w) / (1 - w) + (I - I) = I * (1 + w) / (1 - w) := by ring
  rw [uhpToDiscConj_def, uhpToDisc_def, cayleyToUHP_def]
  simp only [one_mul, add_sub_assoc, add_assoc, hnum, hsum]; field_simp [hw1, hw3]

private lemma hasNontangentialLimit_of_continuousAt_eqOn {g h : ℂ → ℂ} {τ L : ℂ}
    (hcont : ContinuousAt h τ) (hval : h τ = L) (heq : ∀ w ∈ ball (0 : ℂ) 1, g w = h w) :
    HasNontangentialLimit g τ L := by
  rw [hasNontangentialLimit_iff]; intro M _
  refine ((hval ▸ hcont.tendsto).mono_left (nhdsWithin_le_nhds (s := stolzRegion τ M))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (heq w (mem_stolzRegion_iff.mp hw).1).symm

/-- `uhpToDiscConj 1 (fun z ↦ z + I)` belongs to `C_A^2(1)`. -/
theorem isAngularClassAt_two_uhpToDiscConj_add_I :
    IsAngularClassAt 2 (uhpToDiscConj 1 (fun z ↦ z + I)) 1 := by
  let g : ℂ → ℂ := uhpToDiscConj 1 (fun z ↦ z + I)
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := differentiableOn_uhpToDiscConj norm_one
    (differentiable_id.add_const I).differentiableOn fun z hz ↦ by
      have hzpos : 0 < z.im := hz; change 0 < (z + I).im; simpa using add_pos hzpos one_pos
  have hw3_ne : ∀ w ∈ ball (0 : ℂ) 1, (3 : ℂ) - w ≠ 0 := fun w hw h ↦ by
    have hlt := mem_ball_zero_iff.mp hw; have heq : w = 3 := (sub_eq_zero.mp h).symm
    rw [heq] at hlt; norm_num at hlt
  have hg_lim : HasNontangentialLimit g 1 1 := hasNontangentialLimit_of_continuousAt_eqOn
    ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
      (by norm_num)) (by norm_num) uhpToDiscConj_one_add_I_eq
  let γ : ℂ → ℂ := fun w ↦ g w - (1 + (w - 1) + (1 / 2 : ℂ) * (w - 1) ^ 2)
  have hγ_diff : DifferentiableOn ℂ γ (ball 0 1) :=
    hg_diff.sub (((differentiableOn_const (1 : ℂ)).add
      (differentiableOn_id.sub (differentiableOn_const 1))).add
      ((differentiableOn_const (1 / 2 : ℂ)).mul
        ((differentiableOn_id.sub (differentiableOn_const 1)).pow 2)))
  have hγ_lim : HasNontangentialLimit (fun w ↦ γ w / (w - 1) ^ 2) 1 0 :=
    hasNontangentialLimit_of_continuousAt_eqOn (h := fun w : ℂ ↦ (w - 1) / (2 * (3 - w)))
      ((continuousAt_id.sub continuousAt_const).div
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by norm_num))
      (by norm_num) fun w hw ↦ by
        dsimp only [γ, g]; rw [uhpToDiscConj_one_add_I_eq w hw]
        field_simp [sub_ne_zero_of_ball norm_one hw, hw3_ne w hw]; ring
  exact isAngularClassAt_two_iff.mpr ⟨norm_one, hg_diff, hg_lim, 1, 1, γ, hγ_diff,
    fun _ _ ↦ by dsimp only [γ]; ring, hγ_lim⟩

private lemma integral_nevanlinnaKernel_cauchy_pure_im {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, TauCeti.nevanlinnaKernel ((y : ℂ) * I) t ∂cauchyMeasure = I := by
  have _ : IsFiniteMeasure cauchyMeasure := isFiniteMeasure_cauchyMeasure
  have hz_uhp : (y : ℂ) * I ∈ upperHalfPlaneSet := by change 0 < ((y : ℂ) * I).im; simpa using hy
  have hint_ker := TauCeti.integrable_nevanlinnaKernel hz_uhp cauchyMeasure
  have hlt_top : ∀ᵐ t ∂(volume : Measure ℝ), ENNReal.ofReal (cauchyDensity t) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hdens_eq : (fun t : ℝ ↦ (ENNReal.ofReal (cauchyDensity t)).toReal •
      TauCeti.nevanlinnaKernel ((y : ℂ) * I) t) =
      fun t : ℝ ↦ cauchyDensity t • TauCeti.nevanlinnaKernel ((y : ℂ) * I) t := by
    ext t; rw [ENNReal.toReal_ofReal (cauchyDensity_nonneg t)]
  have hint_vol : Integrable
      (fun t : ℝ ↦ cauchyDensity t • TauCeti.nevanlinnaKernel ((y : ℂ) * I) t) volume := by
    rw [← hdens_eq]
    exact (integrable_withDensity_iff_integrable_smul' measurable_ofReal_cauchyDensity hlt_top).mp
      hint_ker
  let rePart : ℝ → ℝ := fun t ↦ t * (1 - y ^ 2) / (Real.pi * (t ^ 2 + y ^ 2) * (1 + t ^ 2))
  let imPart : ℝ → ℝ := fun t ↦ y / (Real.pi * (t ^ 2 + y ^ 2))
  have hsplit_fun : (fun t : ℝ ↦ cauchyDensity t • TauCeti.nevanlinnaKernel ((y : ℂ) * I) t) =
      fun t : ℝ ↦ (rePart t : ℂ) + (imPart t : ℂ) * I := by
    ext t
    have h1 : (t : ℂ) - (y : ℂ) * I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_sub, zero_im, neg_eq_zero] at him
      exact hy.ne' him
    have h3 : (t : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : 0 < t ^ 2 + y ^ 2).ne'
    have h4 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : 0 < 1 + t ^ 2).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [TauCeti.nevanlinnaKernel_def, Complex.real_smul]; dsimp only [cauchyDensity, rePart, imPart]
    push_cast; field_simp [h1, h3, h4, hpi]; ring_nf; rw [I_sq]; ring
  have hre_int : Integrable rePart volume := by
    refine (Complex.reCLM.integrable_comp hint_vol).congr (Eventually.of_forall fun t ↦ ?_)
    change (cauchyDensity t • TauCeti.nevanlinnaKernel ((y : ℂ) * I) t).re = rePart t
    rw [congrFun hsplit_fun t]; simp
  have him_eq : imPart = fun t : ℝ ↦ (Real.pi * y)⁻¹ * (1 + (y⁻¹ * t) ^ 2)⁻¹ := by
    ext t; dsimp [imPart]; field_simp [Real.pi_ne_zero, hy.ne']; ring
  have him_int : Integrable imPart volume := by
    rw [him_eq]
    exact (integrable_inv_one_add_mul_sq (inv_ne_zero hy.ne')).const_mul (Real.pi * y)⁻¹
  have hre_zero : ∫ t : ℝ, rePart t = 0 := by
    have hneg_comp := Measure.integral_comp_mul_left rePart (-1 : ℝ)
    simp only [neg_mul, one_mul] at hneg_comp; norm_num at hneg_comp
    have hodd : (fun t : ℝ ↦ rePart (-t)) = fun t : ℝ ↦ -rePart t := by
      ext t; dsimp [rePart]; ring
    rw [hodd, integral_neg] at hneg_comp; linarith
  have him_one : ∫ t : ℝ, imPart t = 1 := by
    rw [him_eq, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_inv, abs_of_pos hy]
    field_simp [Real.pi_ne_zero, hy.ne']
  rw [cauchyMeasure, integral_withDensity_eq_integral_toReal_smul measurable_ofReal_cauchyDensity
    hlt_top, hdens_eq, hsplit_fun]
  have hre_c : Integrable (fun t : ℝ ↦ (rePart t : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hre_int
  have him_c : Integrable (fun t : ℝ ↦ (imPart t : ℂ) * I) volume :=
    (Complex.ofRealCLM.integrable_comp him_int).mul_const I
  rw [integral_add hre_c him_c, integral_complex_ofReal, integral_mul_const,
    integral_complex_ofReal, hre_zero, him_one]
  simp

private lemma isPreconnected_upperHalfPlaneSet : IsPreconnected upperHalfPlaneSet := by
  have hconv : Convex ℝ upperHalfPlaneSet := by
    intro z hz w hw a b ha hb hab
    have hzp : 0 < z.im := hz; have hwp : 0 < w.im := hw
    change 0 < (a • z + b • w).im
    simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; rw [hab, one_mul, zero_mul, zero_add]; exact hwp
    · nlinarith [mul_pos ha_pos hzp, mul_nonneg hb hwp.le]
  exact hconv.isPreconnected

/-- **Herglotz characterization of `f(z) = z + I`**: `z ↦ z + I` is parabolic at `∞` with
Herglotz shift `0` and Cauchy Herglotz measure `dt / (π * (1 + t^2))`. -/
theorem uhpHerglotz_add_I :
    IsParabolicAtInf (fun z : ℂ ↦ z + I) ∧
      uhpHerglotzShift (fun z : ℂ ↦ z + I) = 0 ∧
      uhpHerglotzMeasure (fun z : ℂ ↦ z + I) =
        (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal ((Real.pi * (1 + t ^ 2))⁻¹)) := by
  have hfin : IsFiniteMeasure cauchyMeasure := isFiniteMeasure_cauchyMeasure
  have hker_eq : ∀ z ∈ upperHalfPlaneSet,
      ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂cauchyMeasure = I := by
    let F : ℂ → ℂ := fun z ↦ ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂cauchyMeasure
    have hF_an : AnalyticOnNhd ℂ F upperHalfPlaneSet :=
      (differentiableOn_integral_nevanlinnaKernel cauchyMeasure).analyticOnNhd
        isOpen_upperHalfPlaneSet
    have hfreq : ∃ᶠ z in 𝓝[≠] I, F z = I := by
      let a : ℕ → ℂ := fun n ↦ (((1 + (1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I)
      have ha_lim : Tendsto a atTop (𝓝[≠] I) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          simpa [a] using ((continuous_ofReal.tendsto 1).comp h1).mul_const I
        · intro h
          have him := congrArg Complex.im h
          simp only [a, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
            add_zero] at him
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      refine ha_lim.frequently (Eventually.of_forall fun n ↦ ?_).frequently
      exact integral_nevanlinnaKernel_cauchy_pure_im (by positivity)
    exact fun z hz ↦ hF_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      isPreconnected_upperHalfPlaneSet (by simp : I ∈ upperHalfPlaneSet) hfreq hz
  have hrep : ∀ z ∈ upperHalfPlaneSet,
      z + I = z + ((0 : ℝ) : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂cauchyMeasure :=
    fun z hz ↦ by rw [hker_eq z hz, Complex.ofReal_zero, add_zero]
  have hp : IsParabolicAtInf (fun z : ℂ ↦ z + I) :=
    isParabolicAtInf_iff_exists_herglotz.mpr
      ⟨0, cauchyMeasure, hfin, Or.inr cauchyMeasure_ne_zero, hrep⟩
  obtain ⟨hβ, hμ⟩ := hp.eq_uhpHerglotzShift_and_uhpHerglotzMeasure hrep
  exact ⟨hp, hβ.symm, hμ.symm⟩

/-- The Cauchy Herglotz measure of `f(z) = z + I` has infinite first moment:
`¬ Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure (fun z ↦ z + I))`. -/
theorem not_integrable_abs_uhpHerglotzMeasure_add_I :
    ¬ Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure (fun z ↦ z + I)) := by
  intro hint; rw [uhpHerglotz_add_I.2.2] at hint
  have hlt : ∀ᵐ t ∂(volume : Measure ℝ), ENNReal.ofReal (cauchyDensity t) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint_vol : Integrable (fun t : ℝ ↦ |t| * cauchyDensity t) volume :=
    ((integrable_withDensity_iff measurable_ofReal_cauchyDensity hlt).mp hint).congr
      (Eventually.of_forall fun t ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (cauchyDensity_nonneg t)])
  have hint_Ioi :
      IntegrableOn (fun t : ℝ ↦ 2 * Real.pi * (|t| * cauchyDensity t)) (Ioi (1 : ℝ)) :=
    (hint_vol.const_mul (2 * Real.pi)).integrableOn
  refine not_integrableOn_Ioi_inv (hint_Ioi.mono'
    ((continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (zero_lt_one.trans ht)).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_))
  have ht1 : 1 < t := ht; have ht0 : 0 < t := zero_lt_one.trans ht1
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht0.le), abs_of_pos ht0]
  dsimp only [cauchyDensity]
  have hpi : 0 < Real.pi := Real.pi_pos; have hden : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, mul_div_assoc', mul_comm (2 * Real.pi) t, ← mul_assoc,
    mul_comm Real.pi (1 + t ^ 2), mul_div_mul_right _ _ hpi.ne', inv_eq_one_div,
    div_le_div_iff₀ ht0 hden]
  nlinarith [sq_nonneg (t - 1)]

/-- Positive non-vacuity witness for `IsParabolicAtInf.isAngularClassAt_two_uhpToDiscConj`: for
any nonzero real translation `f(z) = z + β`, `uhpToDiscConj τ f` satisfies `C_A^2(τ)` with
coefficients `c₁ = 1` and `c₂ = -I * τ⁻¹ * β`. -/
theorem isAngularClassAt_two_uhpToDiscConj_add_real {β : ℝ} (hβ : β ≠ 0) {τ : ℂ}
    (hτ : ‖τ‖ = 1) :
    IsAngularClassAt 2 (uhpToDiscConj τ (fun z : ℂ ↦ z + (β : ℂ))) τ ∧
      ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1,
          uhpToDiscConj τ (fun z : ℂ ↦ z + (β : ℂ)) w =
            τ + (1 : ℂ) * (w - τ) + ((-I * τ⁻¹ * (β : ℂ)) / 2) * (w - τ) ^ 2 + γ w) ∧
        HasNontangentialLimit (fun w ↦ γ w / (w - τ) ^ 2) τ 0 := by
  obtain ⟨hp, hshift, hmeas⟩ := isParabolicAtInf_add_real hβ
  have hmom : Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure (fun z : ℂ ↦ z + (β : ℂ))) := by
    rw [hmeas]; exact integrable_zero_measure
  have hres := hp.isAngularClassAt_two_uhpToDiscConj hmom hτ
  rwa [hshift, hmeas, integral_zero_measure, sub_zero] at hres

end Counterexample

end Complex
