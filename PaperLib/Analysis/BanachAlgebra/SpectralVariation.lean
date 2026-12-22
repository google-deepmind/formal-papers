/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Algebra.Jacobson
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.Topology.Algebra.Ring.MaximalIdeals

/-!
# Spectral Variation, Vesentini Maximum Principle, and Zemánek's Radical Theorem

Foundational spectral-variation and Jacobson-radical theory for complex unital Banach algebras:
upper semicontinuity of `gelfandRadius` and `spectralRadius ℂ`, the Vesentini maximum principle,
Liouville's spectral theorem, unit and quasinilpotent characterizations of `Ring.jacobson`,
the Gelfand–Mazur Schur lemma and Jacobson density on `A ⧸ M`, Zemánek's characterization of the
radical, and concrete witnesses on `ℂ`, `TrivSqZeroExt ℂ ℂ`, and `Matrix (Fin 2) (Fin 2) ℂ`.

## Main declarations

* `BanachAlgebra.gelfandRadius_eq_iInf_norm_pow`,
  `BanachAlgebra.upperSemicontinuous_gelfandRadius`,
  `BanachAlgebra.upperSemicontinuous_spectralRadius`.
* `BanachAlgebra.gelfandRadius_le_of_forall_mem_frontier_le`,
  `BanachAlgebra.spectralRadius_le_of_forall_mem_frontier_le`.
* `BanachAlgebra.gelfandRadius_eq_of_differentiable_of_le`,
  `BanachAlgebra.spectralRadius_eq_of_differentiable_of_le`.
* `BanachAlgebra.mem_jacobson_iff_forall_isQuasinilpotent_mul`,
  `BanachAlgebra.mem_jacobson_iff_forall_isUnit_add`.
* `BanachAlgebra.exists_smul_eq_of_isMaximal`,
  `BanachAlgebra.exists_sub_algebraMap_mem_of_mul_mem_isMaximal`,
  `BanachAlgebra.exists_smul_eq_of_linearIndependent_quotient`,
  `BanachAlgebra.exists_smul_eq_zero_and_eq_of_linearIndependent_quotient`.
* `BanachAlgebra.mem_jacobson_iff_forall_isQuasinilpotent_add`.
* `BanachAlgebra.mem_jacobson_complex_iff`, `BanachAlgebra.inr_one_mem_jacobson_trivSqZeroExt`,
  `BanachAlgebra.exists_isQuasinilpotent_notMem_jacobson_matrix_fin_two`.

## References

* Francois Schulz, *Banach algebra mappings preserving the invertibility of linear pencils*,
  arXiv:2402.03950 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace BanachAlgebra

/-! ### 1. Upper semicontinuity of the Gelfand and spectral radii -/

section UpperSemicontinuity

/-- The Gelfand radius of an element `a` in a seminormed ring equals the infimum
`⨅ n : ℕ+, ‖a ^ n‖ ^ (1 / n)`. -/
theorem gelfandRadius_eq_iInf_norm_pow {A : Type*} [SeminormedRing A] (a : A) :
    gelfandRadius a = ⨅ n : ℕ+, ‖a ^ (n : ℕ)‖ ^ (n : ℝ)⁻¹ := by
  have hbdd : BddBelow (Set.range fun n : ℕ+ ↦ ‖a ^ (n : ℕ)‖ ^ (n : ℝ)⁻¹) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  exact le_antisymm (le_ciInf fun n ↦ gelfandRadius_le_norm_pow a n.ne_zero)
    (ge_of_tendsto' (tendsto_gelfandRadius' a) fun n ↦ ciInf_le hbdd n)

/-- The Gelfand radius `a ↦ gelfandRadius a` is upper semicontinuous on any seminormed ring. -/
theorem upperSemicontinuous_gelfandRadius {A : Type*} [SeminormedRing A] :
    UpperSemicontinuous (gelfandRadius : A → ℝ) := by
  rw [show (gelfandRadius : A → ℝ) = fun a ↦ ⨅ n : ℕ+, ‖a ^ (n : ℕ)‖ ^ (n : ℝ)⁻¹ from
    funext gelfandRadius_eq_iInf_norm_pow]
  refine upperSemicontinuous_ciInf (fun a ↦ ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩) fun n ↦ ?_
  have hc : Continuous (fun a : A ↦ ‖a ^ (n : ℕ)‖ ^ (n : ℝ)⁻¹) :=
    ((continuous_pow (n : ℕ)).norm).rpow_const fun _ ↦ Or.inr (by positivity)
  exact hc.upperSemicontinuous

/-- The spectral radius `a ↦ spectralRadius ℂ a` is upper semicontinuous on any complex Banach
algebra. -/
theorem upperSemicontinuous_spectralRadius {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] :
    UpperSemicontinuous (spectralRadius ℂ : A → ℝ≥0∞) := by
  intro a y hy
  induction y with
  | top =>
    exact Eventually.of_forall fun b ↦ (spectralRadius_le_eNorm ℂ b).trans_lt ENNReal.coe_lt_top
  | coe r =>
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal] at hy
    have hr : 0 < (r : ℝ) := by
      by_contra h; rw [ENNReal.ofReal_of_nonpos (le_of_not_gt h)] at hy; exact not_lt_zero hy
    filter_upwards [upperSemicontinuous_gelfandRadius a (r : ℝ)
      ((ENNReal.ofReal_lt_ofReal_iff hr).mp hy)] with b hb
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hb

end UpperSemicontinuity

/-! ### 2. Vesentini maximum principle -/

section Vesentini

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **Vesentini maximum principle** (real-valued Gelfand radius form): if `f : ℂ → A` is
continuous on `closure U` and holomorphic on a bounded set `U ⊆ ℂ`, and `gelfandRadius (f z) ≤ M`
on `frontier U` for a nonnegative `M`, then `gelfandRadius (f z) ≤ M` on all of `closure U`. -/
theorem gelfandRadius_le_of_forall_mem_frontier_le {f : ℂ → A} {U : Set ℂ}
    (hU : Bornology.IsBounded U) (hf : DiffContOnCl ℂ f U) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z ∈ frontier U, gelfandRadius (f z) ≤ M) {z : ℂ} (hz : z ∈ closure U) :
    gelfandRadius (f z) ≤ M := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set R : ℝ := M + ε
  have hR : 0 < R := by linarith
  have hcov : ∀ w : frontier U, ∃ n : ℕ+, ∃ V : Set ℂ, IsOpen V ∧ w.val ∈ V ∧
      ∀ ζ ∈ V ∩ closure U, ‖f ζ ^ (n : ℕ)‖ < R ^ (n : ℕ) := by
    intro w
    have hlt : gelfandRadius (f w.val) < R := (hb w.val w.property).trans_lt (by linarith)
    obtain ⟨n, hn⟩ := ((tendsto_gelfandRadius' (f w.val)).eventually (gt_mem_nhds hlt)).exists
    have hpow_lt : ‖f w.val ^ (n : ℕ)‖ < R ^ (n : ℕ) := by
      have hpos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
      have h1 := Real.rpow_lt_rpow (by positivity) hn hpos
      rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hpos.ne', Real.rpow_one,
        Real.rpow_natCast] at h1
    have hev := (((hf.continuousOn.pow (n : ℕ)).norm).continuousWithinAt
      (frontier_subset_closure w.property)).eventually (gt_mem_nhds hpow_lt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    exact ⟨n, Metric.ball w.val δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
      fun ζ hζ ↦ hball hζ.1 hζ.2⟩
  choose n_of V hV_open hV_mem hV_lt using hcov
  have hK : IsCompact (frontier U) :=
    hU.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV_open
    (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hV_mem ⟨w, hw⟩⟩)
  set N : ℕ := max 1 (s.lcm fun w ↦ (n_of w : ℕ))
  have hN_ne : N ≠ 0 := by positivity
  have hfront_pow : ∀ w ∈ frontier U, ‖f w ^ N‖ ≤ R ^ N := by
    intro w hw
    have hw' := hs hw; simp only [Set.mem_iUnion] at hw'
    obtain ⟨u, hu_mem, hwV⟩ := hw'
    have hlcm_pos : 0 < s.lcm fun x ↦ (n_of x : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ by
      obtain ⟨x, _, hx0⟩ := Finset.lcm_eq_zero_iff.mp h0; exact (n_of x).ne_zero hx0
    have hN_eq : N = s.lcm fun x ↦ (n_of x : ℕ) := max_eq_right (Nat.succ_le_of_lt hlcm_pos)
    obtain ⟨q, hq⟩ : (n_of u : ℕ) ∣ N := hN_eq ▸ Finset.dvd_lcm hu_mem
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ hN_ne (by simp [hq, hq0])
    rw [hq, pow_mul, pow_mul]
    exact (norm_pow_le' _ hq_pos).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hV_lt u w ⟨hwV, frontier_subset_closure hw⟩).le q)
  have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le hU
    ⟨hf.differentiableOn.pow N, hf.continuousOn.pow N⟩ hfront_pow hz
  calc gelfandRadius (f z) ≤ ‖f z ^ N‖ ^ (N : ℝ)⁻¹ := gelfandRadius_le_norm_pow (f z) hN_ne
    _ ≤ (R ^ N) ^ (N : ℝ)⁻¹ := Real.rpow_le_rpow (norm_nonneg _) hbound (by positivity)
    _ = R := Real.pow_rpow_inv_natCast hR.le hN_ne

/-- **Vesentini maximum principle**: if `f : ℂ → A` is continuous on `closure U` and holomorphic
on a bounded set `U ⊆ ℂ`, and `spectralRadius ℂ (f z) ≤ M` on `frontier U`, then
`spectralRadius ℂ (f z) ≤ M` on all of `closure U`. -/
theorem spectralRadius_le_of_forall_mem_frontier_le [CompleteSpace A] {f : ℂ → A} {U : Set ℂ}
    (hU : Bornology.IsBounded U) (hf : DiffContOnCl ℂ f U) {M : ℝ≥0}
    (hb : ∀ z ∈ frontier U, spectralRadius ℂ (f z) ≤ M) {z : ℂ} (hz : z ∈ closure U) :
    spectralRadius ℂ (f z) ≤ M := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff M.coe_nonneg]
  refine gelfandRadius_le_of_forall_mem_frontier_le hU hf M.coe_nonneg (fun w hw ↦ ?_) hz
  have hbw := hb w hw
  rwa [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff M.coe_nonneg] at hbw

end Vesentini

/-! ### 3. Liouville's spectral theorem -/

section Liouville

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

private lemma gelfandRadius_le_zero_of_differentiable_of_le {f : ℂ → A} (hf : Differentiable ℂ f)
    {M : ℝ} (hM : ∀ z, gelfandRadius (f z) ≤ M) (w : ℂ) :
    gelfandRadius (f w) ≤ gelfandRadius (f 0) := by
  rcases eq_or_ne w 0 with rfl | hw; · exact le_rfl
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set L : ℝ := gelfandRadius (f 0) + ε
  have hL : 0 < L := by linarith [gelfandRadius_nonneg (f 0)]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp <|
    hf.continuous.continuousAt.eventually (upperSemicontinuous_gelfandRadius (f 0) L (by linarith))
  set r : ℝ := min (δ / 2) (‖w‖ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hw_pos)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_lt_w : r < ‖w‖ := (min_le_right _ _).trans_lt (half_lt_self hw_pos)
  have hstep : ∀ k : ℕ, k ≠ 0 → gelfandRadius (f w) ≤ (‖w‖ / r) ^ (k : ℝ)⁻¹ * L := by
    intro k hk
    set R : ℝ := max (‖w‖ + 1) (r * (M / L) ^ k + 1)
    have hR_gt_w : ‖w‖ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR_pos : 0 < R := hw_pos.trans hR_gt_w
    have hR_ge : r * (M / L) ^ k ≤ R := le_trans (by linarith) (le_max_right _ _)
    set U : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}
    have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have hU_bdd : Bornology.IsBounded U :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)).subset fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hz.2
    have hU_cl : closure U ⊆ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
      closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
    let g : ℂ → A := fun z ↦ z⁻¹ • (f z) ^ k
    have hg_diff : DiffContOnCl ℂ g U := by
      have hdiff_cl : DifferentiableOn ℂ g (closure U) := fun z hz ↦
        ((differentiableAt_id.inv (norm_pos_iff.mp (hr_pos.trans_le (hU_cl hz).1))).smul
          ((hf z).pow k)).differentiableWithinAt
      exact ⟨hdiff_cl.mono subset_closure, hdiff_cl.continuousOn⟩
    have hg_front : ∀ z ∈ frontier U, gelfandRadius (g z) ≤ r⁻¹ * L ^ k := by
      intro z hz
      have hcl := hU_cl (frontier_subset_closure hz)
      have hnot : ¬(r < ‖z‖ ∧ ‖z‖ < R) := by rw [frontier, hU_open.interior_eq] at hz; exact hz.2
      simp only [g, gelfandRadius_smul, norm_inv, gelfandRadius_pow_of_ne_zero _ hk]
      have hcase : ‖z‖ = r ∨ ‖z‖ = R := by
        by_contra h; push Not at h
        exact hnot ⟨lt_of_le_of_ne hcl.1 (Ne.symm h.1), lt_of_le_of_ne hcl.2 h.2⟩
      rcases hcase with hzr | hzR
      · rw [hzr]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gelfandRadius_nonneg _)
          (hball (by simpa [dist_zero_right, hzr] using hr_lt_δ)).le k) (by positivity)
      · rw [hzR]
        refine (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (gelfandRadius_nonneg _) (hM z) k) (by positivity)).trans ?_
        rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hR_pos hr_pos]
        have hmul := mul_le_mul_of_nonneg_right hR_ge (pow_nonneg hL.le k)
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero k hL.ne')] at hmul
        linarith
    have hgw := gelfandRadius_le_of_forall_mem_frontier_le hU_bdd hg_diff (by positivity)
      hg_front (subset_closure ⟨hr_lt_w, hR_gt_w⟩)
    simp only [g, gelfandRadius_smul, norm_inv, gelfandRadius_pow_of_ne_zero _ hk] at hgw
    have hpow : gelfandRadius (f w) ^ k ≤ (‖w‖ / r) * L ^ k := by
      have hmul := mul_le_mul_of_nonneg_left hgw hw_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul, ← mul_assoc, ← div_eq_mul_inv] at hmul
    calc gelfandRadius (f w) = (gelfandRadius (f w) ^ k) ^ (k : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (gelfandRadius_nonneg _) hk).symm
      _ ≤ ((‖w‖ / r) * L ^ k) ^ (k : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hpow (by positivity)
      _ = (‖w‖ / r) ^ (k : ℝ)⁻¹ * (L ^ k) ^ (k : ℝ)⁻¹ :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (‖w‖ / r) ^ (k : ℝ)⁻¹ * L := by rw [Real.pow_rpow_inv_natCast hL.le hk]
  have hlim : Tendsto (fun k : ℕ ↦ (‖w‖ / r) ^ (k : ℝ)⁻¹ * L) atTop (𝓝 L) := by
    simpa using (((Real.continuous_const_rpow (div_pos hw_pos hr_pos).ne').tendsto' 0 1
      (Real.rpow_zero _)).comp tendsto_inv_atTop_nhds_zero_nat).mul_const L
  exact ge_of_tendsto hlim ((eventually_ne_atTop 0).mono hstep)

/-- **Liouville's spectral theorem** (Gelfand radius form): if `f : ℂ → A` is entire and
`z ↦ gelfandRadius (f z)` is globally bounded above, then `z ↦ gelfandRadius (f z)` is constant. -/
theorem gelfandRadius_eq_of_differentiable_of_le {f : ℂ → A} (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ z, gelfandRadius (f z) ≤ M) (z w : ℂ) :
    gelfandRadius (f z) = gelfandRadius (f w) := by
  have hle : ∀ a b : ℂ, gelfandRadius (f a) ≤ gelfandRadius (f b) := fun a b ↦ by
    simpa using gelfandRadius_le_zero_of_differentiable_of_le
      (hf.comp (differentiable_id.add_const b)) (fun ζ ↦ hM (ζ + b)) (a - b)
  exact le_antisymm (hle z w) (hle w z)

/-- **Liouville's spectral theorem**: if `f : ℂ → A` is entire and `spectralRadius ℂ (f z) ≤ M`
for all `z : ℂ`, then `z ↦ spectralRadius ℂ (f z)` is constant. -/
theorem spectralRadius_eq_of_differentiable_of_le [CompleteSpace A] {f : ℂ → A}
    (hf : Differentiable ℂ f) {M : ℝ≥0} (hM : ∀ z, spectralRadius ℂ (f z) ≤ M) (z w : ℂ) :
    spectralRadius ℂ (f z) = spectralRadius ℂ (f w) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius]
  congr 1
  refine gelfandRadius_eq_of_differentiable_of_le (M := (M : ℝ)) hf (fun ζ ↦ ?_) z w
  have hζ := hM ζ
  rwa [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff M.coe_nonneg] at hζ

end Liouville

/-! ### 4. Radical-spectrum and radical-invertibility characterizations -/

section RadicalCharacterizations

section BanachRadical

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- In a complex Banach algebra, `x ∈ Ring.jacobson A` if and only if `y * x` is quasinilpotent
for every `y : A`. -/
theorem mem_jacobson_iff_forall_isQuasinilpotent_mul {x : A} :
    x ∈ Ring.jacobson A ↔ ∀ y : A, IsQuasinilpotent (y * x) := by
  simp_rw [TauCeti.Ring.mem_jacobson_iff_forall_gelfandRadius_mul_eq_zero, isQuasinilpotent_iff]

/-- In a complex Banach algebra, `x ∈ Ring.jacobson A` if and only if `x + y` is a unit whenever
`y` is a unit. -/
theorem mem_jacobson_iff_forall_isUnit_add {x : A} :
    x ∈ Ring.jacobson A ↔ ∀ y : A, IsUnit y → IsUnit (x + y) := by
  constructor
  · intro hx y hy
    rw [add_comm]
    exact (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson hx).mpr hy
  · intro hx
    have hunit_qn : ∀ u : Aˣ, IsQuasinilpotent ((u : A) * x) := fun u ↦
      isQuasinilpotent_iff_spectrum_subset_singleton_zero.mpr fun c hc ↦ by
        by_contra hc0
        rw [spectrum.mem_iff] at hc
        apply hc
        have hfac : algebraMap ℂ A c - (u : A) * x =
            (-(u : A)) * (x + algebraMap ℂ A (-c) * (↑u⁻¹ : A)) := by
          rw [neg_mul, mul_add, neg_add, ← mul_assoc, ← Algebra.commutes, mul_assoc, Units.mul_inv,
            mul_one, map_neg, neg_neg, sub_eq_neg_add]
        rw [hfac]
        exact u.isUnit.neg.mul (hx _
          (((Units.mk0 (-c) (neg_ne_zero.mpr hc0)).isUnit.map (algebraMap ℂ A)).mul u⁻¹.isUnit))
    rw [mem_jacobson_iff_forall_isQuasinilpotent_mul]
    intro w
    rw [isQuasinilpotent_iff]
    let f : ℂ → A := fun z ↦ (algebraMap ℂ A z + w) * x
    let R : ℝ := ‖w‖ + 1
    have hR : 0 < R := by positivity
    have hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) :=
      (((Algebra.linearMap ℂ A).toContinuousLinearMap.differentiable.add_const w).mul_const x
        ).diffContOnCl
    have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R), gelfandRadius (f z) ≤ 0 := by
      intro z hz
      have hz_norm : ‖z‖ = R := by
        simpa [Metric.mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hz_norm.symm ▸ hR)
      have hsub_lt : ‖(-z⁻¹) • w‖ < 1 := by
        rw [norm_smul, norm_neg, norm_inv, hz_norm, inv_mul_lt_iff₀ hR, mul_one]; linarith
      have hzw_unit : IsUnit (algebraMap ℂ A z + w) := by
        have hfac : algebraMap ℂ A z + w = algebraMap ℂ A z * (1 - (-z⁻¹) • w) := by
          rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_neg, mul_inv_cancel₀ hz0,
            neg_smul, one_smul, sub_neg_eq_add]
        rw [hfac]
        exact ((Units.mk0 z hz0).isUnit.map (algebraMap ℂ A)).mul (Units.oneSub _ hsub_lt).isUnit
      obtain ⟨u, hu⟩ := hzw_unit
      rw [isQuasinilpotent_iff.mp (show IsQuasinilpotent (f z) by simpa [f, hu] using hunit_qn u)]
    have hle := gelfandRadius_le_of_forall_mem_frontier_le Metric.isBounded_ball hf le_rfl
      hfront (subset_closure (Metric.mem_ball_self hR))
    exact le_antisymm (by simpa [f] using hle) (gelfandRadius_nonneg _)

end BanachRadical

end RadicalCharacterizations

/-! ### 5. Maximal left ideals, Gelfand–Mazur Schur lemma, and Jacobson density -/

section MaximalIdealsAndDensity

private lemma norm_quotient_le_of_mk {A : Type*} [NormedRing A] {M : Ideal A}
    (f : A ⧸ M → A ⧸ M) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ r : A, ‖f (Submodule.Quotient.mk r)‖ ≤ C * ‖r‖) (x : A ⧸ M) :
    ‖f x‖ ≤ C * ‖x‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · rcases Submodule.Quotient.mk_surjective M x with ⟨r, rfl⟩
    linarith [hf r, norm_nonneg (f (Submodule.Quotient.mk r))]
  obtain ⟨r, rfl, hr⟩ := Submodule.Quotient.norm_mk_lt (S := M) x (div_pos hε hCpos)
  calc ‖f (Submodule.Quotient.mk r)‖ ≤ C * ‖r‖ := hf r
    _ ≤ C * (‖(Submodule.Quotient.mk r : A ⧸ M)‖ + ε / C) :=
        mul_le_mul_of_nonneg_left hr.le hCpos.le
    _ = C * ‖(Submodule.Quotient.mk r : A ⧸ M)‖ + ε := by
        rw [mul_add, mul_div_cancel₀ _ hCpos.ne']

section ComplexMaximalIdeal

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private noncomputable def endToCLM {M : Ideal A}
    (φ : Module.End A (A ⧸ M)) : (A ⧸ M) →L[ℂ] (A ⧸ M) := by
  let b : A := Quotient.out (φ (Submodule.Quotient.mk (1 : A)))
  have hφ_mk : ∀ a : A, φ (Submodule.Quotient.mk a) = Submodule.Quotient.mk (a * b) := fun a ↦ by
    have h1 : (Submodule.Quotient.mk a : A ⧸ M) = a • Submodule.Quotient.mk (1 : A) := by
      change Submodule.Quotient.mk a = Submodule.Quotient.mk (a * 1); rw [mul_one]
    rw [h1, map_smul, ← Quotient.out_eq (φ (Submodule.Quotient.mk (1 : A)))]; rfl
  let φℂ : (A ⧸ M) →ₗ[ℂ] (A ⧸ M) :=
    { toFun := φ, map_add' := φ.map_add,
      map_smul' := fun c x ↦ by
        change φ (c • x) = c • φ x; rw [← algebraMap_smul A c x, map_smul, algebraMap_smul] }
  refine φℂ.mkContinuous ‖b‖ (norm_quotient_le_of_mk φ ‖b‖ (norm_nonneg b) fun r ↦ ?_)
  rw [hφ_mk, mul_comm]
  exact (Submodule.Quotient.norm_mk_le M (r * b)).trans (norm_mul_le r b)

/-- **Gelfand–Mazur Schur lemma** for maximal left ideals of a complex Banach algebra: every
`A`-linear endomorphism of `A ⧸ M` is scalar multiplication by some `c : ℂ`. -/
theorem exists_smul_eq_of_isMaximal {M : Ideal A} (hM : M.IsMaximal)
    (φ : Module.End A (A ⧸ M)) : ∃ c : ℂ, ∀ x : A ⧸ M, φ x = c • x := by
  have hclosed : IsClosed (M : Set A) := Ideal.isClosed_of_isMaximal_of_isOpen_isUnit Units.isOpen M
  have hsimple : IsSimpleModule A (A ⧸ M) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
  let S : Subalgebra ℂ ((A ⧸ M) →L[ℂ] (A ⧸ M)) :=
    { carrier := {T | ∀ (a : A) (x : A ⧸ M), T (a • x) = a • T x}
      mul_mem' := fun {T₁ T₂} hT₁ hT₂ a x ↦ by
        change T₁ (T₂ (a • x)) = a • T₁ (T₂ x); rw [hT₂, hT₁]
      one_mem' := fun _ _ ↦ rfl
      add_mem' := fun {T₁ T₂} hT₁ hT₂ a x ↦ by
        change T₁ (a • x) + T₂ (a • x) = a • (T₁ x + T₂ x); rw [hT₁, hT₂, smul_add]
      zero_mem' := fun a _ ↦ by change (0 : A ⧸ M) = a • 0; rw [smul_zero]
      algebraMap_mem' := fun c a x ↦ by change c • (a • x) = a • (c • x); rw [smul_comm] }
  have hS_closed : IsClosed (S : Set ((A ⧸ M) →L[ℂ] (A ⧸ M))) := by
    have hsmul_cont : ∀ a : A, Continuous (fun x : A ⧸ M ↦ a • x) := fun a ↦
      (LinearMap.mkContinuous
        ({ toFun := fun x : A ⧸ M ↦ a • x, map_add' := smul_add a,
           map_smul' := fun c x ↦ smul_comm a c x } : (A ⧸ M) →ₗ[ℂ] (A ⧸ M))
        ‖a‖ (norm_quotient_le_of_mk (a • ·) ‖a‖ (norm_nonneg a) fun r ↦
          (Submodule.Quotient.norm_mk_le M (a * r)).trans (norm_mul_le a r))).continuous
    have hset : (S : Set ((A ⧸ M) →L[ℂ] (A ⧸ M))) =
        ⋂ a : A, ⋂ x : A ⧸ M, {T | T (a • x) = a • T x} := by
      ext T; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
    rw [hset]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun x ↦
      isClosed_eq (ContinuousLinearMap.apply ℂ (A ⧸ M) (a • x)).continuous
        ((hsmul_cont a).comp (ContinuousLinearMap.apply ℂ (A ⧸ M) x).continuous)
  have hS_complete : CompleteSpace S := hS_closed.completeSpace_coe
  have hS_nontriv : Nontrivial S := ⟨⟨1, 0, fun h ↦ by
    have h1 : (Submodule.Quotient.mk (1 : A) : A ⧸ M) = 0 :=
      congrArg (fun T : S ↦ T.val (Submodule.Quotient.mk 1)) h
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr ((Submodule.Quotient.mk_eq_zero M).mp h1))⟩⟩
  have hS_div : ∀ {T : S}, IsUnit T ↔ T ≠ 0 := fun {T} ↦ ⟨IsUnit.ne_zero, fun hT0 ↦ by
    let ψ : Module.End A (A ⧸ M) := ⟨⟨T.val, T.val.map_add⟩, T.property⟩
    have hψ0 : ψ ≠ 0 := fun h ↦ hT0 <| Subtype.ext <| ContinuousLinearMap.ext fun x ↦
      congrArg (fun f : Module.End A (A ⧸ M) ↦ f x) h
    let eψ := LinearEquiv.ofBijective ψ (LinearMap.bijective_of_ne_zero hψ0)
    let Tinv : S := ⟨endToCLM eψ.symm.toLinearMap, fun a x ↦ eψ.symm.map_smul a x⟩
    exact ⟨⟨T, Tinv, Subtype.ext <| ContinuousLinearMap.ext eψ.apply_symm_apply,
      Subtype.ext <| ContinuousLinearMap.ext eψ.symm_apply_apply⟩, rfl⟩⟩
  let eGM : ℂ ≃ₐ[ℂ] S := NormedRing.algEquivComplexOfComplete hS_div
  let Tφ : S := ⟨endToCLM φ, fun a x ↦ φ.map_smul a x⟩
  exact ⟨eGM.symm Tφ, fun x ↦ (congrArg (fun T : S ↦ T.val x) (eGM.apply_symm_apply Tφ)).symm⟩

/-- Idealizer form of the Gelfand–Mazur Schur lemma: if `M` is a maximal left ideal of a complex
Banach algebra `A` and `b : A` satisfies `m * b ∈ M` for all `m ∈ M`, then
`b - algebraMap ℂ A c ∈ M` for some `c : ℂ`. -/
theorem exists_sub_algebraMap_mem_of_mul_mem_isMaximal {M : Ideal A} (hM : M.IsMaximal)
    {b : A} (hb : ∀ m ∈ M, m * b ∈ M) : ∃ c : ℂ, b - algebraMap ℂ A c ∈ M := by
  let φ : Module.End A (A ⧸ M) :=
    M.liftQ (M.mkQ.comp (LinearMap.mulRight A b)) fun m hm ↦ by
      simp [Submodule.Quotient.mk_eq_zero, hb m hm]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_isMaximal hM φ
  refine ⟨c, (Submodule.Quotient.eq M).mp ?_⟩
  have h1 := hc (Submodule.Quotient.mk 1)
  have hlhs : φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk b := by
    change Submodule.Quotient.mk (1 * b) = Submodule.Quotient.mk b; rw [one_mul]
  have hrhs : c • (Submodule.Quotient.mk (1 : A) : A ⧸ M) =
      Submodule.Quotient.mk (algebraMap ℂ A c) := by
    change Submodule.Quotient.mk (c • (1 : A)) = Submodule.Quotient.mk (algebraMap ℂ A c)
    rw [Algebra.smul_def, mul_one]
  rwa [hlhs, hrhs] at h1

/-- **Finite-set Jacobson density** on `A ⧸ M`: for any maximal left ideal `M` of a complex
Banach algebra `A`, any finite `ℂ`-linearly independent family `v : ι → A ⧸ M`, and any target
family `w : ι → A ⧸ M`, there exists `c : A` with `c • v i = w i` for all `i`. -/
theorem exists_smul_eq_of_linearIndependent_quotient {M : Ideal A} (hM : M.IsMaximal)
    {ι : Type*} [Finite ι] {v : ι → A ⧸ M} (hv : LinearIndependent ℂ v) (w : ι → A ⧸ M) :
    ∃ c : A, ∀ i, c • v i = w i := by
  classical
  have := Fintype.ofFinite ι
  have hsimple : IsSimpleModule A (A ⧸ M) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
  let W : Submodule ℂ (A ⧸ M) := Submodule.span ℂ (Set.range v)
  let b : Module.Basis ι ℂ W := Module.Basis.span hv
  obtain ⟨T, hWT⟩ := Submodule.exists_isCompl W
  let g : (A ⧸ M) →ₗ[ℂ] (A ⧸ M) := (b.constr ℂ w).comp (W.projectionOnto T hWT)
  have hgv : ∀ i : ι, g (v i) = w i := fun i ↦ by
    have hbi : (b i : A ⧸ M) = v i := congrArg Subtype.val (Module.Basis.span_apply hv i)
    change (b.constr ℂ w) (W.projectionOnto T hWT (v i)) = w i
    rw [← hbi, Submodule.projectionOnto_apply_left hWT, Module.Basis.constr_basis]
  let f : Module.End (Module.End A (A ⧸ M)) (A ⧸ M) :=
    { toFun := g, map_add' := g.map_add,
      map_smul' := fun φ x ↦ by
        obtain ⟨c, hc⟩ := exists_smul_eq_of_isMaximal hM φ
        change g (φ x) = φ (g x); rw [hc x, hc (g x), g.map_smul] }
  obtain ⟨c, hc⟩ := jacobson_density (R := A) (M := A ⧸ M) f (Finset.univ.image v)
  exact ⟨c, fun i ↦ (hc (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))).symm.trans (hgv i)⟩

/-- **Two-vector Jacobson density** on `A ⧸ M`: if `M` is a maximal left ideal of a complex Banach
algebra `A` and `v₁, v₂ : A ⧸ M` are `ℂ`-linearly independent, then there exists `c : A` with
`c • v₁ = 0` and `c • v₂ = v₁`. -/
theorem exists_smul_eq_zero_and_eq_of_linearIndependent_quotient {M : Ideal A} (hM : M.IsMaximal)
    {v₁ v₂ : A ⧸ M} (hv : LinearIndependent ℂ ![v₁, v₂]) :
    ∃ c : A, c • v₁ = 0 ∧ c • v₂ = v₁ := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_linearIndependent_quotient hM hv ![0, v₁]
  exact ⟨c, hc 0, hc 1⟩

end ComplexMaximalIdeal

end MaximalIdealsAndDensity

/-! ### 6. Zemánek's characterization of the Jacobson radical -/

section Zemanek

private lemma mem_spectrum_of_sub_mem_isMaximal {A : Type*} [Ring A] [Algebra ℂ A]
    {M : Ideal A} (hM : M.IsMaximal) {a : A} {c : ℂ}
    (hmem : algebraMap ℂ A c - a ∈ M) : c ∈ spectrum ℂ a := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  rw [← hu] at hmem
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by simpa using M.mul_mem_left (↑u⁻¹ : A) hmem))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma exp_smul_quotient_eq_tsum {M : Ideal A} [IsClosed (M : Set A)] (x : A)
    (w : A ⧸ M) :
    NormedSpace.exp x • w = ∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • (x ^ n • w) := by
  rcases Submodule.Quotient.mk_surjective M w with ⟨r, rfl⟩
  let φ : A →L[ℂ] (A ⧸ M) :=
    LinearMap.mkContinuous
      { toFun := fun b : A ↦ b • (Submodule.Quotient.mk r : A ⧸ M)
        map_add' := fun b₁ b₂ ↦ add_smul b₁ b₂ _
        map_smul' := fun c b ↦ smul_assoc c b _ }
      ‖r‖ fun b ↦ by
        rw [mul_comm]
        exact (Submodule.Quotient.norm_mk_le M (b * r)).trans (norm_mul_le b r)
  have hsum : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ • x ^ n) (NormedSpace.exp x) := by
    rw [NormedSpace.exp_eq_tsum ℂ]; exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) x).hasSum
  refine (hsum.map φ.toAddMonoidHom φ.continuous).tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  change φ ((Nat.factorial n : ℂ)⁻¹ • x ^ n) =
    (Nat.factorial n : ℂ)⁻¹ • (x ^ n • Submodule.Quotient.mk r)
  rw [map_smul]; rfl

/-- **Zemánek's characterization of the Jacobson radical**: in a complex Banach algebra `A`, an
element `a` belongs to `Ring.jacobson A` if and only if `a + q` is quasinilpotent for every
quasinilpotent element `q : A`. -/
theorem mem_jacobson_iff_forall_isQuasinilpotent_add {a : A} :
    a ∈ Ring.jacobson A ↔ ∀ q : A, IsQuasinilpotent q → IsQuasinilpotent (a + q) := by
  constructor
  · intro ha q hq
    refine isQuasinilpotent_iff_spectrum_subset_singleton_zero.mpr fun c hc ↦ ?_
    by_contra hc0
    rw [spectrum.mem_iff] at hc
    apply hc
    have hfac : algebraMap ℂ A c - (a + q) = (algebraMap ℂ A c - q) + (-a) := by abel
    rw [hfac]
    exact (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson ((Ring.jacobson A).neg_mem ha)).mpr
      (hq.isUnit_smul_sub hc0)
  · intro hadd
    have ha_qn : IsQuasinilpotent a := by simpa using hadd 0 isQuasinilpotent_zero
    by_contra ha_not
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at ha_not
    push Not at ha_not
    obtain ⟨M : Ideal A, hM, haM⟩ := ha_not
    have : M.IsMaximal := hM
    have hclosed : IsClosed (M : Set A) :=
      Ideal.isClosed_of_isMaximal_of_isOpen_isUnit Units.isOpen M
    let v : A ⧸ M := Submodule.Quotient.mk (1 : A)
    have hmk : ∀ b : A, b • v = Submodule.Quotient.mk b := fun b ↦ by
      change Submodule.Quotient.mk (b * 1) = Submodule.Quotient.mk b; rw [mul_one]
    have hv_ne : v ≠ 0 := fun h0 ↦
      hM.ne_top ((Ideal.eq_top_iff_one M).mpr ((Submodule.Quotient.mk_eq_zero M).mp h0))
    have hlin : LinearIndependent ℂ ![v, a • v] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • v + g 1 • (a • v) = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        let lam : ℂ := -(g 0) / g 1
        have hlam_smul : (algebraMap ℂ A lam - a) • v = 0 := by
          have hscale : g 1 • ((algebraMap ℂ A lam - a) • v) = 0 := by
            rw [sub_smul, algebraMap_smul, smul_sub, smul_smul,
              mul_div_cancel₀ _ h1, neg_smul, sub_eq_add_neg, neg_add_eq_zero]
            exact eq_neg_of_add_eq_zero_left hsum
          exact (smul_eq_zero.mp hscale).resolve_left h1
        have hmemM : algebraMap ℂ A lam - a ∈ M :=
          (Submodule.Quotient.mk_eq_zero M).mp ((hmk _).symm.trans hlam_smul)
        have hlam_ne : lam ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero, zero_sub] at hmemM; exact haM (M.neg_mem_iff.mp hmemM)
        exact hlam_ne ((isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp ha_qn)
          (mem_spectrum_of_sub_mem_isMaximal hM hmemM))
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hv_ne
      intro i; fin_cases i <;> assumption
    obtain ⟨c, hcv, hcav⟩ := exists_smul_eq_zero_and_eq_of_linearIndependent_quotient hM hlin
    have : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    let u : A := NormedSpace.exp c
    let u' : A := NormedSpace.exp (-c)
    have huu' : u * u' = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl c).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    have hu'u : u' * u = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl c).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]
    have hu'_v : u' • v = v := by
      rw [exp_smul_quotient_eq_tsum (-c) v, tsum_eq_single 0]
      · simp
      · intro n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [pow_succ, mul_smul, neg_smul, hcv, neg_zero, smul_zero, smul_zero]
    have hu_av : u • (a • v) = a • v + v := by
      rw [exp_smul_quotient_eq_tsum c (a • v), tsum_eq_sum (s := Finset.range 2)]
      · simp [Finset.sum_range_succ, hcav]
      · intro n hn
        have h2 : 2 ≤ n := by rw [Finset.mem_range] at hn; omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
        rw [pow_add, mul_smul, pow_two, mul_smul, hcav, hcv, smul_zero, smul_zero]
    let q : A := -(u * a * u')
    have hconj_pow : ∀ n : ℕ, (u * a * u') ^ n = u * a ^ n * u' := fun n ↦ by
      induction n with
      | zero => simp [huu']
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        calc u * a ^ n * u' * (u * a * u') = u * a ^ n * (u' * u) * a * u' := by
              simp only [mul_assoc]
          _ = u * (a ^ n * a) * u' := by rw [hu'u, mul_one]; simp only [mul_assoc]
    have hq_qn : IsQuasinilpotent q := by
      refine (ha_qn.of_eventually_norm_pow_le (C := ‖u‖ * ‖u'‖)
        (Eventually.of_forall fun n ↦ ?_)).neg
      rw [hconj_pow n]
      calc ‖u * a ^ n * u'‖ ≤ ‖u * a ^ n‖ * ‖u'‖ := norm_mul_le _ _
        _ ≤ ‖u‖ * ‖a ^ n‖ * ‖u'‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖u‖ * ‖u'‖ * ‖a ^ n‖ := by ring
    have hneg1_smul : (algebraMap ℂ A (-1) - (a + q)) • v = 0 := by
      have haq_v : (a + q) • v = -v := by
        rw [add_smul, neg_smul, mul_smul, mul_smul, hu'_v, hu_av]; abel
      rw [sub_smul, algebraMap_smul, haq_v, neg_one_smul, sub_self]
    have hmemM : algebraMap ℂ A (-1) - (a + q) ∈ M :=
      (Submodule.Quotient.mk_eq_zero M).mp ((hmk _).symm.trans hneg1_smul)
    exact neg_ne_zero.mpr one_ne_zero
      ((isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp (hadd q hq_qn))
        (mem_spectrum_of_sub_mem_isMaximal hM hmemM))

end Zemanek

/-! ### 7. Concrete witnesses and noncommutative sharpness -/

section Witnesses

/-- Concrete semisimple witness on `ℂ`: the Jacobson radical of `ℂ` vanishes. -/
theorem mem_jacobson_complex_iff {z : ℂ} : z ∈ Ring.jacobson ℂ ↔ z = 0 := by
  rw [mem_jacobson_iff_forall_isQuasinilpotent_add]
  refine ⟨fun hz ↦ ?_, fun h q hq ↦ by simpa [h] using hq⟩
  have hqn : IsQuasinilpotent z := by simpa using hz 0 isQuasinilpotent_zero
  exact (isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp hqn) (by simp [spectrum.mem_iff])

/-- Concrete non-semisimple witness on complex dual numbers `TrivSqZeroExt ℂ ℂ`: `inr 1` lies in
the Jacobson radical while `inl 1` does not. -/
theorem inr_one_mem_jacobson_trivSqZeroExt :
    TrivSqZeroExt.inr (1 : ℂ) ∈ Ring.jacobson (TrivSqZeroExt ℂ ℂ) ∧
      TrivSqZeroExt.inl (1 : ℂ) ∉ Ring.jacobson (TrivSqZeroExt ℂ ℂ) := by
  constructor
  · exact TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨2, by rw [sq]; ext <;> simp⟩
  · intro h
    have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h) (-1)
    rw [neg_mul, one_mul, TrivSqZeroExt.inl_one, add_neg_cancel] at hu
    exact not_isUnit_zero hu

open scoped Matrix.Norms.Operator in
/-- **Noncommutative sharpness of Zemánek's theorem** on `Matrix (Fin 2) (Fin 2) ℂ`: there exist
quasinilpotent (in fact nilpotent) matrices `a` and `q` whose sum `a + q` is not quasinilpotent,
so `a` lies outside `Ring.jacobson (Matrix (Fin 2) (Fin 2) ℂ)`. -/
theorem exists_isQuasinilpotent_notMem_jacobson_matrix_fin_two :
    ∃ a q : Matrix (Fin 2) (Fin 2) ℂ,
      IsQuasinilpotent a ∧ IsQuasinilpotent q ∧ ¬IsQuasinilpotent (a + q) ∧
        a ∉ Ring.jacobson (Matrix (Fin 2) (Fin 2) ℂ) := by
  let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have ha_qn : IsQuasinilpotent a :=
    IsNilpotent.isQuasinilpotent ⟨2, by
      rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply]⟩
  have hq_qn : IsQuasinilpotent q :=
    IsNilpotent.isQuasinilpotent ⟨2, by
      rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [q, Matrix.mul_apply]⟩
  have haq2 : (a + q) ^ 2 = 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [a, q, Matrix.mul_apply]
  have haq_not : ¬IsQuasinilpotent (a + q) := fun h ↦ by
    have h1 : IsQuasinilpotent ((a + q) ^ 2) := h.pow (by decide)
    rw [haq2] at h1
    have hunit := h1.isUnit_one_sub
    rw [sub_self] at hunit
    exact not_isUnit_zero hunit
  exact ⟨a, q, ha_qn, hq_qn, haq_not, fun hm ↦
    haq_not ((mem_jacobson_iff_forall_isQuasinilpotent_add.mp hm) q hq_qn)⟩

end Witnesses

end BanachAlgebra
