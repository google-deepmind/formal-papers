/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BohnenblustKarlin
public import PaperLib.Analysis.NormedSpace.LumerGiles

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Hermitian Operators on Complex Normed and Banach Spaces

This module defines Hermitian operators on complex seminormed spaces via the spatial numerical
range (`NormedSpace.IsHermitianOperator`) and develops their core structure theory: real-linear
closure and invariance under linear isometric equivalences, Bonsall–Duncan independence of the
choice of Hahn–Banach duality selection or Lumer–Giles semi-inner product, Lumer's vanishing
theorem on complex Banach spaces, equivalence with `NormedSpace.IsVidavLumerHermitian` and
isometric one-parameter exponential groups, and the Fleming–Jamison–Berkson infinitesimal norm
characterization `‖1 + (I * t) • T‖ - 1 = o(t)` at `t = 0`.

## Main declarations

* `NormedSpace.IsHermitianOperator`, `NormedSpace.isHermitianOperator_def`,
  `NormedSpace.isHermitianOperator_iff`: spatial-numerical-range characterization of Hermitian
  operators `T : E →L[ℂ] E`.
* `NormedSpace.IsHermitianOperator.zero`, `NormedSpace.IsHermitianOperator.add`,
  `NormedSpace.IsHermitianOperator.neg`, `NormedSpace.IsHermitianOperator.sub`,
  `NormedSpace.IsHermitianOperator.real_smul`,
  `NormedSpace.IsHermitianOperator.conj_linearIsometryEquiv`: real-subspace closure and
  invariance under linear isometric conjugation.
* `NormedSpace.isHermitianOperator_iff_forall_dualitySet`,
  `NormedSpace.isHermitianOperator_iff_exists_isSemiInnerProduct`,
  `NormedSpace.isHermitianOperator_iff_forall_isSemiInnerProduct`: Bonsall–Duncan independence of
  duality selections and Lumer–Giles semi-inner products.
* `NormedSpace.eq_zero_of_forall_dualitySet_eq_zero`,
  `NormedSpace.eq_zero_of_isSemiInnerProduct_eq_zero`: Lumer's vanishing theorem on complex Banach
  spaces.
* `NormedSpace.IsHermitianOperator.norm_exp_I_mul_smul_le_one`,
  `NormedSpace.IsHermitianOperator.norm_exp_I_mul_smul_eq_one`,
  `NormedSpace.IsHermitianOperator.exp_linearIsometryEquiv`,
  `NormedSpace.isHermitianOperator_iff_isVidavLumerHermitian`,
  `NormedSpace.isHermitianOperator_iff_norm_exp_le_one`,
  `NormedSpace.isHermitianOperator_iff_norm_exp_eq_one`,
  `NormedSpace.isHermitianOperator_of_norm_one_add_le_one_add_isLittleO`,
  `NormedSpace.isHermitianOperator_of_isLittleO_norm_one_add`,
  `NormedSpace.IsHermitianOperator.isLittleO_norm_one_add`,
  `NormedSpace.isHermitianOperator_iff_isLittleO_norm_one_add`,
  `NormedSpace.isHermitianOperator_tfae`: equivalence with Vidav–Lumer Hermitian elements,
  one-parameter groups of surjective linear isometries, and the infinitesimal little-o criterion.
* `NormedSpace.isHermitianOperator_diagPauliZ2`,
  `NormedSpace.not_isHermitianOperator_nilpotentShift2`: concrete witnesses on
  `EuclideanSpace ℂ (Fin 2)`.

## References

* Shiho Oi, *ISOMETRIES AND HERMITIAN OPERATORS ON SPACES OF VECTOR-VALUED LIPSCHITZ MAPS*,
  arXiv:2106.11546 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Asymptotics
open scoped Topology

namespace NormedSpace

/-! ### Definition and Basic Algebraic Properties -/

section Definition

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- A continuous linear endomorphism `T : E →L[ℂ] E` on a complex seminormed space is **Hermitian**
if every point in its spatial numerical range `spatialNumericalRange ℂ T` is real. -/
def IsHermitianOperator (T : E →L[ℂ] E) : Prop :=
  ∀ z ∈ spatialNumericalRange ℂ T, z.im = 0

/-- Definitional unfolding of `NormedSpace.IsHermitianOperator`. -/
theorem isHermitianOperator_def (T : E →L[ℂ] E) :
    IsHermitianOperator T = (∀ z ∈ spatialNumericalRange ℂ T, z.im = 0) := by
  rfl

/-- Spatial-numerical-range characterization of `NormedSpace.IsHermitianOperator`. -/
@[simp, grind =]
theorem isHermitianOperator_iff {T : E →L[ℂ] E} :
    IsHermitianOperator T ↔ ∀ z ∈ spatialNumericalRange ℂ T, z.im = 0 :=
  Iff.rfl

/-- The zero operator is Hermitian. -/
theorem IsHermitianOperator.zero : IsHermitianOperator (0 : E →L[ℂ] E) := by
  rintro z hz
  obtain ⟨x, _, f, _, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
  simp

/-- The sum of two Hermitian operators is Hermitian. -/
theorem IsHermitianOperator.add {T S : E →L[ℂ] E} (hT : IsHermitianOperator T)
    (hS : IsHermitianOperator S) : IsHermitianOperator (T + S) := by
  rintro z hz
  obtain ⟨x, hx, f, hf, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
  have hTz := hT (f (T x)) (mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩)
  have hSz := hS (f (S x)) (mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩)
  simp [hTz, hSz]

/-- The negation of a Hermitian operator is Hermitian. -/
theorem IsHermitianOperator.neg {T : E →L[ℂ] E} (hT : IsHermitianOperator T) :
    IsHermitianOperator (-T) := by
  rintro z hz
  obtain ⟨x, hx, f, hf, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
  have hTz := hT (f (T x)) (mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩)
  simp [hTz]

/-- The difference of two Hermitian operators is Hermitian. -/
theorem IsHermitianOperator.sub {T S : E →L[ℂ] E} (hT : IsHermitianOperator T)
    (hS : IsHermitianOperator S) : IsHermitianOperator (T - S) := by
  simpa [sub_eq_add_neg] using hT.add hS.neg

/-- Real scalar multiples of a Hermitian operator are Hermitian. -/
theorem IsHermitianOperator.real_smul {T : E →L[ℂ] E} (hT : IsHermitianOperator T) (r : ℝ) :
    IsHermitianOperator (r • T) := by
  rintro z hz
  obtain ⟨x, hx, f, hf, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
  have hTz := hT (f (T x)) (mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩)
  rw [smul_apply, ← Complex.coe_smul, map_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hTz]
  ring

end Definition

section Conjugation

/-- Conjugating a Hermitian operator by a complex linear isometric equivalence yields a
Hermitian operator. -/
theorem IsHermitianOperator.conj_linearIsometryEquiv {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F] {T : E →L[ℂ] E}
    (hT : IsHermitianOperator T) (e : E ≃ₗᵢ[ℂ] F) :
    IsHermitianOperator
      (e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  rintro z hz
  obtain ⟨y, hy, g, hg, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
  obtain ⟨hgy, hgn⟩ := TauCeti.mem_dualitySet_iff.mp hg
  let x : E := e.symm y
  have hx : ‖x‖ = 1 := (e.symm.norm_map y).trans hy
  let f : StrongDual ℂ E := g.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : f ∈ TauCeti.dualitySet ℂ x := by
    rw [TauCeti.mem_dualitySet_iff_norm_le, hx, RCLike.ofReal_one, one_pow]
    refine ⟨?_, f.opNorm_le_bound zero_le_one fun v ↦ ?_⟩
    · change g (e (e.symm y)) = 1
      rw [e.apply_symm_apply, hgy, hy, RCLike.ofReal_one, one_pow]
    · calc
        ‖g (e v)‖ ≤ ‖g‖ * ‖e v‖ := g.le_opNorm (e v)
        _ = 1 * ‖v‖ := by rw [hgn, hy, e.norm_map]
  exact hT (f (T x)) (mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩)

end Conjugation

/-! ### Bonsall–Duncan Duality-Set and Semi-Inner-Product Independence -/

section SemiInnerProductIndependence

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

private lemma norm_one_add_smul_apply_le_of_exists_dualitySet_re_nonpos {C : E →L[ℂ] E}
    (hC : ∀ u : E, ∃ g ∈ TauCeti.dualitySet ℂ u, (g (C u)).re ≤ 0)
    {h : ℝ} (hh : 0 < h) (hhC : h * ‖C‖ < 1) (x : E) :
    ‖((1 : E →L[ℂ] E) + h • C) x‖ ≤ (1 + h ^ 2 * ‖C‖ ^ 2) * ‖x‖ := by
  have hlower : ∀ u : E, ‖u‖ ≤ ‖((1 : E →L[ℂ] E) - h • C) u‖ := fun u ↦ by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · rw [← hu0]; exact norm_nonneg _
    obtain ⟨g, hg, hgu⟩ := hC u
    obtain ⟨hguu, hgn⟩ := TauCeti.mem_dualitySet_iff.mp hg
    have hre_ge : ‖u‖ ^ 2 ≤ (g (((1 : E →L[ℂ] E) - h • C) u)).re := by
      have hsub : (g (((1 : E →L[ℂ] E) - h • C) u)).re =
          (g u).re - h * (g (C u)).re := by
        simp only [sub_apply, one_apply_eq_self, smul_apply, ← Complex.coe_smul, map_sub,
          map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      have hgu_re : (g u).re = ‖u‖ ^ 2 := by
        rw [hguu]
        norm_cast
      rw [hsub, hgu_re]
      nlinarith
    have hre_le : (g (((1 : E →L[ℂ] E) - h • C) u)).re ≤
        ‖u‖ * ‖((1 : E →L[ℂ] E) - h • C) u‖ := by
      calc
        (g (((1 : E →L[ℂ] E) - h • C) u)).re ≤ ‖g (((1 : E →L[ℂ] E) - h • C) u)‖ :=
            Complex.re_le_norm _
        _ ≤ ‖g‖ * ‖((1 : E →L[ℂ] E) - h • C) u‖ := g.le_opNorm _
        _ = ‖u‖ * ‖((1 : E →L[ℂ] E) - h • C) u‖ := by rw [hgn]
    exact le_of_mul_le_mul_left (by simpa [sq] using hre_ge.trans hre_le) hu_pos
  let a : E →L[ℂ] E := h • C
  have ha_norm : ‖a‖ = h * ‖C‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
  have ha_lt : ‖a‖ < 1 := ha_norm ▸ hhC
  let S : ℕ → (E →L[ℂ] E) := fun m ↦ ∑ k ∈ Finset.range (m + 1), a ^ k
  have hgeom : ∀ m : ℕ, (1 - a) * S m = 1 - a ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp [S]
    | succ m hm =>
      have hS : S (m + 1) = S m + a ^ (m + 1) := by
        simp [S, Finset.sum_range_succ]
      rw [hS, mul_add, hm, sub_mul, one_mul, ← pow_succ', sub_add_sub_cancel]
  have hS_bound : ∀ m : ℕ, ‖S m x‖ ≤ (1 + ‖a‖ ^ (m + 1)) * ‖x‖ := fun m ↦ by
    have h1 : ((1 : E →L[ℂ] E) - h • C) (S m x) = x - (a ^ (m + 1)) x := by
      change ((1 - a) * S m) x = x - (a ^ (m + 1)) x
      rw [hgeom m]
      rfl
    calc
      ‖S m x‖ ≤ ‖((1 : E →L[ℂ] E) - h • C) (S m x)‖ := hlower (S m x)
      _ = ‖x - (a ^ (m + 1)) x‖ := by rw [h1]
      _ ≤ ‖x‖ + ‖(a ^ (m + 1)) x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖a ^ (m + 1)‖ * ‖x‖ := add_le_add le_rfl ((a ^ (m + 1)).le_opNorm x)
      _ ≤ ‖x‖ + ‖a‖ ^ (m + 1) * ‖x‖ := by
          gcongr
          exact norm_pow_le' a (Nat.succ_pos m)
      _ = (1 + ‖a‖ ^ (m + 1)) * ‖x‖ := by ring
  have hident : ∀ m : ℕ, 1 + a = S m - a ^ 2 * S m + (1 + a) * a ^ (m + 1) := fun m ↦ by
    calc
      1 + a = (1 + a) * ((1 - a) * S m + a ^ (m + 1)) := by
          rw [hgeom m, sub_add_cancel, mul_one]
      _ = ((1 + a) * (1 - a)) * S m + (1 + a) * a ^ (m + 1) := by
          rw [mul_add, mul_assoc]
      _ = (1 - a ^ 2) * S m + (1 + a) * a ^ (m + 1) := by
          rw [show (1 + a) * (1 - a) = 1 - a ^ 2 from (Commute.one_left a).sq_sub_sq.symm]
      _ = S m - a ^ 2 * S m + (1 + a) * a ^ (m + 1) := by rw [sub_mul, one_mul]
  have hstep : ∀ m : ℕ, ‖((1 : E →L[ℂ] E) + h • C) x‖ ≤
      ((1 + ‖a‖ ^ 2) * (1 + ‖a‖ ^ (m + 1)) + ‖1 + a‖ * ‖a‖ ^ (m + 1)) * ‖x‖ := fun m ↦ by
    have hsplit : ((1 : E →L[ℂ] E) + h • C) x =
        S m x - (a ^ 2) (S m x) + (1 + a) ((a ^ (m + 1)) x) := by
      have h1 : ((1 : E →L[ℂ] E) + h • C) x = (1 + a) x := rfl
      rw [h1, congrArg (fun T : E →L[ℂ] E ↦ T x) (hident m)]
      simp only [add_apply, sub_apply, mul_apply_eq_comp]
    have ha2 : ‖a ^ 2‖ ≤ ‖a‖ ^ 2 := norm_pow_le' a zero_lt_two
    have ham : ‖a ^ (m + 1)‖ ≤ ‖a‖ ^ (m + 1) := norm_pow_le' a (Nat.succ_pos m)
    calc
      ‖((1 : E →L[ℂ] E) + h • C) x‖
          = ‖S m x - (a ^ 2) (S m x) + (1 + a) ((a ^ (m + 1)) x)‖ := by rw [hsplit]
      _ ≤ ‖S m x - (a ^ 2) (S m x)‖ + ‖(1 + a) ((a ^ (m + 1)) x)‖ := norm_add_le _ _
      _ ≤ (‖S m x‖ + ‖(a ^ 2) (S m x)‖) + ‖1 + a‖ * ‖(a ^ (m + 1)) x‖ :=
          add_le_add (norm_sub_le _ _) ((1 + a).le_opNorm _)
      _ ≤ (‖S m x‖ + ‖a ^ 2‖ * ‖S m x‖) + ‖1 + a‖ * (‖a ^ (m + 1)‖ * ‖x‖) := by
          gcongr
          · exact (a ^ 2).le_opNorm (S m x)
          · exact (a ^ (m + 1)).le_opNorm x
      _ ≤ (‖S m x‖ + ‖a‖ ^ 2 * ‖S m x‖) + ‖1 + a‖ * (‖a‖ ^ (m + 1) * ‖x‖) := by gcongr
      _ = (1 + ‖a‖ ^ 2) * ‖S m x‖ + ‖1 + a‖ * ‖a‖ ^ (m + 1) * ‖x‖ := by ring
      _ ≤ (1 + ‖a‖ ^ 2) * ((1 + ‖a‖ ^ (m + 1)) * ‖x‖) + ‖1 + a‖ * ‖a‖ ^ (m + 1) * ‖x‖ := by
          gcongr
          exact hS_bound m
      _ = ((1 + ‖a‖ ^ 2) * (1 + ‖a‖ ^ (m + 1)) + ‖1 + a‖ * ‖a‖ ^ (m + 1)) * ‖x‖ := by ring
  have htpow : Tendsto (fun m : ℕ ↦ ‖a‖ ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha_lt).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto
      (fun m : ℕ ↦ ((1 + ‖a‖ ^ 2) * (1 + ‖a‖ ^ (m + 1)) + ‖1 + a‖ * ‖a‖ ^ (m + 1)) * ‖x‖)
      atTop (𝓝 (((1 + ‖a‖ ^ 2) * (1 + 0) + ‖1 + a‖ * 0) * ‖x‖)) :=
    (((tendsto_const_nhds.add htpow).const_mul (1 + ‖a‖ ^ 2)).add
      (htpow.const_mul ‖1 + a‖)).mul_const ‖x‖
  have hlim_eq : ((1 + ‖a‖ ^ 2) * (1 + 0) + ‖1 + a‖ * 0) * ‖x‖ =
      (1 + h ^ 2 * ‖C‖ ^ 2) * ‖x‖ := by
    rw [ha_norm]
    ring
  rw [hlim_eq] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hstep)

private lemma dualitySet_re_nonpos_of_exists_dualitySet_re_nonpos {C : E →L[ℂ] E}
    (hC : ∀ u : E, ∃ g ∈ TauCeti.dualitySet ℂ u, (g (C u)).re ≤ 0)
    {x : E} (hx : ‖x‖ = 1) {f : StrongDual ℂ E} (hf : f ∈ TauCeti.dualitySet ℂ x) :
    (f (C x)).re ≤ 0 := by
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
  rw [hx, RCLike.ofReal_one, one_pow] at hfx
  rw [hx] at hfn
  have hstep : ∀ n : ℕ, (f (C x)).re ≤ ((n : ℝ) + 1 + ‖C‖)⁻¹ * ‖C‖ ^ 2 := fun n ↦ by
    set h : ℝ := ((n : ℝ) + 1 + ‖C‖)⁻¹
    have hpos : 0 < h := by positivity
    have hlt : h * ‖C‖ < 1 := by
      have hden : 0 < (n : ℝ) + 1 + ‖C‖ := by positivity
      calc
        h * ‖C‖ = ‖C‖ / ((n : ℝ) + 1 + ‖C‖) := by rw [div_eq_inv_mul, mul_comm]
        _ < ((n : ℝ) + 1 + ‖C‖) / ((n : ℝ) + 1 + ‖C‖) := by
            gcongr
            linarith
        _ = 1 := div_self hden.ne'
    have hnorm := norm_one_add_smul_apply_le_of_exists_dualitySet_re_nonpos hC hpos hlt x
    rw [hx, mul_one] at hnorm
    have hre : 1 + h * (f (C x)).re ≤ 1 + h ^ 2 * ‖C‖ ^ 2 := by
      have hval : (f (((1 : E →L[ℂ] E) + h • C) x)).re = 1 + h * (f (C x)).re := by
        simp only [add_apply, one_apply_eq_self, smul_apply, ← Complex.coe_smul, map_add,
          map_smul, smul_eq_mul, hfx, Complex.add_re, Complex.one_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [← hval]
      calc
        (f (((1 : E →L[ℂ] E) + h • C) x)).re ≤ ‖f (((1 : E →L[ℂ] E) + h • C) x)‖ :=
            Complex.re_le_norm _
        _ ≤ ‖f‖ * ‖((1 : E →L[ℂ] E) + h • C) x‖ := f.le_opNorm _
        _ = ‖((1 : E →L[ℂ] E) + h • C) x‖ := by rw [hfn, one_mul]
        _ ≤ 1 + h ^ 2 * ‖C‖ ^ 2 := hnorm
    nlinarith
  have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 + ‖C‖)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 + ‖C‖)⁻¹ * ‖C‖ ^ 2) atTop (𝓝 0) := by
    simpa using hbase.mul_const (‖C‖ ^ 2)
  exact ge_of_tendsto hlim (Eventually.of_forall hstep)

/-- A continuous linear operator `T` on a complex seminormed space is Hermitian if and only if
`f (T x)` is real for every `x : E` and every duality functional `f ∈ TauCeti.dualitySet ℂ x`. -/
theorem isHermitianOperator_iff_forall_dualitySet {T : E →L[ℂ] E} :
    IsHermitianOperator T ↔ ∀ x : E, ∀ f ∈ TauCeti.dualitySet ℂ x, (f (T x)).im = 0 := by
  refine ⟨fun hT x f hf ↦ ?_, fun h z hz ↦ ?_⟩
  · rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · have hfn : ‖f‖ = 0 := (TauCeti.mem_dualitySet_iff.mp hf).2.trans hx0.symm
      have hfTx : f (T x) = 0 :=
        norm_le_zero_iff.mp ((f.le_opNorm (T x)).trans (by rw [hfn, zero_mul]))
      rw [hfTx, Complex.zero_im]
    · set u : E := (‖x‖ : ℂ)⁻¹ • x
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hg : star ((‖x‖ : ℂ)⁻¹) • f ∈ TauCeti.dualitySet ℂ u :=
        TauCeti.star_smul_mem_dualitySet hf (‖x‖ : ℂ)⁻¹
      have him := hT _ (mem_spatialNumericalRange_iff.mpr ⟨u, hu, _, hg, rfl⟩)
      have hstar : star ((‖x‖ : ℂ)⁻¹) = (‖x‖ : ℂ)⁻¹ := by
        rw [RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
      have hval : (star ((‖x‖ : ℂ)⁻¹) • f) (T u) = (((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) * f (T x) := by
        simp only [u, smul_apply, smul_eq_mul, hstar, map_smul]
        push_cast
        ring
      rw [hval, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
      have hpos_inv : (‖x‖ ^ 2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hx_pos.ne')
      exact (mul_eq_zero.mp him).resolve_left hpos_inv
  · obtain ⟨x, _, f, hf, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
    exact h x f hf

/-- **Bonsall–Duncan semi-inner-product independence (existential form)**: `T` is Hermitian if
and only if `(s (T x) x).im = 0` for all `x` with respect to *some* Lumer–Giles semi-inner
product `s`. -/
theorem isHermitianOperator_iff_exists_isSemiInnerProduct {T : E →L[ℂ] E} :
    IsHermitianOperator T ↔
      ∃ s : E → E → ℂ, IsSemiInnerProduct ℂ s ∧ ∀ x : E, (s (T x) x).im = 0 := by
  refine ⟨fun hT ↦ ⟨gilesSemiInnerProduct ℂ E, isSemiInnerProduct_gilesSemiInnerProduct, ?_⟩, ?_⟩
  · intro x
    rw [gilesSemiInnerProduct_def]
    exact isHermitianOperator_iff_forall_dualitySet.mp hT x
      (gilesDualityFunctional ℂ E x) (gilesDualityFunctional_mem_dualitySet x)
  · rintro ⟨s, hs, hs_im⟩ z hz
    obtain ⟨x, hx, f, hf, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
    have hpos_C : ∀ u : E, ∃ g ∈ TauCeti.dualitySet ℂ u, (g ((Complex.I • T) u)).re ≤ 0 := by
      intro u
      refine ⟨hs.toStrongDual u, hs.mem_dualitySet u, ?_⟩
      rw [hs.toStrongDual_apply, smul_apply, hs.smul_left, Complex.mul_re, Complex.I_re,
        Complex.I_im, hs_im u]
      ring_nf
      exact le_rfl
    have hneg_C : ∀ u : E, ∃ g ∈ TauCeti.dualitySet ℂ u, (g ((-(Complex.I • T)) u)).re ≤ 0 := by
      intro u
      refine ⟨hs.toStrongDual u, hs.mem_dualitySet u, ?_⟩
      rw [hs.toStrongDual_apply, neg_apply, smul_apply, hs.neg_left, hs.smul_left,
        Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, hs_im u]
      ring_nf
      exact le_rfl
    have h1 := dualitySet_re_nonpos_of_exists_dualitySet_re_nonpos hpos_C hx hf
    have h2 := dualitySet_re_nonpos_of_exists_dualitySet_re_nonpos hneg_C hx hf
    simp only [smul_apply, neg_apply, map_neg, map_smul, smul_eq_mul, Complex.neg_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg] at h1 h2
    linarith

/-- **Bonsall–Duncan semi-inner-product independence (universal form)**: `T` is Hermitian if and
only if `(s (T x) x).im = 0` for all `x` and *every* Lumer–Giles semi-inner product `s`. -/
theorem isHermitianOperator_iff_forall_isSemiInnerProduct {T : E →L[ℂ] E} :
    IsHermitianOperator T ↔
      ∀ s : E → E → ℂ, IsSemiInnerProduct ℂ s → ∀ x : E, (s (T x) x).im = 0 := by
  refine ⟨fun hT s hs x ↦ ?_, fun h ↦ ?_⟩
  · rw [← hs.toStrongDual_apply (T x) x]
    exact isHermitianOperator_iff_forall_dualitySet.mp hT x (hs.toStrongDual x)
      (hs.mem_dualitySet x)
  · exact isHermitianOperator_iff_exists_isSemiInnerProduct.mpr
      ⟨gilesSemiInnerProduct ℂ E, isSemiInnerProduct_gilesSemiInnerProduct,
        h _ isSemiInnerProduct_gilesSemiInnerProduct⟩

end SemiInnerProductIndependence

/-! ### Lumer's Vanishing Theorem on Complex Banach Spaces -/

section LumerVanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- If `f (T x) = 0` for every vector `x : E` and every duality functional
`f ∈ TauCeti.dualitySet ℂ x` on a complex Banach space `E`, then `T = 0`. -/
theorem eq_zero_of_forall_dualitySet_eq_zero {T : E →L[ℂ] E}
    (hT : ∀ x : E, ∀ f ∈ TauCeti.dualitySet ℂ x, f (T x) = 0) : T = 0 := by
  refine spatialNumericalRadius_eq_zero_iff.mp (le_antisymm ?_ (spatialNumericalRadius_nonneg T))
  rw [spatialNumericalRadius_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, _, f, hf, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
  simp [hT x f hf]

/-- **Lumer's vanishing theorem**: on a complex Banach space `E`, if `s (T x) x = 0` for all
`x : E` with respect to some Lumer–Giles semi-inner product `s`, then `T = 0`. -/
theorem eq_zero_of_isSemiInnerProduct_eq_zero {s : E → E → ℂ} (hs : IsSemiInnerProduct ℂ s)
    {T : E →L[ℂ] E} (hT : ∀ x : E, s (T x) x = 0) : T = 0 := by
  have h1 : IsHermitianOperator T :=
    isHermitianOperator_iff_exists_isSemiInnerProduct.mpr
      ⟨s, hs, fun x ↦ by rw [hT x, Complex.zero_im]⟩
  have h2 : IsHermitianOperator (Complex.I • T) :=
    isHermitianOperator_iff_exists_isSemiInnerProduct.mpr
      ⟨s, hs, fun x ↦ by simp [hs.smul_left, hT x]⟩
  refine eq_zero_of_forall_dualitySet_eq_zero fun x f hf ↦ ?_
  have him : (f (T x)).im = 0 := isHermitianOperator_iff_forall_dualitySet.mp h1 x f hf
  have hre_im : (f ((Complex.I • T) x)).im = 0 :=
    isHermitianOperator_iff_forall_dualitySet.mp h2 x f hf
  have hre : (f (T x)).re = 0 := by
    simpa using hre_im
  exact Complex.ext hre him

end LumerVanishing

/-! ### Vidav–Lumer Equivalence, Exponential Isometry Group, and Little-o Criterion -/

section ExponentialAndVidavLumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For a Hermitian operator `T` on a complex normed space,
`‖1 + (I * t) • T‖ ≤ 1 + t ^ 2 * ‖T‖ ^ 2` whenever `|t| * ‖T‖ < 1`. -/
private lemma IsHermitianOperator.norm_one_add_I_mul_smul_le {T : E →L[ℂ] E}
    (hT : IsHermitianOperator T) {t : ℝ} (ht : |t| * ‖T‖ < 1) :
    ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ ≤ 1 + t ^ 2 * ‖T‖ ^ 2 := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · set h : ℝ := -t
    have hh : 0 < h := neg_pos.mpr ht_neg
    set C : E →L[ℂ] E := -(Complex.I • T)
    have hC_norm : ‖C‖ ≤ ‖T‖ := by
      rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    have hhC : h * ‖C‖ < 1 := by
      calc
        h * ‖C‖ ≤ (-t) * ‖T‖ := mul_le_mul_of_nonneg_left hC_norm hh.le
        _ = |t| * ‖T‖ := by rw [abs_of_neg ht_neg]
        _ < 1 := ht
    have hC_duality : ∀ u : E, ∃ g ∈ TauCeti.dualitySet ℂ u, (g (C u)).re ≤ 0 := by
      intro u
      obtain ⟨g, hg⟩ := TauCeti.dualitySet_nonempty ℂ u
      have him := isHermitianOperator_iff_forall_dualitySet.mp hT u g hg
      refine ⟨g, hg, ?_⟩
      simp [C, him]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hsmul : h • C = (Complex.I * (t : ℂ)) • T := by
      ext v
      simp [C, h, ← Complex.coe_smul, smul_smul, neg_smul, mul_comm]
    have hsq : h ^ 2 = t ^ 2 := by
      dsimp [h]
      ring
    calc
      ‖((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T) x‖
          = ‖((1 : E →L[ℂ] E) + h • C) x‖ := by rw [hsmul]
      _ ≤ (1 + h ^ 2 * ‖C‖ ^ 2) * ‖x‖ :=
          norm_one_add_smul_apply_le_of_exists_dualitySet_re_nonpos hC_duality hh hhC x
      _ = (1 + t ^ 2 * ‖C‖ ^ 2) * ‖x‖ := by rw [hsq]
      _ ≤ (1 + t ^ 2 * ‖T‖ ^ 2) * ‖x‖ := by gcongr
  · simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul]
    exact ContinuousLinearMap.norm_id_le
  · set C : E →L[ℂ] E := Complex.I • T
    have hC_norm : ‖C‖ ≤ ‖T‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
    have htC : t * ‖C‖ < 1 := by
      calc
        t * ‖C‖ ≤ t * ‖T‖ := mul_le_mul_of_nonneg_left hC_norm ht_pos.le
        _ = |t| * ‖T‖ := by rw [abs_of_pos ht_pos]
        _ < 1 := ht
    have hC_duality : ∀ u : E, ∃ g ∈ TauCeti.dualitySet ℂ u, (g (C u)).re ≤ 0 := by
      intro u
      obtain ⟨g, hg⟩ := TauCeti.dualitySet_nonempty ℂ u
      have him := isHermitianOperator_iff_forall_dualitySet.mp hT u g hg
      refine ⟨g, hg, ?_⟩
      simp [C, him]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hsmul : t • C = (Complex.I * (t : ℂ)) • T := by
      ext v
      simp [C, ← Complex.coe_smul, smul_smul, mul_comm]
    calc
      ‖((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T) x‖
          = ‖((1 : E →L[ℂ] E) + t • C) x‖ := by rw [hsmul]
      _ ≤ (1 + t ^ 2 * ‖C‖ ^ 2) * ‖x‖ :=
          norm_one_add_smul_apply_le_of_exists_dualitySet_re_nonpos hC_duality ht_pos htC x
      _ ≤ (1 + t ^ 2 * ‖T‖ ^ 2) * ‖x‖ := by gcongr

section Banach

variable [CompleteSpace E]

/-- On a complex Banach space, if `T` is Hermitian then `‖exp ((I * t) • T)‖ ≤ 1` for all
`t : ℝ`. -/
theorem IsHermitianOperator.norm_exp_I_mul_smul_le_one {T : E →L[ℂ] E}
    (hT : IsHermitianOperator T) (t : ℝ) :
    ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖ ≤ 1 := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hbound : ∀ N : ℝ, 0 < N →
      ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖ ≤
        Real.exp ((t * ‖T‖) ^ 2 / (2 * N)) := fun N hN ↦ by
    set A : E →L[ℂ] E := N • (1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T
    have hwA : spatialNumericalRadius ℂ A ≤ N + (t * ‖T‖) ^ 2 / (2 * N) := by
      have hr : 0 ≤ N + (t * ‖T‖) ^ 2 / (2 * N) := by positivity
      rw [spatialNumericalRadius_def]
      refine Real.sSup_le ?_ hr
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, f, hf, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
      obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
      rw [hx, RCLike.ofReal_one, one_pow] at hfx
      rw [hx] at hfn
      have him : (f (T x)).im = 0 := hT _ (mem_spatialNumericalRange_iff.mpr ⟨x, hx, f, hf, rfl⟩)
      have hT_re_le : |(f (T x)).re| ≤ ‖T‖ := by
        have h1 : ‖f (T x)‖ ≤ ‖T‖ := by
          calc
            ‖f (T x)‖ ≤ ‖f‖ * ‖T x‖ := f.le_opNorm (T x)
            _ ≤ 1 * (‖T‖ * ‖x‖) := by
                rw [hfn]
                exact mul_le_mul_of_nonneg_left (T.le_opNorm x) zero_le_one
            _ = ‖T‖ := by rw [hx, mul_one, one_mul]
        calc
          |(f (T x)).re| ≤ ‖f (T x)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖T‖ := h1
      have hfx_eq : f (T x) = ((f (T x)).re : ℂ) := Complex.ext rfl (by simp [him])
      have hfA : f (A x) = (N : ℂ) + Complex.I * ((t * (f (T x)).re : ℝ) : ℂ) := by
        dsimp [A]
        rw [add_apply, smul_apply, smul_apply, one_apply_eq_self, ← Complex.coe_smul N x,
          map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfx, mul_one]
        conv_lhs => rw [hfx_eq]
        push_cast
        ring
      have hsq : ‖f (A x)‖ ^ 2 ≤ (N + (t * ‖T‖) ^ 2 / (2 * N)) ^ 2 := by
        rw [hfA]
        have hnorm_sq : ‖(N : ℂ) + Complex.I * ((t * (f (T x)).re : ℝ) : ℂ)‖ ^ 2 =
            N ^ 2 + (t * (f (T x)).re) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [sq]
        rw [hnorm_sq]
        have htr : (t * (f (T x)).re) ^ 2 ≤ (t * ‖T‖) ^ 2 := by
          rw [mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_left
            (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hT_re_le 2) (sq_nonneg t)
        have hquad : N ^ 2 + (t * ‖T‖) ^ 2 ≤ (N + (t * ‖T‖) ^ 2 / (2 * N)) ^ 2 := by
          have : (N + (t * ‖T‖) ^ 2 / (2 * N)) ^ 2 =
              N ^ 2 + (t * ‖T‖) ^ 2 + ((t * ‖T‖) ^ 2 / (2 * N)) ^ 2 := by
            field_simp [hN.ne']
            ring
          nlinarith [sq_nonneg ((t * ‖T‖) ^ 2 / (2 * N))]
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero hr hsq
    have hexp_A := norm_exp_le_of_spatialNumericalRadius A 1
    simp only [norm_one, one_mul, one_smul] at hexp_A
    have hcomm : Commute (N • (1 : E →L[ℂ] E)) ((Complex.I * (t : ℂ)) • T) :=
      ((Commute.one_left _).smul_left N).smul_right (Complex.I * (t : ℂ))
    have hexp_split : NormedSpace.exp A =
        Real.exp N • NormedSpace.exp ((Complex.I * (t : ℂ)) • T) := by
      dsimp [A]
      rw [exp_add_of_commute hcomm, exp_real_smul_one, smul_mul_assoc, one_mul]
    rw [hexp_split, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg N)] at hexp_A
    have hle_exp : Real.exp N * ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖ ≤
        Real.exp N * Real.exp ((t * ‖T‖) ^ 2 / (2 * N)) := by
      calc
        Real.exp N * ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖
            ≤ Real.exp (spatialNumericalRadius ℂ A) := hexp_A
        _ ≤ Real.exp (N + (t * ‖T‖) ^ 2 / (2 * N)) := Real.exp_le_exp.mpr hwA
        _ = Real.exp N * Real.exp ((t * ‖T‖) ^ 2 / (2 * N)) := Real.exp_add _ _
    exact le_of_mul_le_mul_left hle_exp (Real.exp_pos N)
  have hbase : Tendsto (fun n : ℕ ↦ (t * ‖T‖) ^ 2 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((t * ‖T‖) ^ 2 / 2)
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    field_simp
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp ((t * ‖T‖) ^ 2 / (2 * ((n : ℝ) + 1)))) atTop
      (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hbase
  exact ge_of_tendsto hlim
    (Eventually.of_forall fun n ↦ hbound ((n : ℝ) + 1) (by positivity))

/-- On a nontrivial complex Banach space, if `T` is Hermitian then `‖exp ((I * t) • T)‖ = 1`
for all `t : ℝ`. -/
theorem IsHermitianOperator.norm_exp_I_mul_smul_eq_one [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsHermitianOperator T) (t : ℝ) :
    ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖ = 1 := by
  refine le_antisymm (hT.norm_exp_I_mul_smul_le_one t) ?_
  have hle_neg := hT.norm_exp_I_mul_smul_le_one (-t)
  have hprod : NormedSpace.exp ((Complex.I * (t : ℂ)) • T) *
      NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • T) = 1 := by
    rw [← exp_add_smul]
    have hzero : Complex.I * (t : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [hzero, zero_smul, exp_zero]
  have h1 : (1 : ℝ) ≤ ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖ *
      ‖NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • T)‖ := by
    calc
      (1 : ℝ) = ‖(1 : E →L[ℂ] E)‖ := norm_one.symm
      _ = ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T) *
          NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • T)‖ := congrArg norm hprod.symm
      _ ≤ _ := norm_mul_le _ _
  nlinarith [norm_nonneg (NormedSpace.exp ((Complex.I * (t : ℂ)) • T))]

/-- For a Hermitian operator `T` on a complex Banach space, `exp ((I * t) • T)` defines a
surjective complex linear isometry `E ≃ₗᵢ[ℂ] E` for every `t : ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def IsHermitianOperator.exp_linearIsometryEquiv {T : E →L[ℂ] E}
    (hT : IsHermitianOperator T) (t : ℝ) : E ≃ₗᵢ[ℂ] E :=
  { ((Complex.I * (t : ℂ)) • T).expEquiv.toLinearEquiv with
    norm_map' := fun x ↦ by
      refine le_antisymm ?_ ?_
      · calc
          ‖((Complex.I * (t : ℂ)) • T).expEquiv x‖
              = ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T) x‖ := by
                  rw [ContinuousLinearMap.expEquiv_apply]
          _ ≤ ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖ * ‖x‖ :=
              ContinuousLinearMap.le_opNorm _ x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hT.norm_exp_I_mul_smul_le_one t)
              (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      · have hneg_eq : -((Complex.I * (t : ℂ)) • T) = (Complex.I * ((-t : ℝ) : ℂ)) • T := by
          rw [← neg_smul]
          congr 1
          push_cast
          ring
        have hx : ((Complex.I * (t : ℂ)) • T).expEquiv.symm
            (((Complex.I * (t : ℂ)) • T).expEquiv x) = x :=
          ContinuousLinearEquiv.symm_apply_apply _ x
        calc
          ‖x‖ = ‖((Complex.I * (t : ℂ)) • T).expEquiv.symm
              (((Complex.I * (t : ℂ)) • T).expEquiv x)‖ := by rw [hx]
          _ = ‖NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • T)
              (((Complex.I * (t : ℂ)) • T).expEquiv x)‖ := by
              rw [ContinuousLinearMap.expEquiv_symm_apply, hneg_eq]
          _ ≤ ‖NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • T)‖ *
              ‖((Complex.I * (t : ℂ)) • T).expEquiv x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖((Complex.I * (t : ℂ)) • T).expEquiv x‖ :=
              mul_le_mul_of_nonneg_right (hT.norm_exp_I_mul_smul_le_one (-t)) (norm_nonneg _)
          _ = ‖((Complex.I * (t : ℂ)) • T).expEquiv x‖ := one_mul _ }

/-- Pointwise evaluation of `IsHermitianOperator.exp_linearIsometryEquiv`. -/
@[simp, grind =]
theorem IsHermitianOperator.exp_linearIsometryEquiv_apply {T : E →L[ℂ] E}
    (hT : IsHermitianOperator T) (t : ℝ) (x : E) :
    hT.exp_linearIsometryEquiv t x = NormedSpace.exp ((Complex.I * (t : ℂ)) • T) x :=
  ContinuousLinearMap.expEquiv_apply ((Complex.I * (t : ℂ)) • T) x

/-- Coercion of `IsHermitianOperator.exp_linearIsometryEquiv` to `E →L[ℂ] E`. -/
@[simp]
theorem IsHermitianOperator.coe_exp_linearIsometryEquiv {T : E →L[ℂ] E}
    (hT : IsHermitianOperator T) (t : ℝ) :
    (hT.exp_linearIsometryEquiv t : E →L[ℂ] E) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • T) :=
  ContinuousLinearMap.ext (hT.exp_linearIsometryEquiv_apply t)

/-- Pointwise evaluation of the inverse of `IsHermitianOperator.exp_linearIsometryEquiv`. -/
@[simp, grind =]
theorem IsHermitianOperator.exp_linearIsometryEquiv_symm_apply {T : E →L[ℂ] E}
    (hT : IsHermitianOperator T) (t : ℝ) (x : E) :
    (hT.exp_linearIsometryEquiv t).symm x =
      NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • T) x := by
  have h1 : (hT.exp_linearIsometryEquiv t).symm x =
      ((Complex.I * (t : ℂ)) • T).expEquiv.symm x := rfl
  have hneg_eq : -((Complex.I * (t : ℂ)) • T) = (Complex.I * ((-t : ℝ) : ℂ)) • T := by
    rw [← neg_smul]
    congr 1
    push_cast
    ring
  rw [h1, ContinuousLinearMap.expEquiv_symm_apply, hneg_eq]

/-- Coercion of the inverse of `IsHermitianOperator.exp_linearIsometryEquiv` to `E →L[ℂ] E`. -/
theorem IsHermitianOperator.coe_exp_linearIsometryEquiv_symm {T : E →L[ℂ] E}
    (hT : IsHermitianOperator T) (t : ℝ) :
    ((hT.exp_linearIsometryEquiv t).symm : E →L[ℂ] E) =
      NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • T) :=
  ContinuousLinearMap.ext (hT.exp_linearIsometryEquiv_symm_apply t)

/-- On a complex Banach space `E`, `IsHermitianOperator T` is equivalent to
`IsVidavLumerHermitian T` in `E →L[ℂ] E`. -/
theorem isHermitianOperator_iff_isVidavLumerHermitian {T : E →L[ℂ] E} :
    IsHermitianOperator T ↔ IsVidavLumerHermitian T :=
  ⟨fun hT ↦ isVidavLumerHermitian_of_norm_exp_le_one hT.norm_exp_I_mul_smul_le_one,
    fun hT z hz ↦ hT z (spatialNumericalRange_subset_algNumericalRange T hz)⟩

/-- On a complex Banach space `E`, `IsHermitianOperator T` is equivalent to
`∀ t : ℝ, ‖exp ((I * t) • T)‖ ≤ 1`. -/
theorem isHermitianOperator_iff_norm_exp_le_one {T : E →L[ℂ] E} :
    IsHermitianOperator T ↔ ∀ t : ℝ, ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖ ≤ 1 :=
  ⟨fun hT ↦ hT.norm_exp_I_mul_smul_le_one,
    fun h ↦ isHermitianOperator_iff_isVidavLumerHermitian.mpr
      (isVidavLumerHermitian_of_norm_exp_le_one h)⟩

/-- On a nontrivial complex Banach space `E`, `IsHermitianOperator T` is equivalent to
`∀ t : ℝ, ‖exp ((I * t) • T)‖ = 1`. -/
theorem isHermitianOperator_iff_norm_exp_eq_one [Nontrivial E] {T : E →L[ℂ] E} :
    IsHermitianOperator T ↔ ∀ t : ℝ, ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖ = 1 :=
  isHermitianOperator_iff_isVidavLumerHermitian.trans isVidavLumerHermitian_iff_norm_exp_eq_one

end Banach

end ExponentialAndVidavLumer

section LittleO

/-- If `‖1 + (I * t) • T‖ ≤ 1 + g t` near `0` with `g =o[𝓝 0] (fun t ↦ t)`, then `T` is
Hermitian (without assuming completeness). -/
theorem isHermitianOperator_of_norm_one_add_le_one_add_isLittleO {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {T : E →L[ℂ] E} {g : ℝ → ℝ}
    (hg : g =o[𝓝 0] (fun t : ℝ ↦ t))
    (hbound : ∀ᶠ t : ℝ in 𝓝 0,
      ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ ≤ 1 + g t) :
    IsHermitianOperator T := by
  rintro z hz
  obtain ⟨x, hx, f, hf, rfl⟩ := mem_spatialNumericalRange_iff.mp hz
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
  rw [hx, RCLike.ofReal_one, one_pow] at hfx
  rw [hx] at hfn
  have hle_g : ∀ᶠ t : ℝ in 𝓝 0, -t * (f (T x)).im ≤ g t := by
    filter_upwards [hbound] with t ht
    have hre : 1 - t * (f (T x)).im ≤ ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ := by
      have hval : (f (((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T) x)).re =
          1 - t * (f (T x)).im := by
        simp only [add_apply, one_apply_eq_self, smul_apply, map_add, map_smul, smul_eq_mul, hfx,
          Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero,
          zero_sub]
        ring
      rw [← hval]
      calc
        (f (((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T) x)).re
            ≤ ‖f (((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T) x)‖ := Complex.re_le_norm _
        _ ≤ ‖f‖ * ‖((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T) x‖ := f.le_opNorm _
        _ ≤ 1 * (‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ * ‖x‖) := by
            rw [hfn]
            exact mul_le_mul_of_nonneg_left
              (((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T).le_opNorm x) zero_le_one
        _ = ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ := by rw [hx, mul_one, one_mul]
    linarith
  have habs_le : ∀ ε : ℝ, 0 < ε → |(f (T x)).im| ≤ ε := fun ε hε ↦ by
    have hg_eps : ∀ᶠ t : ℝ in 𝓝 0, ‖g t‖ ≤ ε * ‖t‖ := hg.bound hε
    have hev : ∀ᶠ t : ℝ in 𝓝 0, -t * (f (T x)).im ≤ ε * |t| := by
      filter_upwards [hle_g, hg_eps] with t ht1 ht2
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at ht2
      exact ht1.trans ((le_abs_self (g t)).trans ht2)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    have hpos_mem : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
      linarith
    have hneg_mem : dist (-(δ / 2)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ_pos)]
      linarith
    have h1 := hδ hpos_mem
    have h2 := hδ hneg_mem
    rw [abs_of_pos (half_pos hδ_pos)] at h1
    rw [abs_neg, abs_of_pos (half_pos hδ_pos)] at h2
    have hneg_le : -(f (T x)).im ≤ ε := by
      have : -(δ / 2) * (f (T x)).im ≤ (δ / 2) * ε := by linarith
      exact le_of_mul_le_mul_left (by linarith) (half_pos hδ_pos)
    have hpos_le : (f (T x)).im ≤ ε := by
      have : (δ / 2) * (f (T x)).im ≤ (δ / 2) * ε := by linarith
      exact le_of_mul_le_mul_left (by linarith) (half_pos hδ_pos)
    exact abs_le.mpr ⟨by linarith, hpos_le⟩
  by_contra hne
  have hhalf : |(f (T x)).im| ≤ |(f (T x)).im| / 2 :=
    habs_le (|(f (T x)).im| / 2) (half_pos (abs_pos.mpr hne))
  linarith [abs_pos.mpr hne]

/-- If `‖1 + (I * t) • T‖ - 1 = o(t)` as `t → 0`, then `T` is Hermitian. -/
theorem isHermitianOperator_of_isLittleO_norm_one_add {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {T : E →L[ℂ] E}
    (h : (fun t : ℝ ↦ ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ - 1) =o[𝓝 0]
      (fun t : ℝ ↦ t)) :
    IsHermitianOperator T :=
  isHermitianOperator_of_norm_one_add_le_one_add_isLittleO h
    (Eventually.of_forall fun _ ↦ by linarith)

/-- On a nontrivial complex normed space, every Hermitian operator satisfies
`‖1 + (I * t) • T‖ - 1 = o(t)` as `t → 0`. -/
theorem IsHermitianOperator.isLittleO_norm_one_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] {T : E →L[ℂ] E} (hT : IsHermitianOperator T) :
    (fun t : ℝ ↦ ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ - 1) =o[𝓝 0]
      (fun t : ℝ ↦ t) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : E := (‖v‖ : ℂ)⁻¹ • v
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℂ x
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
  rw [hx, RCLike.ofReal_one, one_pow] at hfx
  rw [hx] at hfn
  have him : (f (T x)).im = 0 := isHermitianOperator_iff_forall_dualitySet.mp hT x f hf
  have hge_one : ∀ t : ℝ, 1 ≤ ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ := fun t ↦ by
    have hval : (f (((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T) x)).re = 1 := by
      simp only [add_apply, one_apply_eq_self, smul_apply, map_add, map_smul, smul_eq_mul, hfx,
        Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, him, zero_mul, sub_zero, mul_zero, add_zero]
    calc
      (1 : ℝ) = (f (((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T) x)).re := hval.symm
      _ ≤ ‖f (((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T) x)‖ := Complex.re_le_norm _
      _ ≤ ‖f‖ * ‖((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T) x‖ := f.le_opNorm _
      _ ≤ 1 * (‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ * ‖x‖) := by
          rw [hfn]
          exact mul_le_mul_of_nonneg_left
            (((1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T).le_opNorm x) zero_le_one
      _ = ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ := by rw [hx, mul_one, one_mul]
  have hsq_o : (fun t : ℝ ↦ t ^ 2 * ‖T‖ ^ 2) =o[𝓝 0] (fun t : ℝ ↦ t) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : Tendsto (fun t : ℝ ↦ |t| * ‖T‖ ^ 2) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    filter_upwards [hcont.eventually (ge_mem_nhds hc)] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg ‖T‖),
      sq, mul_assoc]
    calc
      |t| * (|t| * ‖T‖ ^ 2) = (|t| * ‖T‖ ^ 2) * |t| := by ring
      _ ≤ c * |t| := mul_le_mul_of_nonneg_right ht (abs_nonneg t)
  have hlt : ∀ᶠ t : ℝ in 𝓝 0, |t| * ‖T‖ < 1 := by
    have hcont : Tendsto (fun t : ℝ ↦ |t| * ‖T‖) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact hcont.eventually (gt_mem_nhds zero_lt_one)
  have hO : (fun t : ℝ ↦ ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ - 1) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 2 * ‖T‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.mono hlt fun t ht ↦ ?_)
    have hnonneg : 0 ≤ ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ - 1 :=
      sub_nonneg.mpr (hge_one t)
    have hle : ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ - 1 ≤ t ^ 2 * ‖T‖ ^ 2 := by
      linarith [hT.norm_one_add_I_mul_smul_le ht]
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg,
      abs_of_nonneg (by positivity : 0 ≤ t ^ 2 * ‖T‖ ^ 2)] using hle
  exact hO.trans_isLittleO hsq_o

/-- **Fleming–Jamison–Berkson infinitesimal characterization**: on a nontrivial complex normed
space `E`, `T` is Hermitian if and only if `‖1 + (I * t) • T‖ - 1 = o(t)` as `t → 0`. -/
theorem isHermitianOperator_iff_isLittleO_norm_one_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] {T : E →L[ℂ] E} :
    IsHermitianOperator T ↔
      (fun t : ℝ ↦ ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ - 1) =o[𝓝 0]
        (fun t : ℝ ↦ t) :=
  ⟨IsHermitianOperator.isLittleO_norm_one_add, isHermitianOperator_of_isLittleO_norm_one_add⟩

/-- Complete equivalence (`List.TFAE`) of all standard characterizations of a Hermitian operator
on a nontrivial complex Banach space `E`. -/
theorem isHermitianOperator_tfae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] (T : E →L[ℂ] E) :
    List.TFAE [
      IsHermitianOperator T,
      ∀ x : E, ∀ f ∈ TauCeti.dualitySet ℂ x, (f (T x)).im = 0,
      ∃ s : E → E → ℂ, IsSemiInnerProduct ℂ s ∧ ∀ x : E, (s (T x) x).im = 0,
      ∀ s : E → E → ℂ, IsSemiInnerProduct ℂ s → ∀ x : E, (s (T x) x).im = 0,
      IsVidavLumerHermitian T,
      ∀ t : ℝ, ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖ ≤ 1,
      ∀ t : ℝ, ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • T)‖ = 1,
      (fun t : ℝ ↦ ‖(1 : E →L[ℂ] E) + (Complex.I * (t : ℂ)) • T‖ - 1) =o[𝓝 0]
        (fun t : ℝ ↦ t)
    ] := by
  tfae_have 1 ↔ 2 := isHermitianOperator_iff_forall_dualitySet
  tfae_have 1 ↔ 3 := isHermitianOperator_iff_exists_isSemiInnerProduct
  tfae_have 1 ↔ 4 := isHermitianOperator_iff_forall_isSemiInnerProduct
  tfae_have 1 ↔ 5 := isHermitianOperator_iff_isVidavLumerHermitian
  tfae_have 1 ↔ 6 := isHermitianOperator_iff_norm_exp_le_one
  tfae_have 1 ↔ 7 := isHermitianOperator_iff_norm_exp_eq_one
  tfae_have 1 ↔ 8 := isHermitianOperator_iff_isLittleO_norm_one_add
  tfae_finish

end LittleO

/-! ### Concrete Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- The diagonal Pauli-`Z` operator `diagPauliZ2` on `EuclideanSpace ℂ (Fin 2)` is Hermitian. -/
theorem isHermitianOperator_diagPauliZ2 : IsHermitianOperator diagPauliZ2 :=
  isHermitianOperator_iff_isVidavLumerHermitian.mpr isVidavLumerHermitian_diagPauliZ2

/-- The nilpotent shift operator `nilpotentShift2` on `EuclideanSpace ℂ (Fin 2)` is not
Hermitian. -/
theorem not_isHermitianOperator_nilpotentShift2 : ¬ IsHermitianOperator nilpotentShift2 :=
  fun h ↦ not_isVidavLumerHermitian_nilpotentShift2
    (isHermitianOperator_iff_isVidavLumerHermitian.mp h)

end Witnesses

end NormedSpace
