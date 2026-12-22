module

public import PaperLib.Analysis.Sobolev.CircleReal.NemytskiiBoot
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Integer-Order Regularity and Equivariance of Nemytskii Operators

This module defines the real Nemytskii composition map `nemytskii` on `Sobolev.CircleRealSobolev s`
(`1 / 2 < s`) and proves its basic equivariance properties (zero, constants, identity, translations,
reflections, and inclusions) together with `H¹` and integer-order `H^k` (`k ≥ 1`) stability,
uniform closed-ball bounds, and continuity for `g ∈ C^k(ℝ, ℝ)`.

## Main definitions

* `Sobolev.CircleRealSobolev.nemytskii`: the Nemytskii composition map `u ↦ g ∘ u` on
  `CircleRealSobolev s` (`1 / 2 < s`), returning `0` if `g ∘ u ∉ H^s`.

## Main statements

* `Sobolev.CircleRealSobolev.nemytskii_eq_of_forall_toRealContinuousMap_apply`,
  `Sobolev.CircleRealSobolev.toRealContinuousMap_nemytskii_of_exists`.
* `Sobolev.CircleRealSobolev.nemytskii_zero`, `Sobolev.CircleRealSobolev.nemytskii_const`,
  `Sobolev.CircleRealSobolev.nemytskii_id`, `Sobolev.CircleRealSobolev.shift_nemytskii`,
  `Sobolev.CircleRealSobolev.reflect_nemytskii`,
  `Sobolev.CircleRealSobolev.inclusion_nemytskii_of_exists`.
* `Sobolev.CircleRealSobolev.toRealContinuousMap_nemytskii_nat`,
  `Sobolev.CircleRealSobolev.exists_norm_nemytskii_le_nat`,
  `Sobolev.CircleRealSobolev.continuous_nemytskii_nat`.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, Section 3.
* Timothy E. Faver, Hermen Jan Hupkes, J. Douglas Wright, *Small-amplitude periodic traveling
  waves in dimer Fermi-Pasta-Ulam-Tsingou lattices*, arXiv:2412.17733 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real TauCeti Topology
open scoped ContDiff NNReal Sobolev.CircleRealSobolev

namespace Sobolev.CircleRealSobolev

variable {s t : ℝ}

/-! ### Definition and equivariance properties of `nemytskii` -/

/-- The **Nemytskii composition map** of `g : ℝ → ℝ` on `CircleRealSobolev s` (`1 / 2 < s`):
returns the unique element `w ∈ CircleRealSobolev s` whose continuous representative is `g ∘ u`,
if one exists, and `0` otherwise. -/
def nemytskii (hs : 1 / 2 < s) (g : ℝ → ℝ) (u : CircleRealSobolev s) : CircleRealSobolev s :=
  let _ := Classical.propDecidable
  if h : ∃ w : CircleRealSobolev s,
      ∀ x : AddCircle (2 * π), toRealContinuousMap hs w x = g (toRealContinuousMap hs u x)
  then h.choose
  else 0

/-- Characterization of `nemytskii` by continuous representatives: if `toRealContinuousMap hs w`
equals `x ↦ g (toRealContinuousMap hs u x)`, then `nemytskii hs g u = w`. -/
theorem nemytskii_eq_of_forall_toRealContinuousMap_apply (hs : 1 / 2 < s) {g : ℝ → ℝ}
    {u w : CircleRealSobolev s}
    (h : ∀ x : AddCircle (2 * π), toRealContinuousMap hs w x = g (toRealContinuousMap hs u x)) :
    nemytskii hs g u = w := by
  classical
  have hex : ∃ w' : CircleRealSobolev s,
      ∀ x : AddCircle (2 * π), toRealContinuousMap hs w' x = g (toRealContinuousMap hs u x) :=
    ⟨w, h⟩
  rw [nemytskii]
  split_ifs with h'
  · exact toRealContinuousMap_injective hs (ContinuousMap.ext fun x ↦ (h'.choose_spec x).trans
      (h x).symm)
  · exact absurd hex h'

/-- Pointwise evaluation of `nemytskii hs g u` whenever a Sobolev representative exists. -/
theorem toRealContinuousMap_nemytskii_of_exists (hs : 1 / 2 < s) {g : ℝ → ℝ}
    {u : CircleRealSobolev s}
    (hex : ∃ w : CircleRealSobolev s,
      ∀ x : AddCircle (2 * π), toRealContinuousMap hs w x = g (toRealContinuousMap hs u x))
    (x : AddCircle (2 * π)) :
    toRealContinuousMap hs (nemytskii hs g u) x = g (toRealContinuousMap hs u x) := by
  classical
  have hw := hex.choose_spec
  rw [nemytskii_eq_of_forall_toRealContinuousMap_apply hs hw]
  exact hw x

/-- `nemytskii hs g 0` is the constant mode `constMode (g 0)`. -/
@[simp]
theorem nemytskii_zero (hs : 1 / 2 < s) (g : ℝ → ℝ) :
    nemytskii hs g (0 : CircleRealSobolev s) = constMode (g 0) :=
  nemytskii_eq_of_forall_toRealContinuousMap_apply hs fun x ↦ by simp

/-- The Nemytskii map of a constant function is the constant mode. -/
@[simp]
theorem nemytskii_const (hs : 1 / 2 < s) (c : ℝ) (u : CircleRealSobolev s) :
    nemytskii hs (fun _ ↦ c) u = constMode c :=
  nemytskii_eq_of_forall_toRealContinuousMap_apply hs fun x ↦ by simp

/-- The Nemytskii map of the identity function is the identity. -/
@[simp]
theorem nemytskii_id (hs : 1 / 2 < s) (u : CircleRealSobolev s) :
    nemytskii hs id u = u :=
  nemytskii_eq_of_forall_toRealContinuousMap_apply hs fun _ ↦ rfl

/-- Shifting commutes unconditionally with `nemytskii`. -/
@[simp]
theorem shift_nemytskii (hs : 1 / 2 < s) (g : ℝ → ℝ) (φ : ℝ) (u : CircleRealSobolev s) :
    shift φ (nemytskii hs g u) = nemytskii hs g (shift φ u) := by
  classical
  by_cases hex : ∃ w : CircleRealSobolev s,
      ∀ x : AddCircle (2 * π), toRealContinuousMap hs w x = g (toRealContinuousMap hs u x)
  · have h1 : ∀ x : AddCircle (2 * π),
        toRealContinuousMap hs (shift φ (nemytskii hs g u)) x =
          g (toRealContinuousMap hs (shift φ u) x) := fun x ↦ by
      rw [toRealContinuousMap_shift, toRealContinuousMap_shift,
        toRealContinuousMap_nemytskii_of_exists hs hex]
    exact (nemytskii_eq_of_forall_toRealContinuousMap_apply hs h1).symm
  · have hex' : ¬ ∃ w' : CircleRealSobolev s,
        ∀ x : AddCircle (2 * π),
          toRealContinuousMap hs w' x = g (toRealContinuousMap hs (shift φ u) x) := by
      rintro ⟨w', hw'⟩
      refine hex ⟨shift (-φ) w', fun x ↦ ?_⟩
      rw [toRealContinuousMap_shift, hw' (x + ((-φ : ℝ) : AddCircle (2 * π))),
        toRealContinuousMap_shift, add_assoc, ← AddCircle.coe_add, neg_add_cancel,
        AddCircle.coe_zero, add_zero]
    have hA : nemytskii hs g u = 0 := by
      rw [nemytskii]
      split_ifs with h
      · exact absurd h hex
      · rfl
    have hB : nemytskii hs g (shift φ u) = 0 := by
      rw [nemytskii]
      split_ifs with h
      · exact absurd h hex'
      · rfl
    rw [hA, hB, map_zero]

/-- Reflection commutes unconditionally with `nemytskii`. -/
@[simp]
theorem reflect_nemytskii (hs : 1 / 2 < s) (g : ℝ → ℝ) (u : CircleRealSobolev s) :
    reflect (nemytskii hs g u) = nemytskii hs g (reflect u) := by
  classical
  by_cases hex : ∃ w : CircleRealSobolev s,
      ∀ x : AddCircle (2 * π), toRealContinuousMap hs w x = g (toRealContinuousMap hs u x)
  · have h1 : ∀ x : AddCircle (2 * π),
        toRealContinuousMap hs (reflect (nemytskii hs g u)) x =
          g (toRealContinuousMap hs (reflect u) x) := fun x ↦ by
      rw [toRealContinuousMap_reflect, toRealContinuousMap_reflect,
        toRealContinuousMap_nemytskii_of_exists hs hex]
    exact (nemytskii_eq_of_forall_toRealContinuousMap_apply hs h1).symm
  · have hex' : ¬ ∃ w' : CircleRealSobolev s,
        ∀ x : AddCircle (2 * π),
          toRealContinuousMap hs w' x = g (toRealContinuousMap hs (reflect u) x) := by
      rintro ⟨w', hw'⟩
      refine hex ⟨reflect w', fun x ↦ ?_⟩
      rw [toRealContinuousMap_reflect, hw' (-x), toRealContinuousMap_reflect, neg_neg]
    have hA : nemytskii hs g u = 0 := by
      rw [nemytskii]
      split_ifs with h
      · exact absurd h hex
      · rfl
    have hB : nemytskii hs g (reflect u) = 0 := by
      rw [nemytskii]
      split_ifs with h
      · exact absurd h hex'
      · rfl
    rw [hA, hB, map_zero]

/-- Sobolev inclusion commutes with `nemytskii` whenever the composition exists in `H^s`. -/
theorem inclusion_nemytskii_of_exists (ht : 1 / 2 < t) (hts : t ≤ s) {g : ℝ → ℝ}
    {u : CircleRealSobolev s}
    (hex : ∃ w : CircleRealSobolev s,
      ∀ x : AddCircle (2 * π),
        toRealContinuousMap (ht.trans_le hts) w x =
          g (toRealContinuousMap (ht.trans_le hts) u x)) :
    inclusion hts (nemytskii (ht.trans_le hts) g u) = nemytskii ht g (inclusion hts u) := by
  refine (nemytskii_eq_of_forall_toRealContinuousMap_apply ht fun x ↦ ?_).symm
  rw [toRealContinuousMap_inclusion, toRealContinuousMap_inclusion,
    toRealContinuousMap_nemytskii_of_exists (ht.trans_le hts) hex]

/-! ### `H¹` and integer `H^k` (`k ≥ 1`) regularity -/

private theorem tendsto_continuousMap_comp_truncate {s : ℝ} (hs : 1 / 2 < s)
    {h : ℝ → ℝ} (hh : Continuous h) (u : CircleRealSobolev s) :
    Tendsto
      (fun N ↦ (⟨fun x ↦ h (toRealContinuousMap hs (truncate N s u) x),
        hh.comp (toRealContinuousMap hs (truncate N s u)).continuous⟩ :
        C(AddCircle (2 * π), ℝ)))
      atTop
      (𝓝 ⟨fun x ↦ h (toRealContinuousMap hs u x),
        hh.comp (toRealContinuousMap hs u).continuous⟩) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ :=
    norm_toRealContinuousMap_sub_comp_tendsto_zero hs hh u (show 0 < ε / 2 by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (tendsto_truncate s u) δ hδ
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hdist : ‖truncate N s u - u‖ ≤ δ := by
    simpa [dist_eq_norm] using (hN₀ N hN).le
  have hsub : (⟨fun x ↦ h (toRealContinuousMap hs (truncate N s u) x),
        hh.comp (toRealContinuousMap hs (truncate N s u)).continuous⟩ :
        C(AddCircle (2 * π), ℝ)) -
      ⟨fun x ↦ h (toRealContinuousMap hs u x),
        hh.comp (toRealContinuousMap hs u).continuous⟩ =
      ⟨fun x ↦ h (toRealContinuousMap hs (truncate N s u) x) -
          h (toRealContinuousMap hs u x),
        (hh.comp (toRealContinuousMap hs (truncate N s u)).continuous).sub
          (hh.comp (toRealContinuousMap hs u).continuous)⟩ :=
    rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hsub]
  exact (hδ_spec (truncate N s u) hdist).trans_lt (by linarith)

private theorem weak_deriv_comp_truncate_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (u : CircleRealSobolev 1) (h1 : (1 / 2 : ℝ) < 1) (h01 : (0 : ℝ) + 1 ≤ 1) (N : ℕ) (n : ℤ) :
    (mulContinuous
        ⟨fun x ↦ deriv g (toRealContinuousMap h1 (truncate N 1 u) x),
          (hg.continuous_deriv le_rfl).comp
            (toRealContinuousMap h1 (truncate N 1 u)).continuous⟩
        (derivative h01 (truncate N 1 u))).coeff n =
      (I * n : ℂ) *
        (ofRealContinuousMap
          ⟨fun x ↦ g (toRealContinuousMap h1 (truncate N 1 u) x),
            hg.continuous.comp
              (toRealContinuousMap h1 (truncate N 1 u)).continuous⟩).coeff n := by
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  let uN2 : CircleRealSobolev 2 := truncate N 2 u
  have huN : inclusion (show (1 : ℝ) ≤ 2 by norm_num) uN2 = truncate N 1 u :=
    ext_coeff fun m ↦ by simp [uN2]
  let FN : C(AddCircle (2 * π), ℝ) :=
    ⟨fun x ↦ g (toRealContinuousMap h1 (truncate N 1 u) x),
      hg.continuous.comp (toRealContinuousMap h1 (truncate N 1 u)).continuous⟩
  let dgN : C(AddCircle (2 * π), ℝ) :=
    ⟨fun x ↦ deriv g (toRealContinuousMap h1 (truncate N 1 u) x),
      (hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 (truncate N 1 u)).continuous⟩
  let duN : C(AddCircle (2 * π), ℝ) :=
    toRealContinuousMap h1 (derivative (show (1 : ℝ) + 1 ≤ 2 by norm_num) uN2)
  have hduN_eq : derivative h01 (truncate N 1 u) = ofRealContinuousMap duN := by
    have hd : derivative h01 (truncate N 1 u) =
        inclusion (show (0 : ℝ) ≤ 1 by norm_num)
          (derivative (show (1 : ℝ) + 1 ≤ 2 by norm_num) uN2) := by
      rw [← huN, derivative_inclusion, inclusion_derivative]
    rw [hd, ← ofRealContinuousMap_toRealContinuousMap h1]
  have hmul_eq : mulContinuous dgN (derivative h01 (truncate N 1 u)) =
      ofRealContinuousMap (dgN * duN) := by
    rw [hduN_eq, mulContinuous_ofRealContinuousMap]
  have hderiv_N (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ ((FN y : ℝ) : ℂ)) ((Complex.ofReal ∘ ⇑(dgN * duN)) x) x := by
    have hd_u : HasDerivAt (fun y : ℝ ↦ toRealContinuousMap h1 (truncate N 1 u) y)
        (duN x) x := by
      rw [← huN]
      simpa only [toRealContinuousMap_inclusion] using
        hasDerivAt_toRealContinuousMap h1 (show (1 : ℝ) + 1 ≤ 2 by norm_num) uN2 x
    have hd_g : HasDerivAt g (deriv g (toRealContinuousMap h1 (truncate N 1 u) x))
        (toRealContinuousMap h1 (truncate N 1 u) x) :=
      ((hg.differentiable one_ne_zero).differentiableAt).hasDerivAt
    have hd_real : HasDerivAt (fun y : ℝ ↦ FN y) ((dgN * duN) x) x := by
      simpa [Function.comp_def, FN, dgN, mul_apply] using hd_g.comp x hd_u
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd_real
  rw [hmul_eq, coeff_ofRealContinuousMap, coeff_ofRealContinuousMap]
  change AddCircle.fourierCoeff (Complex.ofReal ∘ ⇑(dgN * duN)) n =
    (I * n : ℂ) * AddCircle.fourierCoeff (Complex.ofReal ∘ ⇑FN) n
  rw [TauCeti.fourierCoeff_of_hasDerivAt (f := Complex.ofReal ∘ ⇑FN) hderiv_N
    (Complex.continuous_ofReal.comp (dgN * duN).continuous) n, smul_eq_mul]
  congr 1
  push_cast
  field_simp [h2pi]

private theorem coeff_mulContinuous_deriv_comp_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (u : CircleRealSobolev 1) (h1 : (1 / 2 : ℝ) < 1) (h01 : (0 : ℝ) + 1 ≤ 1) (n : ℤ) :
    (mulContinuous
        ⟨fun x ↦ deriv g (toRealContinuousMap h1 u x),
          (hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 u).continuous⟩
        (derivative h01 u)).coeff n =
      (I * n : ℂ) *
        (ofRealContinuousMap
          ⟨fun x ↦ g (toRealContinuousMap h1 u x),
            hg.continuous.comp (toRealContinuousMap h1 u).continuous⟩).coeff n := by
  have hF_lim : Tendsto
      (fun N ↦ ofRealContinuousMap
        ⟨fun x ↦ g (toRealContinuousMap h1 (truncate N 1 u) x),
          hg.continuous.comp (toRealContinuousMap h1 (truncate N 1 u)).continuous⟩)
      atTop
      (𝓝 (ofRealContinuousMap
        ⟨fun x ↦ g (toRealContinuousMap h1 u x),
          hg.continuous.comp (toRealContinuousMap h1 u).continuous⟩)) :=
    (ofRealContinuousMap.continuous.tendsto _).comp
      (tendsto_continuousMap_comp_truncate h1 hg.continuous u)
  have hdg_lim : Tendsto
      (fun N ↦ (⟨fun x ↦ deriv g (toRealContinuousMap h1 (truncate N 1 u) x),
        (hg.continuous_deriv le_rfl).comp
          (toRealContinuousMap h1 (truncate N 1 u)).continuous⟩ :
        C(AddCircle (2 * π), ℝ)))
      atTop
      (𝓝 ⟨fun x ↦ deriv g (toRealContinuousMap h1 u x),
        (hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 u).continuous⟩) :=
    tendsto_continuousMap_comp_truncate h1 (hg.continuous_deriv le_rfl) u
  have hv_lim : Tendsto
      (fun N ↦ mulContinuous
        ⟨fun x ↦ deriv g (toRealContinuousMap h1 (truncate N 1 u) x),
          (hg.continuous_deriv le_rfl).comp
            (toRealContinuousMap h1 (truncate N 1 u)).continuous⟩
        (derivative h01 (truncate N 1 u)))
      atTop
      (𝓝 (mulContinuous
        ⟨fun x ↦ deriv g (toRealContinuousMap h1 u x),
          (hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 u).continuous⟩
        (derivative h01 u))) := by
    have hpair := hdg_lim.prodMk_nhds
      (((derivative h01).continuous.tendsto u).comp (tendsto_truncate 1 u))
    exact (mulContinuous.continuous₂.tendsto _).comp hpair
  have hL : Tendsto (fun N ↦
      (mulContinuous
        ⟨fun x ↦ deriv g (toRealContinuousMap h1 (truncate N 1 u) x),
          (hg.continuous_deriv le_rfl).comp
            (toRealContinuousMap h1 (truncate N 1 u)).continuous⟩
        (derivative h01 (truncate N 1 u))).coeff n)
      atTop
      (𝓝 ((mulContinuous
        ⟨fun x ↦ deriv g (toRealContinuousMap h1 u x),
          (hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 u).continuous⟩
        (derivative h01 u)).coeff n)) := by
    have h := ((coeffCLM (s := 0) n).continuous.tendsto _).comp hv_lim
    simpa only [Function.comp_def, coeffCLM_apply] using h
  have hR : Tendsto (fun N ↦ (I * n : ℂ) *
      (ofRealContinuousMap
        ⟨fun x ↦ g (toRealContinuousMap h1 (truncate N 1 u) x),
          hg.continuous.comp
            (toRealContinuousMap h1 (truncate N 1 u)).continuous⟩).coeff n)
      atTop
      (𝓝 ((I * n : ℂ) * (ofRealContinuousMap
        ⟨fun x ↦ g (toRealContinuousMap h1 u x),
          hg.continuous.comp (toRealContinuousMap h1 u).continuous⟩).coeff n)) := by
    have h := (((coeffCLM (s := 0) n).continuous.tendsto _).comp hF_lim).const_mul (I * n : ℂ)
    simpa only [Function.comp_def, coeffCLM_apply] using h
  exact tendsto_nhds_unique hL
    (hR.congr fun N ↦ (weak_deriv_comp_truncate_one hg u h1 h01 N n).symm)

private theorem exists_nemytskii_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (u : CircleRealSobolev 1) :
    ∃ w : CircleRealSobolev 1,
      (∀ x : AddCircle (2 * π),
        toRealContinuousMap (by norm_num) w x = g (toRealContinuousMap (by norm_num) u x)) ∧
      derivative (show (0 : ℝ) + 1 ≤ 1 by norm_num) w =
        mulContinuous ⟨fun x ↦ deriv g (toRealContinuousMap (by norm_num) u x),
          (hg.continuous_deriv le_rfl).comp (toRealContinuousMap (by norm_num) u).continuous⟩
          (derivative (show (0 : ℝ) + 1 ≤ 1 by norm_num) u) ∧
      ‖w‖ ^ 2 ≤ 2 * ‖(⟨fun x ↦ g (toRealContinuousMap (by norm_num) u x),
        hg.continuous.comp (toRealContinuousMap (by norm_num) u).continuous⟩ :
        C(AddCircle (2 * π), ℝ))‖ ^ 2 +
        2 * ‖(⟨fun x ↦ deriv g (toRealContinuousMap (by norm_num) u x),
          (hg.continuous_deriv le_rfl).comp (toRealContinuousMap (by norm_num) u).continuous⟩ :
          C(AddCircle (2 * π), ℝ))‖ ^ 2 * ‖u‖ ^ 2 := by
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h01 : (0 : ℝ) + 1 ≤ 1 := by norm_num
  let F : C(AddCircle (2 * π), ℝ) :=
    ⟨fun x ↦ g (toRealContinuousMap h1 u x),
      hg.continuous.comp (toRealContinuousMap h1 u).continuous⟩
  let dgC : C(AddCircle (2 * π), ℝ) :=
    ⟨fun x ↦ deriv g (toRealContinuousMap h1 u x),
      (hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 u).continuous⟩
  let u₀ : CircleRealSobolev 0 := ofRealContinuousMap F
  let v₀ : CircleRealSobolev 0 := mulContinuous dgC (derivative h01 u)
  obtain ⟨w₀, hwu, hdw⟩ := exists_inclusion_eq_and_derivative_eq u₀ v₀
    (coeff_mulContinuous_deriv_comp_one hg u h1 h01)
  let w : CircleRealSobolev 1 := castOrder (zero_add (1 : ℝ)) w₀
  have hw_inc : inclusion (show (0 : ℝ) ≤ 1 by norm_num) w = u₀ := by
    refine ext_coeff fun n ↦ ?_
    have hn := congrArg (fun a : CircleRealSobolev 0 ↦ a.coeff n) hwu
    simpa [w, coeff_castOrder] using hn
  have hwF : toRealContinuousMap h1 w = F :=
    toRealContinuousMap_eq_of_inclusion_eq_ofRealContinuousMap h1 hw_inc
  have hdw' : derivative h01 w = v₀ := by
    refine ext_coeff fun n ↦ ?_
    have hn := congrArg (fun a : CircleRealSobolev 0 ↦ a.coeff n) hdw
    simpa [w, coeff_castOrder] using hn
  refine ⟨w, fun x ↦ ?_, hdw', ?_⟩
  · simpa only [F, ContinuousMap.coe_mk] using
      congrArg (fun φ : C(AddCircle (2 * π), ℝ) ↦ φ x) hwF
  · have hsq := norm_sq_le_of_derivative (by norm_num : (0 : ℝ) + 1 = 1) w
    rw [hw_inc, hdw'] at hsq
    have h1' : ‖u₀‖ ≤ ‖F‖ := norm_ofRealContinuousMap_le F
    have h2' : ‖v₀‖ ≤ ‖dgC‖ * ‖u‖ :=
      (norm_mulContinuous_le dgC (derivative h01 u)).trans
        (mul_le_mul_of_nonneg_left (norm_derivative_le h01 u) (norm_nonneg dgC))
    have h2'' : ‖v₀‖ ^ 2 ≤ ‖dgC‖ ^ 2 * ‖u‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg v₀) h2' 2
      rwa [mul_pow] at hp
    have h1'' : ‖u₀‖ ^ 2 ≤ ‖F‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg u₀) h1' 2
    calc
      ‖w‖ ^ 2 ≤ 2 * ‖u₀‖ ^ 2 + 2 * ‖v₀‖ ^ 2 := hsq
      _ ≤ 2 * ‖F‖ ^ 2 + 2 * (‖dgC‖ ^ 2 * ‖u‖ ^ 2) := by gcongr
      _ = 2 * ‖F‖ ^ 2 + 2 * ‖dgC‖ ^ 2 * ‖u‖ ^ 2 := by ring

private theorem aux_nat_reg_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    (∀ u : CircleRealSobolev 1, ∃ w : CircleRealSobolev 1,
      ∀ x : AddCircle (2 * π),
        toRealContinuousMap (by norm_num) w x = g (toRealContinuousMap (by norm_num) u x)) ∧
    (∀ R : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : CircleRealSobolev 1, ‖u‖ ≤ R →
      ‖nemytskii (by norm_num) g u‖ ≤ B) ∧
    Continuous (nemytskii (by norm_num : (1 / 2 : ℝ) < 1) g) := by
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hmem : ∀ u : CircleRealSobolev 1, ∃ w : CircleRealSobolev 1,
      ∀ x : AddCircle (2 * π), toRealContinuousMap h1 w x = g (toRealContinuousMap h1 u x) :=
    fun u ↦ by
      obtain ⟨w, hw, _, _⟩ := exists_nemytskii_one hg u
      exact ⟨w, hw⟩
  refine ⟨hmem, fun R ↦ ?_, ?_⟩
  · obtain ⟨Cg, _, hCg⟩ := norm_toRealContinuousMap_comp_le h1 hg.continuous R
    obtain ⟨Cdg, _, hCdg⟩ := norm_toRealContinuousMap_comp_le h1 (hg.continuous_deriv le_rfl) R
    refine ⟨√(2 * Cg ^ 2 + 2 * Cdg ^ 2 * (max R 0) ^ 2), Real.sqrt_nonneg _, fun u hu ↦ ?_⟩
    obtain ⟨w, hw, _, hwnorm⟩ := exists_nemytskii_one hg u
    rw [nemytskii_eq_of_forall_toRealContinuousMap_apply h1 hw]
    have hsq : ‖w‖ ^ 2 ≤ 2 * Cg ^ 2 + 2 * Cdg ^ 2 * (max R 0) ^ 2 := by
      have hgu := hCg u hu
      have hdgu := hCdg u hu
      have hu' : ‖u‖ ≤ max R 0 := hu.trans (le_max_left R 0)
      calc
        ‖w‖ ^ 2
          ≤ 2 * ‖(⟨fun x ↦ g (toRealContinuousMap h1 u x),
              hg.continuous.comp (toRealContinuousMap h1 u).continuous⟩ :
              C(AddCircle (2 * π), ℝ))‖ ^ 2 +
            2 * ‖(⟨fun x ↦ deriv g (toRealContinuousMap h1 u x),
              (hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 u).continuous⟩ :
              C(AddCircle (2 * π), ℝ))‖ ^ 2 * ‖u‖ ^ 2 := hwnorm
        _ ≤ 2 * Cg ^ 2 + 2 * Cdg ^ 2 * (max R 0) ^ 2 := by gcongr
    rw [← Real.sqrt_sq (norm_nonneg w)]
    exact Real.sqrt_le_sqrt hsq
  · rw [Metric.continuous_iff]
    intro u ε hε
    have h01 : (0 : ℝ) + 1 ≤ 1 := by norm_num
    have hd1 : (0 : ℝ) + 1 = (1 : ℝ) := by norm_num
    obtain ⟨Cu, _, hCu⟩ :=
      norm_toRealContinuousMap_comp_le h1 (hg.continuous_deriv le_rfl) (‖u‖ + 1)
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
      norm_toRealContinuousMap_sub_comp_tendsto_zero h1 hg.continuous u
        (show 0 < ε / 2 by positivity)
    have hε₂ : 0 < ε / (4 * (‖u‖ + 1) + 1) := by positivity
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
      norm_toRealContinuousMap_sub_comp_tendsto_zero h1 (hg.continuous_deriv le_rfl) u hε₂
    let δ₃ : ℝ := ε / (4 * (Cu + 1))
    have hδ₃ : 0 < δ₃ := by positivity
    refine ⟨min 1 (min δ₁ (min δ₂ δ₃)), lt_min zero_lt_one (lt_min hδ₁ (lt_min hδ₂ hδ₃)),
      fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    have hv1 : ‖v - u‖ < 1 := hv.trans_le (min_le_left _ _)
    have hvδ₁ : ‖v - u‖ ≤ δ₁ := (hv.le.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hvδ₂ : ‖v - u‖ ≤ δ₂ :=
      ((hv.le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hvδ₃ : ‖v - u‖ < δ₃ := by
      have hv' : ‖v - u‖ < min δ₁ (min δ₂ δ₃) := hv.trans_le (min_le_right _ _)
      have hv'' : ‖v - u‖ < min δ₂ δ₃ := hv'.trans_le (min_le_right _ _)
      exact hv''.trans_le (min_le_right _ _)
    have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
      calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
        _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ 1 + ‖u‖ := by linarith
        _ = ‖u‖ + 1 := add_comm _ _
    obtain ⟨wu, hwu, hdwu, _⟩ := exists_nemytskii_one hg u
    obtain ⟨wv, hwv, hdwv, _⟩ := exists_nemytskii_one hg v
    rw [nemytskii_eq_of_forall_toRealContinuousMap_apply h1 hwu,
      nemytskii_eq_of_forall_toRealContinuousMap_apply h1 hwv]
    have hsq := norm_sq_le_of_derivative hd1 (wv - wu)
    have hinc : ‖inclusion (show (0 : ℝ) ≤ 1 by norm_num) (wv - wu)‖ ≤ ε / 2 := by
      have hF : inclusion (show (0 : ℝ) ≤ 1 by norm_num) (wv - wu) =
          ofRealContinuousMap
            ⟨fun x ↦ g (toRealContinuousMap h1 v x) - g (toRealContinuousMap h1 u x),
              (hg.continuous.comp (toRealContinuousMap h1 v).continuous).sub
                (hg.continuous.comp (toRealContinuousMap h1 u).continuous)⟩ := by
        rw [map_sub, ← ofRealContinuousMap_toRealContinuousMap h1 wv,
          ← ofRealContinuousMap_toRealContinuousMap h1 wu, ← map_sub]
        congr 1
        ext x
        simp [hwv x, hwu x]
      rw [hF]
      exact (norm_ofRealContinuousMap_le _).trans (hδ₁_spec v hvδ₁)
    have hder : ‖derivative h01 (wv - wu)‖ < ε / 2 := by
      let df : C(AddCircle (2 * π), ℝ) :=
        ⟨fun x ↦ deriv g (toRealContinuousMap h1 v x) - deriv g (toRealContinuousMap h1 u x),
          ((hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 v).continuous).sub
            ((hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 u).continuous)⟩
      let dgu : C(AddCircle (2 * π), ℝ) :=
        ⟨fun x ↦ deriv g (toRealContinuousMap h1 u x),
          (hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 u).continuous⟩
      have hsub : derivative h01 (wv - wu) =
          mulContinuous df (derivative h01 v) +
            mulContinuous dgu (derivative h01 (v - u)) := by
        rw [map_sub, hdwv, hdwu, map_sub]
        have heq : (⟨fun x ↦ deriv g (toRealContinuousMap h1 v x),
            (hg.continuous_deriv le_rfl).comp (toRealContinuousMap h1 v).continuous⟩ :
            C(AddCircle (2 * π), ℝ)) - dgu = df := rfl
        rw [← heq, map_sub, sub_apply, map_sub]
        abel
      rw [hsub]
      have hterm1 : ‖mulContinuous df (derivative h01 v)‖ ≤ ε / 4 := by
        refine (norm_mulContinuous_le _ _).trans ?_
        have h1a := hδ₂_spec v hvδ₂
        have h1b : ‖derivative h01 v‖ ≤ ‖u‖ + 1 := (norm_derivative_le h01 v).trans hv_norm
        calc
          ‖df‖ * ‖derivative h01 v‖
            ≤ (ε / (4 * (‖u‖ + 1) + 1)) * (‖u‖ + 1) := by gcongr
          _ ≤ ε / 4 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
      have hterm2 : ‖mulContinuous dgu (derivative h01 (v - u))‖ < ε / 4 := by
        refine (norm_mulContinuous_le _ _).trans_lt ?_
        have h2a := hCu u (by linarith)
        have h2b : ‖derivative h01 (v - u)‖ ≤ ‖v - u‖ := norm_derivative_le h01 (v - u)
        calc
          ‖dgu‖ * ‖derivative h01 (v - u)‖
            ≤ Cu * ‖v - u‖ := by gcongr
          _ ≤ (Cu + 1) * ‖v - u‖ := by
              gcongr
              linarith [norm_nonneg (v - u)]
          _ < (Cu + 1) * δ₃ := mul_lt_mul_of_pos_left hvδ₃ (by positivity)
          _ = ε / 4 := by
              simp only [δ₃]
              field_simp [show Cu + 1 ≠ 0 by positivity]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hsq_lt : ‖wv - wu‖ ^ 2 < ε ^ 2 := by
      have h1_sq : 2 * ‖inclusion (show (0 : ℝ) ≤ 1 by norm_num) (wv - wu)‖ ^ 2 ≤
          2 * (ε / 2) ^ 2 := by gcongr
      have h2_sq : 2 * ‖derivative h01 (wv - wu)‖ ^ 2 < 2 * (ε / 2) ^ 2 := by gcongr
      have heps : 2 * (ε / 2) ^ 2 + 2 * (ε / 2) ^ 2 = ε ^ 2 := by ring
      linarith [hsq, h1_sq, h2_sq, heps]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

private lemma half_lt_nat_of_one_le (k : ℕ) (hk : 1 ≤ k) : (1 / 2 : ℝ) < (k : ℝ) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

private theorem aux_nat_reg (k : ℕ) (hk : 1 ≤ k) :
    ∀ {g : ℝ → ℝ}, ContDiff ℝ k g →
      (∀ u : CircleRealSobolev k, ∃ w : CircleRealSobolev k,
        ∀ x : AddCircle (2 * π),
          toRealContinuousMap (half_lt_nat_of_one_le k hk) w x =
            g (toRealContinuousMap (half_lt_nat_of_one_le k hk) u x)) ∧
      (∀ R : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : CircleRealSobolev k, ‖u‖ ≤ R →
        ‖nemytskii (half_lt_nat_of_one_le k hk) g u‖ ≤ B) ∧
      Continuous (nemytskii (half_lt_nat_of_one_le k hk) g) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro g hg
    have hg1 : ContDiff ℝ 1 g := by simpa using hg
    have h1 : (1 / 2 : ℝ) < ((1 : ℕ) : ℝ) := half_lt_nat_of_one_le 1 le_rfl
    have hbase := aux_nat_reg_one hg1
    refine ⟨fun u ↦ ?_, fun R ↦ ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hbase.1 (castOrder Nat.cast_one u)
      refine ⟨castOrder Nat.cast_one.symm w, fun x ↦ ?_⟩
      rw [toRealContinuousMap_castOrder Nat.cast_one.symm h1 w, hw x,
        toRealContinuousMap_castOrder Nat.cast_one]
    · obtain ⟨B, hB0, hB⟩ := hbase.2.1 R
      refine ⟨B, hB0, fun u hu ↦ ?_⟩
      have heq : nemytskii h1 g u =
          castOrder Nat.cast_one.symm (nemytskii (by norm_num) g (castOrder Nat.cast_one u)) := by
        refine nemytskii_eq_of_forall_toRealContinuousMap_apply h1 fun x ↦ ?_
        rw [toRealContinuousMap_castOrder Nat.cast_one.symm h1,
          toRealContinuousMap_nemytskii_of_exists (by norm_num)
            ⟨(hbase.1 (castOrder Nat.cast_one u)).choose,
              (hbase.1 (castOrder Nat.cast_one u)).choose_spec⟩ x,
          toRealContinuousMap_castOrder Nat.cast_one]
      rw [heq, norm_castOrder]
      exact hB (castOrder Nat.cast_one u) (by simpa [norm_castOrder] using hu)
    · have heq : nemytskii h1 g =
          fun u ↦ castOrder Nat.cast_one.symm
            (nemytskii (by norm_num) g (castOrder Nat.cast_one u)) := by
        funext u
        refine nemytskii_eq_of_forall_toRealContinuousMap_apply h1 fun x ↦ ?_
        rw [toRealContinuousMap_castOrder Nat.cast_one.symm h1,
          toRealContinuousMap_nemytskii_of_exists (by norm_num)
            ⟨(hbase.1 (castOrder Nat.cast_one u)).choose,
              (hbase.1 (castOrder Nat.cast_one u)).choose_spec⟩ x,
          toRealContinuousMap_castOrder Nat.cast_one]
      rw [heq]
      exact (continuous_castOrder Nat.cast_one.symm).comp
        (hbase.2.2.comp (continuous_castOrder Nat.cast_one))
  | succ k hk ih =>
    intro g hg
    have hk_half : (1 / 2 : ℝ) < (k : ℝ) := half_lt_nat_of_one_le k hk
    have hk1_half : (1 / 2 : ℝ) < ((k + 1 : ℕ) : ℝ) := half_lt_nat_of_one_le (k + 1) (by omega)
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk_der_le : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk_eq : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hg_k : ContDiff ℝ k g := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hdg : ContDiff ℝ k (deriv g) := hg.deriv'
    obtain ⟨_, hbd_k, hcont_k⟩ := ih hg_k
    obtain ⟨hmem_dg, hbd_dg, hcont_dg⟩ := ih hdg
    have hlift (u : CircleRealSobolev (k + 1 : ℕ)) :
        ∃ w : CircleRealSobolev (k + 1 : ℕ),
          (∀ x : AddCircle (2 * π),
            toRealContinuousMap hk1_half w x = g (toRealContinuousMap hk1_half u x)) ∧
          derivative hk_der_le w =
            mul hk_half (nemytskii hk_half (deriv g) (inclusion hk_le u))
              (derivative hk_der_le u) ∧
          ‖w‖ ^ 2 ≤ ‖(⟨fun x ↦ g (toRealContinuousMap hk1_half u x),
            hg.continuous.comp (toRealContinuousMap hk1_half u).continuous⟩ :
            C(AddCircle (2 * π), ℝ))‖ ^ 2 +
            4 * ‖mul hk_half (nemytskii hk_half (deriv g) (inclusion hk_le u))
              (derivative hk_der_le u)‖ ^ 2 := by
      let u_k := inclusion hk_le u
      let v₁ := nemytskii hk_half (deriv g) u_k
      let u' := derivative hk_der_le u
      let v := mul hk_half v₁ u'
      let F : C(AddCircle (2 * π), ℝ) :=
        ⟨fun x ↦ g (toRealContinuousMap hk1_half u x),
          hg.continuous.comp (toRealContinuousMap hk1_half u).continuous⟩
      let gC : C(AddCircle (2 * π), ℝ) := toRealContinuousMap hk_half v
      have hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F y) (gC x) x := fun x ↦ by
        have hd_u : HasDerivAt (fun y : ℝ ↦ toRealContinuousMap hk1_half u y)
            (toRealContinuousMap hk_half u' x) x :=
          hasDerivAt_toRealContinuousMap hk_half hk_der_le u x
        have hd_g : HasDerivAt g (deriv g (toRealContinuousMap hk1_half u x))
            (toRealContinuousMap hk1_half u x) :=
          ((hg.differentiable (by positivity)).differentiableAt).hasDerivAt
        have hcomp := hd_g.comp x hd_u
        have hval : deriv g (toRealContinuousMap hk1_half u x) *
            toRealContinuousMap hk_half u' x = gC x := by
          simp only [gC, v, toRealContinuousMap_mul, mul_apply]
          rw [toRealContinuousMap_nemytskii_of_exists hk_half (hmem_dg u_k)]
          simp [u_k]
        simpa [Function.comp_def, F, hval] using hcomp
      have hgv : ofRealContinuousMap gC = inclusion (by positivity : 0 ≤ (k : ℝ)) v := by
        rw [ofRealContinuousMap_toRealContinuousMap hk_half]
      obtain ⟨w₀, hFw₀, hdw₀, hnw₀⟩ :=
        exists_toRealContinuousMap_eq_and_derivative_eq_of_mem (by positivity : 0 ≤ (k : ℝ))
          F gC hF v hgv
      let w : CircleRealSobolev (k + 1 : ℕ) := castOrder hk_eq w₀
      refine ⟨w, fun x ↦ ?_, ?_, ?_⟩
      · rw [toRealContinuousMap_castOrder hk_eq hk1_half w₀]
        simp [hFw₀, F]
      · refine ext_coeff fun n ↦ ?_
        have hn := congrArg (fun a : CircleRealSobolev k ↦ a.coeff n) hdw₀
        simpa [w, coeff_castOrder] using hn
      · simpa [w, norm_castOrder] using hnw₀
    refine ⟨fun u ↦ let ⟨w, hw, _, _⟩ := hlift u; ⟨w, hw⟩, fun R ↦ ?_, ?_⟩
    · obtain ⟨Cg, _, hCg⟩ := norm_toRealContinuousMap_comp_le hk1_half hg.continuous R
      obtain ⟨Cdg, _, hCdg⟩ := hbd_dg R
      let Cm := ‖mul hk_half‖
      refine ⟨√(Cg ^ 2 + 4 * (Cm * Cdg * max R 0) ^ 2), Real.sqrt_nonneg _, fun u hu ↦ ?_⟩
      obtain ⟨w, hw, _, hwnorm⟩ := hlift u
      rw [nemytskii_eq_of_forall_toRealContinuousMap_apply hk1_half hw]
      have hinc_le : ‖inclusion hk_le u‖ ≤ R := (norm_inclusion_le hk_le u).trans hu
      have hmul_le : ‖mul hk_half (nemytskii hk_half (deriv g) (inclusion hk_le u))
          (derivative hk_der_le u)‖ ≤ Cm * Cdg * max R 0 := by
        have h1 := (mul hk_half).le_opNorm₂ (nemytskii hk_half (deriv g) (inclusion hk_le u))
          (derivative hk_der_le u)
        have h2 := hCdg (inclusion hk_le u) hinc_le
        have h3 := (norm_derivative_le hk_der_le u).trans (hu.trans (le_max_left R 0))
        calc
          ‖mul hk_half (nemytskii hk_half (deriv g) (inclusion hk_le u))
              (derivative hk_der_le u)‖
            ≤ Cm * ‖nemytskii hk_half (deriv g) (inclusion hk_le u)‖ *
                ‖derivative hk_der_le u‖ := h1
          _ ≤ Cm * Cdg * max R 0 := by gcongr
      have hsq : ‖w‖ ^ 2 ≤ Cg ^ 2 + 4 * (Cm * Cdg * max R 0) ^ 2 := by
        have hgu := hCg u hu
        have hmul_sq : ‖mul hk_half (nemytskii hk_half (deriv g) (inclusion hk_le u))
            (derivative hk_der_le u)‖ ^ 2 ≤ (Cm * Cdg * max R 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hmul_le 2
        calc ‖w‖ ^ 2 ≤ _ := hwnorm
          _ ≤ Cg ^ 2 + 4 * (Cm * Cdg * max R 0) ^ 2 := by gcongr
      rw [← Real.sqrt_sq (norm_nonneg w)]
      exact Real.sqrt_le_sqrt hsq
    · rw [continuous_iff_continuousAt]
      intro u
      have h_inc : Continuous fun v : CircleRealSobolev (k + 1 : ℕ) ↦
          inclusion hk_le (nemytskii hk1_half g v) := by
        have heq : (fun v : CircleRealSobolev (k + 1 : ℕ) ↦
            inclusion hk_le (nemytskii hk1_half g v)) =
            fun v ↦ nemytskii hk_half g (inclusion hk_le v) := by
          funext v
          obtain ⟨w, hw, _, _⟩ := hlift v
          exact inclusion_nemytskii_of_exists hk_half hk_le ⟨w, hw⟩
        rw [heq]
        exact hcont_k.comp (inclusion hk_le).continuous
      have h_der : Continuous fun v : CircleRealSobolev (k + 1 : ℕ) ↦
          derivative hk_der_le (nemytskii hk1_half g v) := by
        have heq : (fun v : CircleRealSobolev (k + 1 : ℕ) ↦
            derivative hk_der_le (nemytskii hk1_half g v)) =
            fun v ↦ mul hk_half (nemytskii hk_half (deriv g) (inclusion hk_le v))
              (derivative hk_der_le v) := by
          funext v
          obtain ⟨w, hw, hdw, _⟩ := hlift v
          rw [nemytskii_eq_of_forall_toRealContinuousMap_apply hk1_half hw, hdw]
        rw [heq]
        exact (mul hk_half).continuous₂.comp₂
          (hcont_dg.comp (inclusion hk_le).continuous) (derivative hk_der_le).continuous
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.1 h_inc.continuousAt (ε / 2)
        (by positivity)
      obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.1 h_der.continuousAt (ε / 2)
        (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {v} hv ↦ ?_⟩
      have hv1 := hδ₁_spec (hv.trans_le (min_le_left _ _))
      have hv2 := hδ₂_spec (hv.trans_le (min_le_right _ _))
      rw [dist_eq_norm] at hv1 hv2 ⊢
      have hsq := norm_sq_le_of_derivative hk_eq (nemytskii hk1_half g v - nemytskii hk1_half g u)
      rw [map_sub, map_sub] at hsq
      have hlt : ‖nemytskii hk1_half g v - nemytskii hk1_half g u‖ ^ 2 < ε ^ 2 := by
        calc ‖nemytskii hk1_half g v - nemytskii hk1_half g u‖ ^ 2
            ≤ 2 * ‖inclusion hk_le (nemytskii hk1_half g v) -
                inclusion hk_le (nemytskii hk1_half g u)‖ ^ 2 +
              2 * ‖derivative hk_der_le (nemytskii hk1_half g v) -
                derivative hk_der_le (nemytskii hk1_half g u)‖ ^ 2 := hsq
          _ < 2 * (ε / 2) ^ 2 + 2 * (ε / 2) ^ 2 := by
              gcongr
          _ = ε ^ 2 := by ring
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt

/-- For every integer order `k ≥ 1` and `g ∈ C^k(ℝ, ℝ)`, `nemytskii` realizes `g ∘ u` in
`CircleRealSobolev k`. -/
theorem toRealContinuousMap_nemytskii_nat {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ} (hg : ContDiff ℝ k g)
    (u : CircleRealSobolev k) (x : AddCircle (2 * π)) :
    toRealContinuousMap (lt_of_lt_of_le (by norm_num) (Nat.one_le_cast.2 hk))
        (nemytskii (lt_of_lt_of_le (by norm_num) (Nat.one_le_cast.2 hk)) g u) x =
      g (toRealContinuousMap (lt_of_lt_of_le (by norm_num) (Nat.one_le_cast.2 hk)) u x) :=
  toRealContinuousMap_nemytskii_of_exists _ ((aux_nat_reg k hk hg).1 u) x

/-- For every integer order `k ≥ 1` and `g ∈ C^k(ℝ, ℝ)`, `nemytskii` maps closed balls of
`CircleRealSobolev k` into bounded sets. -/
theorem exists_norm_nemytskii_le_nat {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ} (hg : ContDiff ℝ k g)
    (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : CircleRealSobolev k, ‖u‖ ≤ R →
      ‖nemytskii (lt_of_lt_of_le (by norm_num) (Nat.one_le_cast.2 hk)) g u‖ ≤ B :=
  (aux_nat_reg k hk hg).2.1 R

/-- For every integer order `k ≥ 1` and `g ∈ C^k(ℝ, ℝ)`, `nemytskii` is continuous on
`CircleRealSobolev k`. -/
theorem continuous_nemytskii_nat {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ} (hg : ContDiff ℝ k g) :
    Continuous (nemytskii (lt_of_lt_of_le (by norm_num) (Nat.one_le_cast.2 hk)) g) :=
  (aux_nat_reg k hk hg).2.2

end Sobolev.CircleRealSobolev
