/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interpolation.ApproxScale

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Approximation Scale Spaces, `K_2` Equivalence, and Quasi-Normed Group Structure

This module builds on `PaperLib.Analysis.Interpolation.ApproxScale` to establish the full
equivalence between the Peetre–Sparr approximation scale `ℬ_τ^s(A₀, A₁)` and the quadratic
Lions–Peetre interpolation scale `(A₀, A₁)_{θ, q}` for all `0 < θ < 1` and `0 < q ≤ ∞`, together
with quasi-triangle inequalities, separation, subgroup structure, and bundled quasi-normed Abelian
group spaces:

1. **Equivalence of `K_∞`, `K_2`, and `ℬ_τ^s` (`0 < q ≤ ∞`)**: `q = ∞` Tonelli duality
   `kInfMethodENorm_top_eq_approxScaleENorm`, two-sided equivalence between `kTwoMethodENorm` and
   `approxScaleENorm` for all `0 < q ≤ ∞`, and quasi-triangle moduli and separation for
   `approxScaleENorm` and `kTwoMethodENorm`.
2. **Bundled approximation and `K_2` spaces**: subgroups `approxScaleSubgroup` and
   `kTwoSubgroup`, bundled spaces `ApproxScaleSpace` and `KTwoSpace` with
   `NormedSpace.IsQuasiNormedGroup` under `C.IsSeparated`, subgroup equality
   `approxScaleSubgroup_eq_kTwoSubgroup`, and canonical isomorphism `approxScaleEquivKTwo`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Interpolation.GroupCouple.kInfMethodENorm_le_kTwoMethodENorm`,
  `Interpolation.GroupCouple.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm`
* `Interpolation.GroupCouple.kInfMethodENorm_top_eq_approxScaleENorm`,
  `Interpolation.GroupCouple.approxScaleENorm_rpow_le_kTwoMethodENorm`,
  `Interpolation.GroupCouple.kTwoMethodENorm_rpow_le_approxScaleENorm`
* `Interpolation.GroupCouple.approxScaleQuasiModulus`,
  `Interpolation.GroupCouple.approxScaleENorm_add_le`,
  `Interpolation.GroupCouple.kTwoQuasiModulus`,
  `Interpolation.GroupCouple.kTwoMethodENorm_add_le`
* `Interpolation.GroupCouple.approxScaleENorm_eq_zero_iff`,
  `Interpolation.GroupCouple.kTwoMethodENorm_eq_zero_iff`
* `Interpolation.GroupCouple.approxScaleSubgroup`, `Interpolation.GroupCouple.ApproxScaleSpace`,
  `Interpolation.GroupCouple.kTwoSubgroup`, `Interpolation.GroupCouple.KTwoSpace`,
  `Interpolation.GroupCouple.approxScaleEquivKTwo`

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §3.1, §3.4, §3.11, and §7.1.
* J. Peetre and G. Sparr, *Interpolation of normed Abelian groups*, Ann. Mat. Pura Appl. (4)
  92 (1972), 217–262.
* Oleh Lopushansky, *Some exact constants for bilateral approximations in quasi-normed groups*,
  arXiv:2405.09775 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Interpolation

/-! ### 1. Multiplicative Haar measure helpers -/

private lemma multHaar_Ioc_zero_eq_top {δ : ℝ} (hδ : 0 < δ) :
    TauCeti.multHaar (Ioc 0 δ) = ∞ := by
  rw [eq_top_iff]
  refine le_trans ?_ (measure_mono (fun x hx ↦ hx : Ioc 0 δ ⊆ Ioc 0 δ))
  by_contra! hlt
  have hle : ∀ n : ℕ, (n : ℝ≥0∞) ≤ TauCeti.multHaar (Ioc 0 δ) := by
    intro n
    have ha : 0 < δ * Real.exp (-(n : ℝ)) := mul_pos hδ (Real.exp_pos _)
    have hab : δ * Real.exp (-(n : ℝ)) ≤ δ :=
      mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.2 (by simp))
    have hsub : Ico (δ * Real.exp (-(n : ℝ))) δ ⊆ Ioc 0 δ := fun x hx ↦
      ⟨ha.trans_le hx.1, hx.2.le⟩
    have hm : TauCeti.multHaar (Ico (δ * Real.exp (-(n : ℝ))) δ) = (n : ℝ≥0∞) := by
      rw [TauCeti.multHaar_Ico ha hab, Real.log_mul hδ.ne' (Real.exp_ne_zero _),
        Real.log_exp, sub_add_cancel_left, neg_neg, ENNReal.ofReal_natCast]
    exact hm ▸ measure_mono hsub
  exact (hlt.trans_le (ENNReal.iSup_natCast ▸ iSup_le hle)).false

private lemma lintegral_comp_mul_left_multHaar {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ t, f (c * t) ∂TauCeti.multHaar = ∫⁻ t, f t ∂TauCeti.multHaar := by
  conv_rhs => rw [← TauCeti.map_multHaar_mul_left hc]
  exact (lintegral_map hf (measurable_const_mul c)).symm

private lemma lintegral_add_rpow_le_multHaar {F G : ℝ → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) {r : ℝ} (hr : 0 < r) :
    (∫⁻ t, (F t + G t) ^ r ∂TauCeti.multHaar) ^ (1 / r) ≤
      ENNReal.ofReal (2 ^ max (1 / r - 1) 0) *
        ((∫⁻ t, F t ^ r ∂TauCeti.multHaar) ^ (1 / r) +
          (∫⁻ t, G t ^ r ∂TauCeti.multHaar) ^ (1 / r)) := by
  rcases le_or_gt 1 r with hr1 | hr1
  · rw [max_eq_right (sub_nonpos.2 ((div_le_one hr).2 hr1)), Real.rpow_zero, ENNReal.ofReal_one,
      one_mul]
    exact ENNReal.lintegral_Lp_add_le (μ := TauCeti.multHaar) hF.aemeasurable hG.aemeasurable hr1
  · have h2 : (2 : ℝ≥0∞) ^ (1 / r - 1) = ENNReal.ofReal (2 ^ (1 / r - 1)) := by
      rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [max_eq_left (sub_nonneg.2 ((one_le_div hr).2 hr1.le)), ← h2]
    exact ENNReal.lintegral_Lp_add_le_of_le_one (μ := TauCeti.multHaar) hF.aemeasurable hr.le
      hr1.le

private lemma rpow_ne_top_of_rpow_eq_zero {x : ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hx : x ^ p = 0) : x ≠ ∞ := fun htop ↦ by
  rw [htop, ENNReal.top_rpow_of_pos hp] at hx
  exact ENNReal.top_ne_zero hx

namespace GroupCouple

section Equivalence

variable {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
  [AddCommGroup V] (C : GroupCouple A₀ A₁ V)

/-! ### 2. Properties of `kInfFunctional` and equivalence of `K_∞`, `K_2`, `ℬ_τ^s` -/

theorem kInfFunctional_fstToSum_le (t : ℝ) (a₀ : A₀) :
    C.kInfFunctional t (C.fstToSum a₀) ≤ ENNReal.ofReal ‖a₀‖ := by
  refine (C.kInfFunctional_le_of_decomp (a₀ := a₀) (a₁ := 0) (by simp)).trans ?_
  simp [C.quasi₁.norm_zero]

theorem kInfFunctional_sndToSum_le {t : ℝ} (ht : 0 ≤ t) (a₁ : A₁) :
    C.kInfFunctional t (C.sndToSum a₁) ≤ ENNReal.ofReal (t * ‖a₁‖) := by
  refine (C.kInfFunctional_le_of_decomp (a₀ := 0) (a₁ := a₁) (by simp)).trans ?_
  simp [C.quasi₀.norm_zero, ENNReal.ofReal_mul ht]

/-- Quasi-subadditivity of `kInfFunctional` with modulus `max C.K₀ C.K₁`. -/
theorem kInfFunctional_add_le (t : ℝ) (u v : C.SumType) :
    C.kInfFunctional t (u + v) ≤
      ENNReal.ofReal (max C.K₀ C.K₁) * (C.kInfFunctional t u + C.kInfFunctional t v) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hKpos : 0 < max C.K₀ C.K₁ := C.K₀_pos.trans_le (le_max_left _ _)
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)) :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by finiteness)
  have hu' := ENNReal.lt_add_right (C.kInfFunctional_lt_top t u).ne hε2.ne'
  have hv' := ENNReal.lt_add_right (C.kInfFunctional_lt_top t v).ne hε2.ne'
  conv_lhs at hu' => rw [kInfFunctional_def]
  conv_lhs at hv' => rw [kInfFunctional_def]
  simp only [iInf_lt_iff] at hu' hv'
  obtain ⟨a₀, a₁, ha, ha_lt⟩ := hu'
  obtain ⟨b₀, b₁, hb, hb_lt⟩ := hv'
  have hab : C.fstToSum (a₀ + b₀) + C.sndToSum (a₁ + b₁) = u + v := by
    rw [map_add, map_add, add_add_add_comm, ha, hb]
  have h0 : ENNReal.ofReal ‖a₀ + b₀‖ ≤
      ENNReal.ofReal (max C.K₀ C.K₁) * (ENNReal.ofReal ‖a₀‖ + ENNReal.ofReal ‖b₀‖) := by
    rw [← ENNReal.ofReal_add (C.quasi₀.norm_nonneg _) (C.quasi₀.norm_nonneg _),
      ← ENNReal.ofReal_mul hKpos.le]
    refine ENNReal.ofReal_le_ofReal ((C.quasi₀.norm_add_le a₀ b₀).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (C.quasi₀.norm_nonneg _) (C.quasi₀.norm_nonneg _))
  have h1 : ENNReal.ofReal t * ENNReal.ofReal ‖a₁ + b₁‖ ≤
      ENNReal.ofReal (max C.K₀ C.K₁) *
        (ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖ + ENNReal.ofReal t * ENNReal.ofReal ‖b₁‖) := by
    have hK1 : ENNReal.ofReal ‖a₁ + b₁‖ ≤
        ENNReal.ofReal (max C.K₀ C.K₁) * (ENNReal.ofReal ‖a₁‖ + ENNReal.ofReal ‖b₁‖) := by
      rw [← ENNReal.ofReal_add (C.quasi₁.norm_nonneg _) (C.quasi₁.norm_nonneg _),
        ← ENNReal.ofReal_mul hKpos.le]
      refine ENNReal.ofReal_le_ofReal ((C.quasi₁.norm_add_le a₁ b₁).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (C.quasi₁.norm_nonneg _) (C.quasi₁.norm_nonneg _))
    calc ENNReal.ofReal t * ENNReal.ofReal ‖a₁ + b₁‖
        ≤ ENNReal.ofReal t *
            (ENNReal.ofReal (max C.K₀ C.K₁) * (ENNReal.ofReal ‖a₁‖ + ENNReal.ofReal ‖b₁‖)) := by
          gcongr
      _ = ENNReal.ofReal (max C.K₀ C.K₁) *
            (ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖ + ENNReal.ofReal t * ENNReal.ofReal ‖b₁‖) := by
          ring
  have hmax : max (ENNReal.ofReal ‖a₀ + b₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖a₁ + b₁‖) ≤
      ENNReal.ofReal (max C.K₀ C.K₁) *
        (max (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖) +
         max (ENNReal.ofReal ‖b₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖b₁‖)) := by
    rw [mul_add]
    refine max_le (h0.trans ?_) (h1.trans ?_)
    · rw [← mul_add (ENNReal.ofReal (max C.K₀ C.K₁))]; gcongr <;> exact le_max_left _ _
    · rw [← mul_add (ENNReal.ofReal (max C.K₀ C.K₁))]; gcongr <;> exact le_max_right _ _
  have hcancel : ENNReal.ofReal (max C.K₀ C.K₁) *
      ((ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)) +
       (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁))) = ε := by
    calc ENNReal.ofReal (max C.K₀ C.K₁) *
          ((ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)) +
           (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)))
        = (2 * ENNReal.ofReal (max C.K₀ C.K₁)) *
            ((ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁))) := by ring
      _ = ε := ENNReal.mul_div_cancel (by positivity) (by finiteness)
  calc C.kInfFunctional t (u + v)
      ≤ max (ENNReal.ofReal ‖a₀ + b₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖a₁ + b₁‖) :=
        C.kInfFunctional_le_of_decomp hab
    _ ≤ ENNReal.ofReal (max C.K₀ C.K₁) *
          (max (ENNReal.ofReal ‖a₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖a₁‖) +
           max (ENNReal.ofReal ‖b₀‖) (ENNReal.ofReal t * ENNReal.ofReal ‖b₁‖)) := hmax
    _ ≤ ENNReal.ofReal (max C.K₀ C.K₁) *
          ((C.kInfFunctional t u + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁))) +
           (C.kInfFunctional t v + (ε : ℝ≥0∞) / (2 * ENNReal.ofReal (max C.K₀ C.K₁)))) :=
        mul_le_mul' le_rfl (add_le_add ha_lt.le hb_lt.le)
    _ = ENNReal.ofReal (max C.K₀ C.K₁) * (C.kInfFunctional t u + C.kInfFunctional t v) + ε := by
        rw [add_add_add_comm, mul_add, hcancel]

/-- Pointwise lower bound `kInfMethodENorm θ q u ≤ kTwoMethodENorm θ q u`. -/
theorem kInfMethodENorm_le_kTwoMethodENorm (θ : ℝ) (q : ℝ≥0∞) (u : C.SumType) :
    C.kInfMethodENorm θ q u ≤ C.kTwoMethodENorm θ q u := by
  rw [C.kInfMethodENorm_def, C.kTwoMethodENorm_def]
  split_ifs with hq0 hqtop
  · exact le_rfl
  · refine iSup₂_le fun v hv ↦ ?_
    refine le_trans ?_ (le_iSup₂_of_le v hv le_rfl)
    have hle := C.kInfFunctional_le_kTwoFunctional v u
    gcongr
  · have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    refine ENNReal.rpow_le_rpow (lintegral_mono fun v ↦ ENNReal.rpow_le_rpow ?_ hp.le)
      (one_div_pos.mpr hp).le
    have hle := C.kInfFunctional_le_kTwoFunctional v u
    gcongr

/-- Pointwise upper bound `kTwoMethodENorm θ q u ≤ √2 * kInfMethodENorm θ q u`. -/
theorem kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm (θ : ℝ) (q : ℝ≥0∞) (u : C.SumType) :
    C.kTwoMethodENorm θ q u ≤ ENNReal.ofReal (Real.sqrt 2) * C.kInfMethodENorm θ q u := by
  rw [C.kTwoMethodENorm_def, C.kInfMethodENorm_def]
  split_ifs with hq0 hqtop
  · simp
  · refine iSup₂_le fun v hv ↦ ?_
    have hle := C.kTwoFunctional_le_sqrt_two_mul_kInfFunctional v u
    calc ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u
        ≤ ENNReal.ofReal (v ^ (-θ)) *
            (ENNReal.ofReal (Real.sqrt 2) * C.kInfFunctional v u) := by gcongr
      _ = ENNReal.ofReal (Real.sqrt 2) *
            (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) := by ring
      _ ≤ ENNReal.ofReal (Real.sqrt 2) *
            ⨆ w ∈ Ioi (0 : ℝ), ENNReal.ofReal (w ^ (-θ)) * C.kInfFunctional w u := by
          gcongr; exact le_iSup₂_of_le v hv le_rfl
  · have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hmeas : Measurable (fun v : ℝ ↦
        (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal) :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-θ))).mul
        (C.measurable_kInfFunctional u)).pow_const q.toReal
    have hpt : ∀ v : ℝ, (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ q.toReal ≤
        ENNReal.ofReal (Real.sqrt 2) ^ q.toReal *
          (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal := fun v ↦ by
      have hle := C.kTwoFunctional_le_sqrt_two_mul_kInfFunctional v u
      calc (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ q.toReal
          ≤ (ENNReal.ofReal (Real.sqrt 2) *
              (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u)) ^ q.toReal := by
            refine ENNReal.rpow_le_rpow ?_ hp.le
            calc ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u
                ≤ ENNReal.ofReal (v ^ (-θ)) *
                    (ENNReal.ofReal (Real.sqrt 2) * C.kInfFunctional v u) := by gcongr
              _ = ENNReal.ofReal (Real.sqrt 2) *
                    (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) := by ring
        _ = ENNReal.ofReal (Real.sqrt 2) ^ q.toReal *
              (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal :=
            ENNReal.mul_rpow_of_nonneg _ _ hp.le
    calc (∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ q.toReal
            ∂TauCeti.multHaar) ^ (1 / q.toReal)
        ≤ (∫⁻ v, ENNReal.ofReal (Real.sqrt 2) ^ q.toReal *
            (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal
            ∂TauCeti.multHaar) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpt) (one_div_pos.mpr hp).le
      _ = (ENNReal.ofReal (Real.sqrt 2) ^ q.toReal *
            ∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal
              ∂TauCeti.multHaar) ^ (1 / q.toReal) := by
          rw [lintegral_const_mul _ hmeas]
      _ = ENNReal.ofReal (Real.sqrt 2) *
            (∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal
              ∂TauCeti.multHaar) ^ (1 / q.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
            mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- **Exact `q = ∞` Tonelli duality**: for `0 < θ < 1` and `s = (1 - θ) / θ`,
`kInfMethodENorm θ ∞ u = approxScaleENorm s ∞ u ^ θ`. -/
theorem kInfMethodENorm_top_eq_approxScaleENorm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (u : C.SumType) :
    C.kInfMethodENorm θ ∞ u = C.approxScaleENorm ((1 - θ) / θ) ∞ u ^ θ := by
  set s := (1 - θ) / θ
  have hs : 0 < s := div_pos (sub_pos.mpr hθ1) hθ0
  rw [C.kInfMethodENorm_def]
  simp only [ENNReal.top_ne_zero, ↓reduceIte]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun v (hv : 0 < v) ↦ ?_
    rcases eq_or_ne (C.kInfFunctional v u) 0 with hK0 | hK0
    · simp [hK0]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc0
    · exact zero_le
    have hlt_mul : c / ENNReal.ofReal (v ^ (-θ)) < C.kInfFunctional v u := by
      have hv0 : ENNReal.ofReal (v ^ (-θ)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hv _)).ne'
      have hvtop : ENNReal.ofReal (v ^ (-θ)) ≠ ∞ := ENNReal.ofReal_ne_top
      rwa [ENNReal.div_lt_iff (Or.inl hv0) (Or.inl hvtop), mul_comm]
    have hk_pos : 0 < c / ENNReal.ofReal (v ^ (-θ)) :=
      ENNReal.div_pos hc0 ENNReal.ofReal_ne_top
    obtain ⟨lam, hlam_lt, hlam_gt⟩ :
        ∃ lam : ℝ, 0 < lam ∧ c / ENNReal.ofReal (v ^ (-θ)) < ENNReal.ofReal lam ∧
          ENNReal.ofReal lam < C.kInfFunctional v u := by
      obtain ⟨r, hr1, hr2⟩ := exists_between hlt_mul
      have hr0 : 0 < r := hk_pos.trans hr1
      have hrtop : r < ∞ := hr2.trans_le (C.kInfFunctional_lt_top v u).le
      refine ⟨r.toReal, ENNReal.toReal_pos hr0.ne' hrtop.ne, ?_, ?_⟩
      · rwa [ENNReal.ofReal_toReal hrtop.ne]
      · rwa [ENNReal.ofReal_toReal hrtop.ne]
    have he := C.ofReal_lt_mul_eFunctional_of_lt_kInfFunctional hv hlam_lt hlam_gt.2
    have hv0 : ENNReal.ofReal (v ^ (-θ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hv _)).ne'
    have hvtop : ENNReal.ofReal (v ^ (-θ)) ≠ ∞ := ENNReal.ofReal_ne_top
    have hc_lt_lam : c < ENNReal.ofReal (v ^ (-θ)) * ENNReal.ofReal lam := by
      have h1 := (ENNReal.div_lt_iff (Or.inl hv0) (Or.inl hvtop)).mp hlam_gt.1
      rwa [mul_comm] at h1
    have hlam_inv : ENNReal.ofReal v⁻¹ < ENNReal.ofReal lam⁻¹ * C.eFunctional lam u := by
      have hlam_pos : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam_lt).ne'
      have hlam_top : ENNReal.ofReal lam ≠ ∞ := ENNReal.ofReal_ne_top
      have hv_pos : ENNReal.ofReal v ≠ 0 := (ENNReal.ofReal_pos.mpr hv).ne'
      have hmul : ENNReal.ofReal v * (ENNReal.ofReal v⁻¹) <
          ENNReal.ofReal v * (ENNReal.ofReal lam⁻¹ * C.eFunctional lam u) := by
        rw [ENNReal.ofReal_inv_of_pos hv, ENNReal.mul_inv_cancel hv_pos ENNReal.ofReal_ne_top,
          ENNReal.ofReal_inv_of_pos hlam_lt]
        calc (1 : ℝ≥0∞) = ENNReal.ofReal lam * (ENNReal.ofReal lam)⁻¹ :=
              (ENNReal.mul_inv_cancel hlam_pos hlam_top).symm
          _ < (ENNReal.ofReal v * C.eFunctional lam u) * (ENNReal.ofReal lam)⁻¹ := by
              have hinv0 : (ENNReal.ofReal lam)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hlam_top
              have hinvt : (ENNReal.ofReal lam)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hlam_pos
              exact (ENNReal.mul_lt_mul_iff_left hinv0 hinvt).mpr he
          _ = ENNReal.ofReal v * ((ENNReal.ofReal lam)⁻¹ * C.eFunctional lam u) := by ring
      exact (ENNReal.mul_lt_mul_iff_right hv_pos ENNReal.ofReal_ne_top).mp hmul
    have hrpow_v : ENNReal.ofReal (v ^ (-θ)) ≤
        (ENNReal.ofReal lam⁻¹ * C.eFunctional lam u) ^ θ := by
      have heq : ENNReal.ofReal (v ^ (-θ)) = ENNReal.ofReal v⁻¹ ^ θ := by
        rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hv), Real.inv_rpow hv.le, Real.rpow_neg hv.le]
      rw [heq]
      exact ENNReal.rpow_le_rpow hlam_inv.le hθ0.le
    have hcombine : ENNReal.ofReal (v ^ (-θ)) * ENNReal.ofReal lam ≤
        (ENNReal.ofReal (lam ^ s) * C.eFunctional lam u) ^ θ := by
      calc ENNReal.ofReal (v ^ (-θ)) * ENNReal.ofReal lam
          ≤ (ENNReal.ofReal lam⁻¹ * C.eFunctional lam u) ^ θ * ENNReal.ofReal lam := by gcongr
        _ = (ENNReal.ofReal (lam ^ (-θ)) * ENNReal.ofReal lam) * C.eFunctional lam u ^ θ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le,
              ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hlam_lt), Real.inv_rpow hlam_lt.le,
              ← Real.rpow_neg hlam_lt.le]; ring
        _ = ENNReal.ofReal (lam ^ s) ^ θ * C.eFunctional lam u ^ θ := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam_lt.le _),
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hlam_lt s)]
            congr 2; rw [← Real.rpow_mul hlam_lt.le]
            nth_rw 2 [← Real.rpow_one lam]; rw [← Real.rpow_add hlam_lt]
            congr 1; dsimp [s]; field_simp [hθ0.ne']; ring
        _ = (ENNReal.ofReal (lam ^ s) * C.eFunctional lam u) ^ θ :=
            (ENNReal.mul_rpow_of_nonneg _ _ hθ0.le).symm
    refine hc_lt_lam.le.trans (hcombine.trans (ENNReal.rpow_le_rpow ?_ hθ0.le))
    rw [C.approxScaleENorm_top]
    exact le_iSup₂_of_le lam hlam_lt le_rfl
  · rw [C.approxScaleENorm_eq_strict hs ∞ u]
    simp only [ENNReal.top_ne_zero, ↓reduceIte]
    rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hθ0), ← ENNReal.rpow_mul,
      mul_one_div_cancel hθ0.ne', ENNReal.rpow_one]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    rcases eq_or_ne (C.eFunctionalStrict t u) 0 with hE0 | hE0
    · simp [hE0]
    rcases eq_or_ne (C.eFunctionalStrict t u) ∞ with hEtop | hEtop
    · have htop : (⨆ v ∈ Ioi (0 : ℝ), ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) = ∞ := by
        rw [eq_top_iff]
        have hK_ge : ∀ v : ℝ, 0 < v → ENNReal.ofReal t ≤ C.kInfFunctional v u := fun v hv ↦ by
          have hm := C.min_ofReal_le_kInfFunctional v t u
          rw [hEtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hv).ne', min_eq_left le_top] at hm
          exact hm
        by_contra! hlt
        set M := ⨆ v ∈ Ioi (0 : ℝ), ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u
        have hM : M ≠ ∞ := hlt.ne
        set v₀ : ℝ := ((M.toReal + 1) / t) ^ (-θ⁻¹)
        have hv₀ : 0 < v₀ := by positivity
        have hle_M : ENNReal.ofReal (v₀ ^ (-θ)) * C.kInfFunctional v₀ u ≤ M :=
          le_iSup₂_of_le v₀ hv₀ le_rfl
        have h1 : ENNReal.ofReal (M.toReal + 1) ≤ M := by
          calc ENNReal.ofReal (M.toReal + 1)
              = ENNReal.ofReal (v₀ ^ (-θ)) * ENNReal.ofReal t := by
                rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hv₀.le _)]
                congr 1; dsimp [v₀]; rw [← Real.rpow_mul (by positivity)]
                have hexp : (-θ⁻¹) * (-θ) = 1 := by field_simp [hθ0.ne']
                rw [hexp, Real.rpow_one, div_mul_cancel₀ _ ht.ne']
            _ ≤ ENNReal.ofReal (v₀ ^ (-θ)) * C.kInfFunctional v₀ u := by
                have h := hK_ge v₀ hv₀; gcongr
            _ ≤ M := hle_M
        have hlt_M : M < ENNReal.ofReal (M.toReal + 1) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hM]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
        exact (hlt_M.trans_le h1).false
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hθ0)]
      exact le_top
    · set e := (C.eFunctionalStrict t u).toReal
      have he : 0 < e := ENNReal.toReal_pos hE0 hEtop
      have hE_eq : C.eFunctionalStrict t u = ENNReal.ofReal e := (ENNReal.ofReal_toReal hEtop).symm
      set v := t / e
      have hv : 0 < v := div_pos ht he
      have hm := C.min_ofReal_le_kInfFunctional v t u
      have hmin : min (ENNReal.ofReal t) (ENNReal.ofReal v * C.eFunctionalStrict t u) =
          ENNReal.ofReal t := by
        rw [hE_eq, ← ENNReal.ofReal_mul hv.le, div_mul_cancel₀ t he.ne', min_self]
      rw [hmin] at hm
      have hpow : (ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u) ^ θ =
          ENNReal.ofReal (v ^ (-θ)) * ENNReal.ofReal t := by
        rw [hE_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le s),
          ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos ht s) he),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hv.le _)]
        congr 1
        rw [Real.mul_rpow (Real.rpow_pos_of_pos ht s).le he.le]
        have hexp : (1 - θ) / θ * θ = 1 - θ := by field_simp [hθ0.ne']
        calc (t ^ s) ^ θ * e ^ θ
            = t ^ (1 - θ) * e ^ θ := by
              rw [← Real.rpow_mul ht.le]; dsimp [s]; rw [hexp]
          _ = (t / t ^ θ) * e ^ θ := by
              rw [Real.rpow_sub ht, Real.rpow_one]
          _ = (e ^ θ / t ^ θ) * t := by ring
          _ = (t / e) ^ (-θ) * t := by
              rw [Real.rpow_neg (div_pos ht he).le, Real.div_rpow ht.le he.le, inv_div]
      calc ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u
          = ((ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t u) ^ θ) ^ (1 / θ) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one]
        _ = (ENNReal.ofReal (v ^ (-θ)) * ENNReal.ofReal t) ^ (1 / θ) := by rw [hpow]
        _ ≤ (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ (1 / θ) := by gcongr
        _ ≤ (⨆ w ∈ Ioi (0 : ℝ), ENNReal.ofReal (w ^ (-θ)) * C.kInfFunctional w u) ^ (1 / θ) := by
            gcongr; exact le_iSup₂_of_le v hv le_rfl

/-- Lower bound comparing `approxScaleENorm` and `kTwoMethodENorm` for all `0 < q ≤ ∞`. -/
theorem approxScaleENorm_rpow_le_kTwoMethodENorm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (u : C.SumType) :
    C.approxScaleENorm ((1 - θ) / θ)
        (if q = ∞ then ∞ else ENNReal.ofReal (θ * q.toReal)) u ^ θ ≤
      ENNReal.ofReal (if q = ∞ then (1 : ℝ) else θ ^ q.toReal⁻¹) * C.kTwoMethodENorm θ q u := by
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [↓reduceIte, ENNReal.ofReal_one, one_mul,
      ← C.kInfMethodENorm_top_eq_approxScaleENorm hθ0 hθ1 u]
    exact C.kInfMethodENorm_le_kTwoMethodENorm θ ∞ u
  · simp only [hqtop, ↓reduceIte]
    have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hid := C.kInfMethodENorm_rpow_eq_approxScaleENorm hθ0 hθ1 hq0 hqtop u
    have hle : ENNReal.ofReal θ⁻¹ *
          C.approxScaleENorm ((1 - θ) / θ) (ENNReal.ofReal (θ * q.toReal)) u ^ (θ * q.toReal) ≤
        C.kTwoMethodENorm θ q u ^ q.toReal := by
      rw [← hid]
      exact ENNReal.rpow_le_rpow (C.kInfMethodENorm_le_kTwoMethodENorm θ q u) hp.le
    have hmul : C.approxScaleENorm ((1 - θ) / θ)
          (ENNReal.ofReal (θ * q.toReal)) u ^ (θ * q.toReal) ≤
        ENNReal.ofReal θ * C.kTwoMethodENorm θ q u ^ q.toReal := by
      calc C.approxScaleENorm ((1 - θ) / θ) (ENNReal.ofReal (θ * q.toReal)) u ^ (θ * q.toReal)
          = ENNReal.ofReal θ * (ENNReal.ofReal θ⁻¹ *
              C.approxScaleENorm ((1 - θ) / θ)
                (ENNReal.ofReal (θ * q.toReal)) u ^ (θ * q.toReal)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hθ0.le, mul_inv_cancel₀ hθ0.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal θ * C.kTwoMethodENorm θ q u ^ q.toReal := by gcongr
    have hrpow := ENNReal.rpow_le_rpow hmul (one_div_pos.mpr hp).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_assoc, mul_one_div_cancel hp.ne', mul_one,
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos hθ0, one_div] at hrpow
    exact hrpow

/-- Upper bound comparing `kTwoMethodENorm` and `approxScaleENorm` for all `0 < q ≤ ∞`. -/
theorem kTwoMethodENorm_rpow_le_approxScaleENorm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (u : C.SumType) :
    C.kTwoMethodENorm θ q u ≤
      ENNReal.ofReal (Real.sqrt 2 * (if q = ∞ then (1 : ℝ) else θ ^ (-q.toReal⁻¹))) *
        C.approxScaleENorm ((1 - θ) / θ)
          (if q = ∞ then ∞ else ENNReal.ofReal (θ * q.toReal)) u ^ θ := by
  refine (C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm θ q u).trans ?_
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [↓reduceIte, mul_one, C.kInfMethodENorm_top_eq_approxScaleENorm hθ0 hθ1 u]
    exact le_rfl
  · simp only [hqtop, ↓reduceIte]
    have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hid := C.kInfMethodENorm_rpow_eq_approxScaleENorm hθ0 hθ1 hq0 hqtop u
    have hk_eq : C.kInfMethodENorm θ q u = ENNReal.ofReal (θ ^ (-q.toReal⁻¹)) *
        C.approxScaleENorm ((1 - θ) / θ) (ENNReal.ofReal (θ * q.toReal)) u ^ θ := by
      have hr := congrArg (· ^ (1 / q.toReal)) hid
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
        mul_assoc, mul_one_div_cancel hp.ne', mul_one,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hθ0), Real.inv_rpow hθ0.le,
        ← Real.rpow_neg hθ0.le, one_div] at hr
      exact hr
    rw [hk_eq, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]

/-- Quasi-triangle modulus `≥ 1` for `approxScaleENorm s τ`. -/
def approxScaleQuasiModulus (s : ℝ) (τ : ℝ≥0∞) : ℝ :=
  max 1 (C.K₁ * (2 * C.K₀) ^ s *
    if τ = 0 ∨ τ = ∞ ∨ 1 ≤ τ then 1 else (2 : ℝ) ^ (τ.toReal⁻¹ - 1))

theorem one_le_approxScaleQuasiModulus (s : ℝ) (τ : ℝ≥0∞) :
    1 ≤ C.approxScaleQuasiModulus s τ :=
  le_max_left _ _

theorem approxScaleQuasiModulus_pos (s : ℝ) (τ : ℝ≥0∞) :
    0 < C.approxScaleQuasiModulus s τ :=
  zero_lt_one.trans_le (C.one_le_approxScaleQuasiModulus s τ)

/-- Quasi-triangle inequality for `approxScaleENorm` for all `s : ℝ` and `τ : ℝ≥0∞`. -/
theorem approxScaleENorm_add_le (s : ℝ) (τ : ℝ≥0∞) (u v : C.SumType) :
    C.approxScaleENorm s τ (u + v) ≤
      ENNReal.ofReal (C.approxScaleQuasiModulus s τ) *
        (C.approxScaleENorm s τ u + C.approxScaleENorm s τ v) := by
  have hc_pos : 0 < 2 * C.K₀ := mul_pos two_pos C.K₀_pos
  have hc_inv : 0 < (2 * C.K₀)⁻¹ := inv_pos.mpr hc_pos
  have hmod_ge : C.K₁ * (2 * C.K₀) ^ s *
      (if τ = 0 ∨ τ = ∞ ∨ 1 ≤ τ then 1 else (2 : ℝ) ^ (τ.toReal⁻¹ - 1)) ≤
      C.approxScaleQuasiModulus s τ := le_max_right _ _
  rcases eq_or_ne τ 0 with rfl | hτ0
  · simp
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp only [approxScaleENorm_top]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    have ht' : 0 < t / (2 * C.K₀) := div_pos ht hc_pos
    have hsub := C.eFunctional_add_le_div t u v
    have hfac : ENNReal.ofReal (C.K₁ * (2 * C.K₀) ^ s) ≤
        ENNReal.ofReal (C.approxScaleQuasiModulus s ∞) := by
      refine ENNReal.ofReal_le_ofReal ?_
      simp [approxScaleQuasiModulus]
    calc ENNReal.ofReal (t ^ s) * C.eFunctional t (u + v)
        ≤ ENNReal.ofReal (t ^ s) * (ENNReal.ofReal C.K₁ *
            (C.eFunctional (t / (2 * C.K₀)) u + C.eFunctional (t / (2 * C.K₀)) v)) := by gcongr
      _ = ENNReal.ofReal (C.K₁ * (2 * C.K₀) ^ s) *
            (ENNReal.ofReal ((t / (2 * C.K₀)) ^ s) * C.eFunctional (t / (2 * C.K₀)) u +
             ENNReal.ofReal ((t / (2 * C.K₀)) ^ s) * C.eFunctional (t / (2 * C.K₀)) v) := by
          have ht_eq : ENNReal.ofReal (t ^ s) * ENNReal.ofReal C.K₁ =
              ENNReal.ofReal (C.K₁ * (2 * C.K₀) ^ s) * ENNReal.ofReal ((t / (2 * C.K₀)) ^ s) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le s),
              ← ENNReal.ofReal_mul (mul_nonneg C.K₁_pos.le (Real.rpow_nonneg hc_pos.le s))]
            congr 1
            rw [div_eq_mul_inv, Real.mul_rpow ht.le hc_inv.le, Real.inv_rpow hc_pos.le]
            field_simp [hc_pos.ne']
          rw [← mul_assoc, ht_eq, mul_assoc, mul_add]
      _ ≤ ENNReal.ofReal (C.approxScaleQuasiModulus s ∞) *
            ((⨆ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ s) * C.eFunctional r u) +
             (⨆ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ s) * C.eFunctional r v)) :=
          mul_le_mul' hfac
            (add_le_add (le_iSup₂_of_le _ ht' le_rfl) (le_iSup₂_of_le _ ht' le_rfl))
  · rw [C.approxScaleENorm_of_ne_zero_ne_top s hτ0 hτtop,
      C.approxScaleENorm_of_ne_zero_ne_top s hτ0 hτtop,
      C.approxScaleENorm_of_ne_zero_ne_top s hτ0 hτtop]
    set p := τ.toReal
    have hp : 0 < p := ENNReal.toReal_pos hτ0 hτtop
    let F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ s) * C.eFunctional (t / (2 * C.K₀)) u
    let G : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ s) * C.eFunctional (t / (2 * C.K₀)) v
    have hF_meas : Measurable F := (ENNReal.measurable_ofReal.comp
      (measurable_id.pow_const s)).mul
        ((C.measurable_eFunctional u).comp (measurable_id.div_const _))
    have hG_meas : Measurable G := (ENNReal.measurable_ofReal.comp
      (measurable_id.pow_const s)).mul
        ((C.measurable_eFunctional v).comp (measurable_id.div_const _))
    have hpt : ∀ᵐ t ∂TauCeti.multHaar,
        ENNReal.ofReal (t ^ s) * C.eFunctional t (u + v) ≤
          ENNReal.ofReal C.K₁ * (F t + G t) := by
      filter_upwards [TauCeti.ae_pos_multHaar] with t _
      have hsub := C.eFunctional_add_le_div t u v
      calc ENNReal.ofReal (t ^ s) * C.eFunctional t (u + v)
          ≤ ENNReal.ofReal (t ^ s) * (ENNReal.ofReal C.K₁ *
              (C.eFunctional (t / (2 * C.K₀)) u + C.eFunctional (t / (2 * C.K₀)) v)) := by gcongr
        _ = ENNReal.ofReal C.K₁ * (F t + G t) := by dsimp [F, G]; ring
    have hlin1 : (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t (u + v)) ^ p
          ∂TauCeti.multHaar) ^ (1 / p) ≤
        ENNReal.ofReal C.K₁ * (∫⁻ t, (F t + G t) ^ p ∂TauCeti.multHaar) ^ (1 / p) := by
      have hmeas_FG : Measurable (fun t : ℝ ↦ (F t + G t) ^ p) :=
        (hF_meas.add hG_meas).pow_const p
      have h1 : ∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t (u + v)) ^ p ∂TauCeti.multHaar ≤
          ENNReal.ofReal C.K₁ ^ p * ∫⁻ t, (F t + G t) ^ p ∂TauCeti.multHaar := by
        rw [← lintegral_const_mul _ hmeas_FG]
        refine lintegral_mono_ae ?_
        filter_upwards [hpt] with t ht
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        exact ENNReal.rpow_le_rpow ht hp.le
      calc (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t (u + v)) ^ p
              ∂TauCeti.multHaar) ^ (1 / p)
          ≤ (ENNReal.ofReal C.K₁ ^ p *
              ∫⁻ t, (F t + G t) ^ p ∂TauCeti.multHaar) ^ (1 / p) :=
            ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hp).le
        _ = ENNReal.ofReal C.K₁ * (∫⁻ t, (F t + G t) ^ p ∂TauCeti.multHaar) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
              mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    have hscale_F : (∫⁻ t, F t ^ p ∂TauCeti.multHaar) ^ (1 / p) =
        ENNReal.ofReal ((2 * C.K₀) ^ s) *
          (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ p ∂TauCeti.multHaar) ^ (1 / p) := by
      have hmeas_u : Measurable (fun t : ℝ ↦
          (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ p) :=
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).mul
          (C.measurable_eFunctional u)).pow_const p
      have hl : ∫⁻ t, F t ^ p ∂TauCeti.multHaar =
          ENNReal.ofReal ((2 * C.K₀) ^ s) ^ p *
            ∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ p ∂TauCeti.multHaar := by
        rw [← lintegral_const_mul _ hmeas_u,
          ← lintegral_comp_mul_left_multHaar hc_pos (fun t ↦ F t ^ p) (hF_meas.pow_const p)]
        refine lintegral_congr_ae ?_
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht
        have hteq : F (2 * C.K₀ * t) =
            ENNReal.ofReal ((2 * C.K₀) ^ s) * (ENNReal.ofReal (t ^ s) * C.eFunctional t u) := by
          dsimp [F]
          rw [mul_div_cancel_left₀ _ hc_pos.ne', Real.mul_rpow hc_pos.le ht.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le s), mul_assoc]
        rw [hteq, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [hl, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    have hscale_G : (∫⁻ t, G t ^ p ∂TauCeti.multHaar) ^ (1 / p) =
        ENNReal.ofReal ((2 * C.K₀) ^ s) *
          (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t v) ^ p ∂TauCeti.multHaar) ^ (1 / p) := by
      have hmeas_v : Measurable (fun t : ℝ ↦
          (ENNReal.ofReal (t ^ s) * C.eFunctional t v) ^ p) :=
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).mul
          (C.measurable_eFunctional v)).pow_const p
      have hl : ∫⁻ t, G t ^ p ∂TauCeti.multHaar =
          ENNReal.ofReal ((2 * C.K₀) ^ s) ^ p *
            ∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t v) ^ p ∂TauCeti.multHaar := by
        rw [← lintegral_const_mul _ hmeas_v,
          ← lintegral_comp_mul_left_multHaar hc_pos (fun t ↦ G t ^ p) (hG_meas.pow_const p)]
        refine lintegral_congr_ae ?_
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht
        have hteq : G (2 * C.K₀ * t) =
            ENNReal.ofReal ((2 * C.K₀) ^ s) * (ENNReal.ofReal (t ^ s) * C.eFunctional t v) := by
          dsimp [G]
          rw [mul_div_cancel_left₀ _ hc_pos.ne', Real.mul_rpow hc_pos.le ht.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le s), mul_assoc]
        rw [hteq, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [hl, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    have hmink := lintegral_add_rpow_le_multHaar hF_meas hG_meas hp
    rw [hscale_F, hscale_G, ← mul_add, ← mul_assoc] at hmink
    have hconst : ENNReal.ofReal C.K₁ *
        (ENNReal.ofReal (2 ^ max (1 / p - 1) 0) * ENNReal.ofReal ((2 * C.K₀) ^ s)) ≤
        ENNReal.ofReal (C.approxScaleQuasiModulus s τ) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
        ← ENNReal.ofReal_mul C.K₁_pos.le]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hmod_ge)
      have hite : 2 ^ max (1 / p - 1) 0 =
          if τ = 0 ∨ τ = ∞ ∨ 1 ≤ τ then (1 : ℝ) else (2 : ℝ) ^ (p⁻¹ - 1) := by
        split_ifs with hcond
        · rcases hcond with rfl | rfl | h1τ
          · exact (hτ0 rfl).elim
          · exact (hτtop rfl).elim
          · have hp1 : 1 ≤ p := by simpa using ENNReal.toReal_mono hτtop h1τ
            rw [max_eq_right (sub_nonpos.mpr ((div_le_one hp).mpr hp1)), Real.rpow_zero]
        · have hlt : τ < 1 := lt_of_not_ge fun h1τ ↦ hcond (Or.inr (Or.inr h1τ))
          have hp1 : p < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hlt)
          rw [max_eq_left (sub_nonneg.mpr ((one_le_div hp).mpr hp1.le)), one_div]
      rw [hite]
      exact le_of_eq (by ring)
    calc (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t (u + v)) ^ p
            ∂TauCeti.multHaar) ^ (1 / p)
        ≤ ENNReal.ofReal C.K₁ * (∫⁻ t, (F t + G t) ^ p ∂TauCeti.multHaar) ^ (1 / p) := hlin1
      _ ≤ ENNReal.ofReal C.K₁ *
            (ENNReal.ofReal (2 ^ max (1 / p - 1) 0) * ENNReal.ofReal ((2 * C.K₀) ^ s) *
              ((∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ p
                  ∂TauCeti.multHaar) ^ (1 / p) +
               (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t v) ^ p
                  ∂TauCeti.multHaar) ^ (1 / p))) := by gcongr
      _ = (ENNReal.ofReal C.K₁ *
            (ENNReal.ofReal (2 ^ max (1 / p - 1) 0) * ENNReal.ofReal ((2 * C.K₀) ^ s))) *
            ((∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ p
                ∂TauCeti.multHaar) ^ (1 / p) +
             (∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t v) ^ p
                ∂TauCeti.multHaar) ^ (1 / p)) := by ring
      _ ≤ ENNReal.ofReal (C.approxScaleQuasiModulus s τ) * _ := by gcongr

/-- Quasi-triangle modulus `≥ 1` for `kTwoMethodENorm θ q`. -/
def kTwoQuasiModulus (q : ℝ≥0∞) : ℝ :=
  max C.K₀ C.K₁ * if q = 0 ∨ q = ∞ ∨ 1 ≤ q then 1 else (2 : ℝ) ^ (q.toReal⁻¹ - 1)

theorem one_le_kTwoQuasiModulus (q : ℝ≥0∞) : 1 ≤ C.kTwoQuasiModulus q := by
  dsimp [kTwoQuasiModulus]
  have hK : 1 ≤ max C.K₀ C.K₁ := C.one_le_K₀.trans (le_max_left _ _)
  split_ifs with h
  · simpa using hK
  · have hq0 : q ≠ 0 := fun h0 ↦ h (Or.inl h0)
    have hqtop : q ≠ ∞ := fun h0 ↦ h (Or.inr (Or.inl h0))
    have hq1 : ¬ 1 ≤ q := fun h0 ↦ h (Or.inr (Or.inr h0))
    have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hp1 : q.toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using lt_of_not_ge hq1)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (q.toReal⁻¹ - 1) :=
      Real.one_le_rpow one_le_two (sub_nonneg.mpr (one_le_inv₀ hp |>.mpr hp1.le))
    exact one_le_mul_of_one_le_of_one_le hK h2

theorem kTwoQuasiModulus_pos (q : ℝ≥0∞) : 0 < C.kTwoQuasiModulus q :=
  zero_lt_one.trans_le (C.one_le_kTwoQuasiModulus q)

/-- Quasi-triangle inequality for `kTwoMethodENorm` for all `θ : ℝ` and `q : ℝ≥0∞`. -/
theorem kTwoMethodENorm_add_le (θ : ℝ) (q : ℝ≥0∞) (u v : C.SumType) :
    C.kTwoMethodENorm θ q (u + v) ≤
      ENNReal.ofReal (C.kTwoQuasiModulus q) *
        (C.kTwoMethodENorm θ q u + C.kTwoMethodENorm θ q v) := by
  have hKpos : 0 < max C.K₀ C.K₁ := C.K₀_pos.trans_le (le_max_left _ _)
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [kTwoMethodENorm_def]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [kTwoMethodENorm_def, ENNReal.top_ne_zero, ↓reduceIte, kTwoQuasiModulus,
      or_true, true_or, mul_one]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    have hsub := C.kTwoFunctional_add_le t u v
    calc ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (u + v)
        ≤ ENNReal.ofReal (t ^ (-θ)) *
            (ENNReal.ofReal (max C.K₀ C.K₁) * (C.kTwoFunctional t u + C.kTwoFunctional t v)) := by
          gcongr
      _ = ENNReal.ofReal (max C.K₀ C.K₁) *
            (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t u +
             ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t v) := by ring
      _ ≤ ENNReal.ofReal (max C.K₀ C.K₁) *
            ((⨆ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-θ)) * C.kTwoFunctional r u) +
             (⨆ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-θ)) * C.kTwoFunctional r v)) := by
          gcongr
          · exact le_iSup₂_of_le t ht le_rfl
          · exact le_iSup₂_of_le t ht le_rfl
  · simp only [kTwoMethodENorm_def, hq0, hqtop, ↓reduceIte]
    set p := q.toReal
    have hp : 0 < p := ENNReal.toReal_pos hq0 hqtop
    let F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t u
    let G : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t v
    have hF_meas : Measurable F := (ENNReal.measurable_ofReal.comp
      (measurable_id.pow_const (-θ))).mul (C.measurable_kTwoFunctional u)
    have hG_meas : Measurable G := (ENNReal.measurable_ofReal.comp
      (measurable_id.pow_const (-θ))).mul (C.measurable_kTwoFunctional v)
    have hpt : ∀ t : ℝ, ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (u + v) ≤
        ENNReal.ofReal (max C.K₀ C.K₁) * (F t + G t) := fun t ↦ by
      have hsub := C.kTwoFunctional_add_le t u v
      calc ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (u + v)
          ≤ ENNReal.ofReal (t ^ (-θ)) *
              (ENNReal.ofReal (max C.K₀ C.K₁) * (C.kTwoFunctional t u + C.kTwoFunctional t v)) := by
            gcongr
        _ = ENNReal.ofReal (max C.K₀ C.K₁) * (F t + G t) := by dsimp [F, G]; ring
    have hlin1 : (∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (u + v)) ^ p
          ∂TauCeti.multHaar) ^ (1 / p) ≤
        ENNReal.ofReal (max C.K₀ C.K₁) * (∫⁻ t, (F t + G t) ^ p ∂TauCeti.multHaar) ^ (1 / p) := by
      have hmeas_FG : Measurable (fun t : ℝ ↦ (F t + G t) ^ p) :=
        (hF_meas.add hG_meas).pow_const p
      have h1 : ∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (u + v)) ^ p
            ∂TauCeti.multHaar ≤
          ENNReal.ofReal (max C.K₀ C.K₁) ^ p * ∫⁻ t, (F t + G t) ^ p ∂TauCeti.multHaar := by
        rw [← lintegral_const_mul _ hmeas_FG]
        exact lintegral_mono fun t ↦ (ENNReal.mul_rpow_of_nonneg _ _ hp.le) ▸
          ENNReal.rpow_le_rpow (hpt t) hp.le
      calc (∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (u + v)) ^ p
              ∂TauCeti.multHaar) ^ (1 / p)
          ≤ (ENNReal.ofReal (max C.K₀ C.K₁) ^ p *
              ∫⁻ t, (F t + G t) ^ p ∂TauCeti.multHaar) ^ (1 / p) :=
            ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hp).le
        _ = ENNReal.ofReal (max C.K₀ C.K₁) *
              (∫⁻ t, (F t + G t) ^ p ∂TauCeti.multHaar) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
              mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    have hmink := lintegral_add_rpow_le_multHaar hF_meas hG_meas hp
    have hconst : ENNReal.ofReal (max C.K₀ C.K₁) * ENNReal.ofReal (2 ^ max (1 / p - 1) 0) =
        ENNReal.ofReal (C.kTwoQuasiModulus q) := by
      rw [← ENNReal.ofReal_mul hKpos.le]
      congr 1; dsimp [kTwoQuasiModulus]
      rw [one_div]; congr 1
      split_ifs with hcond
      · rcases hcond with rfl | rfl | h1q
        · exact (hq0 rfl).elim
        · exact (hqtop rfl).elim
        · have hp1 : 1 ≤ p := by simpa using ENNReal.toReal_mono hqtop h1q
          rw [max_eq_right (sub_nonpos.mpr (inv_le_one_of_one_le₀ hp1)), Real.rpow_zero]
      · have hlt : q < 1 := lt_of_not_ge fun h1q ↦ hcond (Or.inr (Or.inr h1q))
        have hp1 : p < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hlt)
        rw [max_eq_left (sub_nonneg.mpr ((one_le_inv₀ hp).mpr hp1.le))]
    calc (∫⁻ t, (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t (u + v)) ^ p
            ∂TauCeti.multHaar) ^ (1 / p)
        ≤ ENNReal.ofReal (max C.K₀ C.K₁) *
            (∫⁻ t, (F t + G t) ^ p ∂TauCeti.multHaar) ^ (1 / p) := hlin1
      _ ≤ ENNReal.ofReal (max C.K₀ C.K₁) *
            (ENNReal.ofReal (2 ^ max (1 / p - 1) 0) *
              ((∫⁻ t, F t ^ p ∂TauCeti.multHaar) ^ (1 / p) +
               (∫⁻ t, G t ^ p ∂TauCeti.multHaar) ^ (1 / p))) := by gcongr
      _ = ENNReal.ofReal (C.kTwoQuasiModulus q) *
            ((∫⁻ t, F t ^ p ∂TauCeti.multHaar) ^ (1 / p) +
             (∫⁻ t, G t ^ p ∂TauCeti.multHaar) ^ (1 / p)) := by rw [← mul_assoc, hconst]

/-- Under `C.IsSeparated`, `approxScaleENorm s τ u = 0 ↔ u = 0` for all `s : ℝ` and `τ ≠ 0`. -/
theorem approxScaleENorm_eq_zero_iff (hsep : C.IsSeparated) (s : ℝ) {τ : ℝ≥0∞} (hτ : τ ≠ 0)
    {u : C.SumType} :
    C.approxScaleENorm s τ u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ hu ▸ C.approxScaleENorm_zero s τ⟩
  have hsmall : ∀ δ : ℝ, 0 < δ → ∃ t ∈ Ioc (0 : ℝ) δ, C.eFunctional t u = 0 := by
    intro δ hδ
    rcases eq_or_ne τ ∞ with rfl | hτtop
    · rw [C.approxScaleENorm_top] at h0
      have hval := le_antisymm (le_iSup₂_of_le (δ / 2) (half_pos hδ) le_rfl |>.trans_eq h0)
        zero_le
      rcases mul_eq_zero.mp hval with hpow | hE
      · exact absurd hpow (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos hδ) s)).ne'
      · exact ⟨δ / 2, ⟨half_pos hδ, half_le_self hδ.le⟩, hE⟩
    · rw [C.approxScaleENorm_of_ne_zero_ne_top s hτ hτtop] at h0
      have hp : 0 < τ.toReal := ENNReal.toReal_pos hτ hτtop
      have hl0 : ∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ τ.toReal
          ∂TauCeti.multHaar = 0 := by
        rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h, _⟩ | ⟨_, hneg⟩
        · exact h
        · exact absurd hneg (not_lt_of_gt (one_div_pos.mpr hp))
      have hmeas : Measurable (fun t : ℝ ↦
          (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ τ.toReal) :=
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).mul
          (C.measurable_eFunctional u)).pow_const τ.toReal
      have hae := (lintegral_eq_zero_iff hmeas).mp hl0
      have hne_null : TauCeti.multHaar (Ioc 0 δ) ≠ 0 := by
        rw [multHaar_Ioc_zero_eq_top hδ]; exact ENNReal.top_ne_zero
      have hnot_all : ¬ (∀ t ∈ Ioc (0 : ℝ) δ,
          (ENNReal.ofReal (t ^ s) * C.eFunctional t u) ^ τ.toReal ≠ 0) := fun hbad ↦
        hne_null (measure_mono_null (fun t ht ↦ hbad t ht) (ae_iff.mp hae))
      push Not at hnot_all
      obtain ⟨t, ht, htz⟩ := hnot_all
      have hpow0 : (ENNReal.ofReal (t ^ s) * C.eFunctional t u) = 0 :=
        (ENNReal.rpow_eq_zero_iff.mp htz).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 hp.not_gt)
      rcases mul_eq_zero.mp hpow0 with hp0 | hE0
      · exact absurd hp0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht.1 s)).ne'
      · exact ⟨t, ht, hE0⟩
  have hk0 : C.kInfFunctional 1 u = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    set δ : ℝ := min (ε : ℝ) 1
    have hδ : 0 < δ := lt_min (NNReal.coe_pos.mpr hε) one_pos
    obtain ⟨t, ⟨_, htd⟩, hEt⟩ := hsmall (δ / 2) (half_pos hδ)
    have hlt : C.eFunctional t u < ENNReal.ofReal (δ / 2) :=
      hEt ▸ ENNReal.ofReal_pos.mpr (half_pos hδ)
    simp only [eFunctional_def, iInf_lt_iff] at hlt
    obtain ⟨a₀, a₁, hu, ha₀, ha₁⟩ := hlt
    have ha₀' : ENNReal.ofReal ‖a₀‖ ≤ (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal
        (by linarith [ha₀, htd, half_le_self hδ.le, min_le_left (ε : ℝ) 1])
    have ha₁' : ENNReal.ofReal 1 * ENNReal.ofReal ‖a₁‖ ≤ (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_coe_nnreal]
      exact ha₁.le.trans (ENNReal.ofReal_le_ofReal ((half_le_self hδ.le).trans (min_le_left _ _)))
    exact (C.kInfFunctional_le_of_decomp hu).trans (max_le ha₀' ha₁')
  exact (C.kInfFunctional_eq_zero_iff hsep one_pos).mp hk0

/-- Under `C.IsSeparated`, `kTwoMethodENorm θ q u = 0 ↔ u = 0` for all `θ : ℝ` and `q ≠ 0`. -/
theorem kTwoMethodENorm_eq_zero_iff (hsep : C.IsSeparated) (θ : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0)
    {u : C.SumType} :
    C.kTwoMethodENorm θ q u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ hu ▸ C.kTwoMethodENorm_zero θ q⟩
  have hk0 : C.kInfMethodENorm θ q u = 0 :=
    nonpos_iff_eq_zero.mp ((C.kInfMethodENorm_le_kTwoMethodENorm θ q u).trans_eq h0)
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [C.kInfMethodENorm_def] at hk0
    simp only [ENNReal.top_ne_zero, ↓reduceIte] at hk0
    have h1 := le_antisymm (le_iSup₂_of_le (1 : ℝ) one_pos le_rfl |>.trans_eq hk0) zero_le
    simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
    exact (C.kInfFunctional_eq_zero_iff hsep one_pos).mp h1
  · simp only [C.kInfMethodENorm_def, hq, hqtop, ↓reduceIte] at hk0
    have hp : 0 < q.toReal := ENNReal.toReal_pos hq hqtop
    have hl0 : ∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal
        ∂TauCeti.multHaar = 0 := by
      rcases ENNReal.rpow_eq_zero_iff.mp hk0 with ⟨h, _⟩ | ⟨_, hneg⟩
      · exact h
      · exact absurd hneg (not_lt_of_gt (one_div_pos.mpr hp))
    have hmeas : Measurable (fun v : ℝ ↦
        (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal) :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-θ))).mul
        (C.measurable_kInfFunctional u)).pow_const q.toReal
    have hae := (lintegral_eq_zero_iff hmeas).mp hl0
    have hne_null : TauCeti.multHaar (Ioc 0 1) ≠ 0 := by
      rw [multHaar_Ioc_zero_eq_top one_pos]; exact ENNReal.top_ne_zero
    have hnot_all : ¬ (∀ v ∈ Ioc (0 : ℝ) 1,
        (ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u) ^ q.toReal ≠ 0) := fun hbad ↦
      hne_null (measure_mono_null (fun v hv ↦ hbad v hv) (ae_iff.mp hae))
    push Not at hnot_all
    obtain ⟨v, hv, hvz⟩ := hnot_all
    have hpow0 : ENNReal.ofReal (v ^ (-θ)) * C.kInfFunctional v u = 0 :=
      (ENNReal.rpow_eq_zero_iff.mp hvz).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 hp.not_gt)
    rcases mul_eq_zero.mp hpow0 with hp0 | hK0
    · exact absurd hp0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hv.1 _)).ne'
    · exact (C.kInfFunctional_eq_zero_iff hsep hv.1).mp hK0

/-! ### 3. Subgroups, bundled quasi-normed group spaces, and canonical isomorphism -/

/-- The subgroup `{u : C.SumType | C.approxScaleENorm s τ u < ∞}` of `C.SumType`. -/
def approxScaleSubgroup (s : ℝ) (τ : ℝ≥0∞) : AddSubgroup C.SumType where
  carrier := {u : C.SumType | C.approxScaleENorm s τ u < ∞}
  zero_mem' := by simp
  add_mem' {u v} hu hv :=
    (C.approxScaleENorm_add_le s τ u v).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hu, hv⟩))
  neg_mem' {u} hu := by simpa using hu

@[simp, grind =]
theorem mem_approxScaleSubgroup_iff {s : ℝ} {τ : ℝ≥0∞} {u : C.SumType} :
    u ∈ C.approxScaleSubgroup s τ ↔ C.approxScaleENorm s τ u < ∞ := Iff.rfl

/-- The Peetre–Sparr approximation space `ℬ_τ^s(A₀, A₁)`. -/
@[ext]
structure ApproxScaleSpace (s : ℝ) (τ : ℝ≥0∞) where
  /-- Underlying element of `C.SumType`. -/
  toSum : C.SumType
  /-- Finiteness of `C.approxScaleENorm s τ toSum`. -/
  mem : toSum ∈ C.approxScaleSubgroup s τ

namespace ApproxScaleSpace

variable {C} {s : ℝ} {τ : ℝ≥0∞}

instance : Zero (C.ApproxScaleSpace s τ) :=
  ⟨⟨0, (C.approxScaleSubgroup s τ).zero_mem⟩⟩

instance : Add (C.ApproxScaleSpace s τ) :=
  ⟨fun x y ↦ ⟨x.toSum + y.toSum, (C.approxScaleSubgroup s τ).add_mem x.mem y.mem⟩⟩

instance : Neg (C.ApproxScaleSpace s τ) :=
  ⟨fun x ↦ ⟨-x.toSum, (C.approxScaleSubgroup s τ).neg_mem x.mem⟩⟩

instance : Sub (C.ApproxScaleSpace s τ) :=
  ⟨fun x y ↦ ⟨x.toSum - y.toSum, (C.approxScaleSubgroup s τ).sub_mem x.mem y.mem⟩⟩

instance : SMul ℕ (C.ApproxScaleSpace s τ) :=
  ⟨fun n x ↦ ⟨n • x.toSum, (C.approxScaleSubgroup s τ).nsmul_mem x.mem n⟩⟩

instance : SMul ℤ (C.ApproxScaleSpace s τ) :=
  ⟨fun n x ↦ ⟨n • x.toSum, (C.approxScaleSubgroup s τ).zsmul_mem x.mem n⟩⟩

@[simp, grind =] theorem toSum_zero : (0 : C.ApproxScaleSpace s τ).toSum = 0 := by rfl

@[simp, grind =] theorem toSum_add (x y : C.ApproxScaleSpace s τ) :
    (x + y).toSum = x.toSum + y.toSum := by rfl

@[simp, grind =] theorem toSum_neg (x : C.ApproxScaleSpace s τ) : (-x).toSum = -x.toSum := by rfl

@[simp, grind =] theorem toSum_sub (x y : C.ApproxScaleSpace s τ) :
    (x - y).toSum = x.toSum - y.toSum := by rfl

@[simp, grind =] theorem toSum_nsmul (n : ℕ) (x : C.ApproxScaleSpace s τ) :
    (n • x).toSum = n • x.toSum := by rfl

@[simp, grind =] theorem toSum_zsmul (n : ℤ) (x : C.ApproxScaleSpace s τ) :
    (n • x).toSum = n • x.toSum := by rfl

instance : AddCommGroup (C.ApproxScaleSpace s τ) where
  add_assoc _ _ _ := ApproxScaleSpace.ext (add_assoc _ _ _)
  zero_add _ := ApproxScaleSpace.ext (zero_add _)
  add_zero _ := ApproxScaleSpace.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := ApproxScaleSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := ApproxScaleSpace.ext (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := ApproxScaleSpace.ext (zero_zsmul _)
  zsmul_succ' n x := ApproxScaleSpace.ext (by
    simp only [toSum_zsmul, toSum_add]
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := ApproxScaleSpace.ext (by
    simp only [toSum_zsmul, toSum_neg, natCast_zsmul]
    simp [negSucc_zsmul])
  neg_add_cancel _ := ApproxScaleSpace.ext (neg_add_cancel _)
  add_comm _ _ := ApproxScaleSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ApproxScaleSpace.ext (sub_eq_add_neg _ _)

instance : Norm (C.ApproxScaleSpace s τ) :=
  ⟨fun x ↦ (C.approxScaleENorm s τ x.toSum).toReal⟩

theorem norm_def (x : C.ApproxScaleSpace s τ) :
    ‖x‖ = (C.approxScaleENorm s τ x.toSum).toReal := rfl

@[simp]
theorem ofReal_norm (x : C.ApproxScaleSpace s τ) :
    ENNReal.ofReal ‖x‖ = C.approxScaleENorm s τ x.toSum :=
  ENNReal.ofReal_toReal ((C.mem_approxScaleSubgroup_iff.mp x.mem).ne)

/-- Under `C.IsSeparated` and `τ ≠ 0`, `C.ApproxScaleSpace s τ` is a quasi-normed Abelian group
with modulus `C.approxScaleQuasiModulus s τ`. -/
theorem isQuasiNormedGroup (hsep : C.IsSeparated) (hτ : τ ≠ 0) :
    NormedSpace.IsQuasiNormedGroup (C.ApproxScaleSpace s τ) (C.approxScaleQuasiModulus s τ) := by
  refine ⟨C.one_le_approxScaleQuasiModulus s τ, fun _ ↦ ENNReal.toReal_nonneg, fun x ↦ ?_,
    fun x ↦ ?_, fun x y ↦ ?_⟩
  · constructor
    · intro hx
      have he0 : C.approxScaleENorm s τ x.toSum = 0 := by
        rw [← ofReal_norm, hx, ENNReal.ofReal_zero]
      exact ApproxScaleSpace.ext (((C.approxScaleENorm_eq_zero_iff hsep s hτ).mp he0).trans
        toSum_zero.symm)
    · rintro rfl; simp [norm_def]
  · simp [norm_def]
  · simp only [norm_def]
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (C.approxScaleQuasiModulus_pos s τ).le
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)),
      ENNReal.ofReal_mul (C.approxScaleQuasiModulus_pos s τ).le,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (C.mem_approxScaleSubgroup_iff.mp (x + y).mem).ne,
      ENNReal.ofReal_toReal (C.mem_approxScaleSubgroup_iff.mp x.mem).ne,
      ENNReal.ofReal_toReal (C.mem_approxScaleSubgroup_iff.mp y.mem).ne, toSum_add]
    exact C.approxScaleENorm_add_le s τ x.toSum y.toSum

end ApproxScaleSpace

/-- The subgroup `{u : C.SumType | C.kTwoMethodENorm θ q u < ∞}` of `C.SumType`. -/
def kTwoSubgroup (θ : ℝ) (q : ℝ≥0∞) : AddSubgroup C.SumType where
  carrier := {u : C.SumType | C.kTwoMethodENorm θ q u < ∞}
  zero_mem' := by simp
  add_mem' {u v} hu hv :=
    (C.kTwoMethodENorm_add_le θ q u v).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hu, hv⟩))
  neg_mem' {u} hu := by simpa using hu

@[simp, grind =]
theorem mem_kTwoSubgroup_iff {θ : ℝ} {q : ℝ≥0∞} {u : C.SumType} :
    u ∈ C.kTwoSubgroup θ q ↔ C.kTwoMethodENorm θ q u < ∞ := Iff.rfl

/-- The quadratic Lions–Peetre real interpolation group `(A₀, A₁)_{θ, q}` on `GroupCouple`. -/
@[ext]
structure KTwoSpace (θ : ℝ) (q : ℝ≥0∞) where
  /-- Underlying element of `C.SumType`. -/
  toSum : C.SumType
  /-- Finiteness of `C.kTwoMethodENorm θ q toSum`. -/
  mem : toSum ∈ C.kTwoSubgroup θ q

namespace KTwoSpace

variable {C} {θ : ℝ} {q : ℝ≥0∞}

instance : Zero (C.KTwoSpace θ q) :=
  ⟨⟨0, (C.kTwoSubgroup θ q).zero_mem⟩⟩

instance : Add (C.KTwoSpace θ q) :=
  ⟨fun x y ↦ ⟨x.toSum + y.toSum, (C.kTwoSubgroup θ q).add_mem x.mem y.mem⟩⟩

instance : Neg (C.KTwoSpace θ q) :=
  ⟨fun x ↦ ⟨-x.toSum, (C.kTwoSubgroup θ q).neg_mem x.mem⟩⟩

instance : Sub (C.KTwoSpace θ q) :=
  ⟨fun x y ↦ ⟨x.toSum - y.toSum, (C.kTwoSubgroup θ q).sub_mem x.mem y.mem⟩⟩

instance : SMul ℕ (C.KTwoSpace θ q) :=
  ⟨fun n x ↦ ⟨n • x.toSum, (C.kTwoSubgroup θ q).nsmul_mem x.mem n⟩⟩

instance : SMul ℤ (C.KTwoSpace θ q) :=
  ⟨fun n x ↦ ⟨n • x.toSum, (C.kTwoSubgroup θ q).zsmul_mem x.mem n⟩⟩

@[simp, grind =] theorem toSum_zero : (0 : C.KTwoSpace θ q).toSum = 0 := by rfl

@[simp, grind =] theorem toSum_add (x y : C.KTwoSpace θ q) :
    (x + y).toSum = x.toSum + y.toSum := by rfl

@[simp, grind =] theorem toSum_neg (x : C.KTwoSpace θ q) : (-x).toSum = -x.toSum := by rfl

@[simp, grind =] theorem toSum_sub (x y : C.KTwoSpace θ q) :
    (x - y).toSum = x.toSum - y.toSum := by rfl

@[simp, grind =] theorem toSum_nsmul (n : ℕ) (x : C.KTwoSpace θ q) :
    (n • x).toSum = n • x.toSum := by rfl

@[simp, grind =] theorem toSum_zsmul (n : ℤ) (x : C.KTwoSpace θ q) :
    (n • x).toSum = n • x.toSum := by rfl

instance : AddCommGroup (C.KTwoSpace θ q) where
  add_assoc _ _ _ := KTwoSpace.ext (add_assoc _ _ _)
  zero_add _ := KTwoSpace.ext (zero_add _)
  add_zero _ := KTwoSpace.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := KTwoSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := KTwoSpace.ext (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := KTwoSpace.ext (zero_zsmul _)
  zsmul_succ' n x := KTwoSpace.ext (by
    simp only [toSum_zsmul, toSum_add]
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := KTwoSpace.ext (by
    simp only [toSum_zsmul, toSum_neg, natCast_zsmul]
    simp [negSucc_zsmul])
  neg_add_cancel _ := KTwoSpace.ext (neg_add_cancel _)
  add_comm _ _ := KTwoSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := KTwoSpace.ext (sub_eq_add_neg _ _)

instance : Norm (C.KTwoSpace θ q) :=
  ⟨fun x ↦ (C.kTwoMethodENorm θ q x.toSum).toReal⟩

theorem norm_def (x : C.KTwoSpace θ q) :
    ‖x‖ = (C.kTwoMethodENorm θ q x.toSum).toReal := rfl

@[simp]
theorem ofReal_norm (x : C.KTwoSpace θ q) :
    ENNReal.ofReal ‖x‖ = C.kTwoMethodENorm θ q x.toSum :=
  ENNReal.ofReal_toReal ((C.mem_kTwoSubgroup_iff.mp x.mem).ne)

/-- Under `C.IsSeparated` and `q ≠ 0`, `C.KTwoSpace θ q` is a quasi-normed Abelian group with
modulus `C.kTwoQuasiModulus q`. -/
theorem isQuasiNormedGroup (hsep : C.IsSeparated) (hq : q ≠ 0) :
    NormedSpace.IsQuasiNormedGroup (C.KTwoSpace θ q) (C.kTwoQuasiModulus q) := by
  refine ⟨C.one_le_kTwoQuasiModulus q, fun _ ↦ ENNReal.toReal_nonneg, fun x ↦ ?_,
    fun x ↦ ?_, fun x y ↦ ?_⟩
  · constructor
    · intro hx
      have he0 : C.kTwoMethodENorm θ q x.toSum = 0 := by
        rw [← ofReal_norm, hx, ENNReal.ofReal_zero]
      exact KTwoSpace.ext (((C.kTwoMethodENorm_eq_zero_iff hsep θ hq).mp he0).trans
        toSum_zero.symm)
    · rintro rfl; simp [norm_def]
  · simp [norm_def]
  · simp only [norm_def]
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (C.kTwoQuasiModulus_pos q).le
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)),
      ENNReal.ofReal_mul (C.kTwoQuasiModulus_pos q).le,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (C.mem_kTwoSubgroup_iff.mp (x + y).mem).ne,
      ENNReal.ofReal_toReal (C.mem_kTwoSubgroup_iff.mp x.mem).ne,
      ENNReal.ofReal_toReal (C.mem_kTwoSubgroup_iff.mp y.mem).ne, toSum_add]
    exact C.kTwoMethodENorm_add_le θ q x.toSum y.toSum

end KTwoSpace

/-- Exact subgroup coincidence `approxScaleSubgroup ((1 - θ)/θ) τ = kTwoSubgroup θ q`
for `0 < θ < 1` and `0 < q ≤ ∞`. -/
theorem approxScaleSubgroup_eq_kTwoSubgroup {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    C.approxScaleSubgroup ((1 - θ) / θ) (if q = ∞ then ∞ else ENNReal.ofReal (θ * q.toReal)) =
      C.kTwoSubgroup θ q := by
  ext u
  simp only [mem_approxScaleSubgroup_iff, mem_kTwoSubgroup_iff]
  constructor
  · intro hu
    refine (C.kTwoMethodENorm_rpow_le_approxScaleENorm hθ0 hθ1 hq0 u).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hθ0.le hu.ne)
  · intro hu
    have hlt := (C.approxScaleENorm_rpow_le_kTwoMethodENorm hθ0 hθ1 hq0 u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos hθ0] at hlt
    exact (lt_irrefl ∞ hlt)

/-- Canonical group isomorphism `C.ApproxScaleSpace ((1 - θ)/θ) τ ≃+ C.KTwoSpace θ q`. -/
def approxScaleEquivKTwo {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    C.ApproxScaleSpace ((1 - θ) / θ) (if q = ∞ then ∞ else ENNReal.ofReal (θ * q.toReal)) ≃+
      C.KTwoSpace θ q where
  toFun x := ⟨x.toSum, (C.approxScaleSubgroup_eq_kTwoSubgroup hθ0 hθ1 hq0) ▸ x.mem⟩
  invFun y := ⟨y.toSum, (C.approxScaleSubgroup_eq_kTwoSubgroup hθ0 hθ1 hq0).symm ▸ y.mem⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_add' x y := by ext; rfl

@[simp, grind =]
theorem toSum_approxScaleEquivKTwo {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0)
    (x : C.ApproxScaleSpace ((1 - θ) / θ) (if q = ∞ then ∞ else ENNReal.ofReal (θ * q.toReal))) :
    (C.approxScaleEquivKTwo hθ0 hθ1 hq0 x).toSum = x.toSum := by rfl

@[simp, grind =]
theorem toSum_approxScaleEquivKTwo_symm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (y : C.KTwoSpace θ q) :
    ((C.approxScaleEquivKTwo hθ0 hθ1 hq0).symm y).toSum = y.toSum := by rfl

end Equivalence

end GroupCouple

end Interpolation
