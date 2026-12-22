/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SaloffCoste.WeakSobolev
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Abstract Saloff-Coste Local Sobolev Inequality

Upgrades the weak-type `(1, ν/(ν - 1))` local Sobolev inequality from
`PaperLib.Geometry.Riemannian.SaloffCoste.WeakSobolev` to the Maz'ya strong-type
`(1, ν/(ν - 1))` local Sobolev inequality and the `L²`-to-`L^{2ν/(ν - 2)}` abstract
Saloff-Coste local Sobolev inequality with explicit constant dependence on `(ν, C_D, C_rel, C_P)`,
together with a concrete `[Nontrivial]` witness on `ℝ` with `ν = 3`.

## Main declarations

* `strongSobolevOneConst`, `strong_sobolev_one_of_poincare`: Maz'ya strong-type
  `(1, ν/(ν - 1))` Sobolev inequality via smooth dyadic level-set truncations.
* `saloffCosteConst`, `saloffCoste_sobolev_abstract`: abstract `L²` Saloff-Coste local Sobolev
  inequality with explicit constant polynomial in `(C_D, C_rel, C_P)`.
* `saloffCoste_sobolev_abstract_witness`: concrete `[Nontrivial]` witness on `ℝ` with `ν = 3`.

## References

* Zhen Qiu, Youde Wang, Jun Yang, *Gradient estimates for $p$-Laplacian equation with cubic
  polynomial nonlinearity on Riemannian manifolds*, arXiv:2603.00933 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti.Manifold

/-! ### 1. Maz'ya smooth dyadic truncation and strong-type `(1, ν/(ν - 1))` Sobolev inequality -/

section StrongSobolevOne

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem sum_rpow_le_rpow_sum_of_one_le {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, (f i) ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht
    calc f a ^ p + ∑ i ∈ t, f i ^ p
        ≤ f a ^ p + (∑ i ∈ t, f i) ^ p := add_le_add_right (ih ht) _
      _ ≤ (f a + ∑ i ∈ t, f i) ^ p := Real.add_rpow_le_rpow_add ha hsum hp

/-- Explicit strong-type `(1, ν/(ν - 1))` Sobolev constant in terms of `(ν, C_D, C_rel, C_P)`. -/
def strongSobolevOneConst (ν C_D C_rel C_P : ℝ) : ℝ :=
  64 * weakSobolevConst ν C_D C_rel C_P

theorem strongSobolevOneConst_def (ν C_D C_rel C_P : ℝ) :
    strongSobolevOneConst ν C_D C_rel C_P = 64 * weakSobolevConst ν C_D C_rel C_P := rfl

theorem strongSobolevOneConst_pos {ν C_D C_rel C_P : ℝ} (hCD : 1 ≤ C_D) (hCrel : 0 < C_rel)
    (hCP : 0 < C_P) : 0 < strongSobolevOneConst ν C_D C_rel C_P :=
  mul_pos (by norm_num) (weakSobolevConst_pos hCD hCrel hCP)

private theorem sqrt_sq_add_sq_sub_bounds {t ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ Real.sqrt (t ^ 2 + ε ^ 2) - ε ∧ Real.sqrt (t ^ 2 + ε ^ 2) - ε ≤ |t| := by
  refine ⟨sub_nonneg.mpr ?_, sub_le_iff_le_add.mpr ?_⟩
  · calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε).symm
      _ ≤ Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  · rw [← Real.sqrt_sq (add_nonneg (abs_nonneg t) hε)]
    exact Real.sqrt_le_sqrt (by rw [add_sq, sq_abs]; nlinarith [abs_nonneg t])

/-- **Maz'ya strong-type `(1, ν/(ν - 1))` local Sobolev inequality**: upgrading
`weak_sobolev_one_of_poincare` via smooth dyadic level-set truncations `φ ∘ u` (`φ 0 = 0`, `C¹`),
for bounded continuous `u` and nonnegative `g` vanishing outside `B(o, R)`:
`(∫_{B(o, R)} |u|^(ν/(ν - 1)))^((ν - 1)/ν) ≤
  strongSobolevOneConst ν C_D C_rel C_P * V^(-(1/ν)) * (R * ∫_{B(o, R)} g + ∫_{B(o, R)} |u|)`. -/
theorem strong_sobolev_one_of_poincare [SecondCountableTopology X]
    {μ : Measure X} {o : X} {R ν C_D C_rel C_P : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCrel : 0 < C_rel) (hCP : 0 < C_P)
    (hV_pos : 0 < μ (Metric.ball o R)) (hV_lt : μ (Metric.ball o R) < ⊤)
    (hball_fin : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ 2 * R →
      0 < μ (Metric.ball y r) ∧ μ (Metric.ball y r) < ⊤)
    (hdoub : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ R →
      μ (Metric.ball y (2 * r)) ≤ ENNReal.ofReal C_D * μ (Metric.ball y r))
    (hrel : ∀ x ∈ Metric.ball o R, ∀ r > 0, r ≤ R →
      μ (Metric.ball o R) ≤ ENNReal.ofReal (C_rel * (R / r) ^ ν) * μ (Metric.ball x r))
    {u g : X → ℝ} (hu_cont : Continuous u) (hu_supp : ∀ x, x ∉ Metric.ball o R → u x = 0)
    (hu_bdd : ∃ M : ℝ, ∀ x ∈ Metric.ball o R, |u x| ≤ M)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x, x ∉ Metric.ball o R → g x = 0)
    (hg_int : IntegrableOn g (Metric.ball o R) μ)
    (hpoinc_comp : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 →
      ∀ y ∈ Metric.ball o R, ∀ r > 0, r ≤ R / 2 →
        ∫⁻ z in Metric.ball y r,
          ENNReal.ofReal |φ (u z) -
            (μ.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, φ (u w) ∂μ| ∂μ ≤
          ENNReal.ofReal (C_P * r) *
            ∫⁻ z in Metric.ball y (2 * r), ENNReal.ofReal (|deriv φ (u z)| * g z) ∂μ) :
    let V := μ.real (Metric.ball o R)
    let U := ∫ y in Metric.ball o R, |u y| ∂μ
    let G := ∫ y in Metric.ball o R, g y ∂μ
    (∫ x in Metric.ball o R, |u x| ^ (ν / (ν - 1)) ∂μ) ^ ((ν - 1) / ν) ≤
      strongSobolevOneConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U) := by
  intro V U G
  have hν_pos : 0 < ν := by linarith
  have hν1_pos : 0 < ν - 1 := by linarith
  set p : ℝ := ν / (ν - 1)
  have hp_gt1 : 1 < p := (one_lt_div hν1_pos).mpr (by linarith)
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt1
  have hV_real_pos : 0 < V := ENNReal.toReal_pos hV_pos.ne' hV_lt.ne
  have hCw_pos := weakSobolevConst_pos (ν := ν) hCD hCrel hCP
  have hCs_pos := strongSobolevOneConst_pos (ν := ν) hCD hCrel hCP
  obtain ⟨M₀, hM₀⟩ := hu_bdd
  set B : ℝ := max M₀ 1
  have hu_le_B : ∀ x ∈ Metric.ball o R, |u x| ≤ B := fun x hx ↦ (hM₀ x hx).trans (le_max_left _ _)
  have hu_int_abs : IntegrableOn (fun x ↦ |u x|) (Metric.ball o R) μ :=
    (integrableOn_const (C := B) hV_lt.ne).mono' hu_cont.abs.aestronglyMeasurable
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact hu_le_B x hx)
  have hU_nn : 0 ≤ U := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ abs_nonneg _
  have hG_nn : 0 ≤ G := setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ hg_nn y
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      (∫ x in Metric.ball o R, (Real.sqrt (u x ^ 2 + ε ^ 2) - ε) ^ p ∂μ) ^ ((ν - 1) / ν) ≤
        strongSobolevOneConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U) := by
    intro ε hε
    let s : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + ε ^ 2) - ε
    have hs_zero : s 0 = 0 := by simp [s, Real.sqrt_sq hε.le]
    have hs_nn : ∀ t : ℝ, 0 ≤ s t := fun t ↦ (sqrt_sq_add_sq_sub_bounds hε.le).1
    have hs_le_abs : ∀ t : ℝ, s t ≤ |t| := fun t ↦ (sqrt_sq_add_sq_sub_bounds hε.le).2
    have hs_cd : ContDiff ℝ 1 s :=
      ((contDiff_id.pow 2).add contDiff_const).sqrt (fun t ↦ by positivity) |>.sub contDiff_const
    have hs_deriv : ∀ t : ℝ, HasDerivAt s (t / Real.sqrt (t ^ 2 + ε ^ 2)) t := fun t ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * t) t := by
        convert (hasDerivAt_pow 2 t).add (hasDerivAt_const t (ε ^ 2)) using 1; ring
      convert (h1.sqrt (by positivity)).sub (hasDerivAt_const t ε) using 1; field_simp; ring
    have hs_deriv_abs : ∀ t : ℝ, |deriv s t| ≤ 1 := fun t ↦ by
      rw [(hs_deriv t).deriv, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      exact div_le_one_of_le₀
        (by rw [← Real.sqrt_sq (abs_nonneg t), sq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))
        (Real.sqrt_nonneg _)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt B
    have hB_le_M₂ : B ≤ (2 : ℝ) ^ (M₂ + 1 : ℤ) := by
      have h1 : (M₂ : ℝ) < (2 : ℝ) ^ M₂ := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ M₂ ≤ (2 : ℝ) ^ (M₂ + 1 : ℤ) := by
        rw [zpow_add₀ two_ne_zero, zpow_natCast, zpow_one]
        linarith [pow_pos (zero_lt_two (α := ℝ)) M₂]
      linarith
    have hs_u_cont : Continuous (fun x ↦ s (u x)) := hs_cd.continuous.comp hu_cont
    have hs_u_int : IntegrableOn (fun x ↦ (s (u x)) ^ p) (Metric.ball o R) μ :=
      (integrableOn_const (C := B ^ p) hV_lt.ne).mono'
        (hs_u_cont.rpow_const fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable
        (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hs_nn _) _)]
          exact Real.rpow_le_rpow (hs_nn _) ((hs_le_abs _).trans (hu_le_B x hx)) hp_pos.le)
    have hM₁_bound : ∀ M₁ : ℕ,
        ∫ x in Metric.ball o R, (s (u x)) ^ p ∂μ ≤
          V * ((2 : ℝ) ^ (-(M₁ : ℤ) + 1)) ^ p +
            (strongSobolevOneConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U)) ^ p := by
      intro M₁
      set I : Finset ℤ := Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ)
      let φ : ℤ → ℝ → ℝ := fun k t ↦ (2 : ℝ) ^ k * mazyaRamp (s t / (2 : ℝ) ^ k - 1)
      let A : ℤ → Set X := fun k ↦ {x ∈ Metric.ball o R | (2 : ℝ) ^ (k + 1) < s (u x)}
      have hA_meas : ∀ k : ℤ, MeasurableSet (A k) := fun k ↦
        Metric.isOpen_ball.measurableSet.inter (isOpen_lt continuous_const hs_u_cont).measurableSet
      have hpt_le : ∀ x ∈ Metric.ball o R, (s (u x)) ^ p ≤
          ((2 : ℝ) ^ (-(M₁ : ℤ) + 1)) ^ p +
            ∑ k ∈ I, ((2 : ℝ) ^ (k + 2)) ^ p * (A k).indicator (fun _ ↦ (1 : ℝ)) x := by
        intro x hx
        by_cases hsm : s (u x) ≤ (2 : ℝ) ^ (-(M₁ : ℤ) + 1)
        · have h1 := Real.rpow_le_rpow (hs_nn _) hsm hp_pos.le
          have h2 : 0 ≤ ∑ k ∈ I, ((2 : ℝ) ^ (k + 2)) ^ p * (A k).indicator (fun _ ↦ (1 : ℝ)) x :=
            Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          linarith
        · push Not at hsm
          have hspos : 0 < s (u x) := lt_trans (by positivity) hsm
          set k : ℤ := Int.ceil (Real.log (s (u x)) / Real.log 2) - 2
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          have h2pow_gt : (2 : ℝ) ^ (k + 1) < s (u x) := by
            have hlt : ((k + 1 : ℤ) : ℝ) < Real.log (s (u x)) / Real.log 2 := by
              have := Int.ceil_lt_add_one (Real.log (s (u x)) / Real.log 2)
              dsimp only [k]; push_cast; linarith
            rw [← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two]
            calc Real.exp (Real.log 2 * ((k + 1 : ℤ) : ℝ))
                < Real.exp (Real.log 2 * (Real.log (s (u x)) / Real.log 2)) :=
                  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hlog2)
              _ = s (u x) := by rw [mul_div_cancel₀ _ hlog2.ne', Real.exp_log hspos]
          have h2pow_le : s (u x) ≤ (2 : ℝ) ^ (k + 2) := by
            have hle : Real.log (s (u x)) / Real.log 2 ≤ ((k + 2 : ℤ) : ℝ) := by
              have := Int.le_ceil (Real.log (s (u x)) / Real.log 2)
              dsimp only [k]; push_cast; linarith
            rw [← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two]
            calc s (u x) = Real.exp (Real.log 2 * (Real.log (s (u x)) / Real.log 2)) := by
                  rw [mul_div_cancel₀ _ hlog2.ne', Real.exp_log hspos]
              _ ≤ Real.exp (Real.log 2 * ((k + 2 : ℤ) : ℝ)) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hlog2.le)
          have hk_mem : k ∈ I := Finset.mem_Icc.mpr ⟨by
            by_contra hlt; push Not at hlt
            have : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (-(M₁ : ℤ) + 1) :=
              zpow_le_zpow_right₀ one_le_two (by omega)
            linarith, by
            by_contra hgt; push Not at hgt
            have : (2 : ℝ) ^ ((M₂ : ℤ) + 1) ≤ (2 : ℝ) ^ (k + 1) :=
              zpow_le_zpow_right₀ one_le_two (by omega)
            linarith [(hs_le_abs (u x)).trans (hu_le_B x hx)]⟩
          have hterm : ((2 : ℝ) ^ (k + 2)) ^ p ≤
              ∑ j ∈ I, ((2 : ℝ) ^ (j + 2)) ^ p * (A j).indicator (fun _ ↦ (1 : ℝ)) x := by
            simpa [indicator_of_mem (show x ∈ A k from ⟨hx, h2pow_gt⟩)] using
              Finset.single_le_sum (f := fun j ↦
                ((2 : ℝ) ^ (j + 2)) ^ p * (A j).indicator (fun _ ↦ (1 : ℝ)) x)
                (fun j _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
                  (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) hk_mem
          linarith [Real.rpow_le_rpow (hs_nn _) h2pow_le hp_pos.le,
            Real.rpow_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ (-(M₁ : ℤ) + 1) by positivity) p]
      have hterm_int : ∀ k ∈ I, IntegrableOn (fun x ↦
          ((2 : ℝ) ^ (k + 2)) ^ p * (A k).indicator (fun _ ↦ (1 : ℝ)) x) (Metric.ball o R) μ :=
        fun k _ ↦ ((integrableOn_const (C := (1 : ℝ)) hV_lt.ne).indicator (hA_meas k)).const_mul _
      have hint_rhs : ∫ x in Metric.ball o R, (s (u x)) ^ p ∂μ ≤
          V * ((2 : ℝ) ^ (-(M₁ : ℤ) + 1)) ^ p +
            ∑ k ∈ I, ((2 : ℝ) ^ (k + 2)) ^ p * μ.real (A k) := by
        have hconst : IntegrableOn (fun _ : X ↦ ((2 : ℝ) ^ (-(M₁ : ℤ) + 1)) ^ p)
            (Metric.ball o R) μ := integrableOn_const hV_lt.ne
        have hsum_int : IntegrableOn (fun x ↦
            ∑ k ∈ I, ((2 : ℝ) ^ (k + 2)) ^ p * (A k).indicator (fun _ ↦ (1 : ℝ)) x)
            (Metric.ball o R) μ := integrable_finsetSum I hterm_int
        have h1 := setIntegral_mono_on hs_u_int (hconst.add hsum_int)
          Metric.isOpen_ball.measurableSet hpt_le
        change ∫ x in Metric.ball o R, (s (u x)) ^ p ∂μ ≤
          ∫ x in Metric.ball o R, (((2 : ℝ) ^ (-(M₁ : ℤ) + 1)) ^ p +
            ∑ k ∈ I, ((2 : ℝ) ^ (k + 2)) ^ p * (A k).indicator (fun _ ↦ (1 : ℝ)) x) ∂μ at h1
        rw [integral_add hconst hsum_int, setIntegral_const, smul_eq_mul,
          integral_finsetSum I hterm_int] at h1
        refine h1.trans_eq ?_; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, setIntegral_indicator (hA_meas k),
          inter_eq_right.mpr (show A k ⊆ Metric.ball o R from fun _ hx ↦ hx.1),
          setIntegral_const, smul_eq_mul, mul_one]
      let Gk : ℤ → ℝ := fun k ↦ ∫ y in Metric.ball o R, |deriv (φ k) (u y)| * g y ∂μ
      let Uk : ℤ → ℝ := fun k ↦ ∫ y in Metric.ball o R, |φ k (u y)| ∂μ
      have hφ_cd : ∀ k : ℤ, ContDiff ℝ 1 (φ k) := fun k ↦
        contDiff_const.mul (mazyaRamp_contDiff.comp ((hs_cd.div_const _).sub contDiff_const))
      have hφ_zero : ∀ k : ℤ, φ k 0 = 0 := fun k ↦ by
        simp only [φ, hs_zero, zero_div, zero_sub]
        rw [mazyaRamp_zero_of_nonpos (by norm_num), mul_zero]
      have hφ_deriv : ∀ k : ℤ, ∀ t : ℝ,
          deriv (φ k) t = deriv mazyaRamp (s t / (2 : ℝ) ^ k - 1) * deriv s t := fun k t ↦ by
        have h2k : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
        have h1 : HasDerivAt (fun x ↦ s x / (2 : ℝ) ^ k - 1) (deriv s t / (2 : ℝ) ^ k) t := by
          convert ((hs_cd.differentiable one_ne_zero t).hasDerivAt.div_const ((2 : ℝ) ^ k)).sub
            (hasDerivAt_const t (1 : ℝ)) using 1; ring
        have h2 : HasDerivAt (fun x ↦ mazyaRamp (s x / (2 : ℝ) ^ k - 1))
            (deriv mazyaRamp (s t / (2 : ℝ) ^ k - 1) * (deriv s t / (2 : ℝ) ^ k)) t :=
          ((mazyaRamp_contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t h1
        rw [(h2.const_mul ((2 : ℝ) ^ k)).deriv]; field_simp
      have hφ_deriv_bound : ∀ k : ℤ, ∀ t : ℝ, |deriv (φ k) t| ≤
          8 * (Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))).indicator (fun _ ↦ (1 : ℝ)) (s t) := by
        intro k t; rw [hφ_deriv k t, abs_mul]
        by_cases hmem : s t ∈ Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))
        · rw [indicator_of_mem hmem, mul_one]
          exact (mul_le_mul (abs_deriv_mazyaRamp_le _) (hs_deriv_abs t) (abs_nonneg _)
            (by norm_num)).trans_eq (mul_one _)
        · rw [indicator_of_notMem hmem, mul_zero]
          have hnot : s t / (2 : ℝ) ^ k - 1 ∉ Ioo (0 : ℝ) 1 := fun hioo ↦ hmem <| by
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have h1' : (1 : ℝ) < s t / (2 : ℝ) ^ k := by linarith [hioo.1]
            have h1 : (2 : ℝ) ^ k < s t := by simpa using (lt_div_iff₀ h2k).mp h1'
            have h2' : s t / (2 : ℝ) ^ k < 2 := by linarith [hioo.2]
            have h2 : s t < (2 : ℝ) ^ (k + 1) := by
              rw [zpow_add₀ two_ne_zero, zpow_one]; linarith [(div_lt_iff₀ h2k).mp h2']
            exact ⟨h1, h2⟩
          rw [mazyaRamp_deriv_eq_zero_of_notMem_Ioo hnot, abs_zero, zero_mul]
      have hφ_abs_bound : ∀ k : ℤ, ∀ t : ℝ, |φ k t| ≤
          (2 : ℝ) ^ k * (Ioi ((2 : ℝ) ^ k)).indicator (fun _ ↦ (1 : ℝ)) (s t) := fun k t ↦ by
        dsimp only [φ]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
          abs_of_nonneg (mazyaRamp_nonneg _)]
        by_cases hgt : (2 : ℝ) ^ k < s t
        · rw [indicator_of_mem (show s t ∈ Ioi ((2 : ℝ) ^ k) from hgt), mul_one]
          exact (mul_le_mul_of_nonneg_left (mazyaRamp_le_one _)
            (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)).trans_eq (mul_one _)
        · push Not at hgt
          rw [indicator_of_notMem (show s t ∉ Ioi ((2 : ℝ) ^ k) from not_lt.mpr hgt), mul_zero,
            mazyaRamp_zero_of_nonpos (sub_nonpos.mpr ((div_le_one (by positivity)).mpr hgt)),
            mul_zero]
      have hGk_int : ∀ k : ℤ, IntegrableOn (fun y ↦ |deriv (φ k) (u y)| * g y)
          (Metric.ball o R) μ := fun k ↦
        (hg_int.const_mul 8).mono'
          ((((hφ_cd k).continuous_deriv le_rfl).comp hu_cont).abs.aestronglyMeasurable.mul
            hg_int.aestronglyMeasurable)
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg_nn y))]
            exact mul_le_mul_of_nonneg_right ((hφ_deriv_bound k (u y)).trans (by
              by_cases h : s (u y) ∈ Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))
              · simp [indicator_of_mem h]
              · simp [indicator_of_notMem h])) (hg_nn y))
      have hUk_int : ∀ k : ℤ, IntegrableOn (fun y ↦ φ k (u y)) (Metric.ball o R) μ := fun k ↦
        (integrableOn_const (C := (2 : ℝ) ^ k) hV_lt.ne).mono'
          ((hφ_cd k).continuous.comp hu_cont).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs]
            exact (hφ_abs_bound k (u y)).trans (by
              by_cases h : (2 : ℝ) ^ k < s (u y)
              · rw [indicator_of_mem (show s (u y) ∈ Ioi _ from h), mul_one]
              · rw [indicator_of_notMem (show s (u y) ∉ Ioi _ from h), mul_zero]; positivity))
      have hweak_k : ∀ k : ℤ, ((2 : ℝ) ^ (k + 2)) ^ p * μ.real (A k) ≤
          (8 * weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν))) ^ p *
            (R * Gk k + Uk k) ^ p := fun k ↦ by
        have ht_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
        have hA_sub : A k ⊆ {x ∈ Metric.ball o R | (2 : ℝ) ^ (k - 1) < |φ k (u x)|} := by
          intro x hxA; refine ⟨hxA.1, ?_⟩
          have h1 : (2 : ℝ) * (2 : ℝ) ^ k < s (u x) := by
            have := hxA.2; rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm] at this; exact this
          have h2 : (2 : ℝ) < s (u x) / (2 : ℝ) ^ k :=
            (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mpr h1
          have hval : φ k (u x) = (2 : ℝ) ^ k := by
            dsimp only [φ]; rw [mazyaRamp_one_of_one_le (by linarith), mul_one]
          rw [hval, abs_of_pos (by positivity)]
          exact zpow_lt_zpow_right₀ one_lt_two (by omega)
        have hwk := weak_sobolev_one_of_poincare hR hν hCD hCrel hCP hV_pos hV_lt hball_fin
          hdoub hrel ((hφ_cd k).continuous.comp hu_cont)
          (fun x hx ↦ by change φ k (u x) = 0; rw [hu_supp x hx, hφ_zero k]) (hUk_int k)
          (fun x ↦ mul_nonneg (abs_nonneg _) (hg_nn x))
          (fun x hx ↦ by rw [hg_supp x hx, mul_zero]) (hGk_int k)
          (hpoinc_comp (φ k) (hφ_cd k) (hφ_zero k)) ht_pos
        set Bk : Set X := {x ∈ Metric.ball o R | (2 : ℝ) ^ (k - 1) < |φ k (u x)|}
        have hμ_le : μ.real (A k) ≤ μ.real Bk :=
          ENNReal.toReal_mono
            (lt_of_le_of_lt (measure_mono (show Bk ⊆ Metric.ball o R from fun _ h ↦ h.1)) hV_lt).ne
            (measure_mono hA_sub)
        have h1 : (μ.real (A k)) ^ ((ν - 1) / ν) * (2 : ℝ) ^ (k - 1) ≤
            weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * Gk k + Uk k) :=
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow measureReal_nonneg hμ_le (by positivity))
            ht_pos.le).trans hwk
        have h2 : (μ.real (A k)) ^ ((ν - 1) / ν) * (2 : ℝ) ^ (k + 2) ≤
            8 * weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * Gk k + Uk k) := by
          have h8 : (2 : ℝ) ^ (k + 2) = 8 * (2 : ℝ) ^ (k - 1) := by
            rw [show k + 2 = (k - 1) + 3 by omega, zpow_add₀ two_ne_zero]; norm_num; ring
          rw [h8]; linarith
        have hpow := Real.rpow_le_rpow (by positivity) h2 hp_pos.le
        have hmul_lhs : ((μ.real (A k)) ^ ((ν - 1) / ν) * (2 : ℝ) ^ (k + 2)) ^ p =
            ((2 : ℝ) ^ (k + 2)) ^ p * μ.real (A k) := by
          rw [Real.mul_rpow (Real.rpow_nonneg measureReal_nonneg _) (by positivity),
            ← Real.rpow_mul measureReal_nonneg,
            show (ν - 1) / ν * p = 1 by dsimp only [p]; field_simp, Real.rpow_one, mul_comm]
        have hGk_nn : 0 ≤ Gk k := setIntegral_nonneg Metric.isOpen_ball.measurableSet
          fun y _ ↦ mul_nonneg (abs_nonneg _) (hg_nn y)
        have hUk_nn : 0 ≤ Uk k := setIntegral_nonneg Metric.isOpen_ball.measurableSet
          fun _ _ ↦ abs_nonneg _
        rwa [hmul_lhs, Real.mul_rpow (by positivity) (by positivity)] at hpow
      have hsum_G : ∑ k ∈ I, Gk k ≤ 8 * G := by
        rw [← integral_finsetSum I (fun k _ ↦ hGk_int k), ← integral_const_mul]
        refine setIntegral_mono_on (integrable_finsetSum I fun k _ ↦ hGk_int k)
          (hg_int.const_mul 8) Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
        have hdisj : ∑ k ∈ I, (Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))).indicator
            (fun _ ↦ (1 : ℝ)) (s (u y)) ≤ 1 := by
          by_cases hex : ∃ k ∈ I, s (u y) ∈ Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))
          · rcases hex with ⟨k₀, hk₀I, hk₀⟩
            have huniq : ∀ k ∈ I, k ≠ k₀ → (Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))).indicator
                (fun _ ↦ (1 : ℝ)) (s (u y)) = 0 := fun k _ hne ↦
              indicator_of_notMem (fun hk ↦ by
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k₀ :=
                    zpow_le_zpow_right₀ one_le_two (by omega)
                  linarith [hk.2, hk₀.1]
                · have : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ k :=
                    zpow_le_zpow_right₀ one_le_two (by omega)
                  linarith [hk₀.2, hk.1]) _
            rw [Finset.sum_eq_single k₀ huniq (fun h ↦ absurd hk₀I h), indicator_of_mem hk₀]
          · push Not at hex
            rw [Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hex k hk) _]; norm_num
        calc ∑ k ∈ I, |deriv (φ k) (u y)| * g y
            ≤ ∑ k ∈ I, (8 * (Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))).indicator
                (fun _ ↦ (1 : ℝ)) (s (u y))) * g y :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_right (hφ_deriv_bound k (u y)) (hg_nn y)
          _ = 8 * (∑ k ∈ I, (Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))).indicator
                (fun _ ↦ (1 : ℝ)) (s (u y))) * g y := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ 8 * g y := by
              have := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdisj (by norm_num : (0 : ℝ) ≤ 8)) (hg_nn y)
              linarith
      have hsum_U : ∑ k ∈ I, Uk k ≤ 2 * U := by
        rw [← integral_finsetSum I (fun k _ ↦ (hUk_int k).abs), ← integral_const_mul]
        refine setIntegral_mono_on (integrable_finsetSum I fun k _ ↦ (hUk_int k).abs)
          (hu_int_abs.const_mul 2) Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
        have hgeom : ∑ k ∈ I, (2 : ℝ) ^ k *
            (Ioi ((2 : ℝ) ^ k)).indicator (fun _ ↦ (1 : ℝ)) (s (u y)) ≤ 2 * s (u y) := by
          set J : Finset ℤ := I.filter (fun k ↦ (2 : ℝ) ^ k < s (u y))
          have hsum_eq : ∑ k ∈ I, (2 : ℝ) ^ k *
              (Ioi ((2 : ℝ) ^ k)).indicator (fun _ ↦ (1 : ℝ)) (s (u y)) =
              ∑ k ∈ J, (2 : ℝ) ^ k := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases h : (2 : ℝ) ^ k < s (u y)
            · simp [h]
            · simp [h]
          rw [hsum_eq]
          by_cases hJ : J.Nonempty
          · set m : ℤ := J.max' hJ
            have hm_mem : m ∈ J := Finset.max'_mem J hJ
            have hm_lt : (2 : ℝ) ^ m < s (u y) := (Finset.mem_filter.mp hm_mem).2
            have hJ_sub : J ⊆ Finset.Icc (-(M₁ : ℤ)) m := fun k hk ↦
              Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1,
                Finset.le_max' J k hk⟩
            have hsum_le : ∑ k ∈ J, (2 : ℝ) ^ k ≤ ∑ k ∈ Finset.Icc (-(M₁ : ℤ)) m, (2 : ℝ) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦ by positivity
            have htele : ∑ k ∈ Finset.Icc (-(M₁ : ℤ)) m, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (m + 1) := by
              have hlo : -(M₁ : ℤ) ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
              set L : ℕ := (m - (-(M₁ : ℤ))).toNat
              have hbij : ∑ k ∈ Finset.Icc (-(M₁ : ℤ)) m, (2 : ℝ) ^ k =
                  (2 : ℝ) ^ (-(M₁ : ℤ)) * ∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun k _ ↦ (k - (-(M₁ : ℤ))).toNat)
                  (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
                  (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
                  (fun j hj ↦ by
                    rw [Finset.mem_range] at hj
                    exact ⟨-(M₁ : ℤ) + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
                  (fun k hk ↦ by
                    rw [Finset.mem_Icc] at hk
                    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega)
              rw [hbij, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
              calc (2 : ℝ) ^ (-(M₁ : ℤ)) * (((2 : ℝ) ^ (L + 1) - 1) / (2 - 1))
                  ≤ (2 : ℝ) ^ (-(M₁ : ℤ)) * (2 : ℝ) ^ (L + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = (2 : ℝ) ^ (m + 1) := by
                    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
            have h2m1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by
              rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm]
            linarith [hsum_le.trans htele]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.sum_empty]
            linarith [hs_nn (u y)]
        exact ((Finset.sum_le_sum fun k _ ↦ hφ_abs_bound k (u y)).trans hgeom).trans
          (mul_le_mul_of_nonneg_left (hs_le_abs _) zero_le_two)
      have hterm_nn : ∀ k ∈ I, 0 ≤ R * Gk k + Uk k := fun k _ ↦ add_nonneg
        (mul_nonneg hR.le (setIntegral_nonneg Metric.isOpen_ball.measurableSet
          fun y _ ↦ mul_nonneg (abs_nonneg _) (hg_nn y)))
        (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ abs_nonneg _)
      have hsum_terms : ∑ k ∈ I, ((2 : ℝ) ^ (k + 2)) ^ p * μ.real (A k) ≤
          (strongSobolevOneConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U)) ^ p := by
        have h1 : ∑ k ∈ I, ((2 : ℝ) ^ (k + 2)) ^ p * μ.real (A k) ≤
            (8 * weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν))) ^ p *
              ∑ k ∈ I, (R * Gk k + Uk k) ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hweak_k k
        have h3 : ∑ k ∈ I, (R * Gk k + Uk k) ≤ 8 * (R * G + U) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          nlinarith [mul_le_mul_of_nonneg_left hsum_G hR.le, hsum_U, hU_nn]
        calc ∑ k ∈ I, ((2 : ℝ) ^ (k + 2)) ^ p * μ.real (A k)
            ≤ (8 * weakSobolevConst ν C_D C_rel C_P * V ^ (-(1 / ν))) ^ p *
                (8 * (R * G + U)) ^ p :=
              h1.trans (mul_le_mul_of_nonneg_left
                ((sum_rpow_le_rpow_sum_of_one_le I hterm_nn hp_gt1.le).trans
                  (Real.rpow_le_rpow (Finset.sum_nonneg hterm_nn) h3 hp_pos.le))
                (Real.rpow_nonneg (by positivity) _))
          _ = (strongSobolevOneConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U)) ^ p := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1
              dsimp only [strongSobolevOneConst]; ring
      linarith [hint_rhs, hsum_terms]
    have hint_le : ∫ x in Metric.ball o R, (s (u x)) ^ p ∂μ ≤
        (strongSobolevOneConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U)) ^ p := by
      have htail0 : Tendsto (fun M₁ : ℕ ↦ V * ((2 : ℝ) ^ (-(M₁ : ℤ) + 1)) ^ p) atTop (𝓝 0) := by
        have h1 : Tendsto (fun M₁ : ℕ ↦ ((1 / 2 : ℝ) ^ M₁)) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 : Tendsto (fun M₁ : ℕ ↦ (2 * (1 / 2 : ℝ) ^ M₁) ^ p) atTop (𝓝 0) := by
          simpa [Real.zero_rpow hp_pos.ne'] using
            ((h1.const_mul (2 : ℝ)).rpow_const (p := p) (Or.inr hp_pos.le))
        have heq : (fun M₁ : ℕ ↦ V * ((2 : ℝ) ^ (-(M₁ : ℤ) + 1)) ^ p) =
            fun M₁ : ℕ ↦ V * (2 * (1 / 2 : ℝ) ^ M₁) ^ p := by
          ext M₁; congr 2
          rw [zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_one, one_div, inv_pow, mul_comm]
        rw [heq]; simpa only [mul_zero] using h2.const_mul V
      have hlim := htail0.add (tendsto_const_nhds
        (x := (strongSobolevOneConst ν C_D C_rel C_P * V ^ (-(1 / ν)) * (R * G + U)) ^ p))
      rw [zero_add] at hlim
      exact ge_of_tendsto hlim (Eventually.of_forall hM₁_bound)
    have hpow := Real.rpow_le_rpow
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (hs_nn _) _)
      hint_le (div_pos hν1_pos hν_pos).le
    rwa [← Real.rpow_mul (by positivity),
      show p * ((ν - 1) / ν) = 1 by dsimp only [p]; field_simp, Real.rpow_one] at hpow
  let εs : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hεs_pos : ∀ n : ℕ, 0 < εs n := fun n ↦ by dsimp only [εs]; positivity
  have hεs_tendsto : Tendsto εs atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdom : Tendsto (fun n : ℕ ↦
      ∫ x in Metric.ball o R, (Real.sqrt (u x ^ 2 + (εs n) ^ 2) - εs n) ^ p ∂μ)
      atTop (𝓝 (∫ x in Metric.ball o R, |u x| ^ p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ p) ?_
      (integrableOn_const hV_lt.ne) ?_ ?_
    · intro n
      exact ((((hu_cont.pow 2).add continuous_const).sqrt.sub continuous_const).rpow_const
        fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have ⟨hnn, hle⟩ := sqrt_sq_add_sq_sub_bounds (t := u x) (hεs_pos n).le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn _)]
      exact Real.rpow_le_rpow hnn (hle.trans (hu_le_B x hx)) hp_pos.le
    · refine ae_of_all _ fun x ↦ ?_
      have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (u x ^ 2 + (εs n) ^ 2) - εs n) atTop (𝓝 |u x|) := by
        have hsq : Tendsto (fun n : ℕ ↦ u x ^ 2 + (εs n) ^ 2) atTop (𝓝 (u x ^ 2)) := by
          simpa using (tendsto_const_nhds (x := u x ^ 2)).add (hεs_tendsto.pow 2)
        simpa [Real.sqrt_sq_eq_abs] using (hsq.sqrt).sub hεs_tendsto
      exact h1.rpow_const (Or.inr hp_pos.le)
  exact le_of_tendsto (hdom.rpow_const (Or.inr (div_pos hν1_pos hν_pos).le))
    (Eventually.of_forall fun n ↦ hε_bound (εs n) (hεs_pos n))

end StrongSobolevOne

/-! ### 2. Abstract `L²` Saloff-Coste local Sobolev inequality -/

section SaloffCosteL2

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Explicit `L²` Saloff-Coste local Sobolev constant in terms of `(ν, C_D, C_rel, C_P)`. -/
def saloffCosteConst (ν C_D C_rel C_P : ℝ) : ℝ :=
  2 * (2 * (ν - 1) / (ν - 2)) ^ 2 * (strongSobolevOneConst ν C_D C_rel C_P) ^ 2

theorem saloffCosteConst_def (ν C_D C_rel C_P : ℝ) :
    saloffCosteConst ν C_D C_rel C_P =
      2 * (2 * (ν - 1) / (ν - 2)) ^ 2 * (strongSobolevOneConst ν C_D C_rel C_P) ^ 2 := rfl

theorem saloffCosteConst_pos {ν C_D C_rel C_P : ℝ} (hν : 2 < ν) (hCD : 1 ≤ C_D)
    (hCrel : 0 < C_rel) (hCP : 0 < C_P) : 0 < saloffCosteConst ν C_D C_rel C_P := by
  dsimp only [saloffCosteConst]
  have h1 : 0 < 2 * (ν - 1) / (ν - 2) := div_pos (by linarith) (by linarith)
  have h2 := strongSobolevOneConst_pos (ν := ν) hCD hCrel hCP
  positivity

private theorem smoothPower_deriv {γ δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x ^ 2 + δ ^ 2) ^ (γ / 2) - δ ^ γ)
      (γ * t * (t ^ 2 + δ ^ 2) ^ (γ / 2 - 1)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + δ ^ 2) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).add (hasDerivAt_const t (δ ^ 2)) using 1; ring
  have h2 := (h1.rpow_const (p := γ / 2) (Or.inl (by positivity : t ^ 2 + δ ^ 2 ≠ 0))).sub
    (hasDerivAt_const t (δ ^ γ))
  convert h2 using 1; ring

private theorem smoothPower_abs_deriv_le {γ δ B t : ℝ} (hγ : 2 < γ) (hδ : 0 < δ)
    (hB : |t| ≤ B) :
    |γ * t * (t ^ 2 + δ ^ 2) ^ (γ / 2 - 1)| ≤ γ * (B ^ 2 + δ ^ 2) ^ ((γ - 1) / 2) := by
  have hsq : t ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < γ),
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  have h1 : |t| ≤ (t ^ 2 + δ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (abs_nonneg t), sq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc γ * |t| * (t ^ 2 + δ ^ 2) ^ (γ / 2 - 1)
      ≤ γ * (t ^ 2 + δ ^ 2) ^ ((1 : ℝ) / 2) * (t ^ 2 + δ ^ 2) ^ (γ / 2 - 1) := by gcongr
    _ = γ * (t ^ 2 + δ ^ 2) ^ ((γ - 1) / 2) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
    _ ≤ γ * (B ^ 2 + δ ^ 2) ^ ((γ - 1) / 2) := by
        have : 0 ≤ (γ - 1) / 2 := by linarith
        gcongr

private theorem saloffCoste_algebra_step {ν C₁ V R I G2 U2 : ℝ}
    (hν : 2 < ν) (hC₁ : 0 < C₁) (hV : 0 < V) (hR : 0 < R) (hI : 0 ≤ I) (hG2 : 0 ≤ G2)
    (hU2 : 0 ≤ U2)
    (hlim : I ^ ((ν - 1) / ν) ≤
      C₁ * V ^ (-(1 / ν)) * (R * (2 * (ν - 1) / (ν - 2)) *
        (I ^ ((1 : ℝ) / 2) * G2 ^ ((1 : ℝ) / 2)) + I ^ ((1 : ℝ) / 2) * U2 ^ ((1 : ℝ) / 2))) :
    I ^ ((ν - 2) / ν) ≤
      2 * (2 * (ν - 1) / (ν - 2)) ^ 2 * C₁ ^ 2 * V ^ (-(2 / ν)) * R ^ 2 *
        (G2 + R ^ (-2 : ℝ) * U2) := by
  have hν_pos : 0 < ν := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  set γ : ℝ := 2 * (ν - 1) / (ν - 2)
  have hγ_gt2 : 2 < γ := by dsimp only [γ]; rw [lt_div_iff₀ hν2_pos]; linarith
  rcases hI.eq_or_lt with rfl | hI_pos
  · rw [Real.zero_rpow (div_pos hν2_pos hν_pos).ne']
    have hVpow : 0 ≤ V ^ (-(2 / ν)) := Real.rpow_nonneg hV.le _
    have hR2 : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg hR.le _
    positivity
  · have hI12_pos : 0 < I ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hI_pos _
    have hcomb : I ^ ((ν - 1) / ν) ≤
        (C₁ * V ^ (-(1 / ν)) * (R * γ * G2 ^ ((1 : ℝ) / 2) + U2 ^ ((1 : ℝ) / 2))) *
          I ^ ((1 : ℝ) / 2) := hlim.trans_eq (by ring)
    have hdiv : I ^ ((ν - 2) / (2 * ν)) ≤
        C₁ * V ^ (-(1 / ν)) * (R * γ * G2 ^ ((1 : ℝ) / 2) + U2 ^ ((1 : ℝ) / 2)) := by
      have hexp : I ^ ((ν - 2) / (2 * ν)) * I ^ ((1 : ℝ) / 2) = I ^ ((ν - 1) / ν) := by
        rw [← Real.rpow_add hI_pos]; congr 1; field_simp; ring
      exact le_of_mul_le_mul_right (hexp.symm ▸ hcomb) hI12_pos
    have hlhs_sq : (I ^ ((ν - 2) / (2 * ν))) ^ 2 = I ^ ((ν - 2) / ν) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hI_pos.le]; congr 1; push_cast; field_simp
    have hV_sq : (V ^ (-(1 / ν))) ^ 2 = V ^ (-(2 / ν)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hV.le]; congr 1; push_cast; ring
    have hG2_sq : (G2 ^ ((1 : ℝ) / 2)) ^ 2 = G2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hG2]; norm_num
    have hU2_sq : (U2 ^ ((1 : ℝ) / 2)) ^ 2 = U2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hU2]; norm_num
    have hR_inv : R ^ 2 * R ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]; norm_num
    have hsum_sq : (R * γ * G2 ^ ((1 : ℝ) / 2) + U2 ^ ((1 : ℝ) / 2)) ^ 2 ≤
        2 * γ ^ 2 * R ^ 2 * (G2 + R ^ (-2 : ℝ) * U2) := by
      have h1 : (R * γ * G2 ^ ((1 : ℝ) / 2) + U2 ^ ((1 : ℝ) / 2)) ^ 2 ≤
          2 * (R ^ 2 * γ ^ 2 * G2 + U2) := by
        have h2 : (R * γ * G2 ^ ((1 : ℝ) / 2)) ^ 2 = R ^ 2 * γ ^ 2 * G2 := by
          rw [mul_pow, mul_pow, hG2_sq]
        nlinarith [sq_nonneg (R * γ * G2 ^ ((1 : ℝ) / 2) - U2 ^ ((1 : ℝ) / 2)), h2, hU2_sq]
      have hγ_ge1 : (1 : ℝ) ≤ γ ^ 2 := by nlinarith
      calc (R * γ * G2 ^ ((1 : ℝ) / 2) + U2 ^ ((1 : ℝ) / 2)) ^ 2
          ≤ 2 * (R ^ 2 * γ ^ 2 * G2 + γ ^ 2 * U2) := by nlinarith
        _ = 2 * γ ^ 2 * R ^ 2 * (G2 + R ^ (-2 : ℝ) * U2) := by
            have h3 : 2 * γ ^ 2 * R ^ 2 * (G2 + R ^ (-2 : ℝ) * U2) =
                2 * (R ^ 2 * γ ^ 2 * G2 + γ ^ 2 * (R ^ 2 * R ^ (-2 : ℝ)) * U2) := by ring
            rw [h3, hR_inv, mul_one]
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hI_pos.le _) hdiv 2
    calc I ^ ((ν - 2) / ν) = (I ^ ((ν - 2) / (2 * ν))) ^ 2 := hlhs_sq.symm
      _ ≤ (C₁ * V ^ (-(1 / ν)) * (R * γ * G2 ^ ((1 : ℝ) / 2) + U2 ^ ((1 : ℝ) / 2))) ^ 2 := hsq
      _ = C₁ ^ 2 * V ^ (-(2 / ν)) * (R * γ * G2 ^ ((1 : ℝ) / 2) + U2 ^ ((1 : ℝ) / 2)) ^ 2 := by
          rw [mul_pow, mul_pow, hV_sq]
      _ ≤ C₁ ^ 2 * V ^ (-(2 / ν)) * (2 * γ ^ 2 * R ^ 2 * (G2 + R ^ (-2 : ℝ) * U2)) :=
          mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = 2 * γ ^ 2 * C₁ ^ 2 * V ^ (-(2 / ν)) * R ^ 2 * (G2 + R ^ (-2 : ℝ) * U2) := by ring

/-- **Abstract `L²` Saloff-Coste local Sobolev inequality** on a metric measure ball `B(o, R)`
satisfying local volume doubling (`C_D`), relative volume lower decay of dimension `ν > 2`
(`C_rel`), and local `(1, 1)`-Poincaré (`C_P`) closed under `C¹` compositions `φ ∘ u` (`φ 0 = 0`):
for bounded continuous `u` and nonnegative `g ∈ L²(B(o, R))` vanishing outside `B(o, R)`,
`(∫_{B(o, R)} |u|^(2ν/(ν - 2)))^((ν - 2)/ν) ≤
  saloffCosteConst ν C_D C_rel C_P * V^(-(2/ν)) * R^2 *
    (∫_{B(o, R)} g^2 + R^(-2) * ∫_{B(o, R)} u^2)`. -/
theorem saloffCoste_sobolev_abstract [SecondCountableTopology X]
    {μ : Measure X} {o : X} {R ν C_D C_rel C_P : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCrel : 0 < C_rel) (hCP : 0 < C_P)
    (hV_pos : 0 < μ (Metric.ball o R)) (hV_lt : μ (Metric.ball o R) < ⊤)
    (hball_fin : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ 2 * R →
      0 < μ (Metric.ball y r) ∧ μ (Metric.ball y r) < ⊤)
    (hdoub : ∀ y ∈ Metric.ball o (2 * R), ∀ r > 0, r ≤ R →
      μ (Metric.ball y (2 * r)) ≤ ENNReal.ofReal C_D * μ (Metric.ball y r))
    (hrel : ∀ x ∈ Metric.ball o R, ∀ r > 0, r ≤ R →
      μ (Metric.ball o R) ≤ ENNReal.ofReal (C_rel * (R / r) ^ ν) * μ (Metric.ball x r))
    {u g : X → ℝ} (hu_cont : Continuous u) (hu_supp : ∀ x, x ∉ Metric.ball o R → u x = 0)
    (hu_bdd : ∃ M : ℝ, ∀ x ∈ Metric.ball o R, |u x| ≤ M)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_supp : ∀ x, x ∉ Metric.ball o R → g x = 0)
    (hg_meas : AEStronglyMeasurable g (μ.restrict (Metric.ball o R)))
    (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) (Metric.ball o R) μ)
    (hpoinc_comp : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 →
      ∀ y ∈ Metric.ball o R, ∀ r > 0, r ≤ R / 2 →
        ∫⁻ z in Metric.ball y r,
          ENNReal.ofReal |φ (u z) -
            (μ.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, φ (u w) ∂μ| ∂μ ≤
          ENNReal.ofReal (C_P * r) *
            ∫⁻ z in Metric.ball y (2 * r), ENNReal.ofReal (|deriv φ (u z)| * g z) ∂μ) :
    let V := μ.real (Metric.ball o R)
    (∫ x in Metric.ball o R, |u x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      saloffCosteConst ν C_D C_rel C_P * V ^ (-(2 / ν)) * R ^ 2 *
        (∫ x in Metric.ball o R, g x ^ 2 ∂μ +
          R ^ (-2 : ℝ) * ∫ x in Metric.ball o R, u x ^ 2 ∂μ) := by
  intro V
  have hν_pos : 0 < ν := by linarith
  have hν1_pos : 0 < ν - 1 := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  have hV_real_pos : 0 < V := ENNReal.toReal_pos hV_pos.ne' hV_lt.ne
  set γ : ℝ := 2 * (ν - 1) / (ν - 2)
  set q : ℝ := 2 * ν / (ν - 2)
  set C₁ : ℝ := strongSobolevOneConst ν C_D C_rel C_P
  have hC₁_pos : 0 < C₁ := strongSobolevOneConst_pos hCD hCrel hCP
  have hγ_gt2 : 2 < γ := by dsimp only [γ]; rw [lt_div_iff₀ hν2_pos]; linarith
  have hγ_pos : 0 < γ := by linarith
  have hγ1_pos : 0 < γ - 1 := by linarith
  have hγ_prod : γ * (ν / (ν - 1)) = q := by dsimp only [γ, q]; field_simp
  have h2γ1 : (γ - 1) * 2 = q := by dsimp only [γ, q]; field_simp; ring
  obtain ⟨M₀, hM₀⟩ := hu_bdd
  set B : ℝ := max M₀ 1
  have hu_le_B : ∀ x ∈ Metric.ball o R, |u x| ≤ B := fun x hx ↦ (hM₀ x hx).trans (le_max_left _ _)
  have hg_int : IntegrableOn g (Metric.ball o R) μ := by
    refine (hg_sq.add (integrableOn_const (C := (1 : ℝ)) hV_lt.ne)).mono' hg_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (g x - 1)]
  have hψ_nn_gen : ∀ δ > 0, ∀ t : ℝ, 0 ≤ (t ^ 2 + δ ^ 2) ^ (γ / 2) - δ ^ γ := fun δ hδ t ↦
    sub_nonneg.mpr <| by
      calc δ ^ γ = (δ ^ 2) ^ (γ / 2) := by
            rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]; congr 1; push_cast; ring
        _ ≤ (t ^ 2 + δ ^ 2) ^ (γ / 2) :=
            Real.rpow_le_rpow (sq_nonneg δ) (by nlinarith) (by positivity)
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      let ψ : ℝ → ℝ := fun t ↦ (t ^ 2 + δ ^ 2) ^ (γ / 2) - δ ^ γ
      (∫ x in Metric.ball o R, (ψ (u x)) ^ (ν / (ν - 1)) ∂μ) ^ ((ν - 1) / ν) ≤
        C₁ * V ^ (-(1 / ν)) * (R * ∫ x in Metric.ball o R, |deriv ψ (u x)| * g x ∂μ +
          ∫ x in Metric.ball o R, |ψ (u x)| ∂μ) := by
    intro δ hδ ψ
    have hψ_zero : ψ 0 = 0 := by
      dsimp only [ψ]; rw [zero_pow two_ne_zero, zero_add, ← Real.rpow_natCast δ 2,
        ← Real.rpow_mul hδ.le, show ((2 : ℕ) : ℝ) * (γ / 2) = γ by push_cast; ring, sub_self]
    have hψ_cd : ContDiff ℝ 1 ψ :=
      (((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne (fun t ↦ by positivity)).sub
        contDiff_const
    have hψ_bdd : ∃ M : ℝ, ∀ x ∈ Metric.ball o R, |ψ (u x)| ≤ M :=
      ⟨(B ^ 2 + δ ^ 2) ^ (γ / 2), fun x hx ↦ by
        rw [abs_of_nonneg (hψ_nn_gen δ hδ _)]
        have hsq : u x ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs (u x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_le_B x hx) 2
        exact (sub_le_self _ (Real.rpow_nonneg hδ.le _)).trans
          (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))⟩
    have hdg_int : IntegrableOn (fun x ↦ |deriv ψ (u x)| * g x) (Metric.ball o R) μ := by
      refine (hg_int.const_mul (γ * (B ^ 2 + δ ^ 2) ^ ((γ - 1) / 2))).mono'
        (((hψ_cd.continuous_deriv le_rfl).comp hu_cont).abs.aestronglyMeasurable.mul hg_meas) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg_nn x)),
        (smoothPower_deriv hδ (u x)).deriv]
      exact mul_le_mul_of_nonneg_right
        (smoothPower_abs_deriv_le hγ_gt2 hδ (hu_le_B x hx)) (hg_nn x)
    have hcomp_poinc : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 →
        ∀ y ∈ Metric.ball o R, ∀ r > 0, r ≤ R / 2 →
          ∫⁻ z in Metric.ball y r,
            ENNReal.ofReal |φ (ψ (u z)) -
              (μ.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, φ (ψ (u w)) ∂μ| ∂μ ≤
            ENNReal.ofReal (C_P * r) *
              ∫⁻ z in Metric.ball y (2 * r),
                ENNReal.ofReal (|deriv φ (ψ (u z))| * (|deriv ψ (u z)| * g z)) ∂μ := by
      intro φ hφ_cd hφ_zero y hy r hr hr2
      have hpo := hpoinc_comp (φ ∘ ψ) (hφ_cd.comp hψ_cd)
        (by simp only [Function.comp_apply, hψ_zero, hφ_zero]) y hy r hr hr2
      refine hpo.trans_eq ?_; congr 1
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
      have hd : deriv (φ ∘ ψ) (u z) = deriv φ (ψ (u z)) * deriv ψ (u z) :=
        ((hφ_cd.differentiable one_ne_zero _).hasDerivAt.comp (u z)
          (hψ_cd.differentiable one_ne_zero _).hasDerivAt).deriv
      rw [hd, abs_mul, mul_assoc]
    have hst := strong_sobolev_one_of_poincare hR hν hCD hCrel hCP hV_pos hV_lt hball_fin hdoub
      hrel (hψ_cd.continuous.comp hu_cont)
      (fun x hx ↦ by change ψ (u x) = 0; rw [hu_supp x hx, hψ_zero])
      hψ_bdd (fun x ↦ mul_nonneg (abs_nonneg _) (hg_nn x))
      (fun x hx ↦ by rw [hg_supp x hx, mul_zero]) hdg_int hcomp_poinc
    dsimp only [Function.comp_apply] at hst
    have habs_eq : (fun x ↦ |ψ (u x)| ^ (ν / (ν - 1))) = fun x ↦ (ψ (u x)) ^ (ν / (ν - 1)) := by
      ext x; rw [abs_of_nonneg (hψ_nn_gen δ hδ _)]
    rwa [habs_eq] at hst
  let δs : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδs_pos : ∀ n : ℕ, 0 < δs n := fun n ↦ by dsimp only [δs]; positivity
  have hδs_le1 : ∀ n : ℕ, δs n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by linarith)
  have hδs_tendsto : Tendsto δs atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let ψs : ℕ → ℝ → ℝ := fun n t ↦ (t ^ 2 + (δs n) ^ 2) ^ (γ / 2) - (δs n) ^ γ
  have hψs_le : ∀ n, ∀ x ∈ Metric.ball o R, ψs n (u x) ≤ (B ^ 2 + 1) ^ (γ / 2) := fun n x hx ↦ by
    have hsq : u x ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (u x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_le_B x hx) 2
    have hδ2 : (δs n) ^ 2 ≤ 1 := by nlinarith [hδs_pos n, hδs_le1 n]
    exact (sub_le_self _ (Real.rpow_nonneg (hδs_pos n).le _)).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have hψs_tendsto : ∀ t : ℝ, Tendsto (fun n ↦ ψs n t) atTop (𝓝 (|t| ^ γ)) := fun t ↦ by
    have hadd : Tendsto (fun n ↦ t ^ 2 + (δs n) ^ 2) atTop (𝓝 (t ^ 2)) := by
      simpa using (tendsto_const_nhds (x := t ^ 2)).add (hδs_tendsto.pow 2)
    have h1 := hadd.rpow_const (p := γ / 2) (Or.inr (by positivity))
    have h2 : Tendsto (fun n ↦ (δs n) ^ γ) atTop (𝓝 (0 : ℝ)) := by
      simpa [Real.zero_rpow hγ_pos.ne'] using hδs_tendsto.rpow_const (Or.inr hγ_pos.le)
    have hsq_eq : (t ^ 2) ^ (γ / 2) = |t| ^ γ := by
      rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
      congr 1; push_cast; ring
    simpa [ψs, hsq_eq] using h1.sub h2
  have hlim_lhs : Tendsto (fun n ↦ ∫ x in Metric.ball o R, (ψs n (u x)) ^ (ν / (ν - 1)) ∂μ)
      atTop (𝓝 (∫ x in Metric.ball o R, |u x| ^ q ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ ((B ^ 2 + 1) ^ (γ / 2)) ^ (ν / (ν - 1))) ?_ (integrableOn_const hV_lt.ne) ?_ ?_
    · intro n
      have hc : Continuous (fun x ↦ (ψs n (u x)) ^ (ν / (ν - 1))) :=
        ((((hu_cont.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)).sub
          continuous_const).rpow_const fun _ ↦ Or.inr (div_pos hν_pos hν1_pos).le
      exact hc.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hψ_nn_gen _ (hδs_pos n) _) _)]
      exact Real.rpow_le_rpow (hψ_nn_gen _ (hδs_pos n) _) (hψs_le n x hx)
        (div_pos hν_pos hν1_pos).le
    · refine ae_of_all _ fun x ↦ ?_
      have := (hψs_tendsto (u x)).rpow_const (p := ν / (ν - 1)) (Or.inr (div_pos hν_pos hν1_pos).le)
      rwa [← Real.rpow_mul (abs_nonneg _), hγ_prod] at this
  have hlim_U : Tendsto (fun n ↦ ∫ x in Metric.ball o R, |ψs n (u x)| ∂μ)
      atTop (𝓝 (∫ x in Metric.ball o R, |u x| ^ γ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (B ^ 2 + 1) ^ (γ / 2)) ?_
      (integrableOn_const hV_lt.ne) ?_ ?_
    · intro n
      exact (((((hu_cont.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)).sub
        continuous_const).abs).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (hψ_nn_gen _ (hδs_pos n) _)]
      exact hψs_le n x hx
    · refine ae_of_all _ fun x ↦ ?_
      simpa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) γ)] using (hψs_tendsto (u x)).abs
  have hlim_G : Tendsto (fun n ↦ ∫ x in Metric.ball o R, |deriv (ψs n) (u x)| * g x ∂μ)
      atTop (𝓝 (∫ x in Metric.ball o R, (γ * |u x| ^ (γ - 1)) * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (γ * (B ^ 2 + 1) ^ ((γ - 1) / 2)) * g x) ?_ (hg_int.const_mul _) ?_ ?_
    · intro n
      have hcont : Continuous (fun x ↦ |deriv (ψs n) (u x)|) := by
        have : (fun x ↦ |deriv (ψs n) (u x)|) =
            fun x ↦ |γ * u x * (u x ^ 2 + (δs n) ^ 2) ^ (γ / 2 - 1)| := by
          ext x; rw [(smoothPower_deriv (hδs_pos n) (u x)).deriv]
        rw [this]
        have hpos_n : 0 < (δs n) ^ 2 := pow_pos (hδs_pos n) 2
        exact ((continuous_const.mul hu_cont).mul
          (((hu_cont.pow 2).add continuous_const).rpow_const
            fun x ↦ Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]
                               linarith [sq_nonneg (u x)]))).abs
      exact hcont.aestronglyMeasurable.mul hg_meas
    · intro n
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg_nn x)),
        (smoothPower_deriv (hδs_pos n) (u x)).deriv]
      have hδ2 : (δs n) ^ 2 ≤ 1 := by nlinarith [hδs_pos n, hδs_le1 n]
      have hbase_le : B ^ 2 + (δs n) ^ 2 ≤ B ^ 2 + 1 := by linarith
      have hdt := (smoothPower_abs_deriv_le hγ_gt2 (hδs_pos n) (hu_le_B x hx)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hbase_le (by positivity)) hγ_pos.le)
      exact mul_le_mul_of_nonneg_right hdt (hg_nn x)
    · refine ae_of_all _ fun x ↦ ?_
      have hadd : Tendsto (fun n ↦ u x ^ 2 + (δs n) ^ 2) atTop (𝓝 (u x ^ 2)) := by
        simpa using (tendsto_const_nhds (x := u x ^ 2)).add (hδs_tendsto.pow 2)
      have h1 := hadd.rpow_const (p := γ / 2 - 1) (Or.inr (by linarith))
      have heq_f : (fun n ↦ |deriv (ψs n) (u x)|) =
          fun n ↦ γ * |u x| * (u x ^ 2 + (δs n) ^ 2) ^ (γ / 2 - 1) := by
        ext n; rw [(smoothPower_deriv (hδs_pos n) (u x)).deriv, abs_mul, abs_mul,
          abs_of_pos hγ_pos, abs_of_pos (Real.rpow_pos_of_pos (by have := hδs_pos n; positivity) _)]
      have hlim_eq : γ * |u x| * (u x ^ 2) ^ (γ / 2 - 1) = γ * |u x| ^ (γ - 1) := by
        by_cases hu0 : u x = 0
        · simp [hu0, Real.zero_rpow hγ1_pos.ne']
        · have habs : 0 < |u x| := abs_pos.mpr hu0
          rw [← sq_abs (u x), ← Real.rpow_natCast |u x| 2, ← Real.rpow_mul habs.le,
            mul_assoc, ← Real.rpow_one_add' habs.le (by linarith)]
          congr 2; push_cast; ring
      have hdt : Tendsto (fun n ↦ |deriv (ψs n) (u x)|) atTop (𝓝 (γ * |u x| ^ (γ - 1))) := by
        rw [heq_f, ← hlim_eq]; exact h1.const_mul (γ * |u x|)
      exact hdt.mul_const (g x)
  have hlimit_ineq : (∫ x in Metric.ball o R, |u x| ^ q ∂μ) ^ ((ν - 1) / ν) ≤
      C₁ * V ^ (-(1 / ν)) * (R * (γ * ∫ x in Metric.ball o R, |u x| ^ (γ - 1) * g x ∂μ) +
        ∫ x in Metric.ball o R, |u x| ^ γ ∂μ) := by
    have hrhs := ((hlim_G.const_mul R).add hlim_U).const_mul (C₁ * V ^ (-(1 / ν)))
    have hle := le_of_tendsto_of_tendsto (hlim_lhs.rpow_const (Or.inr (div_pos hν1_pos hν_pos).le))
      hrhs (Eventually.of_forall fun n ↦ hδ_bound (δs n) (hδs_pos n))
    have hpull : ∫ x in Metric.ball o R, (γ * |u x| ^ (γ - 1)) * g x ∂μ =
        γ * ∫ x in Metric.ball o R, |u x| ^ (γ - 1) * g x ∂μ := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rwa [hpull] at hle
  set I : ℝ := ∫ x in Metric.ball o R, |u x| ^ q ∂μ
  set G2 : ℝ := ∫ x in Metric.ball o R, g x ^ 2 ∂μ
  set U2 : ℝ := ∫ x in Metric.ball o R, u x ^ 2 ∂μ
  have hfin_meas : IsFiniteMeasure (μ.restrict (Metric.ball o R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hV_lt⟩
  have hmem_uγ1 : MemLp (fun x ↦ |u x| ^ (γ - 1)) (ENNReal.ofReal 2)
      (μ.restrict (Metric.ball o R)) :=
    memLp_of_bounded (a := 0) (b := B ^ (γ - 1))
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦
        ⟨Real.rpow_nonneg (abs_nonneg _) _, Real.rpow_le_rpow (abs_nonneg _) (hu_le_B x hx)
          hγ1_pos.le⟩)
      (hu_cont.abs.rpow_const fun _ ↦ Or.inr hγ1_pos.le).aestronglyMeasurable _
  have hmem_g : MemLp g (ENNReal.ofReal 2) (μ.restrict (Metric.ball o R)) := by
    rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq hg_meas).mpr hg_sq
  have hmem_u : MemLp (fun x ↦ |u x|) (ENNReal.ofReal 2) (μ.restrict (Metric.ball o R)) :=
    memLp_of_bounded (a := 0) (b := B)
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦
        ⟨abs_nonneg _, hu_le_B x hx⟩) hu_cont.abs.aestronglyMeasurable _
  have hpow2_uγ1 : ∀ x : X, (|u x| ^ (γ - 1)) ^ (2 : ℝ) = |u x| ^ q := fun x ↦ by
    rw [← Real.rpow_mul (abs_nonneg _), h2γ1]
  have hCS_g : ∫ x in Metric.ball o R, |u x| ^ (γ - 1) * g x ∂μ ≤
      I ^ ((1 : ℝ) / 2) * G2 ^ ((1 : ℝ) / 2) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) (ae_of_all _ hg_nn) hmem_uγ1 hmem_g
    simpa only [hpow2_uγ1, Real.rpow_two] using h
  have hCS_u : ∫ x in Metric.ball o R, |u x| ^ γ ∂μ ≤ I ^ ((1 : ℝ) / 2) * U2 ^ ((1 : ℝ) / 2) := by
    have heq : (fun x ↦ |u x| ^ γ) = fun x ↦ |u x| ^ (γ - 1) * |u x| := by
      ext x; by_cases hu0 : u x = 0
      · simp [hu0, Real.zero_rpow hγ_pos.ne']
      · rw [← Real.rpow_add_one (abs_pos.mpr hu0).ne']; congr 1; ring
    rw [heq]
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) (ae_of_all _ fun _ ↦ abs_nonneg _)
      hmem_uγ1 hmem_u
    simpa only [hpow2_uγ1, Real.rpow_two, sq_abs] using h
  have hcomb : I ^ ((ν - 1) / ν) ≤
      C₁ * V ^ (-(1 / ν)) * (R * γ * (I ^ ((1 : ℝ) / 2) * G2 ^ ((1 : ℝ) / 2)) +
        I ^ ((1 : ℝ) / 2) * U2 ^ ((1 : ℝ) / 2)) :=
    hlimit_ineq.trans (mul_le_mul_of_nonneg_left
      (add_le_add (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hCS_g (by positivity))
        hCS_u) (by positivity))
  exact saloffCoste_algebra_step hν hC₁_pos hV_real_pos hR
    (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _)
    (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
    (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _) hcomb

end SaloffCosteL2

/-! ### 3. Concrete `[Nontrivial]` non-vacuity witness on `ℝ` -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness for `saloffCoste_sobolev_abstract` on `ℝ` with
Lebesgue measure, `o = 0`, `R = 1`, `ν = 3`, `C_D = 2`, `C_rel = 2`, `C_P = 2`, and the
nontrivial smooth bump `u x = mazyaRamp (1 - 4 * x ^ 2)` (`u 0 = 1 ≠ 0`). -/
theorem saloffCoste_sobolev_abstract_witness :
    let u : ℝ → ℝ := fun x ↦ mazyaRamp (1 - 4 * x ^ 2)
    let g : ℝ → ℝ := fun x ↦ |deriv u x|
    u 0 = 1 ∧
      (∫ x in Metric.ball (0 : ℝ) 1, |u x| ^ (2 * (3 : ℝ) / (3 - 2)) ∂volume) ^
          ((3 - 2) / (3 : ℝ)) ≤
        saloffCosteConst 3 2 2 2 * (volume.real (Metric.ball (0 : ℝ) 1)) ^ (-(2 / (3 : ℝ))) *
          (1 : ℝ) ^ 2 * (∫ x in Metric.ball (0 : ℝ) 1, g x ^ 2 ∂volume +
            (1 : ℝ) ^ (-2 : ℝ) * ∫ x in Metric.ball (0 : ℝ) 1, u x ^ 2 ∂volume) := by
  intro u g
  refine ⟨by simp [u], ?_⟩
  have hvol : ∀ y : ℝ, ∀ r > 0, volume (Metric.ball y r) = ENNReal.ofReal (2 * r) := fun y r _ ↦ by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
  have hball_fin : ∀ y ∈ Metric.ball (0 : ℝ) (2 * 1), ∀ r > 0, r ≤ 2 * 1 →
      0 < volume (Metric.ball y r) ∧ volume (Metric.ball y r) < ⊤ := fun y _ r hr _ ↦ by
    rw [hvol y r hr]; exact ⟨ENNReal.ofReal_pos.mpr (by linarith), ENNReal.ofReal_lt_top⟩
  have hdoub : ∀ y ∈ Metric.ball (0 : ℝ) (2 * 1), ∀ r > 0, r ≤ 1 →
      volume (Metric.ball y (2 * r)) ≤ ENNReal.ofReal 2 * volume (Metric.ball y r) := by
    intro y _ r hr _
    rw [hvol y (2 * r) (by linarith), hvol y r hr, ← ENNReal.ofReal_mul zero_le_two]
  have hrel : ∀ x ∈ Metric.ball (0 : ℝ) 1, ∀ r > 0, r ≤ 1 →
      volume (Metric.ball (0 : ℝ) 1) ≤
        ENNReal.ofReal (2 * (1 / r) ^ (3 : ℝ)) * volume (Metric.ball x r) := by
    intro x _ r hr hr1
    rw [hvol 0 1 zero_lt_one, hvol x r hr, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr3 : (1 / r) ^ (3 : ℝ) = r⁻¹ ^ 3 := by
      rw [one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hr3]
    have h1 : 1 ≤ r⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hr).mpr hr1)
    have h2 : r⁻¹ ^ 3 * (2 * r) = 2 * r⁻¹ ^ 2 := by field_simp [hr.ne']
    nlinarith
  have hu_cd : ContDiff ℝ 1 u :=
    mazyaRamp_contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  have hu_supp : ∀ x : ℝ, x ∉ Metric.ball (0 : ℝ) 1 → u x = 0 := fun x hx ↦ by
    have h1 : 1 ≤ |x| := by simpa [Real.dist_eq] using hx
    exact mazyaRamp_zero_of_nonpos (by nlinarith [sq_abs x])
  have hg_supp : ∀ x : ℝ, x ∉ Metric.ball (0 : ℝ) 1 → g x = 0 := fun x hx ↦ by
    have h1 : 1 ≤ |x| := by simpa [Real.dist_eq] using hx
    have hlt : 1 - 4 * x ^ 2 < 0 := by nlinarith [sq_abs x]
    have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
      ((isOpen_lt (continuous_const.sub (continuous_const.mul (continuous_pow 2)))
        continuous_const).mem_nhds hlt) fun y hy ↦ mazyaRamp_zero_of_nonpos hy.le
    simp [g, hev.deriv_eq, deriv_const]
  have hpoinc : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 →
      ∀ y ∈ Metric.ball (0 : ℝ) 1, ∀ r > 0, r ≤ 1 / 2 →
        ∫⁻ z in Metric.ball y r, ENNReal.ofReal |φ (u z) -
          (volume.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, φ (u w) ∂volume| ∂volume ≤
          ENNReal.ofReal (2 * r) *
            ∫⁻ z in Metric.ball y (2 * r), ENNReal.ofReal (|deriv φ (u z)| * g z) ∂volume := by
    intro φ hφ_cd _ y _ r hr _
    set f : ℝ → ℝ := φ ∘ u
    have hf_cd : ContDiff ℝ 1 f := hφ_cd.comp hu_cd
    have hf_deriv : ∀ z : ℝ, deriv f z = deriv φ (u z) * deriv u z := fun z ↦
      ((hφ_cd.differentiable one_ne_zero _).hasDerivAt.comp z
        (hu_cd.differentiable one_ne_zero _).hasDerivAt).deriv
    have hfin : volume (Metric.ball y r) < ⊤ := by rw [hvol y r hr]; exact ENNReal.ofReal_lt_top
    have hV_eq : volume.real (Metric.ball y r) = 2 * r := by
      rw [Measure.real, hvol y r hr, ENNReal.toReal_ofReal (by linarith)]
    have hf_int : IntegrableOn f (Metric.ball y r) volume :=
      (hf_cd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall y r)).mono_set
        Metric.ball_subset_closedBall
    have hdf_int : IntegrableOn (fun z ↦ |deriv f z|) (Metric.ball y r) volume :=
      ((hf_cd.continuous_deriv le_rfl).abs.continuousOn.integrableOn_compact
        (isCompact_closedBall y r)).mono_set Metric.ball_subset_closedBall
    set J : ℝ := ∫ t in Metric.ball y r, |deriv f t| ∂volume
    have hdiff_le : ∀ z ∈ Metric.ball y r, ∀ w ∈ Metric.ball y r, |f z - f w| ≤ J := by
      intro z hz w hw
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := w) (b := z)
        (f := f) (f' := deriv f) (fun x _ ↦ (hf_cd.differentiable one_ne_zero x).hasDerivAt)
        ((hf_cd.continuous_deriv le_rfl).intervalIntegrable w z)
      have hsub : uIoc w z ⊆ Metric.ball y r := fun t ht ↦ by
        rw [Real.ball_eq_Ioo] at hz hw ⊢
        rcases le_total w z with hle | hle
        · rw [uIoc_of_le hle] at ht; exact ⟨lt_of_lt_of_le hw.1 ht.1.le, lt_of_le_of_lt ht.2 hz.2⟩
        · rw [uIoc_of_ge hle] at ht; exact ⟨lt_of_lt_of_le hz.1 ht.1.le, lt_of_le_of_lt ht.2 hw.2⟩
      have hint_uIoc : |∫ t in w..z, deriv f t| ≤ ∫ t in uIoc w z, |deriv f t| ∂volume := by
        rcases le_total w z with hle | hle
        · rw [intervalIntegral.integral_of_le hle, uIoc_of_le hle]
          exact abs_integral_le_integral_abs
        · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hle,
            uIoc_of_ge hle]
          exact abs_integral_le_integral_abs
      calc |f z - f w| = |∫ t in w..z, deriv f t| := by rw [hftc]
        _ ≤ ∫ t in uIoc w z, |deriv f t| ∂volume := hint_uIoc
        _ ≤ J := setIntegral_mono_set hdf_int (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Eventually.of_forall hsub)
    have hpt_avg : ∀ z ∈ Metric.ball y r,
        |f z - (volume.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, f w ∂volume| ≤ J := by
      intro z hz
      have hVpos : 0 < volume.real (Metric.ball y r) := by linarith
      have heq : f z - (volume.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, f w ∂volume =
          (volume.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, (f z - f w) ∂volume := by
        rw [integral_sub (integrableOn_const hfin.ne) hf_int, setIntegral_const, smul_eq_mul,
          mul_sub, ← mul_assoc, inv_mul_cancel₀ hVpos.ne', one_mul]
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hVpos)]
      have h1 : |∫ w in Metric.ball y r, (f z - f w) ∂volume| ≤
          volume.real (Metric.ball y r) * J := by
        calc |∫ w in Metric.ball y r, (f z - f w) ∂volume|
            ≤ ∫ w in Metric.ball y r, |f z - f w| ∂volume := abs_integral_le_integral_abs
          _ ≤ ∫ _ in Metric.ball y r, J ∂volume :=
              setIntegral_mono_on ((integrableOn_const hfin.ne).sub hf_int).abs
                (integrableOn_const hfin.ne) Metric.isOpen_ball.measurableSet
                fun w hw ↦ hdiff_le z hz w hw
          _ = volume.real (Metric.ball y r) * J := by rw [setIntegral_const, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hVpos.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hVpos.ne', one_mul])
    have hlhs : ∫⁻ z in Metric.ball y r, ENNReal.ofReal |f z -
        (volume.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, f w ∂volume| ∂volume ≤
        ENNReal.ofReal (2 * r) * ENNReal.ofReal J := by
      calc ∫⁻ z in Metric.ball y r, ENNReal.ofReal |f z -
            (volume.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, f w ∂volume| ∂volume
          ≤ ∫⁻ _ in Metric.ball y r, ENNReal.ofReal J ∂volume :=
            setLIntegral_mono' Metric.isOpen_ball.measurableSet
              fun z hz ↦ ENNReal.ofReal_le_ofReal (hpt_avg z hz)
        _ = ENNReal.ofReal J * volume (Metric.ball y r) := setLIntegral_const _ _
        _ = ENNReal.ofReal (2 * r) * ENNReal.ofReal J := by rw [hvol y r hr, mul_comm]
    have hJ_eq : ENNReal.ofReal J =
        ∫⁻ z in Metric.ball y r, ENNReal.ofReal (|deriv φ (u z)| * g z) ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hdf_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
      rw [hf_deriv z, abs_mul]
    exact hlhs.trans (mul_le_mul_of_nonneg_left
      (hJ_eq ▸ lintegral_mono_set (Metric.ball_subset_ball (by linarith))) bot_le)
  exact saloffCoste_sobolev_abstract (X := ℝ) (μ := volume) (o := 0) (R := 1) (ν := 3)
    (C_D := 2) (C_rel := 2) (C_P := 2) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hvol 0 1 zero_lt_one]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    (by rw [hvol 0 1 zero_lt_one]; exact ENNReal.ofReal_lt_top) hball_fin hdoub hrel
    hu_cd.continuous hu_supp
    ⟨1, fun x _ ↦ by rw [abs_of_nonneg (mazyaRamp_nonneg _)]; exact mazyaRamp_le_one _⟩
    (fun _ ↦ abs_nonneg _) hg_supp (hu_cd.continuous_deriv le_rfl).abs.aestronglyMeasurable
    (((hu_cd.continuous_deriv le_rfl).abs.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℝ) 1) |>.mono_set Metric.ball_subset_closedBall)
    hpoinc

end Witness

end TauCeti.Manifold
