module

public import PaperLib.Analysis.ODE.Floquet
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sharp 1D Nagy–Talenti Sobolev Constants and Inequalities

This module develops the sharp one-dimensional Sobolev embedding theory of Nagy and Talenti on
compact intervals of length at most `2π`, together with the `L^k(0, 2π)` damped Torres stability
sets and continuous positive periodic envelopes:

1. **Nagy–Talenti 1D Sobolev constants and damped Torres sets**: we define the conjugate Sobolev
   exponent `ODE.torresConjugateExp`, the sharp constant `ODE.torresSobolevConst`, the damped
   threshold `ODE.dampedTorresBound`, positive-measure nonnegativity `ODE.IsPosPeriodicAE`, and
   membership `ODE.MemDampedTorresSet`, together with the continuous positive `2π`-periodic
   envelope lemma `ODE.exists_continuous_periodic_gt_memDampedTorresSet`.
2. **Nagy's sharp 1D Sobolev inequalities**: on `[a, b]` with `a < b` and `b - a ≤ 2π` for `C¹`
   functions vanishing at both endpoints, we establish the pointwise `L^∞` bounds
   `ODE.sq_le_pi_div_two_mul_integral_derivWithin_sq` and
   `ODE.mul_sq_le_integral_derivWithin_sq_add_sq` together with the sharp finite-exponent `L^r`
   inequality `ODE.torresSobolevConst_mul_rpow_integral_le` (`1 ≤ r < ∞`) and its `r = 2`
   Wirtinger specialization `ODE.quarter_mul_integral_sq_le_integral_derivWithin_sq`.

## Main declarations

* `ODE.torresConjugateExp`, `ODE.torresSobolevConst`, `ODE.dampedTorresBound`,
  `ODE.IsPosPeriodicAE`, `ODE.MemDampedTorresSet`,
  `ODE.exists_continuous_periodic_gt_memDampedTorresSet`.
* `ODE.sq_le_pi_div_two_mul_integral_derivWithin_sq`,
  `ODE.mul_sq_le_integral_derivWithin_sq_add_sq`,
  `ODE.torresSobolevConst_mul_rpow_integral_le`,
  `ODE.quarter_mul_integral_sq_le_integral_derivWithin_sq`.

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Topology ContDiff

namespace ODE

/-! ### 1. Nagy–Talenti 1D Sobolev Constant and Damped Torres Set -/

section TorresDefs

/-- Conjugate Sobolev exponent `2k / (k - 1)` associated with a potential integrability exponent
`k : ℝ≥0∞`, mapping `k ≤ 1` to `⊤`, `k = ⊤` to `2`, and `1 < k < ⊤` to
`ENNReal.ofReal (2 * k.toReal / (k.toReal - 1))`. -/
noncomputable def torresConjugateExp (k : ℝ≥0∞) : ℝ≥0∞ :=
  if k ≤ 1 then ⊤ else if k = ⊤ then 2 else ENNReal.ofReal (2 * k.toReal / (k.toReal - 1))

/-- Unfolded conditional formula for `ODE.torresConjugateExp`. -/
theorem torresConjugateExp_def (k : ℝ≥0∞) :
    torresConjugateExp k =
      if k ≤ 1 then ⊤ else if k = ⊤ then 2 else ENNReal.ofReal (2 * k.toReal / (k.toReal - 1)) :=
  rfl

@[simp, grind =]
theorem torresConjugateExp_one : torresConjugateExp 1 = ⊤ := by
  simp [torresConjugateExp_def]

@[simp, grind =]
theorem torresConjugateExp_top : torresConjugateExp ⊤ = 2 := by
  simp [torresConjugateExp_def]

/-- For `1 < k` and `k ≠ ⊤`, `ODE.torresConjugateExp k` evaluates to
`ENNReal.ofReal (2 * k.toReal / (k.toReal - 1))`. -/
theorem torresConjugateExp_of_one_lt_ne_top {k : ℝ≥0∞} (hk1 : 1 < k) (hktop : k ≠ ⊤) :
    torresConjugateExp k = ENNReal.ofReal (2 * k.toReal / (k.toReal - 1)) := by
  rw [torresConjugateExp_def, ite_eq_right (fun h ↦ (not_le.2 hk1 h).elim),
    ite_eq_right (fun h ↦ (hktop h).elim)]

/-- Every value of `ODE.torresConjugateExp` is at least `2`. -/
theorem two_le_torresConjugateExp (k : ℝ≥0∞) : 2 ≤ torresConjugateExp k := by
  rw [torresConjugateExp_def]
  split_ifs with h1 htop
  · exact le_top
  · exact le_rfl
  · have hk1 : 1 < k := not_le.1 h1
    have hk_real : 1 < k.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hk1
    have hsub : 0 < k.toReal - 1 := sub_pos.2 hk_real
    have hgt : 2 ≤ 2 * k.toReal / (k.toReal - 1) := by
      rw [le_div_iff₀ hsub]
      linarith
    exact ENNReal.ofReal_ofNat 2 ▸ ENNReal.ofReal_le_ofReal hgt

/-- Every value of `ODE.torresConjugateExp` is at least `1`. -/
theorem one_le_torresConjugateExp (k : ℝ≥0∞) : 1 ≤ torresConjugateExp k :=
  (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (two_le_torresConjugateExp k)

/-- Sharp 1D Nagy–Talenti Sobolev constant `K(q)` on intervals of length at most `2π`: equals
`2 / π` at `q = ⊤`, `0` when `q.toReal < 1`, and the explicit Euler Gamma quotient for finite
`1 ≤ q < ⊤`. -/
noncomputable def torresSobolevConst (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then 2 / Real.pi else
    let r := q.toReal
    if r < 1 then 0 else
      (1 / (Real.pi * r * (2 * Real.pi) ^ (2 / r))) *
        (2 / (2 + r)) ^ (1 - 2 / r) *
        (Real.Gamma (1 / r) * Real.Gamma (1 / 2) / Real.Gamma (1 / 2 + 1 / r)) ^ 2

/-- Unfolded conditional formula for `ODE.torresSobolevConst`. -/
theorem torresSobolevConst_def (q : ℝ≥0∞) :
    torresSobolevConst q =
      if q = ⊤ then 2 / Real.pi else
        let r := q.toReal
        if r < 1 then 0 else
          (1 / (Real.pi * r * (2 * Real.pi) ^ (2 / r))) *
            (2 / (2 + r)) ^ (1 - 2 / r) *
            (Real.Gamma (1 / r) * Real.Gamma (1 / 2) / Real.Gamma (1 / 2 + 1 / r)) ^ 2 :=
  rfl

@[simp, grind =]
theorem torresSobolevConst_top : torresSobolevConst ⊤ = 2 / Real.pi := by
  simp [torresSobolevConst_def]

@[simp, grind =]
theorem torresSobolevConst_two : torresSobolevConst 2 = 1 / 4 := by
  have h2_ne : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [torresSobolevConst_def, ite_eq_right (fun h ↦ (h2_ne h).elim)]
  simp only [ENNReal.toReal_ofNat]
  rw [ite_eq_right (by norm_num : ((2 : ℝ) < 1) → _),
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, sub_self, Real.rpow_zero, mul_one,
    show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one, Real.Gamma_one_half_eq,
    Real.mul_self_sqrt Real.pi_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Evaluation of `ODE.torresSobolevConst` on a finite exponent `ENNReal.ofReal r` with `1 ≤ r`. -/
theorem torresSobolevConst_ofReal {r : ℝ} (hr : 1 ≤ r) :
    torresSobolevConst (ENNReal.ofReal r) =
      (1 / (Real.pi * r * (2 * Real.pi) ^ (2 / r))) *
        (2 / (2 + r)) ^ (1 - 2 / r) *
        (Real.Gamma (1 / r) * Real.Gamma (1 / 2) / Real.Gamma (1 / 2 + 1 / r)) ^ 2 := by
  rw [torresSobolevConst_def, ite_eq_right (fun h ↦ (ENNReal.ofReal_ne_top h).elim),
    ENNReal.toReal_ofReal (zero_le_one.trans hr),
    ite_eq_right (fun h ↦ (not_lt.2 hr h).elim)]

/-- Strict positivity of `ODE.torresSobolevConst q` for all `1 ≤ q`. -/
theorem torresSobolevConst_pos {q : ℝ≥0∞} (hq : 1 ≤ q) : 0 < torresSobolevConst q := by
  rw [torresSobolevConst_def]
  split_ifs with htop
  · positivity
  · have h1 : (1 : ℝ) ≤ q.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono htop hq
    dsimp only
    rw [ite_eq_right (fun h : q.toReal < 1 ↦ (not_lt.2 h1 h).elim)]
    have hr_pos : 0 < q.toReal := zero_lt_one.trans_le h1
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1' : 0 < 1 / (Real.pi * q.toReal * (2 * Real.pi) ^ (2 / q.toReal)) :=
      div_pos one_pos (mul_pos (mul_pos Real.pi_pos hr_pos) (Real.rpow_pos_of_pos hpi _))
    have h2' : 0 < (2 / (2 + q.toReal)) ^ (1 - 2 / q.toReal) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hg1 : 0 < Real.Gamma (1 / q.toReal) := Real.Gamma_pos_of_pos (by positivity)
    have hg2 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hg3 : 0 < Real.Gamma (1 / 2 + 1 / q.toReal) := Real.Gamma_pos_of_pos (by positivity)
    have h3' : 0 < (Real.Gamma (1 / q.toReal) * Real.Gamma (1 / 2) /
        Real.Gamma (1 / 2 + 1 / q.toReal)) ^ 2 :=
      sq_pos_of_pos (div_pos (mul_pos hg1 hg2) hg3)
    exact mul_pos (mul_pos h1' h2') h3'

/-- Nonnegativity of `ODE.torresSobolevConst q` for all `q : ℝ≥0∞`. -/
theorem torresSobolevConst_nonneg (q : ℝ≥0∞) : 0 ≤ torresSobolevConst q := by
  by_cases hq : 1 ≤ q
  · exact (torresSobolevConst_pos hq).le
  · have hlt : q.toReal < 1 := by
      have hq' : q < 1 := not_le.1 hq
      have hne : q ≠ ⊤ := (hq'.trans_le le_top).ne
      simpa using (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).2 hq'
    have hne : q ≠ ⊤ := fun h ↦ by simp [h] at hq
    rw [torresSobolevConst_def, ite_eq_right (fun h ↦ (hne h).elim)]
    dsimp only
    rw [ite_eq_left hlt]

/-- Damped Torres `L^k(0, 2π)` threshold: equals `(1 + c ^ 2) / 4` at `k = ⊤`, `max (2 / π) c` for
`k ≤ 1`, and `torresSobolevConst (torresConjugateExp k)` for `1 < k < ⊤`. -/
noncomputable def dampedTorresBound (k : ℝ≥0∞) (c : ℝ) : ℝ :=
  if k = ⊤ then (1 + c ^ 2) / 4
  else if k ≤ 1 then max (2 / Real.pi) c
  else torresSobolevConst (torresConjugateExp k)

/-- Unfolded conditional formula for `ODE.dampedTorresBound`. -/
theorem dampedTorresBound_def (k : ℝ≥0∞) (c : ℝ) :
    dampedTorresBound k c =
      if k = ⊤ then (1 + c ^ 2) / 4
      else if k ≤ 1 then max (2 / Real.pi) c
      else torresSobolevConst (torresConjugateExp k) :=
  rfl

@[simp, grind =]
theorem dampedTorresBound_top (c : ℝ) : dampedTorresBound ⊤ c = (1 + c ^ 2) / 4 := by
  simp [dampedTorresBound_def]

@[simp, grind =]
theorem dampedTorresBound_one (c : ℝ) : dampedTorresBound 1 c = max (2 / Real.pi) c := by
  simp [dampedTorresBound_def]

/-- Strict positivity of `ODE.dampedTorresBound k c` for all `k : ℝ≥0∞` and `c : ℝ`. -/
theorem dampedTorresBound_pos (k : ℝ≥0∞) (c : ℝ) : 0 < dampedTorresBound k c := by
  rw [dampedTorresBound_def]
  split_ifs with htop hle
  · positivity
  · exact lt_of_lt_of_le (by positivity : 0 < 2 / Real.pi) (le_max_left _ _)
  · exact torresSobolevConst_pos (one_le_torresConjugateExp k)

/-- Almost-everywhere nonnegativity on `(0, T)` together with strict positivity on a subset of
positive Lebesgue measure inside `(0, T)` (`f ≻ 0` on `(0, T)`). -/
def IsPosPeriodicAE (T : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ᵐ t ∂Measure.restrict volume (Ioo 0 T), 0 ≤ f t) ∧
    0 < volume (Ioo 0 T ∩ {t | 0 < f t})

/-- Unfolded conjunction for `ODE.IsPosPeriodicAE`. -/
theorem isPosPeriodicAE_def (T : ℝ) (f : ℝ → ℝ) :
    IsPosPeriodicAE T f =
      ((∀ᵐ t ∂Measure.restrict volume (Ioo 0 T), 0 ≤ f t) ∧
        0 < volume (Ioo 0 T ∩ {t | 0 < f t})) :=
  rfl

@[simp, grind =]
theorem isPosPeriodicAE_iff {T : ℝ} {f : ℝ → ℝ} :
    IsPosPeriodicAE T f ↔
      (∀ᵐ t ∂Measure.restrict volume (Ioo 0 T), 0 ≤ f t) ∧
        0 < volume (Ioo 0 T ∩ {t | 0 < f t}) :=
  Iff.rfl

/-- Every function strictly positive on `(0, T)` with `0 < T` satisfies `ODE.IsPosPeriodicAE T`. -/
theorem IsPosPeriodicAE.of_pos_on_Ioo {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo 0 T, 0 < f t) : IsPosPeriodicAE T f := by
  refine ⟨(ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ (hf t ht).le), ?_⟩
  have heq : Ioo 0 T ∩ {t | 0 < f t} = Ioo 0 T := inter_eq_left.2 hf
  rw [heq, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hT)

/-- Any function satisfying `ODE.IsPosPeriodicAE T` is strictly positive at some point of
`Ioo 0 T`. -/
theorem IsPosPeriodicAE.exists_mem_Ioo_pos {T : ℝ} {f : ℝ → ℝ} (hf : IsPosPeriodicAE T f) :
    ∃ t ∈ Ioo 0 T, 0 < f t := by
  have hne : (Ioo 0 T ∩ {t | 0 < f t}).Nonempty :=
    nonempty_of_measure_ne_zero hf.2.ne'
  rcases hne with ⟨t, ht1, ht2⟩
  exact ⟨t, ht1, ht2⟩

/-- Membership in the damped Torres `L^k(0, 2π)` stability set `Ω_{k, c}`: `1 ≤ k`, `f ≻ 0` on
`(0, 2π)`, `f ∈ L^k(0, 2π)`, and `‖f‖_{L^k(0, 2π)} < dampedTorresBound k c`. -/
def MemDampedTorresSet (k : ℝ≥0∞) (c : ℝ) (f : ℝ → ℝ) : Prop :=
  1 ≤ k ∧ IsPosPeriodicAE (2 * Real.pi) f ∧
    MemLp f k (Measure.restrict volume (Ioo 0 (2 * Real.pi))) ∧
    (eLpNorm f k (Measure.restrict volume (Ioo 0 (2 * Real.pi)))).toReal < dampedTorresBound k c

/-- Unfolded conjunction for `ODE.MemDampedTorresSet`. -/
theorem memDampedTorresSet_def (k : ℝ≥0∞) (c : ℝ) (f : ℝ → ℝ) :
    MemDampedTorresSet k c f =
      (1 ≤ k ∧ IsPosPeriodicAE (2 * Real.pi) f ∧
        MemLp f k (Measure.restrict volume (Ioo 0 (2 * Real.pi))) ∧
        (eLpNorm f k (Measure.restrict volume (Ioo 0 (2 * Real.pi)))).toReal <
          dampedTorresBound k c) :=
  rfl

@[simp, grind =]
theorem memDampedTorresSet_iff {k : ℝ≥0∞} {c : ℝ} {f : ℝ → ℝ} :
    MemDampedTorresSet k c f ↔
      1 ≤ k ∧ IsPosPeriodicAE (2 * Real.pi) f ∧
        MemLp f k (Measure.restrict volume (Ioo 0 (2 * Real.pi))) ∧
        (eLpNorm f k (Measure.restrict volume (Ioo 0 (2 * Real.pi)))).toReal <
          dampedTorresBound k c :=
  Iff.rfl

/-- **Continuous positive `2π`-periodic envelope lemma.** If `f` belongs to
`ODE.MemDampedTorresSet k c f` and `b : ℝ → ℝ` is continuous and `2π`-periodic with `b ≤ f`
almost everywhere on `(0, 2π)`, then there exists a continuous `2π`-periodic function `m : ℝ → ℝ`
such that `0 < m t` and `b t < m t` for all `t : ℝ`, and `m` also belongs to
`ODE.MemDampedTorresSet k c m`. -/
theorem exists_continuous_periodic_gt_memDampedTorresSet {k : ℝ≥0∞} {c : ℝ} {f b : ℝ → ℝ}
    (hf : MemDampedTorresSet k c f) (hb_cont : Continuous b)
    (hb_per : Function.Periodic b (2 * Real.pi))
    (hbf : ∀ᵐ t ∂Measure.restrict volume (Ioo 0 (2 * Real.pi)), b t ≤ f t) :
    ∃ m : ℝ → ℝ, Continuous m ∧ Function.Periodic m (2 * Real.pi) ∧
      (∀ t, 0 < m t) ∧ (∀ t, b t < m t) ∧ MemDampedTorresSet k c m := by
  rcases hf with ⟨hk, hf_pos, hf_mem, hf_lt⟩
  set μ : Measure ℝ := Measure.restrict volume (Ioo 0 (2 * Real.pi))
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hμ_vol : volume (Ioo 0 (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
    simp [Real.volume_Ioo]
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, hμ_vol]; exact ENNReal.ofReal_lt_top⟩
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have h1 : μ univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, hμ_vol, ENNReal.ofReal_eq_zero] at h1
    linarith
  let b₀ : ℝ → ℝ := fun t ↦ max (b t) 0
  have hb₀_cont : Continuous b₀ := hb_cont.max continuous_const
  have hb₀_ae : ∀ᵐ t ∂μ, ‖b₀ t‖ ≤ ‖f t‖ := by
    filter_upwards [hbf, hf_pos.1] with t hbt hft
    have hb₀_nonneg : 0 ≤ b₀ t := le_max_right _ _
    have hb₀_le : b₀ t ≤ f t := max_le hbt hft
    rw [Real.norm_of_nonneg hb₀_nonneg, Real.norm_of_nonneg hft]
    exact hb₀_le
  have hb₀_eLp : eLpNorm b₀ k μ ≤ eLpNorm f k μ :=
    eLpNorm_mono_ae hb₀_cont.aestronglyMeasurable hb₀_ae
  have hb₀_mem : MemLp b₀ k μ := hf_mem.of_le hb₀_cont.aestronglyMeasurable hb₀_ae
  have hb₀_lp_le : lpNorm b₀ k μ ≤ lpNorm f k μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hf_mem.eLpNorm_ne_top hb₀_eLp
  rw [toReal_eLpNorm] at hf_lt
  set δ : ℝ := dampedTorresBound k c - lpNorm b₀ k μ
  have hδ_pos : 0 < δ := sub_pos.2 (hb₀_lp_le.trans_lt hf_lt)
  have hk_ne_zero : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hμ_real_pos : 0 < μ.real univ := by
    rw [Measure.real, Measure.restrict_apply_univ, hμ_vol, ENNReal.toReal_ofReal h2pi.le]
    exact h2pi
  set Ck : ℝ := μ.real univ ^ k.toReal⁻¹
  have hCk_pos : 0 < Ck := Real.rpow_pos_of_pos hμ_real_pos _
  set ε : ℝ := δ / (2 * Ck)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  let m : ℝ → ℝ := fun t ↦ b₀ t + ε
  have hm_pos : ∀ t ∈ Ioo 0 (2 * Real.pi), 0 < m t :=
    fun t _ ↦ add_pos_of_nonneg_of_pos (le_max_right _ _) hε_pos
  refine ⟨m, hb₀_cont.add continuous_const, fun t ↦ by dsimp [m, b₀]; rw [hb_per t],
    fun t ↦ add_pos_of_nonneg_of_pos (le_max_right _ _) hε_pos,
    fun t ↦ lt_add_of_le_of_pos (le_max_left _ _) hε_pos, hk,
    IsPosPeriodicAE.of_pos_on_Ioo h2pi hm_pos,
    hb₀_mem.add (memLp_const ε), ?_⟩
  rw [toReal_eLpNorm]
  have hadd : lpNorm m k μ ≤ lpNorm b₀ k μ + lpNorm (fun _ : ℝ ↦ ε) k μ :=
    lpNorm_add_le hb₀_mem hk
  have hconst : lpNorm (fun _ : ℝ ↦ ε) k μ = δ / 2 := by
    rw [lpNorm_const hk_ne_zero hμ_ne ε, Real.norm_of_nonneg hε_pos.le]
    change ε * Ck = δ / 2
    dsimp [ε]
    field_simp [hCk_pos.ne']
  linarith

end TorresDefs

/-! ### 2. Nagy's Sharp 1D Sobolev Inequalities on `[a, b]` -/

section NagySobolev

/-- Nodal subinterval extraction: if `v` is continuous on `[a, b]` with `v a = 0`, `v b = 0`, and
`0 < v tStar` at `tStar ∈ Icc a b`, then there exist zeros `a₁, b₁` with
`a ≤ a₁ < tStar < b₁ ≤ b`, `v a₁ = 0`, `v b₁ = 0`, and `0 ≤ v t` on `[a₁, b₁]`. -/
private lemma exists_nodal_subinterval_of_pos {a b : ℝ} {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc a b)) (hva : v a = 0) (hvb : v b = 0)
    {tStar : ℝ} (htStar : tStar ∈ Icc a b) (hpos : 0 < v tStar) :
    ∃ a₁ b₁ : ℝ, a ≤ a₁ ∧ a₁ < tStar ∧ tStar < b₁ ∧ b₁ ≤ b ∧
      v a₁ = 0 ∧ v b₁ = 0 ∧ ∀ t ∈ Icc a₁ b₁, 0 ≤ v t := by
  have hta : a < tStar := lt_of_le_of_ne htStar.1 (fun h ↦ by linarith [h ▸ hva])
  have htb : tStar < b := lt_of_le_of_ne htStar.2 (fun h ↦ by linarith [h ▸ hvb])
  let S₁ : Set ℝ := {t ∈ Icc a tStar | v t = 0}
  have hS₁_closed : IsClosed S₁ :=
    (hv_cont.mono (Icc_subset_Icc_right htStar.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hS₁_ne : S₁.Nonempty := ⟨a, ⟨le_rfl, hta.le⟩, hva⟩
  have hS₁_bdd : BddAbove S₁ := ⟨tStar, fun _ ht ↦ ht.1.2⟩
  set a₁ := sSup S₁
  have ha₁_mem : a₁ ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  have ha₁_lt : a₁ < tStar := lt_of_le_of_ne ha₁_mem.1.2 (fun h ↦ by linarith [h ▸ ha₁_mem.2])
  let S₂ : Set ℝ := {t ∈ Icc tStar b | v t = 0}
  have hS₂_closed : IsClosed S₂ :=
    (hv_cont.mono (Icc_subset_Icc_left htStar.1)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hS₂_ne : S₂.Nonempty := ⟨b, ⟨htb.le, le_rfl⟩, hvb⟩
  have hS₂_bdd : BddBelow S₂ := ⟨tStar, fun _ ht ↦ ht.1.1⟩
  set b₁ := sInf S₂
  have hb₁_mem : b₁ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have hb₁_gt : tStar < b₁ := lt_of_le_of_ne hb₁_mem.1.1 (fun h ↦ by linarith [h ▸ hb₁_mem.2])
  refine ⟨a₁, b₁, ha₁_mem.1.1, ha₁_lt, hb₁_gt, hb₁_mem.1.2, ha₁_mem.2, hb₁_mem.2, fun t ht ↦ ?_⟩
  by_contra hneg
  push Not at hneg
  rcases le_or_gt t tStar with htt | htt
  · have hvt_cont : ContinuousOn v (Icc t tStar) :=
      hv_cont.mono (fun s hs ↦ ⟨ha₁_mem.1.1.trans (ht.1.trans hs.1), hs.2.trans htStar.2⟩)
    have h0_mem : (0 : ℝ) ∈ Icc (v t) (v tStar) := ⟨hneg.le, hpos.le⟩
    obtain ⟨z, hz_mem, hvz⟩ := intermediate_value_Icc htt hvt_cont h0_mem
    have hz_S₁ : z ∈ S₁ := ⟨⟨ha₁_mem.1.1.trans (ht.1.trans hz_mem.1), hz_mem.2⟩, hvz⟩
    have hz_le : z ≤ a₁ := le_csSup hS₁_bdd hz_S₁
    have ha₁_lt_t : a₁ < t := lt_of_le_of_ne ht.1 (fun h ↦ by linarith [h ▸ ha₁_mem.2])
    linarith [hz_mem.1]
  · have hvt_cont : ContinuousOn v (Icc tStar t) :=
      hv_cont.mono (fun s hs ↦ ⟨htStar.1.trans hs.1, hs.2.trans (ht.2.trans hb₁_mem.1.2)⟩)
    have h0_mem : (0 : ℝ) ∈ Icc (v t) (v tStar) := ⟨hneg.le, hpos.le⟩
    obtain ⟨z, hz_mem, hvz⟩ := intermediate_value_Icc' htt.le hvt_cont h0_mem
    have hz_S₂ : z ∈ S₂ := ⟨⟨hz_mem.1, hz_mem.2.trans (ht.2.trans hb₁_mem.1.2)⟩, hvz⟩
    have hb₁_le : b₁ ≤ z := csInf_le hS₂_bdd hz_S₂
    have ht_lt_b₁ : t < b₁ := lt_of_le_of_ne ht.2 (fun h ↦ by linarith [h ▸ hb₁_mem.2])
    linarith [hz_mem.2]

/-- On `[a, b]` with `a < b`, a `C¹` function `v` has continuous derivative
`derivWithin v (Icc a b)` and satisfies `HasDerivWithinAt` on `[a, b]`. -/
lemma contDiffOn_Icc_derivWithin_props {a b : ℝ} (hab : a < b) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc a b)) :
    ContinuousOn v (Icc a b) ∧
      ContinuousOn (derivWithin v (Icc a b)) (Icc a b) ∧
      ∀ s ∈ Icc a b, HasDerivWithinAt v (derivWithin v (Icc a b) s) (Icc a b) s :=
  ⟨hv.continuousOn, hv.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl,
    fun s hs ↦ ((hv s hs).differentiableWithinAt one_ne_zero).hasDerivWithinAt⟩

/-- For a `C¹` function `v` on `[a, b]` (`a < b`) and any `c ≤ d` in `[a, b]`, the FTC gives
`v d - v c = ∫ s in c..d, derivWithin v (Icc a b) s`. -/
private lemma integral_derivWithin_Icc_sub {a b c d : ℝ} (_hab : a < b) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc a b)) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    ∫ s in c..d, derivWithin v (Icc a b) s = v d - v c := by
  have hsub : Icc c d ⊆ Icc a b := fun s hs ↦ ⟨hc.1.trans hs.1, hs.2.trans hd.2⟩
  have hftc := integral_derivWithin_Icc_of_contDiffOn_Icc (hv.mono hsub) hcd
  rw [← hftc, intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd,
    ← restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hmem_ab : s ∈ Ioo a b := ⟨hc.1.trans_lt hs.1, hs.2.trans_le hd.2⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem_ab.1 hmem_ab.2),
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]

/-- Cauchy–Schwarz for continuous nonnegative real functions on `[a, b]` (`a ≤ b`). -/
private lemma sq_integral_mul_le_integral_sq_mul_integral_sq {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ s ∈ Icc a b, 0 ≤ f s) (hg0 : ∀ s ∈ Icc a b, 0 ≤ g s) :
    (∫ s in a..b, f s * g s) ^ 2 ≤
      (∫ s in a..b, (f s) ^ 2) * ∫ s in a..b, (g s) ^ 2 := by
  let μ : Measure ℝ := Measure.restrict volume (Ioc a b)
  have hf_mem : MemLp f (ENNReal.ofReal 2) μ :=
    (hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
      (ENNReal.ofReal 2))
  have hg_mem : MemLp g (ENNReal.ofReal 2) μ :=
    (hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
      (ENNReal.ofReal 2))
  have hf_ae : 0 ≤ᵐ[μ] f := (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun s hs ↦ hf0 s (Ioc_subset_Icc_self hs))
  have hg_ae : 0 ≤ᵐ[μ] g := (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun s hs ↦ hg0 s (Ioc_subset_Icc_self hs))
  have hcs :=
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf_ae hg_ae hf_mem hg_mem
  have hint_pos : 0 ≤ ∫ s in a..b, f s * g s :=
    intervalIntegral.integral_nonneg hab (fun s hs ↦ mul_nonneg (hf0 s hs) (hg0 s hs))
  have hAf_pos : 0 ≤ ∫ s, f s ^ (2 : ℝ) ∂μ :=
    MeasureTheory.integral_nonneg_of_ae (hf_ae.mono fun s hs ↦ Real.rpow_nonneg hs 2)
  have hAg_pos : 0 ≤ ∫ s, g s ^ (2 : ℝ) ∂μ :=
    MeasureTheory.integral_nonneg_of_ae (hg_ae.mono fun s hs ↦ Real.rpow_nonneg hs 2)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab] at *
  have hsq := pow_le_pow_left₀ hint_pos hcs 2
  rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul hAf_pos, ← Real.rpow_mul hAg_pos] at hsq
  norm_num at hsq
  simpa only [Real.rpow_two] using hsq

/-- **Pointwise `q = ⊤` Nagy–Sobolev inequality on `[a, b]`.** If `a < b` with `b - a ≤ 2π` and
`v : ℝ → ℝ` is `C¹` on `[a, b]` with `v a = 0` and `v b = 0`, then
`(v t) ^ 2 ≤ (π / 2) * ∫ s in a..b, (derivWithin v (Icc a b) s) ^ 2` for every `t ∈ [a, b]`. -/
theorem sq_le_pi_div_two_mul_integral_derivWithin_sq {a b : ℝ} (hab : a < b)
    (hlen : b - a ≤ 2 * Real.pi) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc a b))
    (hva : v a = 0) (hvb : v b = 0) {t : ℝ} (ht : t ∈ Icc a b) :
    (v t) ^ 2 ≤ (Real.pi / 2) * ∫ s in a..b, (derivWithin v (Icc a b) s) ^ 2 := by
  obtain ⟨_, hv'_cont, _⟩ := contDiffOn_Icc_derivWithin_props hab hv
  set w := derivWithin v (Icc a b)
  have hw_abs_cont : ContinuousOn (fun s ↦ |w s|) (Icc a b) :=
    continuous_abs.comp_continuousOn hv'_cont
  have hleft_eq := integral_derivWithin_Icc_sub hab hv (left_mem_Icc.2 hab.le) ht ht.1
  have hright_eq := integral_derivWithin_Icc_sub hab hv ht (right_mem_Icc.2 hab.le) ht.2
  rw [hva, sub_zero] at hleft_eq
  rw [hvb, zero_sub] at hright_eq
  have hleft_abs : |v t| ≤ ∫ s in a..t, |w s| := by
    rw [← hleft_eq]
    exact intervalIntegral.abs_integral_le_integral_abs ht.1
  have hright_abs : |v t| ≤ ∫ s in t..b, |w s| := by
    rw [← abs_neg (v t), ← hright_eq]
    exact intervalIntegral.abs_integral_le_integral_abs ht.2
  have hw_abs_int1 : IntervalIntegrable (fun s ↦ |w s|) volume a t :=
    (hw_abs_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hw_abs_int2 : IntervalIntegrable (fun s ↦ |w s|) volume t b :=
    (hw_abs_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
  have hsum : 2 * |v t| ≤ ∫ s in a..b, |w s| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hw_abs_int1 hw_abs_int2]
    linarith
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hab.le
    hw_abs_cont continuousOn_const (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ zero_le_one)
  simp only [mul_one, one_pow, intervalIntegral.integral_const, smul_eq_mul, sq_abs] at hcs
  have hsq : 4 * (v t) ^ 2 ≤ (∫ s in a..b, |w s|) ^ 2 := by
    have h4 : (2 * |v t|) ^ 2 ≤ (∫ s in a..b, |w s|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    nlinarith [sq_abs (v t)]
  have hint_sq_nonneg : 0 ≤ ∫ s in a..b, (w s) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ ↦ sq_nonneg _)
  have hle_2pi : (∫ s in a..b, (w s) ^ 2) * (b - a) ≤
      (∫ s in a..b, (w s) ^ 2) * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_left hlen hint_sq_nonneg
  linarith [Real.pi_pos]

private lemma integral_two_mul_mul_derivWithin_Icc {a b c d : ℝ} (hab : a < b) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc a b)) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    ∫ s in c..d, 2 * v s * derivWithin v (Icc a b) s = (v d) ^ 2 - (v c) ^ 2 := by
  have hftc := integral_derivWithin_Icc_sub hab (hv.pow 2) hc hd hcd
  rw [← hftc, intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd,
    ← restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs_ab : s ∈ Ioo a b := ⟨hc.1.trans_lt hs.1, hs.2.trans_le hd.2⟩
  have hnhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs_ab.1 hs_ab.2
  have hd : HasDerivAt v (derivWithin v (Icc a b) s) s := by
    have hda : DifferentiableAt ℝ v s :=
      ((hv s (Ioo_subset_Icc_self hs_ab)).differentiableWithinAt one_ne_zero).differentiableAt
        hnhds
    simpa only [derivWithin_of_mem_nhds hnhds] using hda.hasDerivAt
  have hd2 : HasDerivAt (fun x ↦ v x ^ 2) (2 * v s * derivWithin v (Icc a b) s) s := by
    refine (hd.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  rw [derivWithin_of_mem_nhds (f := fun y ↦ v y ^ 2) hnhds, hd2.deriv]

/-- **Damped pointwise `L^∞` Sobolev inequality on `[a, b]`.** If `0 < c`, `a < b`, and
`v : ℝ → ℝ` is `C¹` on `[a, b]` with `v a = 0` and `v b = 0`, then
`c * (v t) ^ 2 ≤ ∫ s in a..b, ((derivWithin v (Icc a b) s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2)`
for every `t ∈ [a, b]`. -/
theorem mul_sq_le_integral_derivWithin_sq_add_sq {a b c : ℝ} (_hc : 0 < c) (hab : a < b)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc a b)) (hva : v a = 0) (hvb : v b = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    c * (v t) ^ 2 ≤
      ∫ s in a..b, ((derivWithin v (Icc a b) s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2) := by
  obtain ⟨hv_cont, hv'_cont, _⟩ := contDiffOn_Icc_derivWithin_props hab hv
  set w := derivWithin v (Icc a b)
  have h1 := integral_two_mul_mul_derivWithin_Icc hab hv (left_mem_Icc.2 hab.le) ht ht.1
  have h2 := integral_two_mul_mul_derivWithin_Icc hab hv ht (right_mem_Icc.2 hab.le) ht.2
  rw [hva, zero_pow two_ne_zero, sub_zero] at h1
  rw [hvb, zero_pow two_ne_zero, zero_sub] at h2
  have hi_left1 :
      IntervalIntegrable (fun s ↦ (w s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2) volume a t :=
    (((hv'_cont.mono (Icc_subset_Icc_right ht.2)).pow 2).add
      (continuousOn_const.mul ((hv_cont.mono (Icc_subset_Icc_right ht.2)).pow 2))
    ).intervalIntegrable_of_Icc ht.1
  have hi_right1 :
      IntervalIntegrable (fun s ↦ (w s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2) volume t b :=
    (((hv'_cont.mono (Icc_subset_Icc_left ht.1)).pow 2).add
      (continuousOn_const.mul ((hv_cont.mono (Icc_subset_Icc_left ht.1)).pow 2))
    ).intervalIntegrable_of_Icc ht.2
  have hi_left2 : IntervalIntegrable (fun s ↦ c * v s * w s) volume a t :=
    (((continuousOn_const.mul (hv_cont.mono (Icc_subset_Icc_right ht.2))).mul
      (hv'_cont.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1
  have hi_right2 : IntervalIntegrable (fun s ↦ c * v s * w s) volume t b :=
    (((continuousOn_const.mul (hv_cont.mono (Icc_subset_Icc_left ht.1))).mul
      (hv'_cont.mono (Icc_subset_Icc_left ht.1)))).intervalIntegrable_of_Icc ht.2
  have hleft_le : (c / 2) * (v t) ^ 2 ≤ ∫ s in a..t, ((w s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2) := by
    have hmul : ∫ s in a..t, c * v s * w s = (c / 2) * (v t) ^ 2 := by
      have heq : (fun s ↦ c * v s * w s) = fun s ↦ (c / 2) * (2 * v s * w s) := by
        ext s; ring
      rw [heq, intervalIntegral.integral_const_mul, h1]
    rw [← hmul]
    exact intervalIntegral.integral_mono_on ht.1 hi_left2 hi_left1 fun s _ ↦ by
      have hsq : 0 ≤ (w s - (c / 2) * v s) ^ 2 := sq_nonneg _
      linarith
  have hright_le : (c / 2) * (v t) ^ 2 ≤ ∫ s in t..b, ((w s) ^ 2 + (c ^ 2 / 4) * (v s) ^ 2) := by
    have hmul : ∫ s in t..b, (-(c * v s * w s)) = (c / 2) * (v t) ^ 2 := by
      have heq : (fun s ↦ -(c * v s * w s)) = fun s ↦ (-(c / 2)) * (2 * v s * w s) := by
        ext s; ring
      rw [heq, intervalIntegral.integral_const_mul, h2]
      ring
    rw [← hmul]
    exact intervalIntegral.integral_mono_on ht.2 hi_right2.neg hi_right1 fun s _ ↦ by
      have hsq : 0 ≤ (w s + (c / 2) * v s) ^ 2 := sq_nonneg _
      linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left1 hi_right1]
  linarith

/-- Beta integral evaluation of `∫ u in 0..1, Real.sqrt (1 - u ^ r)` for `r ≥ 1`. -/
private lemma integral_sqrt_one_sub_rpow {r : ℝ} (hr : 1 ≤ r) :
    ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ r) =
      Real.Gamma (1 / r) * Real.Gamma (1 / 2) /
        ((r + 2) * Real.Gamma (1 / 2 + 1 / r)) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have heq : (fun u : ℝ ↦ Real.sqrt (1 - u ^ r)) =
      fun u : ℝ ↦ (1 - u ^ r) ^ ((3 / 2 : ℝ) - 1) := by
    ext u
    rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
  rw [heq, TauCeti.integral_one_sub_rpow_rpow hr_pos (by norm_num : (0 : ℝ) < 3 / 2),
    ProbabilityTheory.beta_comm, ProbabilityTheory.beta]
  have hhalf_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 + r⁻¹ = (1 / 2 + 1 / r) + 1 := by
    rw [one_div]; ring
  have hsum_ne : (1 / 2 : ℝ) + 1 / r ≠ 0 := by positivity
  rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one hhalf_ne,
    hsum, Real.Gamma_add_one hsum_ne, one_div]
  have hg_ne : Real.Gamma (1 / 2 + r⁻¹) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hr_pos.ne', hg_ne]

/-- Helper: on `[c, d]` with `c ≤ d`, `0 ≤ v ≤ M` on `[c, d]`, and `r ≥ 1`, we have
`∫ u in 0..M, √(M ^ r - (max 0 (min M u)) ^ r) ≤
  ∫ s in c..d, |derivWithin v (Icc a b) s| * √(M ^ r - |v s| ^ r)`
whenever `[c, d] ⊆ [a, b]` and `|v d - v c| = M`. -/
private lemma integral_sqrt_sub_rpow_le_of_monotone_endpoints {a b c d M r : ℝ} (_hab : a < b)
    (hca : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hM : 0 < M) (hr : 1 ≤ r) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc a b))
    (hv_nonneg : ∀ s ∈ Icc c d, 0 ≤ v s) (hv_le : ∀ s ∈ Icc c d, v s ≤ M)
    (hend : |v d - v c| = M) :
    ∫ u in (0 : ℝ)..M, Real.sqrt (M ^ r - (max 0 (min M u)) ^ r) ≤
      ∫ s in c..d, |derivWithin v (Icc a b) s| * Real.sqrt (M ^ r - |v s| ^ r) := by
  obtain ⟨hv_cont, hv'_cont, _⟩ := contDiffOn_Icc_derivWithin_props _hab hv
  let f : ℝ → ℝ := fun u ↦ Real.sqrt (M ^ r - (max 0 (min M u)) ^ r)
  let G : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, f u
  have hf_cont : Continuous f := by
    refine Continuous.sqrt (continuous_const.sub ?_)
    exact (continuous_const.max (continuous_const.min continuous_id)).rpow_const
      (fun _ ↦ Or.inr (zero_le_one.trans hr))
  have hG_deriv : ∀ y : ℝ, HasDerivAt G (f y) y :=
    fun y ↦ (hf_cont.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hsub_ab : Icc c d ⊆ Icc a b := fun s hs ↦ ⟨hca.trans hs.1, hs.2.trans hdb⟩
  have hGv_cont : ContinuousOn (fun s ↦ G (v s)) (Icc c d) :=
    (continuous_iff_continuousAt.2 fun y ↦ (hG_deriv y).continuousAt).comp_continuousOn
      (hv_cont.mono hsub_ab)
  have hGv_deriv : ∀ s ∈ Ioo c d,
      HasDerivAt (fun x ↦ G (v x)) (f (v s) * derivWithin v (Icc a b) s) s := by
    intro s hs
    have hs_ab : s ∈ Ioo a b := ⟨hca.trans_lt hs.1, hs.2.trans_le hdb⟩
    have hnhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs_ab.1 hs_ab.2
    have hdv : HasDerivAt v (derivWithin v (Icc a b) s) s := by
      have hda : DifferentiableAt ℝ v s :=
        ((hv s (Ioo_subset_Icc_self hs_ab)).differentiableWithinAt one_ne_zero).differentiableAt
          hnhds
      simpa only [derivWithin_of_mem_nhds hnhds] using hda.hasDerivAt
    exact (hG_deriv (v s)).comp s hdv
  have hG_int : IntervalIntegrable (fun s ↦ f (v s) * derivWithin v (Icc a b) s) volume c d :=
    ((hf_cont.comp_continuousOn (hv_cont.mono hsub_ab)).mul
      (hv'_cont.mono hsub_ab)).intervalIntegrable_of_Icc hcd
  have hftc : ∫ s in c..d, f (v s) * derivWithin v (Icc a b) s = G (v d) - G (v c) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd hGv_cont hGv_deriv hG_int
  have hGM_eq : |G (v d) - G (v c)| = G M := by
    have hG0 : G 0 = 0 := by simp [G]
    have hGM_nonneg : 0 ≤ G M :=
      intervalIntegral.integral_nonneg hM.le (fun _ _ ↦ Real.sqrt_nonneg _)
    rcases le_or_gt (v c) (v d) with hvc_le | hvd_lt
    · have h0 : v c = 0 ∧ v d = M := by
        have h1 := hv_nonneg c (left_mem_Icc.2 hcd)
        have h2 := hv_le d (right_mem_Icc.2 hcd)
        rw [abs_of_nonneg (sub_nonneg.2 hvc_le)] at hend
        exact ⟨by linarith, by linarith⟩
      rw [h0.1, h0.2, hG0, sub_zero, abs_of_nonneg hGM_nonneg]
    · have h0 : v d = 0 ∧ v c = M := by
        have h1 := hv_nonneg d (right_mem_Icc.2 hcd)
        have h2 := hv_le c (left_mem_Icc.2 hcd)
        rw [abs_of_neg (sub_neg.2 hvd_lt), neg_sub] at hend
        exact ⟨by linarith, by linarith⟩
      rw [h0.1, h0.2, hG0, zero_sub, abs_neg, abs_of_nonneg hGM_nonneg]
  have hle_abs : G M ≤ ∫ s in c..d, |f (v s) * derivWithin v (Icc a b) s| := by
    rw [← hGM_eq, ← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs hcd
  refine hle_abs.trans_eq (intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [uIcc_of_le hcd] at hs
  have hvs0 : 0 ≤ v s := hv_nonneg s hs
  have hvsM : v s ≤ M := hv_le s hs
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), min_eq_right hvsM, max_eq_right hvs0,
    abs_of_nonneg hvs0, mul_comm]

/-- **Nagy's sharp 1D Sobolev inequality for finite exponents `1 ≤ r < ∞`.** If `a < b` with
`b - a ≤ 2π`, `1 ≤ r`, and `v : ℝ → ℝ` is `C¹` on `[a, b]` with `v a = 0` and `v b = 0`, then
`torresSobolevConst (ENNReal.ofReal r) * (∫ s in a..b, |v s| ^ r) ^ (2 / r) ≤
  ∫ s in a..b, (derivWithin v (Icc a b) s) ^ 2`. -/
theorem torresSobolevConst_mul_rpow_integral_le {a b r : ℝ} (hab : a < b)
    (hlen : b - a ≤ 2 * Real.pi) (hr : 1 ≤ r) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc a b))
    (hva : v a = 0) (hvb : v b = 0) :
    torresSobolevConst (ENNReal.ofReal r) * (∫ s in a..b, |v s| ^ r) ^ (2 / r) ≤
      ∫ s in a..b, (derivWithin v (Icc a b) s) ^ 2 := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨hv_cont, _, _⟩ := contDiffOn_Icc_derivWithin_props hab hv
  by_cases hv_zero : ∀ t ∈ Icc a b, v t = 0
  · have hint0 : ∫ s in a..b, |v s| ^ r = 0 := by
      have hcongr : ∫ s in a..b, |v s| ^ r = ∫ _ in a..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hab.le] at hs
        rw [hv_zero s hs, abs_zero, Real.zero_rpow hr_pos.ne']
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hint0, Real.zero_rpow (by positivity), mul_zero]
    exact intervalIntegral.integral_nonneg hab.le (fun _ _ ↦ sq_nonneg _)
  push Not at hv_zero
  have h_abs_cont : ContinuousOn (fun t ↦ |v t|) (Icc a b) :=
    continuous_abs.comp_continuousOn hv_cont
  obtain ⟨tStar, htStar, htStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) h_abs_cont
  set M := |v tStar|
  have hM_pos : 0 < M := by
    obtain ⟨t₀, ht₀, hvt₀⟩ := hv_zero
    exact lt_of_lt_of_le (abs_pos.2 hvt₀) (htStar_max ht₀)
  suffices hpos_case : ∀ (u : ℝ → ℝ), ContDiffOn ℝ 1 u (Icc a b) → u a = 0 → u b = 0 →
      0 < u tStar → (∀ t ∈ Icc a b, |u t| ≤ u tStar) →
      torresSobolevConst (ENNReal.ofReal r) * (∫ s in a..b, |u s| ^ r) ^ (2 / r) ≤
        ∫ s in a..b, (derivWithin u (Icc a b) s) ^ 2 by
    rcases le_or_gt 0 (v tStar) with hv_ge | hv_lt
    · have hM_eq : M = v tStar := abs_of_nonneg hv_ge
      exact hpos_case v hv hva hvb (hM_eq ▸ hM_pos) (fun t ht ↦ hM_eq ▸ htStar_max ht)
    · have hM_eq : M = -v tStar := abs_of_neg hv_lt
      have hneg_sol := hpos_case (-v) hv.neg (by simp [hva]) (by simp [hvb])
        (by simp [neg_pos.2 hv_lt])
        (fun t ht ↦ by simp only [Pi.neg_apply, abs_neg]; exact (htStar_max ht).trans_eq hM_eq)
      have hLHS : ∫ s in a..b, |(-v) s| ^ r = ∫ s in a..b, |v s| ^ r := by
        simp only [Pi.neg_apply, abs_neg]
      have hRHS : ∫ s in a..b, (derivWithin (-v) (Icc a b) s) ^ 2 =
          ∫ s in a..b, (derivWithin v (Icc a b) s) ^ 2 := by
        rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
          ← restrict_Ioo_eq_restrict_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hnhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        have hda : DifferentiableAt ℝ v s :=
          ((hv s (Ioo_subset_Icc_self hs)).differentiableWithinAt one_ne_zero).differentiableAt
            hnhds
        rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds,
          show (-v) = fun x ↦ -(v x) from rfl, deriv.fun_neg, neg_sq]
      rwa [hLHS, hRHS] at hneg_sol
  intro u hu hua hub hu_pos hu_le
  set U := u tStar
  obtain ⟨hu_cont, hu'_cont, _⟩ := contDiffOn_Icc_derivWithin_props hab hu
  obtain ⟨a₁, b₁, ha₁_ge, ha₁_lt, hb₁_gt, hb₁_le, hua₁, hub₁, hu_nonneg⟩ :=
    exists_nodal_subinterval_of_pos hu_cont hua hub htStar hu_pos
  have ha₁_le_b₁ : a₁ ≤ b₁ := ha₁_lt.le.trans hb₁_gt.le
  let ψ : ℝ → ℝ := fun s ↦ |derivWithin u (Icc a b) s| * Real.sqrt (U ^ r - |u s| ^ r)
  have hψ_cont : ContinuousOn ψ (Icc a b) := by
    refine (continuous_abs.comp_continuousOn hu'_cont).mul (ContinuousOn.sqrt ?_)
    refine continuousOn_const.sub ?_
    exact (continuous_abs.comp_continuousOn hu_cont).rpow_const (fun _ _ ↦ Or.inr hr_pos.le)
  have hψ_nonneg : ∀ s ∈ Icc a b, 0 ≤ ψ s :=
    fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hL : ∫ y in (0 : ℝ)..U, Real.sqrt (U ^ r - (max 0 (min U y)) ^ r) ≤ ∫ s in a₁..tStar, ψ s :=
    integral_sqrt_sub_rpow_le_of_monotone_endpoints hab ha₁_ge ha₁_lt.le (hb₁_gt.le.trans hb₁_le)
      hu_pos hr hu (fun s hs ↦ hu_nonneg s ⟨hs.1, hs.2.trans hb₁_gt.le⟩)
      (fun s hs ↦ (le_abs_self _).trans
        (hu_le s ⟨ha₁_ge.trans hs.1, hs.2.trans (hb₁_gt.le.trans hb₁_le)⟩))
      (by rw [hua₁, sub_zero, abs_of_pos hu_pos])
  have hR : ∫ y in (0 : ℝ)..U, Real.sqrt (U ^ r - (max 0 (min U y)) ^ r) ≤ ∫ s in tStar..b₁, ψ s :=
    integral_sqrt_sub_rpow_le_of_monotone_endpoints hab (ha₁_ge.trans ha₁_lt.le) hb₁_gt.le hb₁_le
      hu_pos hr hu (fun s hs ↦ hu_nonneg s ⟨ha₁_lt.le.trans hs.1, hs.2⟩)
      (fun s hs ↦ (le_abs_self _).trans
        (hu_le s ⟨ha₁_ge.trans (ha₁_lt.le.trans hs.1), hs.2.trans hb₁_le⟩))
      (by rw [hub₁, zero_sub, abs_neg, abs_of_pos hu_pos])
  have h_sub_le : ∫ s in a₁..b₁, ψ s ≤ ∫ s in a..b, ψ s := by
    refine intervalIntegral.integral_mono_interval ha₁_ge ha₁_le_b₁ hb₁_le ?_ ?_
    · exact (ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun s hs ↦ hψ_nonneg s (Ioc_subset_Icc_self hs))
    · exact hψ_cont.intervalIntegrable_of_Icc hab.le
  have h_adj : (∫ s in a₁..tStar, ψ s) + (∫ s in tStar..b₁, ψ s) = ∫ s in a₁..b₁, ψ s :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hψ_cont.mono (Icc_subset_Icc ha₁_ge (hb₁_gt.le.trans hb₁_le))).intervalIntegrable_of_Icc
        ha₁_lt.le)
      ((hψ_cont.mono (Icc_subset_Icc (ha₁_ge.trans ha₁_lt.le) hb₁_le)).intervalIntegrable_of_Icc
        hb₁_gt.le)
  let G_val : ℝ := ∫ y in (0 : ℝ)..U, Real.sqrt (U ^ r - (max 0 (min U y)) ^ r)
  have h2G_le : 2 * G_val ≤ ∫ s in a..b, ψ s := by
    have h1 : 2 * G_val ≤ ∫ s in a₁..b₁, ψ s := by linarith
    exact h1.trans h_sub_le
  set I_r : ℝ := ∫ z in (0 : ℝ)..1, Real.sqrt (1 - z ^ r)
  have hI_r_eq : I_r = Real.Gamma (1 / r) * Real.Gamma (1 / 2) /
      ((r + 2) * Real.Gamma (1 / 2 + 1 / r)) := integral_sqrt_one_sub_rpow hr
  have hI_r_pos : 0 < I_r := by
    rw [hI_r_eq]
    have hg1 : 0 < Real.Gamma (1 / r) := Real.Gamma_pos_of_pos (by positivity)
    have hg2 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hg3 : 0 < Real.Gamma (1 / 2 + 1 / r) := Real.Gamma_pos_of_pos (by positivity)
    exact div_pos (mul_pos hg1 hg2) (mul_pos (by positivity) hg3)
  have hG_scale : G_val = U ^ (1 + r / 2) * I_r := by
    have h_mul : ∫ z in (0 : ℝ)..1, Real.sqrt (U ^ r - (max 0 (min U (U * z))) ^ r) =
        U⁻¹ * G_val := by
      simpa only [mul_zero, mul_one, smul_eq_mul] using
        (intervalIntegral.integral_comp_mul_left
          (fun y ↦ Real.sqrt (U ^ r - (max 0 (min U y)) ^ r)) hu_pos.ne' (a := 0) (b := 1))
    have h_eq_integrand :
        ∫ z in (0 : ℝ)..1, Real.sqrt (U ^ r - (max 0 (min U (U * z))) ^ r) =
          U ^ (r / 2) * I_r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le zero_le_one] at hz
      have hUz_nonneg : 0 ≤ U * z := mul_nonneg hu_pos.le hz.1
      have hUz_le : U * z ≤ U := mul_le_of_le_one_right hu_pos.le hz.2
      rw [min_eq_right hUz_le, max_eq_right hUz_nonneg,
        Real.mul_rpow hu_pos.le hz.1,
        show U ^ r - U ^ r * z ^ r = U ^ r * (1 - z ^ r) by ring,
        Real.sqrt_mul (Real.rpow_nonneg hu_pos.le r),
        Real.sqrt_eq_rpow (U ^ r), ← Real.rpow_mul hu_pos.le, mul_one_div]
    rw [h_eq_integrand] at h_mul
    have hG_eq : G_val = U * (U ^ (r / 2) * I_r) := by
      have h := congrArg (fun x ↦ U * x) h_mul
      rw [← mul_assoc U U⁻¹ G_val, mul_inv_cancel₀ hu_pos.ne', one_mul] at h
      exact h.symm
    rw [hG_eq, ← mul_assoc, ← Real.rpow_one_add' hu_pos.le (by positivity : 1 + r / 2 ≠ 0)]
  have hsqrt_cont : ContinuousOn (fun s ↦ Real.sqrt (U ^ r - |u s| ^ r)) (Icc a b) := by
    refine ContinuousOn.sqrt (continuousOn_const.sub ?_)
    exact (continuous_abs.comp_continuousOn hu_cont).rpow_const (fun _ _ ↦ Or.inr hr_pos.le)
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hab.le
    (continuous_abs.comp_continuousOn hu'_cont) hsqrt_cont
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
  have h_sq_abs : (∫ s in a..b, (fun x ↦ |derivWithin u (Icc a b) x|) s ^ 2) =
      ∫ s in a..b, (derivWithin u (Icc a b) s) ^ 2 := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact sq_abs _
  have h_sq_sqrt : ∫ s in a..b, (Real.sqrt (U ^ r - |u s| ^ r)) ^ 2 =
      (b - a) * U ^ r - ∫ s in a..b, |u s| ^ r := by
    have hcongr : ∫ s in a..b, (Real.sqrt (U ^ r - |u s| ^ r)) ^ 2 =
        ∫ s in a..b, (U ^ r - |u s| ^ r) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hab.le] at hs
      have hle_r : |u s| ^ r ≤ U ^ r := Real.rpow_le_rpow (abs_nonneg _) (hu_le s hs) hr_pos.le
      exact Real.sq_sqrt (sub_nonneg.2 hle_r)
    have h_u_int : IntervalIntegrable (fun s ↦ |u s| ^ r) volume a b :=
      ((continuous_abs.comp_continuousOn hu_cont).rpow_const
        (fun _ _ ↦ Or.inr hr_pos.le)).intervalIntegrable_of_Icc hab.le
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const h_u_int,
      intervalIntegral.integral_const, smul_eq_mul]
  change (∫ s in a..b, ψ s) ^ 2 ≤
    (∫ s in a..b, (fun x ↦ |derivWithin u (Icc a b) x|) s ^ 2) *
      ∫ s in a..b, (Real.sqrt (U ^ r - |u s| ^ r)) ^ 2 at hcs
  rw [h_sq_abs, h_sq_sqrt] at hcs
  set D := ∫ s in a..b, (derivWithin u (Icc a b) s) ^ 2
  set J := ∫ s in a..b, |u s| ^ r
  have hD_nonneg : 0 ≤ D := intervalIntegral.integral_nonneg hab.le (fun _ _ ↦ sq_nonneg _)
  have hJ_pos : 0 < J := by
    refine intervalIntegral.integral_pos hab
      ((continuous_abs.comp_continuousOn hu_cont).rpow_const (fun _ _ ↦ Or.inr hr_pos.le))
      (fun s _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
      ⟨tStar, htStar, Real.rpow_pos_of_pos (abs_pos.2 hu_pos.ne') r⟩
  have hG_nonneg : 0 ≤ G_val := by
    rw [hG_scale]
    exact mul_nonneg (Real.rpow_nonneg hu_pos.le _) hI_r_pos.le
  have h4G_sq : (2 * G_val) ^ 2 ≤ D * (2 * Real.pi * U ^ r - J) := by
    have hpow := pow_le_pow_left₀ (mul_nonneg zero_le_two hG_nonneg) h2G_le 2
    have hlen_mul : (b - a) * U ^ r - J ≤ 2 * Real.pi * U ^ r - J := by
      nlinarith [Real.rpow_pos_of_pos hu_pos r]
    exact hpow.trans (hcs.trans (mul_le_mul_of_nonneg_left hlen_mul hD_nonneg))
  have hU_pow : (U ^ (1 + r / 2)) ^ 2 = U ^ (r + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    congr 1; ring
  have h_ineq1 : 4 * I_r ^ 2 * U ^ (r + 2) ≤ D * (2 * Real.pi * U ^ r - J) := by
    have h4G : (2 * G_val) ^ 2 = 4 * I_r ^ 2 * U ^ (r + 2) := by
      rw [hG_scale, mul_pow, mul_pow, hU_pow]; ring
    linarith
  have hD_pos : 0 < D := by
    by_contra hD0
    have hD_eq : D = 0 := le_antisymm (not_lt.1 hD0) hD_nonneg
    rw [hD_eq, zero_mul] at h_ineq1
    have hLHS : 0 < 4 * I_r ^ 2 * U ^ (r + 2) := by positivity
    linarith
  have h_rem_pos : 0 < 2 * Real.pi * U ^ r - J := by
    by_contra hle
    have hRHS : D * (2 * Real.pi * U ^ r - J) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD_nonneg (not_lt.1 hle)
    have hLHS : 0 < 4 * I_r ^ 2 * U ^ (r + 2) := by positivity
    linarith
  set w₁ : ℝ := 2 / (r + 2)
  set w₂ : ℝ := r / (r + 2)
  set p₁ : ℝ := (r + 2) / 2 * J
  set p₂ : ℝ := (r + 2) / r * (2 * Real.pi * U ^ r - J)
  have hw₁ : 0 < w₁ := by positivity
  have hw₂ : 0 < w₂ := by positivity
  have hp₁ : 0 < p₁ := by positivity
  have hp₂ : 0 < p₂ := by positivity
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    field_simp
    ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hp₁.le hp₂.le hw_sum
  have harith : w₁ * p₁ + w₂ * p₂ = 2 * Real.pi * U ^ r := by
    dsimp [w₁, w₂, p₁, p₂]
    field_simp
    ring
  rw [harith] at hamgm
  have hamgm_pow := Real.rpow_le_rpow (by positivity) hamgm (by positivity : 0 ≤ (r + 2) / r)
  have h_lhs_pow : (p₁ ^ w₁ * p₂ ^ w₂) ^ ((r + 2) / r) =
      ((r + 2) / 2) ^ (2 / r) * ((r + 2) / r) * J ^ (2 / r) * (2 * Real.pi * U ^ r - J) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp₁.le _) (Real.rpow_nonneg hp₂.le _),
      ← Real.rpow_mul hp₁.le, ← Real.rpow_mul hp₂.le]
    have hw1_mul : w₁ * ((r + 2) / r) = 2 / r := by
      dsimp [w₁]; field_simp
    have hw2_mul : w₂ * ((r + 2) / r) = 1 := by
      dsimp [w₂]; field_simp
    rw [hw1_mul, hw2_mul, Real.rpow_one]
    dsimp [p₁, p₂]
    rw [Real.mul_rpow (by positivity) hJ_pos.le]
    ring
  have h_rhs_pow : (2 * Real.pi * U ^ r) ^ ((r + 2) / r) =
      (2 * Real.pi) ^ (1 + 2 / r) * U ^ (r + 2) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu_pos.le _),
      ← Real.rpow_mul hu_pos.le]
    congr 1
    · congr 1; field_simp
    · congr 1; field_simp
  rw [h_lhs_pow, h_rhs_pow] at hamgm_pow
  have h_mult : 4 * I_r ^ 2 * U ^ (r + 2) * J ^ (2 / r) ≤
      D * (J ^ (2 / r) * (2 * Real.pi * U ^ r - J)) := by
    have h1 := mul_le_mul_of_nonneg_right h_ineq1 (Real.rpow_nonneg hJ_pos.le (2 / r))
    linarith [h1]
  set C_am : ℝ := (r + 2) / r * ((r + 2) / 2) ^ (2 / r)
  have hC_am_pos : 0 < C_am := by positivity
  have h_bound_J : C_am * (J ^ (2 / r) * (2 * Real.pi * U ^ r - J)) ≤
      (2 * Real.pi) ^ (1 + 2 / r) * U ^ (r + 2) := by
    linarith [hamgm_pow]
  have h_combined : C_am * (4 * I_r ^ 2 * U ^ (r + 2) * J ^ (2 / r)) ≤
      D * ((2 * Real.pi) ^ (1 + 2 / r) * U ^ (r + 2)) := by
    calc C_am * (4 * I_r ^ 2 * U ^ (r + 2) * J ^ (2 / r))
        ≤ C_am * (D * (J ^ (2 / r) * (2 * Real.pi * U ^ r - J))) :=
          mul_le_mul_of_nonneg_left h_mult hC_am_pos.le
      _ = D * (C_am * (J ^ (2 / r) * (2 * Real.pi * U ^ r - J))) := by ring
      _ ≤ D * ((2 * Real.pi) ^ (1 + 2 / r) * U ^ (r + 2)) :=
          mul_le_mul_of_nonneg_left h_bound_J hD_nonneg
  have h_cancel : C_am * (4 * I_r ^ 2) * J ^ (2 / r) ≤ D * (2 * Real.pi) ^ (1 + 2 / r) := by
    have hU_r2 : 0 < U ^ (r + 2) := Real.rpow_pos_of_pos hu_pos _
    have hfac : C_am * (4 * I_r ^ 2 * U ^ (r + 2) * J ^ (2 / r)) =
        (C_am * (4 * I_r ^ 2) * J ^ (2 / r)) * U ^ (r + 2) := by ring
    have hfac2 : D * ((2 * Real.pi) ^ (1 + 2 / r) * U ^ (r + 2)) =
        (D * (2 * Real.pi) ^ (1 + 2 / r)) * U ^ (r + 2) := by ring
    rw [hfac, hfac2] at h_combined
    exact le_of_mul_le_mul_right h_combined hU_r2
  have h_const_eq :
      torresSobolevConst (ENNReal.ofReal r) =
        C_am * (4 * I_r ^ 2) / (2 * Real.pi) ^ (1 + 2 / r) := by
    rw [torresSobolevConst_ofReal hr, hI_r_eq]
    have hpi : 0 < 2 * Real.pi := by positivity
    have h2r_pos : 0 < 2 + r := by positivity
    have h1_pow : (2 * Real.pi) ^ (1 + 2 / r) = (2 * Real.pi) * (2 * Real.pi) ^ (2 / r) := by
      rw [Real.rpow_add hpi, Real.rpow_one]
    have h2_pow : (2 / (2 + r)) ^ (1 - 2 / r) =
        (2 / (2 + r)) * ((r + 2) / 2) ^ (2 / r) := by
      rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div, add_comm r 2]
    dsimp [C_am]
    rw [h1_pow, h2_pow]
    have hr2_ne : r + 2 ≠ 0 := by linarith
    have h2pi_ne : (2 * Real.pi) ^ (2 / r) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hg_ne : Real.Gamma (1 / 2 + 1 / r) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [show r + 2 = 2 + r by ring] at *
    field_simp [hr_pos.ne', hr2_ne, h2pi_ne, hpi_ne, hg_ne]
    ring
  rw [h_const_eq, div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
  exact h_cancel

/-- **1D Wirtinger inequality on `[a, b]` (`b - a ≤ 2π`).** Specialization of
`ODE.torresSobolevConst_mul_rpow_integral_le` at `r = 2`, yielding
`(1 / 4) * ∫ s in a..b, (v s) ^ 2 ≤ ∫ s in a..b, (derivWithin v (Icc a b) s) ^ 2`. -/
theorem quarter_mul_integral_sq_le_integral_derivWithin_sq {a b : ℝ} (hab : a < b)
    (hlen : b - a ≤ 2 * Real.pi) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc a b))
    (hva : v a = 0) (hvb : v b = 0) :
    (1 / 4 : ℝ) * ∫ s in a..b, (v s) ^ 2 ≤ ∫ s in a..b, (derivWithin v (Icc a b) s) ^ 2 := by
  have h := torresSobolevConst_mul_rpow_integral_le hab hlen (by norm_num : (1 : ℝ) ≤ 2) hv hva hvb
  rw [ENNReal.ofReal_ofNat, torresSobolevConst_two, show (2 : ℝ) / 2 = 1 by norm_num,
    Real.rpow_one] at h
  have hcongr : ∫ s in a..b, |v s| ^ (2 : ℝ) = ∫ s in a..b, (v s) ^ 2 := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Real.rpow_two, sq_abs]
  rwa [hcongr] at h

end NagySobolev

end ODE
