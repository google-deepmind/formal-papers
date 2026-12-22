module

public import PaperLib.Analysis.StrongMaximal.DyadicGrid
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import PaperLib.MeasureTheory.Covering.IntervalSubcover
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Jessen–Marcinkiewicz–Zygmund Weak-$L(\log^+ L)^{d-1}$ Inequality for the Strong Maximal Operator

This module proves the classical Jessen–Marcinkiewicz–Zygmund (1935) weak-$L(\log^+ L)^{d-1}$
inequality for `MeasureTheory.strongMaximal` on `Fin d → ℝ` (`1 ≤ d`) under standard Lean axioms,
following the iterated one-dimensional method (Jessen–Marcinkiewicz–Zygmund 1935;
Córdoba–Fefferman 1975):

1. **Orlicz profile `jmzPhi`**: `jmzPhi k t = t * (1 + (log^+ t)^k)` on `ℝ≥0∞` (`jmzPhi k ∞ = ∞`),
   with monotonicity, Borel measurability, `t ≤ jmzPhi k t`, dyadic doubling
   `jmzPhi_two_mul_le`, and rescaling `jmzPhi_div_le_of_one_le`.
2. **One-coordinate uncentered maximal operator (`coordMaximal1D`)**: rational interval
   representation `uncenteredMaximalFunction_real_eq_iSup_rat`, Borel measurability, sharp
   constant-`2` one-dimensional weak-$(1, 1)$ inequality for `TauCeti.uncenteredMaximalFunction`,
   Fubini slice weak-$(1, 1)$, and truncated weak-$(1, 1)$ `measure_ofReal_lt_coordMaximal1D_le`.
3. **Layer-cake $L(\log^+ L)^m$ coordinate propagation**: exact 1D layer-cake formula
   `setLIntegral_jmzPhi_eq` via the fundamental theorem of calculus on `t * (Real.log t) ^ m`,
   upgrading truncated weak-$(1, 1)$ to `setLIntegral_jmzPhi_coordMaximal1D_le`.
4. **Iterated domination and JMZ theorem**: `iteratedCoordMaximal` dominates `strongMaximal`
   pointwise (`strongMaximal_le_iteratedCoordMaximal`), yielding `strongMaximal_weak_logPow` and
   almost-everywhere finiteness `strongMaximal_ae_lt_top_of_lintegral_jmzPhi_lt_top`.

## Main declarations

* `MeasureTheory.jmzPhi`, `MeasureTheory.jmzPhi_def`, `MeasureTheory.jmzPhi_zero`,
  `MeasureTheory.jmzPhi_top`, `MeasureTheory.jmzPhi_ofReal`, `MeasureTheory.jmzPhi_mono`,
  `MeasureTheory.measurable_jmzPhi`, `MeasureTheory.self_le_jmzPhi`,
  `MeasureTheory.jmzPhi_two_mul_le`.
* `MeasureTheory.coordMaximal1D`, `MeasureTheory.coordMaximal1D_def`,
  `MeasureTheory.measurable_coordMaximal1D`,
  `MeasureTheory.mul_measure_lt_uncenteredMaximalFunction_real_le`,
  `MeasureTheory.mul_measure_lt_coordMaximal1D_le`,
  `MeasureTheory.measure_ofReal_lt_coordMaximal1D_le`.
* `MeasureTheory.setLIntegral_jmzPhi_eq`,
  `MeasureTheory.setLIntegral_jmzPhi_coordMaximal1D_le`.
* `MeasureTheory.iteratedCoordMaximal`,
  `MeasureTheory.strongMaximal_le_iteratedCoordMaximal`,
  `MeasureTheory.strongMaximal_weak_logPow`,
  `MeasureTheory.strongMaximal_ae_lt_top_of_lintegral_jmzPhi_lt_top`.

## References

* Moyan Qin, Huoxiong Wu, Qingying Xue, *The limiting weak type behaviors and The lower bound
  for a new weak $L\log L$ type norm of strong maximal operators*, arXiv:2104.03497 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. The Orlicz Profile `jmzPhi` -/

section JmzPhi

/-- The Jessen–Marcinkiewicz–Zygmund Orlicz profile `t * (1 + (log^+ t) ^ k)` on `ℝ≥0∞`,
taking the value `∞` at `t = ∞`. -/
noncomputable def jmzPhi (k : ℕ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t = ∞ then ∞ else t * (1 + ENNReal.ofReal ((max (Real.log t.toReal) 0) ^ k))

theorem jmzPhi_def (k : ℕ) (t : ℝ≥0∞) :
    jmzPhi k t =
      if t = ∞ then ∞ else t * (1 + ENNReal.ofReal ((max (Real.log t.toReal) 0) ^ k)) := by
  rfl

@[simp]
theorem jmzPhi_zero (k : ℕ) : jmzPhi k 0 = 0 := by
  simp [jmzPhi_def]

@[simp]
theorem jmzPhi_top (k : ℕ) : jmzPhi k ⊤ = ⊤ := by
  simp [jmzPhi_def]

/-- Evaluation of `jmzPhi` on nonnegative real inputs `ENNReal.ofReal r`. -/
theorem jmzPhi_ofReal {k : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    jmzPhi k (ENNReal.ofReal r) = ENNReal.ofReal (r * (1 + (max (Real.log r) 0) ^ k)) := by
  rw [jmzPhi_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal hr]
  have hpow : 0 ≤ (max (Real.log r) 0) ^ k := pow_nonneg (le_max_right _ _) k
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hpow, ENNReal.ofReal_mul hr]

/-- Monotonicity of `jmzPhi k` on `ℝ≥0∞`. -/
theorem jmzPhi_mono (k : ℕ) : Monotone (jmzPhi k) := by
  intro a b hab
  by_cases hb : b = ∞
  · simp [hb]
  · have ha : a ≠ ∞ := ne_top_of_le_ne_top hb hab
    rw [jmzPhi_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ha),
      jmzPhi_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with rfl | ha_pos
    · simp
    · have ha_real : 0 < a.toReal := ENNReal.toReal_pos ha_pos.ne' ha
      have hlog : Real.log a.toReal ≤ Real.log b.toReal :=
        Real.log_le_log ha_real (ENNReal.toReal_mono hb hab)
      refine mul_le_mul' hab (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hlog) k

/-- Borel measurability of `jmzPhi k`. -/
@[fun_prop]
theorem measurable_jmzPhi (k : ℕ) : Measurable (jmzPhi k) :=
  (jmzPhi_mono k).measurable

/-- Pointwise lower bound `t ≤ jmzPhi k t`. -/
theorem self_le_jmzPhi (k : ℕ) (t : ℝ≥0∞) : t ≤ jmzPhi k t := by
  by_cases ht : t = ∞
  · simp [ht]
  · rw [jmzPhi_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    exact le_mul_of_one_le_right' le_self_add

private lemma one_add_pow_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    1 + (a + b) ^ k ≤ 2 ^ k * (1 + a ^ k) * (1 + b ^ k) := by
  have hsum : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (pow_nonneg ha k)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (pow_nonneg hb k)
  have hpow : (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) :=
    (pow_le_pow_left₀ (add_nonneg ha hb) hsum k).trans
      ((mul_pow 2 (max a b) k).symm ▸ mul_le_mul_of_nonneg_left hmax (by positivity))
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hprod : 1 + a ^ k + b ^ k ≤ (1 + a ^ k) * (1 + b ^ k) := by
    nlinarith [pow_nonneg ha k, pow_nonneg hb k]
  calc 1 + (a + b) ^ k ≤ 2 ^ k + 2 ^ k * (a ^ k + b ^ k) := add_le_add h2k hpow
    _ = 2 ^ k * (1 + a ^ k + b ^ k) := by ring
    _ ≤ 2 ^ k * ((1 + a ^ k) * (1 + b ^ k)) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 ^ k * (1 + a ^ k) * (1 + b ^ k) := by ring

/-- Doubling inequality for `jmzPhi k`: `jmzPhi k (2 * t)` is bounded by an explicit multiple of
`jmzPhi k t`. -/
theorem jmzPhi_two_mul_le (k : ℕ) (t : ℝ≥0∞) :
    jmzPhi k (2 * t) ≤ ENNReal.ofReal (2 ^ (k + 1) * (1 + (Real.log 2) ^ k)) * jmzPhi k t := by
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hc_pos : 0 < 2 ^ (k + 1) * (1 + (Real.log 2) ^ k) := by positivity
  by_cases ht : t = ∞
  · subst ht
    rw [ENNReal.mul_top (by norm_num), jmzPhi_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht_pos
  · simp
  · set r : ℝ := t.toReal
    have hr : 0 < r := ENNReal.toReal_pos ht_pos.ne' ht
    have ht_eq : t = ENNReal.ofReal r := (ENNReal.ofReal_toReal ht).symm
    have h2t_eq : 2 * t = ENNReal.ofReal (2 * r) := by
      rw [ht_eq, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (by positivity)]
    rw [h2t_eq, jmzPhi_ofReal (by positivity), ht_eq, jmzPhi_ofReal hr.le,
      ← ENNReal.ofReal_mul hc_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmax : max (Real.log (2 * r)) 0 ≤ Real.log 2 + max (Real.log r) 0 := by
      refine max_le ?_ (add_nonneg hlog2 (le_max_right _ _))
      rw [Real.log_mul two_ne_zero hr.ne']; exact add_le_add le_rfl (le_max_left _ _)
    have h1 := (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) hmax k)).trans
      (one_add_pow_add_le hlog2 (le_max_right (Real.log r) 0) k)
    calc 2 * r * (1 + (max (Real.log (2 * r)) 0) ^ k)
        ≤ 2 * r * (2 ^ k * (1 + Real.log 2 ^ k) * (1 + max (Real.log r) 0 ^ k)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 ^ (k + 1) * (1 + Real.log 2 ^ k)) * (r * (1 + max (Real.log r) 0 ^ k)) := by
          rw [pow_succ]; ring

/-- Rescaling bound `jmzPhi k (t / ENNReal.ofReal r) ≤ (ENNReal.ofReal r)⁻¹ * jmzPhi k t`
for `1 ≤ r`. -/
theorem jmzPhi_div_le_of_one_le {k : ℕ} (t : ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    jmzPhi k (t / ENNReal.ofReal r) ≤ (ENNReal.ofReal r)⁻¹ * jmzPhi k t := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  by_cases ht : t = ∞
  · subst ht
    rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, jmzPhi_top,
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht_pos
  · simp
  · set u : ℝ := t.toReal
    have hu : 0 < u := ENNReal.toReal_pos ht_pos.ne' ht
    have ht_eq : t = ENNReal.ofReal u := (ENNReal.ofReal_toReal ht).symm
    have hdiv_eq : t / ENNReal.ofReal r = ENNReal.ofReal (u / r) := by
      rw [ht_eq, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hr_pos,
        ← ENNReal.ofReal_mul hu.le, div_eq_mul_inv]
    rw [hdiv_eq, jmzPhi_ofReal (div_nonneg hu.le hr_pos.le), ht_eq, jmzPhi_ofReal hu.le,
      ← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : Real.log (u / r) ≤ Real.log u :=
      Real.log_le_log (div_pos hu hr_pos) (div_le_self hu.le hr)
    have hpow : (max (Real.log (u / r)) 0) ^ k ≤ (max (Real.log u) 0) ^ k :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hlog) k
    rw [div_eq_mul_inv, mul_assoc, mul_left_comm u r⁻¹]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (by simpa only [div_eq_mul_inv] using hpow)) hu.le)
      (inv_nonneg.mpr hr_pos.le)

end JmzPhi

/-! ### 2. One-Coordinate Uncentered Maximal Operator and Weak-$(1, 1)$ Inequalities -/

section CoordMaximal1D

/-- One-coordinate uncentered Hardy–Littlewood maximal operator acting along coordinate
`i : Fin d` on `Fin d → ℝ` while holding all other coordinates fixed. -/
noncomputable def coordMaximal1D {d : ℕ} {F : Type*} [ENorm F] (i : Fin d)
    (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) : ℝ≥0∞ :=
  TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
    (fun t ↦ f (Function.update x i t)) (x i)

theorem coordMaximal1D_def {d : ℕ} {F : Type*} [ENorm F] (i : Fin d) (f : (Fin d → ℝ) → F)
    (x : Fin d → ℝ) :
    coordMaximal1D i f x =
      TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
        (fun t ↦ f (Function.update x i t)) (x i) := by
  rfl

@[simp]
theorem coordMaximal1D_enorm {d : ℕ} {F : Type*} [ENorm F] (i : Fin d) (f : (Fin d → ℝ) → F) :
    coordMaximal1D i (fun y ↦ ‖f y‖ₑ) = coordMaximal1D i f := by
  ext x; simp [coordMaximal1D_def, TauCeti.uncenteredMaximalFunction_def]

/-- Pointwise monotonicity of `coordMaximal1D`. -/
theorem coordMaximal1D_mono {d : ℕ} {F F' : Type*} [ENorm F] [ENorm F'] (i : Fin d)
    {f : (Fin d → ℝ) → F} {g : (Fin d → ℝ) → F'} (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : Fin d → ℝ) :
    coordMaximal1D i f x ≤ coordMaximal1D i g x :=
  TauCeti.uncenteredMaximalFunction_le fun _ _ hx ↦
    (setLAverage_mono_ae _ (.of_forall fun _ ↦ h _)).trans
      (setLAverage_le_uncenteredMaximalFunction _ _ hx)

/-- Pointwise `L^∞` non-expansiveness for `coordMaximal1D`. -/
theorem coordMaximal1D_le_of_forall_le {d : ℕ} {F : Type*} [ENorm F] (i : Fin d)
    {f : (Fin d → ℝ) → F} {b : ℝ≥0∞} (h : ∀ y, ‖f y‖ₑ ≤ b) (x : Fin d → ℝ) :
    coordMaximal1D i f x ≤ b :=
  TauCeti.uncenteredMaximalFunction_le fun y r _ ↦ by
    refine (setLAverage_mono_ae _ (.of_forall fun _ ↦ h _)).trans ?_
    rw [setLAverage_eq, setLIntegral_const]
    exact ENNReal.div_le_of_le_mul le_rfl

private lemma measurable_update_right {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    Measurable (Function.update x i) :=
  measurable_pi_iff.mpr fun r ↦ by
    by_cases hri : r = i
    · subst hri; simp only [Function.update_self]; exact measurable_id
    · simp only [Function.update_of_ne hri]; exact measurable_const

/-- Positive `ℝ≥0∞`-homogeneity of `coordMaximal1D` for measurable nonnegative functions. -/
theorem coordMaximal1D_const_mul {d : ℕ} (i : Fin d) (c : ℝ≥0∞) {g : (Fin d → ℝ) → ℝ≥0∞}
    (hg : Measurable g) (x : Fin d → ℝ) :
    coordMaximal1D i (fun y ↦ c * g y) x = c * coordMaximal1D i g x := by
  rw [coordMaximal1D_def, coordMaximal1D_def, TauCeti.uncenteredMaximalFunction_def,
    TauCeti.uncenteredMaximalFunction_def, ENNReal.mul_iSup]
  refine iSup_congr fun y ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  simp only [eNorm_eq_self, setLAverage_eq, ENNReal.div_eq_inv_mul]
  have hm : Measurable (fun z : ℝ ↦ g (Function.update x i z)) :=
    hg.comp (measurable_update_right x i)
  rw [lintegral_const_mul c hm, mul_left_comm]

/-- Positive `ℝ≥0∞`-homogeneity of `coordMaximal1D` for finite constants `c ≠ ∞` without
measurability assumptions on `g`. -/
theorem coordMaximal1D_const_mul_of_ne_top {d : ℕ} (i : Fin d) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (g : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    coordMaximal1D i (fun y ↦ c * g y) x = c * coordMaximal1D i g x := by
  rw [coordMaximal1D_def, coordMaximal1D_def, TauCeti.uncenteredMaximalFunction_def,
    TauCeti.uncenteredMaximalFunction_def, ENNReal.mul_iSup]
  refine iSup_congr fun y ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  simp only [eNorm_eq_self, setLAverage_eq, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' c _ hc, mul_left_comm]

/-- Pointwise subadditivity of `coordMaximal1D` on measurable `ℝ≥0∞`-valued functions. -/
theorem coordMaximal1D_add_le {d : ℕ} (i : Fin d) {f g : (Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (x : Fin d → ℝ) :
    coordMaximal1D i (f + g) x ≤ coordMaximal1D i f x + coordMaximal1D i g x := by
  refine TauCeti.uncenteredMaximalFunction_le fun y r hx ↦ ?_
  have hm : Measurable (fun z : ℝ ↦ f (Function.update x i z)) :=
    hf.comp (measurable_update_right x i)
  calc ⨍⁻ z in ball y r, ‖(f + g) (Function.update x i z)‖ₑ ∂volume
      = ⨍⁻ z in ball y r, (f (Function.update x i z) + g (Function.update x i z)) ∂volume := by
        simp [Pi.add_apply]
    _ = ⨍⁻ z in ball y r, f (Function.update x i z) ∂volume +
          ⨍⁻ z in ball y r, g (Function.update x i z) ∂volume := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left hm, ENNReal.add_div]
    _ ≤ coordMaximal1D i f x + coordMaximal1D i g x := by
        have h1 := setLAverage_le_uncenteredMaximalFunction
          (volume : Measure ℝ) (fun t ↦ f (Function.update x i t)) hx
        have h2 := setLAverage_le_uncenteredMaximalFunction
          (volume : Measure ℝ) (fun t ↦ g (Function.update x i t)) hx
        simp only [eNorm_eq_self] at h1 h2
        exact add_le_add h1 h2

/-- Slice evaluation identity for `coordMaximal1D` on `i.insertNth t y`. -/
theorem coordMaximal1D_insertNth {d : ℕ} {F : Type*} [ENorm F] (i : Fin (d + 1))
    (f : (Fin (d + 1) → ℝ) → F) (t : ℝ) (y : Fin d → ℝ) :
    coordMaximal1D i f (i.insertNth t y) =
      TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) (fun s ↦ f (i.insertNth s y)) t := by
  have hupd : ∀ s : ℝ, Function.update (i.insertNth t y) i s =
      Fin.insertNth (α := fun _ ↦ ℝ) i s y := by
    intro s; ext r; by_cases hr : r = i
    · subst hr; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp [Fin.succAbove_ne]
  simp [coordMaximal1D_def, hupd]

/-- **Countable rational interval representation** of the one-dimensional uncentered maximal
function on `(ℝ, volume)`. -/
theorem uncenteredMaximalFunction_real_eq_iSup_rat {F : Type*} [ENorm F] (u : ℝ → F) (y : ℝ) :
    TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) u y =
      ⨆ (q₁ : ℚ) (q₂ : ℚ) (_ : (q₁ : ℝ) < y ∧ y < q₂),
        ⨍⁻ z in Ioo (q₁ : ℝ) q₂, ‖u z‖ₑ ∂volume := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.uncenteredMaximalFunction_le fun c r hy ↦ ?_
    have hr : 0 < r := pos_of_mem_ball hy
    rw [Real.ball_eq_Ioo] at hy ⊢
    refine le_of_forall_lt fun t ht ↦ ?_
    have ht_top : t ≠ ∞ := ne_top_of_lt ht
    have hvol : volume (Ioo (c - r) (c + r)) = ENNReal.ofReal ((c + r) - (c - r)) :=
      Real.volume_Ioo
    rw [setLAverage_eq, hvol] at ht
    have hmul : t * ENNReal.ofReal ((c + r) - (c - r)) <
        ∫⁻ z in Ioo (c - r) (c + r), ‖u z‖ₑ ∂volume := ENNReal.mul_lt_of_lt_div ht
    let V : ℝ → ℝ≥0∞ := fun δ ↦ ENNReal.ofReal ((c + r) - (c - r) + 2 * δ)
    have hV0 : V 0 = ENNReal.ofReal ((c + r) - (c - r)) := by simp [V]
    have hVcont : Continuous V := ENNReal.continuous_ofReal.comp (by fun_prop)
    have htend : Tendsto (fun δ ↦ t * V δ) (𝓝 0) (𝓝 (t * V 0)) :=
      ENNReal.Tendsto.const_mul (hVcont.tendsto 0) (.inr ht_top)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (htend.eventually (isOpen_Iio.mem_nhds (hV0.symm ▸ hmul)))
    set δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    have hδ_lt : t * V δ < ∫⁻ z in Ioo (c - r) (c + r), ‖u z‖ₑ ∂volume :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; exact half_lt_self hε)
    obtain ⟨q₁, _, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self (c - r) hδ)
    obtain ⟨q₂, hq₂_lo, _⟩ := exists_rat_btwn (lt_add_of_pos_right (c + r) hδ)
    have hq₁y : (q₁ : ℝ) < y := hq₁_hi.trans hy.1
    have hyq₂ : y < q₂ := hy.2.trans hq₂_lo
    have hsub : Ioo (c - r) (c + r) ⊆ Ioo (q₁ : ℝ) q₂ := Ioo_subset_Ioo hq₁_hi.le hq₂_lo.le
    have hqvol_pos : 0 < volume (Ioo (q₁ : ℝ) q₂) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hq₁y.trans hyq₂))
    have hqvol_le : volume (Ioo (q₁ : ℝ) q₂) ≤ V δ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hlt_q : t < ⨍⁻ z in Ioo (q₁ : ℝ) q₂, ‖u z‖ₑ ∂volume := by
      rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (.inl hqvol_pos.ne')
        (.inl (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))]
      exact (mul_le_mul_right hqvol_le t).trans_lt (hδ_lt.trans_le (lintegral_mono_set hsub))
    exact hlt_q.trans_le (le_iSup₂_of_le q₁ q₂ (le_iSup (fun _ : (q₁ : ℝ) < y ∧ y < q₂ ↦
      ⨍⁻ z in Ioo (q₁ : ℝ) q₂, ‖u z‖ₑ ∂volume) ⟨hq₁y, hyq₂⟩))
  · refine iSup₂_le fun q₁ q₂ ↦ iSup_le fun hq ↦ ?_
    have heq : Ioo (q₁ : ℝ) q₂ = ball (((q₁ : ℝ) + q₂) / 2) ((q₂ - q₁) / 2) := by
      rw [Real.ball_eq_Ioo]; congr 1 <;> ring
    have hy_mem : y ∈ Ioo (q₁ : ℝ) q₂ := hq
    rw [heq] at hy_mem ⊢
    exact setLAverage_le_uncenteredMaximalFunction (volume : Measure ℝ) u hy_mem

private lemma measurable_uncenteredMaximalFunction_param {α : Type*} [MeasurableSpace α]
    {u : α × ℝ → ℝ≥0∞} (hu : Measurable u) {x₀ : α → ℝ} (hx₀ : Measurable x₀) :
    Measurable fun a ↦ TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
      (fun t ↦ u (a, t)) (x₀ a) := by
  have heq : (fun a ↦ TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
      (fun t ↦ u (a, t)) (x₀ a)) = fun a ↦ ⨆ p : ℚ × ℚ,
      if (p.1 : ℝ) < x₀ a ∧ x₀ a < p.2 then
        ⨍⁻ z in Ioo (p.1 : ℝ) p.2, u (a, z) ∂volume else 0 := by
    ext a; rw [uncenteredMaximalFunction_real_eq_iSup_rat]; simp only [eNorm_eq_self, iSup_prod]
    refine iSup_congr fun q₁ ↦ iSup_congr fun q₂ ↦ ?_
    by_cases h : (q₁ : ℝ) < x₀ a ∧ x₀ a < q₂ <;> simp [h]
  rw [heq]
  refine Measurable.iSup fun p ↦ Measurable.ite (hx₀ measurableSet_Ioo) ?_ measurable_const
  simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
  exact (Measurable.lintegral_prod_right' hu).const_mul _

/-- Borel measurability of `coordMaximal1D i g` when `g` is Borel measurable. -/
@[fun_prop]
theorem measurable_coordMaximal1D {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℝ≥0∞}
    (hg : Measurable g) : Measurable (coordMaximal1D i g) := by
  have hjoint : Measurable fun p : (Fin d → ℝ) × ℝ ↦ g (Function.update p.1 i p.2) :=
    hg.comp (measurable_pi_iff.mpr fun r ↦ by
      by_cases hri : r = i
      · subst hri; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne hri]; exact (measurable_pi_apply r).comp measurable_fst)
  exact measurable_uncenteredMaximalFunction_param hjoint (measurable_pi_apply i)

private lemma sum_setLIntegral_le_lintegral_sum {ι α : Type*} [MeasurableSpace α] (μ : Measure α)
    (G : Finset ι) (I : ι → Set α) (hI : ∀ p ∈ G, MeasurableSet (I p)) (f : α → ℝ≥0∞) :
    ∑ p ∈ G, ∫⁻ z in I p, f z ∂μ ≤ ∫⁻ z, ∑ p ∈ G, (I p).indicator f z ∂μ := by
  classical
  induction G using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hIa := hI a (Finset.mem_insert_self a s)
    calc ∫⁻ z in I a, f z ∂μ + ∑ p ∈ s, ∫⁻ z in I p, f z ∂μ
        ≤ ∫⁻ z, (I a).indicator f z ∂μ + ∫⁻ z, ∑ p ∈ s, (I p).indicator f z ∂μ :=
          add_le_add (lintegral_indicator hIa f).ge
            (ih fun p hp ↦ hI p (Finset.mem_insert_of_mem hp))
      _ ≤ ∫⁻ z, ((I a).indicator f z + ∑ p ∈ s, (I p).indicator f z) ∂μ := le_lintegral_add _ _
      _ = ∫⁻ z, ∑ p ∈ insert a s, (I p).indicator f z ∂μ := by
          refine lintegral_congr fun z ↦ ?_; rw [Finset.sum_insert ha]

/-- **Sharp one-dimensional weak-$(1, 1)$ inequality** for the uncentered Hardy–Littlewood
maximal function on `(ℝ, volume)`, with constant `2` via multiplicity-two interval subcover
pruning. -/
theorem mul_measure_lt_uncenteredMaximalFunction_real_le {F : Type*} [ENorm F] (g : ℝ → F)
    (t : ℝ≥0∞) :
    t * volume {x : ℝ | t < TauCeti.uncenteredMaximalFunction volume g x} ≤
      2 * ∫⁻ x, ‖g x‖ₑ ∂volume := by
  let E : Set ℝ := {x : ℝ | t < TauCeti.uncenteredMaximalFunction volume g x}
  have hE_open : IsOpen E :=
    isOpen_iff_mem_nhds.mpr fun x hx ↦
      TauCeti.lowerSemicontinuous_uncenteredMaximalFunction volume g x t hx
  have hE : MeasurableSet E := hE_open.measurableSet
  rw [hE.measure_eq_iSup_isCompact]
  simp_rw [ENNReal.mul_iSup]
  refine iSup₂_le fun K hKE ↦ iSup_le fun hKc ↦ ?_
  classical
  let J : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | t * volume (Ioo p.1 p.2) ≤ ∫⁻ z in Ioo p.1 p.2, ‖g z‖ₑ ∂volume}
  obtain ⟨F₀, hKF₀⟩ := hKc.elim_finite_subcover (fun p : J ↦ Ioo p.val.1 p.val.2)
    (fun _ ↦ isOpen_Ioo) fun x hxK ↦ by
      obtain ⟨c, r, hx_ball, hlt⟩ := TauCeti.lt_uncenteredMaximalFunction_iff.mp (hKE hxK)
      rw [Real.ball_eq_Ioo] at hx_ball hlt
      rw [setLAverage_eq] at hlt
      exact mem_iUnion.mpr ⟨⟨(c - r, c + r), ENNReal.mul_le_of_le_div hlt.le⟩, hx_ball⟩
  let F : Finset (ℝ × ℝ) := F₀.image Subtype.val
  have hF_mem : ∀ p ∈ F, p ∈ J := fun p hpF ↦ by
    rcases Finset.mem_image.mp hpF with ⟨q, _, rfl⟩; exact q.property
  have hKF : K ⊆ ⋃ p ∈ F, Ioo p.1 p.2 := fun x hxK ↦ by
    rcases mem_iUnion₂.mp (hKF₀ hxK) with ⟨q, hqF₀, hxq⟩
    exact mem_iUnion₂.mpr ⟨q.val, Finset.mem_image_of_mem Subtype.val hqF₀, hxq⟩
  obtain ⟨G, hGF, hG_union, hG_mult⟩ :=
    exists_subset_biUnion_eq_and_card_le_two_Ioo F Prod.fst Prod.snd
  calc t * volume K
      ≤ t * volume (⋃ p ∈ G, Ioo p.1 p.2) :=
        mul_le_mul_right (measure_mono (hG_union.symm ▸ hKF)) t
    _ ≤ t * ∑ p ∈ G, volume (Ioo p.1 p.2) := mul_le_mul_right (measure_biUnion_finset_le G _) t
    _ = ∑ p ∈ G, t * volume (Ioo p.1 p.2) := Finset.mul_sum G _ t
    _ ≤ ∑ p ∈ G, ∫⁻ z in Ioo p.1 p.2, ‖g z‖ₑ ∂volume :=
        Finset.sum_le_sum fun p hpG ↦ hF_mem p (hGF hpG)
    _ ≤ ∫⁻ z, ∑ p ∈ G, (Ioo p.1 p.2).indicator (fun w ↦ ‖g w‖ₑ) z ∂volume :=
        sum_setLIntegral_le_lintegral_sum volume G (fun p ↦ Ioo p.1 p.2)
          (fun _ _ ↦ measurableSet_Ioo) (fun w ↦ ‖g w‖ₑ)
    _ ≤ ∫⁻ z, (2 * ‖g z‖ₑ) ∂volume := lintegral_mono fun z ↦ by
        have hind : ∑ p ∈ G, (Ioo p.1 p.2).indicator (fun w ↦ ‖g w‖ₑ) z =
            (({p ∈ G | z ∈ Ioo p.1 p.2}).card : ℝ≥0∞) * ‖g z‖ₑ := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hz : z ∈ Ioo p.1 p.2 <;> simp [hz]
        rw [hind]; exact mul_le_mul_left (Nat.cast_le.mpr (hG_mult z)) ‖g z‖ₑ
    _ = 2 * ∫⁻ z, ‖g z‖ₑ ∂volume := lintegral_const_mul' 2 _ (by simp)

/-- **Slice weak-$(1, 1)$ inequality** for `coordMaximal1D`. -/
theorem mul_measure_lt_coordMaximal1D_le {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℝ≥0∞}
    (hg : Measurable g) (t : ℝ≥0∞) :
    t * volume {x | t < coordMaximal1D i g x} ≤ 2 * ∫⁻ x, g x ∂volume := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases ht : t = ∞
    · subst ht; simp
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have he : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    let S : Set (Fin (n + 1) → ℝ) := {x | t < coordMaximal1D i g x}
    have hSm : MeasurableSet S :=
      measurableSet_lt measurable_const (measurable_coordMaximal1D i hg)
    have hvol : volume S = ∫⁻ y : Fin n → ℝ,
        volume {s : ℝ | t < TauCeti.uncenteredMaximalFunction volume
          (fun r ↦ g (i.insertNth r y)) s} ∂volume := by
      rw [← he.map_eq, Measure.map_apply e.symm.measurable hSm,
        Measure.prod_apply_symm (e.symm.measurable hSm)]
      refine lintegral_congr fun y ↦ ?_; congr 1; ext s
      have he_eq : e.symm (s, y) = i.insertNth s y := rfl
      change (e.symm (s, y) ∈ S) ↔ _
      simp [S, he_eq, coordMaximal1D_insertNth]
    calc t * volume S
        = ∫⁻ y : Fin n → ℝ,
            t * volume {s : ℝ | t < TauCeti.uncenteredMaximalFunction volume
              (fun r ↦ g (i.insertNth r y)) s} ∂volume := by
          rw [hvol, ← lintegral_const_mul' t _ ht]
      _ ≤ ∫⁻ y : Fin n → ℝ, 2 * ∫⁻ s : ℝ, g (i.insertNth s y) ∂volume ∂volume := by
          refine lintegral_mono fun y ↦ ?_
          simpa only [eNorm_eq_self] using
            mul_measure_lt_uncenteredMaximalFunction_real_le (fun r ↦ g (i.insertNth r y)) t
      _ = 2 * ∫⁻ p : ℝ × (Fin n → ℝ), g (e.symm p) ∂(volume.prod volume) := by
          rw [lintegral_const_mul' 2 _ (by simp),
            lintegral_prod_symm (fun p : ℝ × (Fin n → ℝ) ↦ g (e.symm p))
              (hg.comp e.symm.measurable).aemeasurable]
          rfl
      _ = 2 * ∫⁻ x, g x ∂volume := by
          congr 1; exact he.lintegral_comp_emb e.symm.measurableEmbedding g

/-- **Truncated weak-$(1, 1)$ inequality** for `coordMaximal1D`. -/
theorem measure_ofReal_lt_coordMaximal1D_le {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℝ≥0∞}
    (hg : Measurable g) {r : ℝ} (hr : 0 < r) :
    volume {x | ENNReal.ofReal r < coordMaximal1D i g x} ≤
      ENNReal.ofReal (4 / r) * ∫⁻ x in {x | ENNReal.ofReal (r / 2) < g x}, g x ∂volume := by
  set S : Set (Fin d → ℝ) := {x | ENNReal.ofReal (r / 2) < g x}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hg
  have hsub : {x | ENNReal.ofReal r < coordMaximal1D i g x} ⊆
      {x | ENNReal.ofReal (r / 2) < coordMaximal1D i (S.indicator g) x} := fun x hx ↦ by
    have hle_sum : ∀ y, ‖g y‖ₑ ≤ ‖(S.indicator g + Sᶜ.indicator g) y‖ₑ := fun y ↦ by
      by_cases hy : y ∈ S <;> simp [Pi.add_apply, hy]
    have hlow : ∀ y, ‖Sᶜ.indicator g y‖ₑ ≤ ENNReal.ofReal (r / 2) := fun y ↦ by
      by_cases hy : y ∈ S
      · simp [hy]
      · simp only [eNorm_eq_self, Set.indicator_of_mem (mem_compl hy)]; exact not_lt.mp hy
    have hmono : coordMaximal1D i g x ≤
        coordMaximal1D i (S.indicator g) x + ENNReal.ofReal (r / 2) :=
      (coordMaximal1D_mono i hle_sum x).trans
        ((coordMaximal1D_add_le i (hg.indicator hSm) x).trans
          (add_le_add le_rfl (coordMaximal1D_le_of_forall_le i hlow x)))
    have hr_split : ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp
      ((hr_split.symm ▸ hx).trans_le hmono)
  have hweak := mul_measure_lt_coordMaximal1D_le i (hg.indicator hSm) (ENNReal.ofReal (r / 2))
  have hr2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (r / 2) := ENNReal.ofReal_pos.mpr (half_pos hr)
  rw [mul_comm] at hweak
  have hdiv := (ENNReal.le_div_iff_mul_le (.inl hr2_pos.ne') (.inl ENNReal.ofReal_ne_top)).mpr
    ((mul_le_mul_left (measure_mono hsub) _).trans hweak)
  refine hdiv.trans_eq ?_
  rw [lintegral_indicator hSm g, ENNReal.div_eq_inv_mul, mul_left_comm, ← mul_assoc,
    ← ENNReal.ofReal_inv_of_pos (half_pos hr), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

end CoordMaximal1D

/-! ### 3. Layer-Cake Representation and $L(\log^+ L)^m$ Coordinate Propagation -/

section LayerCake

private noncomputable def jmzWeight (m : ℕ) (t : ℝ) : ℝ :=
  1 + (Real.log t) ^ m + (m : ℝ) * (Real.log t) ^ (m - 1)

private lemma one_le_jmzWeight_of_one_le (m : ℕ) {t : ℝ} (ht : 1 ≤ t) : 1 ≤ jmzWeight m t := by
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  unfold jmzWeight
  linarith [pow_nonneg hlog m, mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hlog (m - 1))]

private lemma continuousOn_jmzWeight (m : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (jmzWeight m) (Icc a b) := by
  unfold jmzWeight
  have hlog : ContinuousOn Real.log (Icc a b) :=
    Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (ha.trans_le hx.1)
  exact (continuousOn_const.add (hlog.pow m)).add (continuousOn_const.mul (hlog.pow (m - 1)))

private lemma hasDerivAt_jmzAntideriv (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s + s * (Real.log s) ^ m) (jmzWeight m t) t := by
  cases m with
  | zero =>
    have h2 : HasDerivAt (fun s : ℝ ↦ s + s * (Real.log s) ^ 0) (1 + 1) t := by
      simpa using (hasDerivAt_id' t).fun_add (hasDerivAt_id' t)
    exact h2.congr_deriv (by simp [jmzWeight])
  | succ k =>
    have hsum := (hasDerivAt_id' t).fun_add
      ((hasDerivAt_id' t).fun_mul ((Real.hasDerivAt_log ht).fun_pow (k + 1)))
    refine hsum.congr_deriv ?_
    unfold jmzWeight
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, one_mul]
    field_simp [ht]
    ring

private lemma setLIntegral_jmzWeight_Ioo (m : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ∫⁻ t in Ioo (1 : ℝ) u, ENNReal.ofReal (jmzWeight m t) ∂volume =
      ENNReal.ofReal (u + u * (Real.log u) ^ m - (1 + (0 : ℝ) ^ m)) := by
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) u,
      HasDerivAt (fun s : ℝ ↦ s + s * (Real.log s) ^ m) (jmzWeight m t) t := fun t ht ↦
    hasDerivAt_jmzAntideriv m (by rw [uIcc_of_le hu] at ht; linarith [ht.1])
  have hint : IntervalIntegrable (jmzWeight m) volume 1 u :=
    (continuousOn_jmzWeight m zero_lt_one).intervalIntegrable_of_Icc hu
  have hioc : IntegrableOn (jmzWeight m) (Ioc 1 u) volume :=
    ((continuousOn_jmzWeight m zero_lt_one).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : ∀ᵐ t ∂volume.restrict (Ioc 1 u), 0 ≤ jmzWeight m t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact .of_forall fun t ht ↦ zero_le_one.trans (one_le_jmzWeight_of_one_le m ht.1.le)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hioc hnn,
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_one, one_mul]

private lemma indicator_jmzPhi_eq (m : ℕ) (z : ℝ≥0∞) :
    ({z' : ℝ≥0∞ | 1 < z'}.indicator (jmzPhi m)) z =
      ({z' : ℝ≥0∞ | 1 < z'}.indicator (fun _ ↦ jmzPhi m 1)) z +
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (jmzWeight m t) *
          ({z' : ℝ≥0∞ | ENNReal.ofReal t < z'}.indicator (fun _ ↦ (1 : ℝ≥0∞))) z ∂volume := by
  by_cases hz1 : 1 < z
  · by_cases hz_top : z = ∞
    · subst hz_top
      have hinf : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (jmzWeight m t) *
          ({z' : ℝ≥0∞ | ENNReal.ofReal t < z'}.indicator (fun _ ↦ (1 : ℝ≥0∞))) ⊤
          ∂volume = ∞ := by
        rw [← top_le_iff]
        calc (∞ : ℝ≥0∞) = ∫⁻ _ in Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂volume := by
              rw [setLIntegral_one, Real.volume_Ioi]
          _ ≤ _ := setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦ by
              have hmem : (⊤ : ℝ≥0∞) ∈ {z' : ℝ≥0∞ | ENNReal.ofReal t < z'} := ENNReal.ofReal_lt_top
              rw [Set.indicator_of_mem hmem, mul_one]
              exact ENNReal.one_le_ofReal.mpr (one_le_jmzWeight_of_one_le m ht.le))
      rw [Set.indicator_of_mem hz1, Set.indicator_of_mem hz1, jmzPhi_top, hinf, add_top]
    · set u : ℝ := z.toReal
      have hz_eq : z = ENNReal.ofReal u := (ENNReal.ofReal_toReal hz_top).symm
      have hu : 1 < u := by
        rwa [hz_eq, ← ENNReal.ofReal_one,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at hz1
      have hlog : 0 ≤ Real.log u := Real.log_nonneg hu.le
      have hlhs : ({z' : ℝ≥0∞ | 1 < z'}.indicator (jmzPhi m)) z =
          ENNReal.ofReal (u + u * (Real.log u) ^ m) := by
        rw [Set.indicator_of_mem hz1, hz_eq, jmzPhi_ofReal (zero_le_one.trans hu.le),
          max_eq_left hlog]
        congr 1; ring
      have hterm1 : ({z' : ℝ≥0∞ | 1 < z'}.indicator (fun _ ↦ jmzPhi m 1)) z =
          ENNReal.ofReal (1 + (0 : ℝ) ^ m) := by
        rw [Set.indicator_of_mem hz1, ← ENNReal.ofReal_one, jmzPhi_ofReal zero_le_one,
          Real.log_one, max_self, one_mul]
      have hterm2 : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (jmzWeight m t) *
          ({z' : ℝ≥0∞ | ENNReal.ofReal t < z'}.indicator (fun _ ↦ (1 : ℝ≥0∞))) z ∂volume =
          ∫⁻ t in Ioo (1 : ℝ) u, ENNReal.ofReal (jmzWeight m t) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht1 : 1 < t
        · by_cases htu : t < u
          · have hlt : ENNReal.ofReal t < z :=
              hz_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hu)).mpr htu
            simp [ht1, htu, hlt]
          · have hnlt : ¬ ENNReal.ofReal t < z := by
              rw [hz_eq, ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hu)]; exact htu
            simp [ht1, htu, hnlt]
        · simp [ht1]
      have hdiff_nn : 0 ≤ u + u * (Real.log u) ^ m - (1 + (0 : ℝ) ^ m) := by
        cases m with
        | zero => simp; linarith
        | succ k => simp; nlinarith [pow_nonneg hlog (k + 1)]
      rw [hlhs, hterm1, hterm2, setLIntegral_jmzWeight_Ioo m hu.le,
        ← ENNReal.ofReal_add (by positivity) hdiff_nn]
      congr 1; ring
  · have hzero : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (jmzWeight m t) *
        ({z' : ℝ≥0∞ | ENNReal.ofReal t < z'}.indicator (fun _ ↦ (1 : ℝ≥0∞))) z ∂volume = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_), lintegral_zero]
      have hnlt : ¬ ENNReal.ofReal t < z := fun h ↦ hz1 <|
        (ENNReal.ofReal_one ▸
          (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans ht)).mpr ht).trans h
      simp [hnlt]
    simp [hz1, hzero]

/-- **Exact layer-cake integral identity** for `jmzPhi m` on `{x | 1 < u x}`. -/
theorem setLIntegral_jmzPhi_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    (m : ℕ) {u : α → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x in {x | 1 < u x}, jmzPhi m (u x) ∂μ =
      jmzPhi m 1 * μ {x | 1 < u x} +
        ∫⁻ t in Ioi (1 : ℝ),
          ENNReal.ofReal (1 + (Real.log t) ^ m + (m : ℝ) * (Real.log t) ^ (m - 1)) *
            μ {x | ENNReal.ofReal t < u x} ∂volume := by
  have hset : MeasurableSet {x : α | 1 < u x} := measurableSet_lt measurable_const hu
  have hind_pt : ∀ x, {x' : α | 1 < u x'}.indicator (fun y ↦ jmzPhi m (u y)) x =
      {z : ℝ≥0∞ | 1 < z}.indicator (jmzPhi m) (u x) := fun x ↦ by
    by_cases hx : 1 < u x <;> simp [hx]
  have hjoint : Measurable fun p : α × ℝ ↦ ENNReal.ofReal (jmzWeight m p.2) *
      ({z : ℝ≥0∞ | ENNReal.ofReal p.2 < z}.indicator (fun _ ↦ (1 : ℝ≥0∞))) (u p.1) := by
    have hm1 : Measurable fun p : α × ℝ ↦ ENNReal.ofReal (jmzWeight m p.2) :=
      ENNReal.measurable_ofReal.comp <| by
        unfold jmzWeight
        exact ((measurable_const.add (Real.measurable_log.pow_const m)).add
          (measurable_const.mul (Real.measurable_log.pow_const (m - 1)))).comp measurable_snd
    have hm2 : MeasurableSet {p : α × ℝ | ENNReal.ofReal p.2 < u p.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hu.comp measurable_fst)
    have heq : (fun p : α × ℝ ↦
        ({z : ℝ≥0∞ | ENNReal.ofReal p.2 < z}.indicator (fun _ ↦ (1 : ℝ≥0∞))) (u p.1)) =
        {p : α × ℝ | ENNReal.ofReal p.2 < u p.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext p; by_cases hp : ENNReal.ofReal p.2 < u p.1 <;> simp [hp]
    exact hm1.mul (heq ▸ measurable_const.indicator hm2)
  rw [← lintegral_indicator hset]
  simp_rw [hind_pt, indicator_jmzPhi_eq]
  have hterm1_meas : Measurable fun x : α ↦
      {z : ℝ≥0∞ | 1 < z}.indicator (fun _ ↦ jmzPhi m 1) (u x) :=
    (measurable_const.indicator (measurableSet_lt measurable_const measurable_id)).comp hu
  rw [lintegral_add_left hterm1_meas]
  congr 1
  · have heq1 : (fun x : α ↦ {z : ℝ≥0∞ | 1 < z}.indicator (fun _ ↦ jmzPhi m 1) (u x)) =
        {x : α | 1 < u x}.indicator (fun _ ↦ jmzPhi m 1) := by
      ext x; by_cases hx : 1 < u x <;> simp [hx]
    rw [heq1, lintegral_indicator hset, setLIntegral_const]
  · rw [lintegral_lintegral_swap hjoint.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
    have htm : MeasurableSet {x : α | ENNReal.ofReal t < u x} :=
      measurableSet_lt measurable_const hu
    have heqt : ∀ x : α,
        ({z : ℝ≥0∞ | ENNReal.ofReal t < z}.indicator (fun _ ↦ (1 : ℝ≥0∞))) (u x) =
        {x : α | ENNReal.ofReal t < u x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
      by_cases hx : ENNReal.ofReal t < u x <;> simp [hx]
    simp_rw [heqt]
    rw [lintegral_const_mul _ (measurable_const.indicator htm), lintegral_indicator htm,
      setLIntegral_one]
    rfl

private noncomputable def jmzWeightDivAntideriv : ℕ → ℝ → ℝ
  | 0, s => 2 * Real.log s
  | k + 1, s => Real.log s + (Real.log s) ^ (k + 2) / ((k + 2 : ℕ) : ℝ) + (Real.log s) ^ (k + 1)

private lemma hasDerivAt_jmzWeightDivAntideriv (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (jmzWeightDivAntideriv m) (jmzWeight m t / t) t := by
  cases m with
  | zero =>
    have h : HasDerivAt (jmzWeightDivAntideriv 0) (2 * t⁻¹) t :=
      (Real.hasDerivAt_log ht).const_mul 2
    exact h.congr_deriv (by unfold jmzWeight; simp [div_eq_mul_inv]; norm_num)
  | succ k =>
    have hd : HasDerivAt (jmzWeightDivAntideriv (k + 1))
        (t⁻¹ + ((k + 2 : ℕ) : ℝ) * (Real.log t) ^ (k + 1) * t⁻¹ / ((k + 2 : ℕ) : ℝ) +
          ((k + 1 : ℕ) : ℝ) * (Real.log t) ^ k * t⁻¹) t := by
      have hd0 := ((Real.hasDerivAt_log ht).fun_add
        (((Real.hasDerivAt_log ht).fun_pow (k + 2)).div_const ((k + 2 : ℕ) : ℝ))).fun_add
        ((Real.hasDerivAt_log ht).fun_pow (k + 1))
      simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at hd0
      exact hd0
    refine hd.congr_deriv ?_
    unfold jmzWeight
    simp only [Nat.add_sub_cancel]
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [ht, hk2]

private lemma setLIntegral_jmzWeight_div_Ioo_le (m : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ∫⁻ t in Ioo (1 : ℝ) u, ENNReal.ofReal (4 * jmzWeight m t / t) ∂volume ≤
      ENNReal.ofReal (12 * (1 + (Real.log u) ^ (m + 1))) := by
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) u, HasDerivAt (jmzWeightDivAntideriv m) (jmzWeight m t / t) t :=
    fun t ht ↦ hasDerivAt_jmzWeightDivAntideriv m (by rw [uIcc_of_le hu] at ht; linarith [ht.1])
  have hcont : ContinuousOn (fun t ↦ jmzWeight m t / t) (Icc 1 u) :=
    (continuousOn_jmzWeight m zero_lt_one).div continuousOn_id
      fun t ht ↦ ne_of_gt (zero_lt_one.trans_le ht.1)
  have hint : IntervalIntegrable (fun t ↦ jmzWeight m t / t) volume 1 u :=
    hcont.intervalIntegrable_of_Icc hu
  have hbound_int : ∫ t in (1 : ℝ)..u, jmzWeight m t / t ≤ 3 * (1 + (Real.log u) ^ (m + 1)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hG1 : jmzWeightDivAntideriv m 1 = 0 := by
      cases m <;> simp [jmzWeightDivAntideriv]
    rw [hG1, sub_zero]
    set L : ℝ := Real.log u
    have hL : 0 ≤ L := Real.log_nonneg hu
    have hpow_le : ∀ j ≤ m + 1, L ^ j ≤ 1 + L ^ (m + 1) := fun j hj ↦ by
      rcases le_or_gt L 1 with hL1 | hL1
      · exact (pow_le_one₀ hL hL1).trans (le_add_of_nonneg_right (pow_nonneg hL _))
      · exact (pow_le_pow_right₀ hL1.le hj).trans (le_add_of_nonneg_left zero_le_one)
    cases m with
    | zero =>
      simp only [jmzWeightDivAntideriv, zero_add, pow_one]
      have hL1 : L ≤ 1 + L := by linarith
      linarith
    | succ k =>
      simp only [jmzWeightDivAntideriv]
      have hL1 : L ≤ 1 + L ^ (k + 2) := by simpa using hpow_le 1 (by omega)
      have hLk : L ^ (k + 1) ≤ 1 + L ^ (k + 2) := hpow_le (k + 1) (by omega)
      have hdiv : L ^ (k + 2) / ((k + 2 : ℕ) : ℝ) ≤ L ^ (k + 2) :=
        div_le_self (pow_nonneg hL _) (by norm_cast; omega)
      linarith
  have hioc : IntegrableOn (fun t ↦ 4 * jmzWeight m t / t) (Ioc 1 u) volume :=
    ((continuousOn_const.mul (continuousOn_jmzWeight m zero_lt_one)).div continuousOn_id
      fun t ht ↦ ne_of_gt (zero_lt_one.trans_le ht.1)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hnn : ∀ᵐ t ∂volume.restrict (Ioc 1 u), 0 ≤ 4 * jmzWeight m t / t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact .of_forall fun t ht ↦ div_nonneg (mul_nonneg (by norm_num)
      (zero_le_one.trans (one_le_jmzWeight_of_one_le m ht.1.le))) (zero_le_one.trans ht.1.le)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hioc hnn,
    ← intervalIntegral.integral_of_le hu,
    show (fun t ↦ 4 * jmzWeight m t / t) = fun t ↦ 4 * (jmzWeight m t / t) by ext t; ring,
    intervalIntegral.integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Layer-cake $L(\log^+ L)^m$ coordinate propagation**: if `g` is Borel measurable on
`Fin d → ℝ`, then integrating `jmzPhi m (coordMaximal1D i g)` over `{1 < coordMaximal1D i g}`
is controlled by integrating `jmzPhi (m + 1) g` over `{ENNReal.ofReal (1 / 2) < g}`. -/
theorem setLIntegral_jmzPhi_coordMaximal1D_le (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ≥0∞), Measurable g →
      ∫⁻ x in {x | 1 < coordMaximal1D i g x}, jmzPhi m (coordMaximal1D i g x) ∂volume ≤
        ENNReal.ofReal C *
          ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, jmzPhi (m + 1) (g x) ∂volume := by
  set C₁ : ℝ := 12 * 2 ^ (m + 1) * (1 + (Real.log 2) ^ (m + 1))
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨8 + C₁, by positivity, fun {d} i g hg ↦ ?_⟩
  have hM : Measurable (coordMaximal1D i g) := measurable_coordMaximal1D i hg
  have hS_half : MeasurableSet {x : Fin d → ℝ | ENNReal.ofReal (1 / 2) < g x} :=
    measurableSet_lt measurable_const hg
  rw [setLIntegral_jmzPhi_eq m hM]
  have hbound1 : jmzPhi m 1 * volume {x | 1 < coordMaximal1D i g x} ≤
      ENNReal.ofReal 8 *
        ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, jmzPhi (m + 1) (g x) ∂volume := by
    have hphi1 : jmzPhi m 1 ≤ 2 := by
      rw [← ENNReal.ofReal_one, jmzPhi_ofReal zero_le_one, Real.log_one, max_self,
        ← ENNReal.ofReal_ofNat]
      refine ENNReal.ofReal_le_ofReal ?_
      cases m <;> norm_num
    have hweak1 : volume {x | 1 < coordMaximal1D i g x} ≤
        ENNReal.ofReal 4 * ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, g x ∂volume := by
      simpa using measure_ofReal_lt_coordMaximal1D_le i hg zero_lt_one
    have hle_phi : ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, g x ∂volume ≤
        ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, jmzPhi (m + 1) (g x) ∂volume :=
      setLIntegral_mono' hS_half fun x _ ↦ self_le_jmzPhi (m + 1) (g x)
    calc jmzPhi m 1 * volume {x | 1 < coordMaximal1D i g x}
        ≤ 2 * (ENNReal.ofReal 4 * ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, g x ∂volume) :=
          mul_le_mul' hphi1 hweak1
      _ = ENNReal.ofReal 8 * ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, g x ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul_right hle_phi _
  have hjoint2 : Measurable fun p : ℝ × (Fin d → ℝ) ↦
      ENNReal.ofReal (4 * jmzWeight m p.1 / p.1) *
        ({x : Fin d → ℝ | ENNReal.ofReal (p.1 / 2) < g x}.indicator g) p.2 := by
    have hm1 : Measurable fun p : ℝ × (Fin d → ℝ) ↦
        ENNReal.ofReal (4 * jmzWeight m p.1 / p.1) := by
      unfold jmzWeight
      exact ENNReal.measurable_ofReal.comp
        (((measurable_const.mul ((measurable_const.add (Real.measurable_log.pow_const m)).add
          (measurable_const.mul (Real.measurable_log.pow_const (m - 1))))).div
          measurable_id).comp measurable_fst)
    have hm2 : MeasurableSet {p : ℝ × (Fin d → ℝ) | ENNReal.ofReal (p.1 / 2) < g p.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_fst.div_const 2))
        (hg.comp measurable_snd)
    have hm_ind : Measurable fun p : ℝ × (Fin d → ℝ) ↦
        ({x : Fin d → ℝ | ENNReal.ofReal (p.1 / 2) < g x}.indicator g) p.2 := by
      have heq : (fun p : ℝ × (Fin d → ℝ) ↦
          ({x : Fin d → ℝ | ENNReal.ofReal (p.1 / 2) < g x}.indicator g) p.2) =
          {p : ℝ × (Fin d → ℝ) | ENNReal.ofReal (p.1 / 2) < g p.2}.indicator (g ∘ Prod.snd) := by
        ext p; by_cases hp : ENNReal.ofReal (p.1 / 2) < g p.2 <;> simp [hp]
      exact heq ▸ (hg.comp measurable_snd).indicator hm2
    exact hm1.mul hm_ind
  have hbound2 : ∫⁻ t in Ioi (1 : ℝ),
        ENNReal.ofReal (jmzWeight m t) * volume {x | ENNReal.ofReal t < coordMaximal1D i g x}
        ∂volume ≤
      ENNReal.ofReal C₁ *
        ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, jmzPhi (m + 1) (g x) ∂volume := by
    calc ∫⁻ t in Ioi (1 : ℝ),
          ENNReal.ofReal (jmzWeight m t) * volume {x | ENNReal.ofReal t < coordMaximal1D i g x}
          ∂volume
        ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (jmzWeight m t) *
            (ENNReal.ofReal (4 / t) *
              ∫⁻ x in {x | ENNReal.ofReal (t / 2) < g x}, g x ∂volume) ∂volume :=
          setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦
            mul_le_mul_right (measure_ofReal_lt_coordMaximal1D_le i hg (zero_lt_one.trans ht)) _)
      _ = ∫⁻ t in Ioi (1 : ℝ), ∫⁻ x, ENNReal.ofReal (4 * jmzWeight m t / t) *
            ({x' | ENNReal.ofReal (t / 2) < g x'}.indicator g) x ∂volume ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            have hw_nn : 0 ≤ jmzWeight m t :=
              zero_le_one.trans (one_le_jmzWeight_of_one_le m ht.le)
            have htm : MeasurableSet {x : Fin d → ℝ | ENNReal.ofReal (t / 2) < g x} :=
              measurableSet_lt measurable_const hg
            rw [← mul_assoc, ← ENNReal.ofReal_mul hw_nn,
              show jmzWeight m t * (4 / t) = 4 * jmzWeight m t / t by ring,
              ← lintegral_indicator htm g, ← lintegral_const_mul _ (hg.indicator htm)]
      _ = ∫⁻ x, ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (4 * jmzWeight m t / t) *
            ({x' | ENNReal.ofReal (t / 2) < g x'}.indicator g) x ∂volume ∂volume :=
          lintegral_lintegral_swap hjoint2.aemeasurable
      _ ≤ ∫⁻ x, ({x' : Fin d → ℝ | ENNReal.ofReal (1 / 2) < g x'}.indicator
            (fun y ↦ ENNReal.ofReal C₁ * jmzPhi (m + 1) (g y))) x ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hgx : ENNReal.ofReal (1 / 2) < g x
          · rw [Set.indicator_of_mem hgx]
            by_cases hx_top : g x = ∞
            · rw [hx_top, jmzPhi_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₁_pos).ne']
              exact le_top
            · set u : ℝ := (g x).toReal
              have hgx_eq : g x = ENNReal.ofReal u := (ENNReal.ofReal_toReal hx_top).symm
              have h2u : 1 < 2 * u := by
                have : 1 / 2 < u := by
                  rwa [hgx_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)] at hgx
                linarith
              have hinner : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (4 * jmzWeight m t / t) *
                  ({x' | ENNReal.ofReal (t / 2) < g x'}.indicator g) x ∂volume =
                  g x * ∫⁻ t in Ioo 1 (2 * u),
                    ENNReal.ofReal (4 * jmzWeight m t / t) ∂volume := by
                have heq_t : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (4 * jmzWeight m t / t) *
                    ({x' | ENNReal.ofReal (t / 2) < g x'}.indicator g) x ∂volume =
                    ∫⁻ t in Ioo 1 (2 * u),
                      ENNReal.ofReal (4 * jmzWeight m t / t) * g x ∂volume := by
                  rw [← lintegral_indicator measurableSet_Ioi,
                    ← lintegral_indicator measurableSet_Ioo]
                  refine lintegral_congr fun t ↦ ?_
                  by_cases ht1 : 1 < t
                  · by_cases htu : t < 2 * u
                    · have hlt : ENNReal.ofReal (t / 2) < g x := by
                        rw [hgx_eq, ENNReal.ofReal_lt_ofReal_iff (by linarith)]; linarith
                      simp [ht1, htu, hlt]
                    · have hnlt : ¬ ENNReal.ofReal (t / 2) < g x := by
                        rw [hgx_eq, ENNReal.ofReal_lt_ofReal_iff (by linarith)]; linarith
                      simp [ht1, htu, hnlt]
                  · simp [ht1]
                rw [heq_t, ← lintegral_const_mul' (g x) _ hx_top]
                exact lintegral_congr fun t ↦ mul_comm _ _
              have hlog2u : 1 + (Real.log (2 * u)) ^ (m + 1) ≤
                  2 ^ (m + 1) * (1 + Real.log 2 ^ (m + 1)) *
                    (1 + max (Real.log u) 0 ^ (m + 1)) := by
                have hmax_log : Real.log (2 * u) ≤ Real.log 2 + max (Real.log u) 0 := by
                  rw [Real.log_mul two_ne_zero (by linarith)]
                  exact add_le_add le_rfl (le_max_left _ _)
                exact (add_le_add le_rfl (pow_le_pow_left₀ (Real.log_nonneg h2u.le)
                  hmax_log (m + 1))).trans
                  (one_add_pow_add_le hlog2 (le_max_right (Real.log u) 0) (m + 1))
              rw [hinner]
              calc g x * ∫⁻ t in Ioo 1 (2 * u), ENNReal.ofReal (4 * jmzWeight m t / t) ∂volume
                  ≤ g x * ENNReal.ofReal (12 * (1 + (Real.log (2 * u)) ^ (m + 1))) :=
                    mul_le_mul_right (setLIntegral_jmzWeight_div_Ioo_le m h2u.le) _
                _ ≤ ENNReal.ofReal u *
                      ENNReal.ofReal (C₁ * (1 + (max (Real.log u) 0) ^ (m + 1))) := by
                    rw [hgx_eq]
                    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
                    exact (mul_le_mul_of_nonneg_left hlog2u (by norm_num)).trans_eq
                      (by dsimp [C₁]; ring)
                _ = ENNReal.ofReal C₁ * jmzPhi (m + 1) (g x) := by
                    rw [hgx_eq, jmzPhi_ofReal (by linarith), ← ENNReal.ofReal_mul (by positivity),
                      ← ENNReal.ofReal_mul hC₁_pos.le]
                    congr 1; ring
          · rw [Set.indicator_of_notMem hgx,
              setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_), lintegral_zero]
            have hnlt : ¬ ENNReal.ofReal (t / 2) < g x := fun h ↦ hgx <|
              ((ENNReal.ofReal_lt_ofReal_iff (half_pos (zero_lt_one.trans ht))).mpr
                (div_lt_div_of_pos_right ht zero_lt_two)).trans h
            simp [hnlt]
      _ = ENNReal.ofReal C₁ *
            ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, jmzPhi (m + 1) (g x) ∂volume := by
          rw [lintegral_indicator hS_half]
          exact lintegral_const_mul (ENNReal.ofReal C₁)
            (show Measurable fun x ↦ jmzPhi (m + 1) (g x) from
              (measurable_jmzPhi (m + 1)).comp hg)
  calc jmzPhi m 1 * volume {x | 1 < coordMaximal1D i g x} +
        ∫⁻ t in Ioi (1 : ℝ),
          ENNReal.ofReal (jmzWeight m t) * volume {x | ENNReal.ofReal t < coordMaximal1D i g x}
          ∂volume
      ≤ ENNReal.ofReal 8 *
            ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, jmzPhi (m + 1) (g x) ∂volume +
          ENNReal.ofReal C₁ *
            ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, jmzPhi (m + 1) (g x) ∂volume :=
        add_le_add hbound1 hbound2
    _ = ENNReal.ofReal (8 + C₁) *
          ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < g x}, jmzPhi (m + 1) (g x) ∂volume := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) hC₁_pos.le]

end LayerCake

/-! ### 4. Iterated Domination and the Jessen–Marcinkiewicz–Zygmund Theorem -/

section WeakOrliczMain

/-- Iterated one-coordinate uncentered maximal operator on `Fin d → ℝ`, defined recursively in
`d : ℕ` by applying `coordMaximal1D 0` to the `(d - 1)`-dimensional iterated maximal operator on
tail slices. -/
noncomputable def iteratedCoordMaximal :
    ∀ {d : ℕ}, ((Fin d → ℝ) → ℝ≥0∞) → ((Fin d → ℝ) → ℝ≥0∞)
  | 0, g, x => g x
  | _ + 1, g, x =>
      coordMaximal1D 0
        (fun y ↦ iteratedCoordMaximal (fun z ↦ g (Fin.cons (y 0) z)) (Fin.tail y)) x

@[simp]
theorem iteratedCoordMaximal_zero (g : (Fin 0 → ℝ) → ℝ≥0∞) (x : Fin 0 → ℝ) :
    iteratedCoordMaximal g x = g x := by rfl

theorem iteratedCoordMaximal_succ {d : ℕ} (g : (Fin (d + 1) → ℝ) → ℝ≥0∞)
    (x : Fin (d + 1) → ℝ) :
    iteratedCoordMaximal g x =
      coordMaximal1D 0
        (fun y ↦ iteratedCoordMaximal (fun z ↦ g (Fin.cons (y 0) z)) (Fin.tail y)) x := by
  rfl

/-- Pointwise monotonicity of `iteratedCoordMaximal`. -/
theorem iteratedCoordMaximal_mono :
    ∀ {d : ℕ} {f g : (Fin d → ℝ) → ℝ≥0∞},
      (∀ y, f y ≤ g y) → ∀ x, iteratedCoordMaximal f x ≤ iteratedCoordMaximal g x
  | 0, _, _, h, x => h x
  | _ + 1, _, _, h, x =>
      coordMaximal1D_mono 0 (fun _ ↦ iteratedCoordMaximal_mono (fun _ ↦ h _) _) x

private def piHeadTailEquiv (d : ℕ) : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun j : Fin d ↦ measurable_pi_apply j.succ)
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦
      Fin.cases measurable_fst (fun j : Fin d ↦ (measurable_pi_apply j).comp measurable_snd) i

private lemma volume_preserving_piHeadTailEquiv (d : ℕ) :
    MeasurePreserving (piHeadTailEquiv d) volume volume := by
  have heq : (piHeadTailEquiv d : (Fin (d + 1) → ℝ) → ℝ × (Fin d → ℝ)) =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0 := by
    ext x <;> rfl
  simpa only [heq] using volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0

private lemma update_zero_eq_cons {d : ℕ} (x : Fin (d + 1) → ℝ) (t : ℝ) :
    Function.update x 0 t = Fin.cons t (Fin.tail x) := by
  ext i; exact Fin.cases (by simp) (fun j ↦ by simp [Fin.tail]) i

private lemma measurable_iteratedCoordMaximal_param {α : Type*} [MeasurableSpace α] :
    ∀ {d : ℕ} {g : α × (Fin d → ℝ) → ℝ≥0∞}, Measurable g →
      Measurable fun p : α × (Fin d → ℝ) ↦ iteratedCoordMaximal (fun y ↦ g (p.1, y)) p.2
  | 0, _, hg => hg
  | d + 1, g, hg => by
    let e := (piHeadTailEquiv d).symm
    have hg_cons : Measurable fun r : (α × ℝ) × (Fin d → ℝ) ↦ g (r.1.1, Fin.cons r.1.2 r.2) :=
      hg.comp ((measurable_fst.comp measurable_fst).prodMk
        (e.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hinner : Measurable fun q : (α × (Fin (d + 1) → ℝ)) × ℝ ↦
        iteratedCoordMaximal (fun z : Fin d → ℝ ↦ g (q.1.1, Fin.cons q.2 z))
          (Fin.tail q.1.2) :=
      (measurable_iteratedCoordMaximal_param hg_cons).comp
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          ((measurable_snd.comp (piHeadTailEquiv d).measurable).comp
            (measurable_snd.comp measurable_fst)))
    have hm := measurable_uncenteredMaximalFunction_param hinner
      ((measurable_pi_apply (0 : Fin (d + 1))).comp measurable_snd)
    have heq : (fun p : α × (Fin (d + 1) → ℝ) ↦
        TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
          (fun t ↦ iteratedCoordMaximal (fun z ↦ g (p.1, Fin.cons t z)) (Fin.tail p.2))
          (p.2 0)) =
        fun p ↦ iteratedCoordMaximal (fun y ↦ g (p.1, y)) p.2 := by
      ext p
      rw [iteratedCoordMaximal_succ, coordMaximal1D_def]
      simp_rw [update_zero_eq_cons, Fin.cons_zero, Fin.tail_cons]
    exact heq ▸ hm

/-- Borel measurability of `iteratedCoordMaximal g` when `g` is Borel measurable. -/
@[fun_prop]
theorem measurable_iteratedCoordMaximal {d : ℕ} {g : (Fin d → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (iteratedCoordMaximal g) :=
  (@measurable_iteratedCoordMaximal_param Unit _ d (fun p : Unit × (Fin d → ℝ) ↦ g p.2)
    (hg.comp measurable_snd)).comp ((measurable_const (a := ())).prodMk measurable_id)

private lemma measurable_tailMaximal {d : ℕ} {g : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun y : Fin (d + 1) → ℝ ↦
      iteratedCoordMaximal (fun z ↦ g (Fin.cons (y 0) z)) (Fin.tail y) :=
  (measurable_iteratedCoordMaximal_param (hg.comp (piHeadTailEquiv d).symm.measurable)).comp
    (piHeadTailEquiv d).measurable

/-- Positive `ℝ≥0∞`-homogeneity of `iteratedCoordMaximal` for measurable functions. -/
theorem iteratedCoordMaximal_const_mul :
    ∀ {d : ℕ} (c : ℝ≥0∞) {g : (Fin d → ℝ) → ℝ≥0∞}, Measurable g →
      ∀ x, iteratedCoordMaximal (fun y ↦ c * g y) x = c * iteratedCoordMaximal g x
  | 0, _, _, _, _ => rfl
  | d + 1, c, g, hg, x => by
    let M_tail : (Fin (d + 1) → ℝ) → ℝ≥0∞ :=
      fun y ↦ iteratedCoordMaximal (fun z ↦ g (Fin.cons (y 0) z)) (Fin.tail y)
    have hcongr : (fun y : Fin (d + 1) → ℝ ↦
        iteratedCoordMaximal (fun z ↦ c * g (Fin.cons (y 0) z)) (Fin.tail y)) =
        fun y ↦ c * M_tail y := by
      ext y
      have hslice : Measurable fun z : Fin d → ℝ ↦ g (Fin.cons (y 0) z) :=
        hg.comp ((piHeadTailEquiv d).symm.measurable.comp (measurable_const.prodMk measurable_id))
      exact iteratedCoordMaximal_const_mul c hslice (Fin.tail y)
    rw [iteratedCoordMaximal_succ, iteratedCoordMaximal_succ, hcongr,
      coordMaximal1D_const_mul 0 c (measurable_tailMaximal hg) x]

private lemma setLAverage_pi_Ioo_le_iteratedCoordMaximal :
    ∀ {d : ℕ} (g : (Fin d → ℝ) → ℝ≥0∞), Measurable g → ∀ (x a b : Fin d → ℝ),
      (∀ i, a i < x i ∧ x i < b i) →
      ⨍⁻ y in Set.univ.pi (fun i ↦ Ioo (a i) (b i)), g y ∂volume ≤ iteratedCoordMaximal g x
  | 0, g, _, x, a, b, _ => by
    have huniv : (Set.univ.pi fun i : Fin 0 ↦ Ioo (a i) (b i)) = Set.univ := by ext y; simp
    have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    have hsub : ∀ y : Fin 0 → ℝ, y = x := fun y ↦ Subsingleton.elim y x
    rw [huniv, setLAverage_eq, hvol, div_one]
    simp_rw [hsub]
    rw [lintegral_const, Measure.restrict_univ, hvol, mul_one, iteratedCoordMaximal_zero]
  | d + 1, g, hg, x, a, b, haxb => by
    let e := piHeadTailEquiv d
    have he : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piHeadTailEquiv d).symm
    let U : Set (Fin (d + 1) → ℝ) := Set.univ.pi fun i ↦ Ioo (a i) (b i)
    let I₀ : Set ℝ := Ioo (a 0) (b 0)
    let U' : Set (Fin d → ℝ) := Set.univ.pi fun j : Fin d ↦ Ioo (a j.succ) (b j.succ)
    have hpre : e.symm ⁻¹' U = I₀ ×ˢ U' := by
      ext ⟨s, y⟩
      simp only [U, I₀, U', mem_preimage, mem_univ_pi, mem_prod]
      exact ⟨fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩, fun ⟨hs, hy⟩ i ↦ Fin.cases hs hy i⟩
    have hvol_U : volume U = volume I₀ * volume U' := by
      rw [← he.map_eq,
        Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
        hpre, Measure.prod_prod]
    have hvolI₀_pos : 0 < volume I₀ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith [(haxb 0).1, (haxb 0).2])
    have hvolI₀_top : volume I₀ ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hint_eq : ∫⁻ w in U, g w ∂volume =
        ∫⁻ s in I₀, ∫⁻ y in U', g (Fin.cons s y) ∂volume ∂volume := by
      rw [← he.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding g U, hpre,
        ← Measure.prod_restrict]
      exact lintegral_prod _ (hg.comp e.symm.measurable).aemeasurable
    have havg_eq : ⨍⁻ w in U, g w ∂volume =
        ⨍⁻ s in I₀, (⨍⁻ y in U', g (Fin.cons s y) ∂volume) ∂volume := by
      calc ⨍⁻ w in U, g w ∂volume
          = (volume I₀)⁻¹ * ((volume U')⁻¹ *
              ∫⁻ s in I₀, ∫⁻ y in U', g (Fin.cons s y) ∂volume ∂volume) := by
            rw [setLAverage_eq, hvol_U, hint_eq, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (.inl hvolI₀_pos.ne') (.inl hvolI₀_top), mul_assoc]
        _ = (volume I₀)⁻¹ * ∫⁻ s in I₀,
              (volume U')⁻¹ * ∫⁻ y in U', g (Fin.cons s y) ∂volume ∂volume := by
            congr 1
            exact (lintegral_const_mul _ (hg.comp e.symm.measurable).lintegral_prod_right').symm
        _ = ⨍⁻ s in I₀, (⨍⁻ y in U', g (Fin.cons s y) ∂volume) ∂volume := by
            rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
            congr 1; refine lintegral_congr fun s ↦ ?_
            rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
    have hinner : ∀ s : ℝ, ⨍⁻ y in U', g (Fin.cons s y) ∂volume ≤
        iteratedCoordMaximal (fun y ↦ g (Fin.cons s y)) (Fin.tail x) := fun s ↦
      setLAverage_pi_Ioo_le_iteratedCoordMaximal _
        (hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        (Fin.tail x) (fun j ↦ a j.succ) (fun j ↦ b j.succ) (fun j ↦ haxb j.succ)
    have hI₀_ball : I₀ = ball ((a 0 + b 0) / 2) ((b 0 - a 0) / 2) := by
      rw [Real.ball_eq_Ioo]; dsimp only [I₀]; congr 1 <;> ring
    have hx₀_ball : x 0 ∈ ball ((a 0 + b 0) / 2) ((b 0 - a 0) / 2) := hI₀_ball ▸ haxb 0
    calc ⨍⁻ w in U, g w ∂volume
        = ⨍⁻ s in I₀, (⨍⁻ y in U', g (Fin.cons s y) ∂volume) ∂volume := havg_eq
      _ ≤ ⨍⁻ s in I₀, iteratedCoordMaximal (fun y ↦ g (Fin.cons s y)) (Fin.tail x) ∂volume :=
          setLAverage_mono_ae _ (.of_forall hinner)
      _ ≤ TauCeti.uncenteredMaximalFunction volume
            (fun s ↦ iteratedCoordMaximal (fun y ↦ g (Fin.cons s y)) (Fin.tail x)) (x 0) := by
          rw [hI₀_ball]
          simpa only [eNorm_eq_self] using setLAverage_le_uncenteredMaximalFunction volume
            (fun s ↦ iteratedCoordMaximal (fun y ↦ g (Fin.cons s y)) (Fin.tail x)) hx₀_ball
      _ = iteratedCoordMaximal g x := by
          rw [iteratedCoordMaximal_succ, coordMaximal1D_def]
          simp_rw [update_zero_eq_cons, Fin.cons_zero, Fin.tail_cons]

/-- **Pointwise domination of the continuous strong maximal operator by `iteratedCoordMaximal`**
for measurable nonnegative functions. -/
theorem strongMaximal_le_iteratedCoordMaximal {d : ℕ} (g : (Fin d → ℝ) → ℝ≥0∞)
    (hg : Measurable g) (x : Fin d → ℝ) :
    strongMaximal g x ≤ iteratedCoordMaximal g x := by
  refine le_of_forall_lt fun t ht ↦ ?_
  obtain ⟨a, b, haxb, hlt⟩ := lt_strongMaximal_iff_open.mp ht
  simp only [eNorm_eq_self] at hlt
  exact hlt.trans_le (setLAverage_pi_Ioo_le_iteratedCoordMaximal g hg x a b haxb)

private lemma lintegral_jmzPhi_half_tail_le {n m : ℕ} {C_ih : ℝ} (hC_ih : 0 < C_ih)
    (hih : ∀ (h : (Fin n → ℝ) → ℝ≥0∞), Measurable h →
      ∫⁻ z in {z | 1 < iteratedCoordMaximal h z}, jmzPhi m (iteratedCoordMaximal h z) ∂volume ≤
        ENNReal.ofReal C_ih * ∫⁻ z, jmzPhi (m + n) (h z) ∂volume)
    (g : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in {x : Fin (n + 1) → ℝ | ENNReal.ofReal (1 / 2) <
        iteratedCoordMaximal (fun z ↦ g (Fin.cons (x 0) z)) (Fin.tail x)},
      jmzPhi m (iteratedCoordMaximal (fun z ↦ g (Fin.cons (x 0) z)) (Fin.tail x)) ∂volume ≤
      ENNReal.ofReal (C_ih * (2 ^ (m + n + 1) * (1 + (Real.log 2) ^ (m + n)))) *
        ∫⁻ x, jmzPhi (m + n) (g x) ∂volume := by
  let e := (piHeadTailEquiv n).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piHeadTailEquiv n).symm
  let M_tail : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    fun y ↦ iteratedCoordMaximal (fun z ↦ g (Fin.cons (y 0) z)) (Fin.tail y)
  have hM_tail : Measurable M_tail := measurable_tailMaximal hg
  let S₂ : Set (Fin (n + 1) → ℝ) := {x | 1 < 2 * M_tail x}
  have hS₂m : MeasurableSet S₂ := measurableSet_lt measurable_const (hM_tail.const_mul 2)
  have hsub : {x | ENNReal.ofReal (1 / 2) < M_tail x} ⊆ S₂ := fun x hx ↦ by
    have h1 : (1 : ℝ≥0∞) = 2 * ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    change 1 < 2 * M_tail x
    exact h1 ▸ (ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).mpr hx
  set D : ℝ := 2 ^ (m + n + 1) * (1 + (Real.log 2) ^ (m + n))
  have hle_two : ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < M_tail x}, jmzPhi m (M_tail x) ∂volume ≤
      ∫⁻ x in S₂, jmzPhi m (2 * M_tail x) ∂volume :=
    (setLIntegral_mono' (measurableSet_lt measurable_const hM_tail) fun x _ ↦
      jmzPhi_mono m (le_mul_of_one_le_left' (by norm_num))).trans (lintegral_mono_set hsub)
  have hsplit : ∫⁻ x in S₂, jmzPhi m (2 * M_tail x) ∂volume =
      ∫⁻ t : ℝ, ∫⁻ z in {z : Fin n → ℝ |
          1 < iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z},
        jmzPhi m (iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z) ∂volume ∂volume := by
    rw [← lintegral_indicator hS₂m, ← he.lintegral_comp_emb e.measurableEmbedding]
    have hprod_meas : Measurable fun p : ℝ × (Fin n → ℝ) ↦
        (S₂.indicator (fun y ↦ jmzPhi m (2 * M_tail y))) (e p) :=
      (((measurable_jmzPhi m).comp (hM_tail.const_mul 2)).indicator hS₂m).comp e.measurable
    rw [lintegral_prod _ hprod_meas.aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    have hgt_slice : Measurable fun w : Fin n → ℝ ↦ g (Fin.cons t w) :=
      hg.comp (e.measurable.comp (measurable_const.prodMk measurable_id))
    have hgt : ∀ z : Fin n → ℝ, 2 * M_tail (e (t, z)) =
        iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z := fun z ↦ by
      dsimp [M_tail, e, piHeadTailEquiv]
      exact (iteratedCoordMaximal_const_mul 2 hgt_slice z).symm
    have hmS : MeasurableSet {z : Fin n → ℝ |
        1 < iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z} :=
      measurableSet_lt measurable_const (measurable_iteratedCoordMaximal (hgt_slice.const_mul 2))
    rw [← lintegral_indicator hmS]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : 1 < iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z
    · have hz' : e (t, z) ∈ S₂ := by change 1 < 2 * M_tail (e (t, z)); rwa [hgt z]
      simp [hz, hz', hgt z]
    · have hz' : e (t, z) ∉ S₂ := by change ¬ 1 < 2 * M_tail (e (t, z)); rwa [hgt z]
      simp [hz, hz']
  have hslice_le : ∀ t : ℝ, ∫⁻ z in {z : Fin n → ℝ |
        1 < iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z},
        jmzPhi m (iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z) ∂volume ≤
      ENNReal.ofReal (C_ih * D) *
        ∫⁻ z : Fin n → ℝ, jmzPhi (m + n) (g (Fin.cons t z)) ∂volume := by
    intro t
    have hgt_slice : Measurable fun w : Fin n → ℝ ↦ g (Fin.cons t w) :=
      hg.comp (e.measurable.comp (measurable_const.prodMk measurable_id))
    have hms : Measurable fun z : Fin n → ℝ ↦ jmzPhi (m + n) (g (Fin.cons t z)) :=
      (measurable_jmzPhi (m + n)).comp hgt_slice
    calc ∫⁻ z in {z : Fin n → ℝ | 1 < iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z},
          jmzPhi m (iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z) ∂volume
        ≤ ENNReal.ofReal C_ih * ∫⁻ z : Fin n → ℝ, jmzPhi (m + n) (2 * g (Fin.cons t z)) ∂volume :=
          hih (fun w ↦ 2 * g (Fin.cons t w)) (hgt_slice.const_mul 2)
      _ ≤ ENNReal.ofReal C_ih * (ENNReal.ofReal D *
            ∫⁻ z : Fin n → ℝ, jmzPhi (m + n) (g (Fin.cons t z)) ∂volume) := by
          refine mul_le_mul_right ?_ _
          rw [← lintegral_const_mul (ENNReal.ofReal D) hms]
          exact lintegral_mono fun z ↦ jmzPhi_two_mul_le (m + n) (g (Fin.cons t z))
      _ = ENNReal.ofReal (C_ih * D) *
            ∫⁻ z : Fin n → ℝ, jmzPhi (m + n) (g (Fin.cons t z)) ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_ih.le]
  calc ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < M_tail x}, jmzPhi m (M_tail x) ∂volume
      ≤ ∫⁻ t : ℝ, ∫⁻ z in {z : Fin n → ℝ |
            1 < iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z},
          jmzPhi m (iteratedCoordMaximal (fun w ↦ 2 * g (Fin.cons t w)) z) ∂volume ∂volume :=
        hle_two.trans_eq hsplit
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (C_ih * D) *
          ∫⁻ z : Fin n → ℝ, jmzPhi (m + n) (g (Fin.cons t z)) ∂volume ∂volume :=
        lintegral_mono hslice_le
    _ = ENNReal.ofReal (C_ih * D) *
          ∫⁻ t : ℝ, ∫⁻ z : Fin n → ℝ, jmzPhi (m + n) (g (Fin.cons t z)) ∂volume ∂volume :=
        lintegral_const_mul _
          ((measurable_jmzPhi (m + n)).comp (hg.comp e.measurable)).lintegral_prod_right'
    _ = ENNReal.ofReal (C_ih * D) * ∫⁻ x, jmzPhi (m + n) (g x) ∂volume := by
        congr 1
        have hpe : ∫⁻ p : ℝ × (Fin n → ℝ), jmzPhi (m + n) (g (e p)) ∂(volume.prod volume) =
            ∫⁻ t : ℝ, ∫⁻ z : Fin n → ℝ, jmzPhi (m + n) (g (Fin.cons t z)) ∂volume ∂volume :=
          lintegral_prod (fun p : ℝ × (Fin n → ℝ) ↦ jmzPhi (m + n) (g (e p)))
            ((measurable_jmzPhi (m + n)).comp (hg.comp e.measurable)).aemeasurable
        rw [← hpe]
        exact he.lintegral_comp_emb e.measurableEmbedding (fun x ↦ jmzPhi (m + n) (g x))

private theorem setLIntegral_jmzPhi_iteratedCoordMaximal_le :
    ∀ (n m : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ (g : (Fin n → ℝ) → ℝ≥0∞), Measurable g →
      ∫⁻ x in {x | 1 < iteratedCoordMaximal g x}, jmzPhi m (iteratedCoordMaximal g x) ∂volume ≤
        ENNReal.ofReal C * ∫⁻ x, jmzPhi (m + n) (g x) ∂volume
  | 0, m => ⟨1, zero_lt_one, fun _ _ ↦ by
      rw [ENNReal.ofReal_one, one_mul, add_zero]; exact setLIntegral_le_lintegral _ _⟩
  | n + 1, m => by
    obtain ⟨C_step, hC_step, hstep⟩ := setLIntegral_jmzPhi_coordMaximal1D_le m
    obtain ⟨C_ih, hC_ih, hih⟩ := setLIntegral_jmzPhi_iteratedCoordMaximal_le n (m + 1)
    set D : ℝ := 2 ^ (m + n + 2) * (1 + (Real.log 2) ^ (m + n + 1))
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    have hD_pos : 0 < D := by positivity
    refine ⟨C_step * (C_ih * D), by positivity, fun g hg ↦ ?_⟩
    have houter : ∫⁻ x in {x | 1 < iteratedCoordMaximal g x},
          jmzPhi m (iteratedCoordMaximal g x) ∂volume ≤
        ENNReal.ofReal C_step * ∫⁻ x in {x : Fin (n + 1) → ℝ | ENNReal.ofReal (1 / 2) <
            iteratedCoordMaximal (fun z ↦ g (Fin.cons (x 0) z)) (Fin.tail x)},
          jmzPhi (m + 1) (iteratedCoordMaximal (fun z ↦ g (Fin.cons (x 0) z)) (Fin.tail x))
          ∂volume := by
      simpa only [iteratedCoordMaximal_succ] using hstep 0 _ (measurable_tailMaximal hg)
    have htail := lintegral_jmzPhi_half_tail_le hC_ih hih g hg
    rw [show m + 1 + n = m + (n + 1) by omega] at htail
    calc ∫⁻ x in {x | 1 < iteratedCoordMaximal g x}, jmzPhi m (iteratedCoordMaximal g x) ∂volume
        ≤ ENNReal.ofReal C_step * (ENNReal.ofReal (C_ih * D) *
            ∫⁻ x, jmzPhi (m + (n + 1)) (g x) ∂volume) :=
          houter.trans (mul_le_mul_right htail _)
      _ = ENNReal.ofReal (C_step * (C_ih * D)) * ∫⁻ x, jmzPhi (m + (n + 1)) (g x) ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_step.le]

/-- **Jessen–Marcinkiewicz–Zygmund (1935) weak-$L(\log^+ L)^{d-1}$ inequality** for the
continuous strong maximal operator on `Fin d → ℝ` (`1 ≤ d`). -/
theorem strongMaximal_weak_logPow {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [ENorm F] (f : (Fin d → ℝ) → F),
      AEMeasurable (fun x ↦ ‖f x‖ₑ) volume → ∀ r : ℝ, 0 < r →
        volume {x | ENNReal.ofReal r < strongMaximal f x} ≤
          ENNReal.ofReal C * ∫⁻ x, jmzPhi (d - 1) (‖f x‖ₑ / ENNReal.ofReal r) ∂volume := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨C_ih, hC_ih, hih⟩ := setLIntegral_jmzPhi_iteratedCoordMaximal_le n 0
  set D : ℝ := 2 ^ (n + 1) * (1 + (Real.log 2) ^ n)
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hD_pos : 0 < D := by positivity
  refine ⟨4 * (C_ih * D), by positivity, fun {F} _ f hf r hr ↦ ?_⟩
  let g : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦ hf.mk (fun y ↦ ‖f y‖ₑ) x / ENNReal.ofReal r
  have hg : Measurable g := hf.measurable_mk.div_const _
  have hae_g : (fun x ↦ ‖f x‖ₑ / ENNReal.ofReal r) =ᵐ[volume] g :=
    hf.ae_eq_mk.mono fun x hx ↦ by simp [g, hx]
  have hr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have hsm_scale : ∀ x : Fin (n + 1) → ℝ,
      strongMaximal (fun y ↦ ‖f y‖ₑ / ENNReal.ofReal r) x =
        strongMaximal f x / ENNReal.ofReal r := by
    intro x
    rw [strongMaximal_def, strongMaximal_def]
    simp_rw [ENNReal.div_eq_inv_mul, ENNReal.mul_iSup]
    refine iSup_congr fun R ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
    simp only [eNorm_eq_self, setLAverage_eq]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hr_pos.ne'), mul_div_assoc', mul_comm]
  have hsm_eq : strongMaximal (fun y ↦ ‖f y‖ₑ / ENNReal.ofReal r) = strongMaximal g :=
    strongMaximal_congr_ae (hae_g.mono fun x hx ↦ by simp [hx])
  have hsub : {x | ENNReal.ofReal r < strongMaximal f x} ⊆
      {x | 1 < iteratedCoordMaximal g x} := by
    intro x hx
    have h1 : 1 < strongMaximal g x := by
      rw [← hsm_eq, hsm_scale x,
        ENNReal.lt_div_iff_mul_lt (.inl hr_pos.ne') (.inl ENNReal.ofReal_ne_top), one_mul]
      exact hx
    exact h1.trans_le (strongMaximal_le_iteratedCoordMaximal g hg x)
  let M_tail : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    fun y ↦ iteratedCoordMaximal (fun z ↦ g (Fin.cons (y 0) z)) (Fin.tail y)
  have hM_tail : Measurable M_tail := measurable_tailMaximal hg
  have hweak : volume {x | 1 < iteratedCoordMaximal g x} ≤
      ENNReal.ofReal 4 * ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < M_tail x}, M_tail x ∂volume := by
    have := measure_ofReal_lt_coordMaximal1D_le 0 hM_tail zero_lt_one
    simpa only [iteratedCoordMaximal_succ, ENNReal.ofReal_one, div_one] using this
  have hle_phi : ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < M_tail x}, M_tail x ∂volume ≤
      ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < M_tail x}, jmzPhi 0 (M_tail x) ∂volume :=
    setLIntegral_mono' (measurableSet_lt measurable_const hM_tail) fun x _ ↦ self_le_jmzPhi 0 _
  have htail := lintegral_jmzPhi_half_tail_le hC_ih hih g hg
  rw [zero_add] at htail
  have hcongr : ∫⁻ x, jmzPhi n (g x) ∂volume =
      ∫⁻ x, jmzPhi (n + 1 - 1) (‖f x‖ₑ / ENNReal.ofReal r) ∂volume := by
    rw [Nat.add_sub_cancel]; exact lintegral_congr_ae (hae_g.mono fun x hx ↦ by simp [hx])
  calc volume {x | ENNReal.ofReal r < strongMaximal f x}
      ≤ volume {x | 1 < iteratedCoordMaximal g x} := measure_mono hsub
    _ ≤ ENNReal.ofReal 4 * ∫⁻ x in {x | ENNReal.ofReal (1 / 2) < M_tail x}, M_tail x ∂volume :=
        hweak
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (C_ih * D) * ∫⁻ x, jmzPhi n (g x) ∂volume) :=
        mul_le_mul_right (hle_phi.trans htail) _
    _ = ENNReal.ofReal (4 * (C_ih * D)) *
          ∫⁻ x, jmzPhi (n + 1 - 1) (‖f x‖ₑ / ENNReal.ofReal r) ∂volume := by
        rw [hcongr, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]

/-- **Almost-everywhere finiteness** of `strongMaximal f` for functions in the Zygmund class
$L(\log^+ L)^{d-1}(\mathbb{R}^d)$ (`1 ≤ d`). -/
theorem strongMaximal_ae_lt_top_of_lintegral_jmzPhi_lt_top {d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [ENorm F] {f : (Fin d → ℝ) → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume)
    (hfin : ∫⁻ x, jmzPhi (d - 1) ‖f x‖ₑ ∂volume < ∞) :
    ∀ᵐ x ∂volume, strongMaximal f x < ∞ := by
  obtain ⟨C, _, hweak⟩ := strongMaximal_weak_logPow hd
  set B : ℝ≥0∞ := ENNReal.ofReal C * ∫⁻ x, jmzPhi (d - 1) ‖f x‖ₑ ∂volume
  have hB : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have hbound : ∀ n : ℕ,
      volume {x | strongMaximal f x = ∞} ≤ B * ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
    intro n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsub : {x | strongMaximal f x = ∞} ⊆
        {x | ENNReal.ofReal ((n : ℝ) + 1) < strongMaximal f x} := fun x hx ↦ by
      rw [mem_ofPred_eq] at hx ⊢; rw [hx]; exact ENNReal.ofReal_lt_top
    calc volume {x | strongMaximal f x = ∞}
        ≤ volume {x | ENNReal.ofReal ((n : ℝ) + 1) < strongMaximal f x} := measure_mono hsub
      _ ≤ ENNReal.ofReal C *
            ∫⁻ x, jmzPhi (d - 1) (‖f x‖ₑ / ENNReal.ofReal ((n : ℝ) + 1)) ∂volume :=
          hweak f hf ((n : ℝ) + 1) (by positivity)
      _ ≤ ENNReal.ofReal C *
            ∫⁻ x, (ENNReal.ofReal ((n : ℝ) + 1))⁻¹ * jmzPhi (d - 1) ‖f x‖ₑ ∂volume :=
          mul_le_mul_right (lintegral_mono fun x ↦ jmzPhi_div_le_of_one_le _ hn1) _
      _ = B * ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
            (by positivity)).ne'), ENNReal.ofReal_inv_of_pos (by positivity)]
          dsimp [B]; ring
  have htend : Tendsto (fun n : ℕ ↦ B * ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
    have h0 :=
      ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto 0).comp h1) (.inr hB)
    rwa [ENNReal.ofReal_zero, mul_zero] at h0
  have hzero : volume {x | strongMaximal f x = ∞} = 0 :=
    nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound)
  have hne : ∀ᵐ x ∂volume, strongMaximal f x ≠ ∞ :=
    ae_iff.mpr (by simpa only [ne_eq, not_not] using hzero)
  filter_upwards [hne] with x hx
  exact lt_top_iff_ne_top.mpr hx

end WeakOrliczMain

end MeasureTheory
