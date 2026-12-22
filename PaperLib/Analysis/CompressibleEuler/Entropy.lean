module

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy for the Compressible Euler Equations

This file develops thermodynamic and mathematical entropy properties for an ideal polytropic gas,
including monotonicity of specific mathematical entropy with respect to pressure, mixture bounds,
strict convexity of the mathematical entropy in conservative variables on the admissible state
space, and strict positivity and monotonicity of the entropy jump across normal shocks.

## References

* R. Courant and K. O. Friedrichs, *Supersonic Flow and Shock Waves* (1948).
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics* (2016).
-/

@[expose] public section

namespace CompressibleEuler

open PaperLib.CompressibleEuler

section IdealAndMixtureEntropy

/-- Specific mathematical entropy `-log (p / ((γ - 1) * ρ ^ γ))` of an ideal polytropic gas
with adiabatic index `γ`, density `ρ`, and pressure `p`. -/
noncomputable def idealGasSpecificEntropy (γ ρ p : ℝ) : ℝ :=
  -Real.log (p / ((γ - 1) * ρ ^ γ))

theorem idealGasSpecificEntropy_def (γ ρ p : ℝ) :
    idealGasSpecificEntropy γ ρ p = -Real.log (p / ((γ - 1) * ρ ^ γ)) :=
  rfl

/-- Mathematical entropy `-ρ * log (p / ((γ - 1) * ρ ^ γ))` of an ideal polytropic gas
with adiabatic index `γ`, density `ρ`, and pressure `p`. -/
noncomputable def idealGasEntropy (γ ρ p : ℝ) : ℝ :=
  -ρ * Real.log (p / ((γ - 1) * ρ ^ γ))

theorem idealGasEntropy_def (γ ρ p : ℝ) :
    idealGasEntropy γ ρ p = -ρ * Real.log (p / ((γ - 1) * ρ ^ γ)) :=
  rfl

theorem idealGasEntropy_eq_mul_specific (γ ρ p : ℝ) :
    idealGasEntropy γ ρ p = ρ * idealGasSpecificEntropy γ ρ p := by
  rw [idealGasEntropy, idealGasSpecificEntropy]
  ring

theorem idealGasEntropy_eq_log_decomp {γ ρ p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    idealGasEntropy γ ρ p =
      ρ * Real.log (γ - 1) + γ * ρ * Real.log ρ - ρ * Real.log p := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hpow : 0 < ρ ^ γ := Real.rpow_pos_of_pos hρ γ
  have hden : 0 < (γ - 1) * ρ ^ γ := mul_pos hγ1 hpow
  rw [idealGasEntropy, Real.log_div hp.ne' hden.ne', Real.log_mul hγ1.ne' hpow.ne',
    Real.log_rpow hρ γ]
  ring

theorem idealGasSpecificEntropy_strictAnti_pressure {γ ρ p₁ p₂ : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hp₁ : 0 < p₁) (h12 : p₁ < p₂) :
    idealGasSpecificEntropy γ ρ p₂ < idealGasSpecificEntropy γ ρ p₁ := by
  have hden : 0 < (γ - 1) * ρ ^ γ :=
    mul_pos (sub_pos.mpr hγ) (Real.rpow_pos_of_pos hρ γ)
  have hdiv : p₁ / ((γ - 1) * ρ ^ γ) < p₂ / ((γ - 1) * ρ ^ γ) :=
    div_lt_div_of_pos_right h12 hden
  have hpos : 0 < p₁ / ((γ - 1) * ρ ^ γ) := div_pos hp₁ hden
  rw [idealGasSpecificEntropy, idealGasSpecificEntropy]
  linarith [Real.log_lt_log hpos hdiv]

/-- Volume-fraction-weighted mixture mathematical entropy of two ideal gases at common
pressure `p` with volume fraction `vf`. -/
noncomputable def mixtureGasEntropy (γ₁ γ₂ ρ₁ ρ₂ p vf : ℝ) : ℝ :=
  vf * idealGasEntropy γ₁ ρ₁ p + (1 - vf) * idealGasEntropy γ₂ ρ₂ p

theorem mixtureGasEntropy_mem_Icc {γ₁ γ₂ ρ₁ ρ₂ p vf : ℝ}
    (hvf0 : 0 ≤ vf) (hvf1 : vf ≤ 1) :
    min (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) ≤
        mixtureGasEntropy γ₁ γ₂ ρ₁ ρ₂ p vf ∧
      mixtureGasEntropy γ₁ γ₂ ρ₁ ρ₂ p vf ≤
        max (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) := by
  rw [mixtureGasEntropy]
  have hvf1' : 0 ≤ 1 - vf := sub_nonneg.mpr hvf1
  refine ⟨?_, ?_⟩
  · calc
      min (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p)
          = vf * min (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) +
              (1 - vf) * min (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) := by ring
      _ ≤ vf * idealGasEntropy γ₁ ρ₁ p + (1 - vf) * idealGasEntropy γ₂ ρ₂ p :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hvf0)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hvf1')
  · calc
      vf * idealGasEntropy γ₁ ρ₁ p + (1 - vf) * idealGasEntropy γ₂ ρ₂ p
          ≤ vf * max (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) +
              (1 - vf) * max (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hvf0)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hvf1')
      _ = max (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) := by ring

end IdealAndMixtureEntropy

section ConservativeStrictConvexity

/-- Ideal-gas pressure recovered from conservative variables `(ρ, (m, E))` and
adiabatic index `γ`. -/
noncomputable def eulerPressureOfCons {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (γ - 1) * (U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1))

theorem eulerPressureOfCons_def {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerPressureOfCons γ U =
      (γ - 1) * (U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)) :=
  rfl

/-- Admissible set of conservative Euler states `(ρ, (m, E))` having strictly positive
density and strictly positive internal energy. -/
def eulerAdmissibleSet (d : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :=
  {U | 0 < U.1 ∧ 0 < U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)}

@[simp, grind =]
theorem mem_eulerAdmissibleSet_iff {d : ℕ} {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} :
    U ∈ eulerAdmissibleSet d ↔ 0 < U.1 ∧ 0 < U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1) :=
  Iff.rfl

theorem eulerPressureOfCons_pos {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    0 < eulerPressureOfCons γ U := by
  rw [mem_eulerAdmissibleSet_iff] at hU
  exact mul_pos (sub_pos.mpr hγ) hU.2

/-- Mathematical entropy of conservative Euler states `(ρ, (m, E))` for an ideal gas
with adiabatic index `γ`. -/
noncomputable def eulerMathEntropy {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  idealGasEntropy γ U.1 (eulerPressureOfCons γ U)

theorem eulerMathEntropy_def {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerMathEntropy γ U = idealGasEntropy γ U.1 (eulerPressureOfCons γ U) :=
  rfl

private lemma internalEnergy_diff_eq {d : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hU₁ : U₁ ∈ eulerAdmissibleSet d) (hU₂ : U₂ ∈ eulerAdmissibleSet d) :
    ((a • U₁ + b • U₂).2.2 - ‖(a • U₁ + b • U₂).2.1‖ ^ 2 / (2 * (a • U₁ + b • U₂).1)) -
        (a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
          b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1))) =
      a * b * ‖U₂.1 • U₁.2.1 - U₁.1 • U₂.2.1‖ ^ 2 /
        (2 * U₁.1 * U₂.1 * (a * U₁.1 + b * U₂.1)) := by
  rw [mem_eulerAdmissibleSet_iff] at hU₁ hU₂
  have h1 : 0 < U₁.1 := hU₁.1
  have h2 : 0 < U₂.1 := hU₂.1
  have hsum : 0 < a * U₁.1 + b * U₂.1 := by positivity
  have hfst : (a • U₁ + b • U₂).1 = a * U₁.1 + b * U₂.1 := rfl
  have hsnd1 : (a • U₁ + b • U₂).2.1 = a • U₁.2.1 + b • U₂.2.1 := rfl
  have hsnd2 : (a • U₁ + b • U₂).2.2 = a * U₁.2.2 + b * U₂.2.2 := rfl
  rw [hfst, hsnd1, hsnd2, norm_add_sq_real, norm_sub_sq_real,
    norm_smul, norm_smul, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
    Real.norm_of_nonneg h1.le, Real.norm_of_nonneg h2.le]
  field_simp
  ring

theorem internalEnergy_convex_ineq {d : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hU₁ : U₁ ∈ eulerAdmissibleSet d) (hU₂ : U₂ ∈ eulerAdmissibleSet d) :
    a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
        b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)) ≤
      (a • U₁ + b • U₂).2.2 - ‖(a • U₁ + b • U₂).2.1‖ ^ 2 / (2 * (a • U₁ + b • U₂).1) := by
  have heq := internalEnergy_diff_eq ha hb hU₁ hU₂
  rw [mem_eulerAdmissibleSet_iff] at hU₁ hU₂
  have h1 : 0 < U₁.1 := hU₁.1
  have h2 : 0 < U₂.1 := hU₂.1
  have hnonneg :
      0 ≤ a * b * ‖U₂.1 • U₁.2.1 - U₁.1 • U₂.2.1‖ ^ 2 /
        (2 * U₁.1 * U₂.1 * (a * U₁.1 + b * U₂.1)) := by
    positivity
  linarith

theorem convex_eulerAdmissibleSet (d : ℕ) : Convex ℝ (eulerAdmissibleSet d) := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa only [zero_smul, one_smul, zero_add] using hU₂
  rcases hb.eq_or_lt with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa only [zero_smul, one_smul, add_zero] using hU₁
  have h1 : 0 < U₁.1 := (mem_eulerAdmissibleSet_iff.mp hU₁).1
  have h2 : 0 < U₂.1 := (mem_eulerAdmissibleSet_iff.mp hU₂).1
  have he1 : 0 < U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1) := (mem_eulerAdmissibleSet_iff.mp hU₁).2
  have he2 : 0 < U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1) := (mem_eulerAdmissibleSet_iff.mp hU₂).2
  rw [mem_eulerAdmissibleSet_iff]
  refine ⟨?_, ?_⟩
  · change 0 < a * U₁.1 + b * U₂.1
    positivity
  · have hineq := internalEnergy_convex_ineq ha' hb' hU₁ hU₂
    have hpos : 0 < a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
        b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)) := by
      positivity
    linarith

theorem isOpen_eulerAdmissibleSet (d : ℕ) : IsOpen (eulerAdmissibleSet d) := by
  have heq : eulerAdmissibleSet d =
      {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < U.1} ∩
        {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < 2 * U.1 * U.2.2 - ‖U.2.1‖ ^ 2} := by
    ext U
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_eulerAdmissibleSet_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h2' : ‖U.2.1‖ ^ 2 / (2 * U.1) < U.2.2 := sub_pos.mp h2
      have h2'' : ‖U.2.1‖ ^ 2 < U.2.2 * (2 * U.1) := (div_lt_iff₀ (by positivity)).mp h2'
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h2' : ‖U.2.1‖ ^ 2 < U.2.2 * (2 * U.1) := by linarith
      have h2'' : ‖U.2.1‖ ^ 2 / (2 * U.1) < U.2.2 := (div_lt_iff₀ (by positivity)).mpr h2'
      exact sub_pos.mpr h2''
  rw [heq]
  refine IsOpen.inter (isOpen_lt continuous_const continuous_fst) ?_
  refine isOpen_lt continuous_const ?_
  exact ((continuous_const.mul continuous_fst).mul (continuous_snd.comp continuous_snd)).sub
    ((continuous_fst.comp continuous_snd).norm.pow 2)

private lemma log_lt_sub_one_of_pos_ne_one {v : ℝ} (hv : 0 < v) (hv1 : v ≠ 1) :
    Real.log v < v - 1 := by
  have hlog : Real.log v ≠ 0 := by
    intro h
    have hexp := congrArg Real.exp h
    rw [Real.exp_log hv, Real.exp_zero] at hexp
    exact hv1 hexp
  linarith [Real.add_one_lt_exp hlog, Real.exp_log hv]

private lemma mul_log_strictConvex_aux {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a * x + b * y) * Real.log (a * x + b * y) ≤ a * (x * Real.log x) + b * (y * Real.log y) ∧
      (x ≠ y →
        (a * x + b * y) * Real.log (a * x + b * y) <
          a * (x * Real.log x) + b * (y * Real.log y)) := by
  set z := a * x + b * y
  have hz : 0 < z := by positivity
  by_cases hxy : x = y
  · subst hxy
    have hzx : z = x := by
      calc
        z = (a + b) * x := by simp only [z]; ring
        _ = x := by rw [hab, one_mul]
    rw [hzx]
    have heq : a * (x * Real.log x) + b * (x * Real.log x) = x * Real.log x := by
      calc
        a * (x * Real.log x) + b * (x * Real.log x) = (a + b) * (x * Real.log x) := by ring
        _ = x * Real.log x := by rw [hab, one_mul]
    rw [heq]
    exact ⟨le_rfl, fun h => (h rfl).elim⟩
  · have hzx1 : z / x ≠ 1 := by
      intro h
      have hzx : z = x := (div_eq_one_iff_eq hx.ne').mp h
      have hmul : b * (y - x) = 0 := by
        calc
          b * (y - x) = (a * x + b * y) - (a + b) * x := by ring
          _ = z - 1 * x := by rw [hab]
          _ = 0 := by rw [hzx, one_mul, sub_self]
      rcases mul_eq_zero.mp hmul with hb0 | hyx
      · linarith
      · exact hxy (sub_eq_zero.mp hyx).symm
    have hzy1 : z / y ≠ 1 := by
      intro h
      have hzy : z = y := (div_eq_one_iff_eq hy.ne').mp h
      have hmul : a * (x - y) = 0 := by
        calc
          a * (x - y) = (a * x + b * y) - (a + b) * y := by ring
          _ = z - 1 * y := by rw [hab]
          _ = 0 := by rw [hzy, one_mul, sub_self]
      rcases mul_eq_zero.mp hmul with ha0 | hxy'
      · linarith
      · exact hxy (sub_eq_zero.mp hxy')
    have h1 : Real.log z - Real.log x < z / x - 1 := by
      rw [← Real.log_div hz.ne' hx.ne']
      exact log_lt_sub_one_of_pos_ne_one (div_pos hz hx) hzx1
    have h2 : Real.log z - Real.log y < z / y - 1 := by
      rw [← Real.log_div hz.ne' hy.ne']
      exact log_lt_sub_one_of_pos_ne_one (div_pos hz hy) hzy1
    have hm1 : a * x * (Real.log z - Real.log x) < a * z - a * x := by
      have hmul := mul_lt_mul_of_pos_left h1 (mul_pos ha hx)
      have hr : a * x * (z / x - 1) = a * z - a * x := by
        field_simp
      linarith
    have hm2 : b * y * (Real.log z - Real.log y) < b * z - b * y := by
      have hmul := mul_lt_mul_of_pos_left h2 (mul_pos hb hy)
      have hr : b * y * (z / y - 1) = b * z - b * y := by
        field_simp
      linarith
    have hlt : z * Real.log z < a * (x * Real.log x) + b * (y * Real.log y) := by
      have hadd := add_lt_add hm1 hm2
      have h0 : (a * z - a * x) + (b * z - b * y) = 0 := by
        calc
          (a * z - a * x) + (b * z - b * y) = (a + b) * z - (a * x + b * y) := by ring
          _ = 1 * z - z := by rw [hab]
          _ = 0 := by ring
      rw [h0] at hadd
      linarith
    exact ⟨hlt.le, fun _ => hlt⟩

private lemma log_strictConcave_aux {u v t s : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (hs : 0 < s) (hts : t + s = 1) :
    t * Real.log u + s * Real.log v ≤ Real.log (t * u + s * v) ∧
      (u ≠ v → t * Real.log u + s * Real.log v < Real.log (t * u + s * v)) := by
  set w := t * u + s * v
  have hw : 0 < w := by positivity
  by_cases huv : u = v
  · subst huv
    have hwu : w = u := by
      calc
        w = (t + s) * u := by simp only [w]; ring
        _ = u := by rw [hts, one_mul]
    rw [hwu]
    have heq : t * Real.log u + s * Real.log u = Real.log u := by
      calc
        t * Real.log u + s * Real.log u = (t + s) * Real.log u := by ring
        _ = Real.log u := by rw [hts, one_mul]
    rw [heq]
    exact ⟨le_rfl, fun h => (h rfl).elim⟩
  · have huw1 : u / w ≠ 1 := by
      intro h
      have huw : u = w := (div_eq_one_iff_eq hw.ne').mp h
      have hmul : s * (v - u) = 0 := by
        calc
          s * (v - u) = (t * u + s * v) - (t + s) * u := by ring
          _ = w - 1 * u := by rw [hts]
          _ = 0 := by rw [← huw, one_mul, sub_self]
      rcases mul_eq_zero.mp hmul with hs0 | hvu
      · linarith
      · exact huv (sub_eq_zero.mp hvu).symm
    have hvw1 : v / w ≠ 1 := by
      intro h
      have hvw : v = w := (div_eq_one_iff_eq hw.ne').mp h
      have hmul : t * (u - v) = 0 := by
        calc
          t * (u - v) = (t * u + s * v) - (t + s) * v := by ring
          _ = w - 1 * v := by rw [hts]
          _ = 0 := by rw [← hvw, one_mul, sub_self]
      rcases mul_eq_zero.mp hmul with ht0 | huv'
      · linarith
      · exact huv (sub_eq_zero.mp huv')
    have h1 : Real.log u - Real.log w < u / w - 1 := by
      rw [← Real.log_div hu.ne' hw.ne']
      exact log_lt_sub_one_of_pos_ne_one (div_pos hu hw) huw1
    have h2 : Real.log v - Real.log w < v / w - 1 := by
      rw [← Real.log_div hv.ne' hw.ne']
      exact log_lt_sub_one_of_pos_ne_one (div_pos hv hw) hvw1
    have hm1 : t * (Real.log u - Real.log w) < t * (u / w) - t := by
      have hmul := mul_lt_mul_of_pos_left h1 ht
      linarith
    have hm2 : s * (Real.log v - Real.log w) < s * (v / w) - s := by
      have hmul := mul_lt_mul_of_pos_left h2 hs
      linarith
    have hlt : t * Real.log u + s * Real.log v < Real.log w := by
      have hadd := add_lt_add hm1 hm2
      have h0 : (t * (u / w) - t) + (s * (v / w) - s) = 0 := by
        have hnum : t * (u / w) + s * (v / w) = w / w := by
          dsimp only [w]
          ring
        calc
          (t * (u / w) - t) + (s * (v / w) - s)
              = (t * (u / w) + s * (v / w)) - (t + s) := by ring
          _ = w / w - (t + s) := by rw [hnum]
          _ = 1 - 1 := by rw [div_self hw.ne', hts]
          _ = 0 := by ring
      rw [h0] at hadd
      have hleft : t * (Real.log u - Real.log w) + s * (Real.log v - Real.log w) =
          t * Real.log u + s * Real.log v - Real.log w := by
        calc
          t * (Real.log u - Real.log w) + s * (Real.log v - Real.log w)
              = t * Real.log u + s * Real.log v - (t + s) * Real.log w := by ring
          _ = t * Real.log u + s * Real.log v - Real.log w := by rw [hts, one_mul]
      linarith
    exact ⟨hlt.le, fun _ => hlt⟩

private lemma eulerMathEntropy_eq_decomp {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerMathEntropy γ U =
      (γ - 1) * U.1 * Real.log U.1 -
        U.1 * Real.log ((U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)) / U.1) := by
  have hρ : 0 < U.1 := (mem_eulerAdmissibleSet_iff.mp hU).1
  have he : 0 < U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1) := (mem_eulerAdmissibleSet_iff.mp hU).2
  have hp : 0 < eulerPressureOfCons γ U := eulerPressureOfCons_pos hγ hU
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [eulerMathEntropy, idealGasEntropy_eq_log_decomp hγ hρ hp, eulerPressureOfCons,
    Real.log_mul hγ1.ne' he.ne', Real.log_div he.ne' hρ.ne']
  ring

theorem strictConvexOn_eulerMathEntropy {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ (eulerAdmissibleSet d) (eulerMathEntropy γ) := by
  refine ⟨convex_eulerAdmissibleSet d, ?_⟩
  intro U₁ hU₁ U₂ hU₂ hne a b ha hb hab
  set U := a • U₁ + b • U₂
  have hU : U ∈ eulerAdmissibleSet d := convex_eulerAdmissibleSet d hU₁ hU₂ ha.le hb.le hab
  set ρ₁ := U₁.1
  set ρ₂ := U₂.1
  set ρ := U.1
  set e₁ := U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)
  set e₂ := U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)
  set e := U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)
  have hρ₁ : 0 < ρ₁ := (mem_eulerAdmissibleSet_iff.mp hU₁).1
  have hρ₂ : 0 < ρ₂ := (mem_eulerAdmissibleSet_iff.mp hU₂).1
  have hρ : 0 < ρ := (mem_eulerAdmissibleSet_iff.mp hU).1
  have he₁ : 0 < e₁ := (mem_eulerAdmissibleSet_iff.mp hU₁).2
  have he₂ : 0 < e₂ := (mem_eulerAdmissibleSet_iff.mp hU₂).2
  have he : 0 < e := (mem_eulerAdmissibleSet_iff.mp hU).2
  have hρ_eq_sum : ρ = a * ρ₁ + b * ρ₂ := rfl
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  set t := a * ρ₁ / ρ
  set s := b * ρ₂ / ρ
  have ht : 0 < t := by positivity
  have hs : 0 < s := by positivity
  have hts : t + s = 1 := by
    simp only [t, s]
    rw [← add_div, ← hρ_eq_sum, div_self hρ.ne']
  have he_comb : t * (e₁ / ρ₁) + s * (e₂ / ρ₂) = (a * e₁ + b * e₂) / ρ := by
    simp only [t, s]
    field_simp
  set T₁ := (γ - 1) * (a * (ρ₁ * Real.log ρ₁) + b * (ρ₂ * Real.log ρ₂) - ρ * Real.log ρ)
  set T₂ := ρ * (Real.log ((a * e₁ + b * e₂) / ρ) -
    (t * Real.log (e₁ / ρ₁) + s * Real.log (e₂ / ρ₂)))
  set T₃ := ρ * (Real.log (e / ρ) - Real.log ((a * e₁ + b * e₂) / ρ))
  have hdecomp :
      a * eulerMathEntropy γ U₁ + b * eulerMathEntropy γ U₂ - eulerMathEntropy γ U =
        T₁ + T₂ + T₃ := by
    rw [eulerMathEntropy_eq_decomp hγ hU₁, eulerMathEntropy_eq_decomp hγ hU₂,
      eulerMathEntropy_eq_decomp hγ hU]
    change a * ((γ - 1) * ρ₁ * Real.log ρ₁ - ρ₁ * Real.log (e₁ / ρ₁)) +
        b * ((γ - 1) * ρ₂ * Real.log ρ₂ - ρ₂ * Real.log (e₂ / ρ₂)) -
        ((γ - 1) * ρ * Real.log ρ - ρ * Real.log (e / ρ)) = T₁ + T₂ + T₃
    simp only [T₁, T₂, T₃, t, s]
    field_simp
    ring
  have hlog1 := mul_log_strictConvex_aux hρ₁ hρ₂ ha hb hab
  have hlog2 := log_strictConcave_aux (div_pos he₁ hρ₁) (div_pos he₂ hρ₂) ht hs hts
  have hT₁_nonneg : 0 ≤ T₁ := by
    have hle : ρ * Real.log ρ ≤ a * (ρ₁ * Real.log ρ₁) + b * (ρ₂ * Real.log ρ₂) := by
      simpa only [← hρ_eq_sum] using hlog1.1
    exact mul_nonneg hγ1.le (sub_nonneg.mpr hle)
  have hT₂_nonneg : 0 ≤ T₂ := by
    have hle : t * Real.log (e₁ / ρ₁) + s * Real.log (e₂ / ρ₂) ≤
        Real.log ((a * e₁ + b * e₂) / ρ) := by
      simpa only [he_comb] using hlog2.1
    exact mul_nonneg hρ.le (sub_nonneg.mpr hle)
  have he_ineq : a * e₁ + b * e₂ ≤ e := internalEnergy_convex_ineq ha hb hU₁ hU₂
  have hT₃_nonneg : 0 ≤ T₃ := by
    have hdiv_le : (a * e₁ + b * e₂) / ρ ≤ e / ρ := div_le_div_of_nonneg_right he_ineq hρ.le
    have hpos_div : 0 < (a * e₁ + b * e₂) / ρ := by positivity
    exact mul_nonneg hρ.le (sub_nonneg.mpr (Real.log_le_log hpos_div hdiv_le))
  have hsum_pos : 0 < T₁ + T₂ + T₃ := by
    by_cases hρ12 : ρ₁ ≠ ρ₂
    · have hT₁_pos : 0 < T₁ := by
        have hlt : ρ * Real.log ρ < a * (ρ₁ * Real.log ρ₁) + b * (ρ₂ * Real.log ρ₂) := by
          simpa only [← hρ_eq_sum] using hlog1.2 hρ12
        exact mul_pos hγ1 (sub_pos.mpr hlt)
      linarith
    · by_cases he12 : e₁ / ρ₁ ≠ e₂ / ρ₂
      · have hT₂_pos : 0 < T₂ := by
          have hlt : t * Real.log (e₁ / ρ₁) + s * Real.log (e₂ / ρ₂) <
              Real.log ((a * e₁ + b * e₂) / ρ) := by
            simpa only [he_comb] using hlog2.2 he12
          exact mul_pos hρ (sub_pos.mpr hlt)
        linarith
      · by_cases hm12 : U₂.1 • U₁.2.1 ≠ U₁.1 • U₂.2.1
        · have hsub_ne : U₂.1 • U₁.2.1 - U₁.1 • U₂.2.1 ≠ 0 := sub_ne_zero.mpr hm12
          have hnorm_pos : 0 < ‖U₂.1 • U₁.2.1 - U₁.1 • U₂.2.1‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)
          have hdiff := internalEnergy_diff_eq ha hb hU₁ hU₂
          have hdiff_pos : 0 < e - (a * e₁ + b * e₂) := by
            have hpos :
                0 < a * b * ‖U₂.1 • U₁.2.1 - U₁.1 • U₂.2.1‖ ^ 2 /
                  (2 * U₁.1 * U₂.1 * (a * U₁.1 + b * U₂.1)) := by
              positivity
            linarith
          have hdiv_lt : (a * e₁ + b * e₂) / ρ < e / ρ :=
            div_lt_div_of_pos_right (sub_pos.mp hdiff_pos) hρ
          have hpos_div : 0 < (a * e₁ + b * e₂) / ρ := by positivity
          have hT₃_pos : 0 < T₃ :=
            mul_pos hρ (sub_pos.mpr (Real.log_lt_log hpos_div hdiv_lt))
          linarith
        · exfalso
          have hρ_eq : U₁.1 = U₂.1 := not_ne_iff.mp hρ12
          have he_div_eq : e₁ / ρ₁ = e₂ / ρ₂ := not_ne_iff.mp he12
          have hm_smul_eq : U₂.1 • U₁.2.1 = U₁.1 • U₂.2.1 := not_ne_iff.mp hm12
          have he_eq : e₁ = e₂ := by
            have he1' : e₁ = (e₁ / ρ₁) * ρ₁ := (div_mul_cancel₀ e₁ hρ₁.ne').symm
            have he2' : e₂ = (e₂ / ρ₂) * ρ₂ := (div_mul_cancel₀ e₂ hρ₂.ne').symm
            rw [he1', he2', he_div_eq, show ρ₁ = ρ₂ from hρ_eq]
          have hm_eq : U₁.2.1 = U₂.2.1 := by
            have hm' : U₁.1 • U₁.2.1 = U₁.1 • U₂.2.1 := by
              simpa only [← hρ_eq] using hm_smul_eq
            have hne0 : U₁.1 ≠ 0 := hρ₁.ne'
            have hm'' := congrArg (U₁.1⁻¹ • ·) hm'
            simpa only [inv_smul_smul₀ hne0] using hm''
          have hE_eq : U₁.2.2 = U₂.2.2 := by
            have hE1 : U₁.2.2 = e₁ + ‖U₁.2.1‖ ^ 2 / (2 * U₁.1) := by
              simp only [e₁]
              ring
            have hE2 : U₂.2.2 = e₂ + ‖U₂.2.1‖ ^ 2 / (2 * U₂.1) := by
              simp only [e₂]
              ring
            rw [hE1, hE2, he_eq, hm_eq, hρ_eq]
          exact hne (Prod.ext hρ_eq (Prod.ext hm_eq hE_eq))
  change eulerMathEntropy γ U < a * eulerMathEntropy γ U₁ + b * eulerMathEntropy γ U₂
  linarith

end ConservativeStrictConvexity

section NormalShockEntropy

/-- Rankine–Hugoniot density ratio across a normal shock of Mach number `M` in an ideal
gas with adiabatic index `γ`. -/
noncomputable def normalShockDensityRatio (γ M : ℝ) : ℝ :=
  (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2)

theorem normalShockDensityRatio_def (γ M : ℝ) :
    normalShockDensityRatio γ M = (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2) :=
  rfl

/-- Rankine–Hugoniot pressure ratio across a normal shock of Mach number `M` in an ideal
gas with adiabatic index `γ`. -/
noncomputable def normalShockPressureRatio (γ M : ℝ) : ℝ :=
  (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1)

theorem normalShockPressureRatio_def (γ M : ℝ) :
    normalShockPressureRatio γ M = (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1) :=
  rfl

/-- Dimensionless logarithmic entropy jump `log (p₂ / p₁) - γ * log (ρ₂ / ρ₁)` across a
normal shock of Mach number `M` in an ideal gas with adiabatic index `γ`. -/
noncomputable def normalShockEntropyLogJump (γ M : ℝ) : ℝ :=
  Real.log (normalShockPressureRatio γ M) - γ * Real.log (normalShockDensityRatio γ M)

theorem normalShockEntropyLogJump_def (γ M : ℝ) :
    normalShockEntropyLogJump γ M =
      Real.log (normalShockPressureRatio γ M) - γ * Real.log (normalShockDensityRatio γ M) :=
  rfl

theorem normalShockDensityRatio_gt_one {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    1 < normalShockDensityRatio γ M := by
  have hM2 : 1 < M ^ 2 := by nlinarith [sq M]
  have hγ1 : 0 < γ - 1 := by linarith
  have hden : 0 < (γ - 1) * M ^ 2 + 2 := by positivity
  rw [normalShockDensityRatio, one_lt_div hden]
  nlinarith

theorem normalShockPressureRatio_gt_one {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    1 < normalShockPressureRatio γ M := by
  have hM2 : 1 < M ^ 2 := by nlinarith [sq M]
  have hden : 0 < γ + 1 := by linarith
  rw [normalShockPressureRatio, one_lt_div hden]
  nlinarith

theorem normalShock_hugoniot_eq {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    normalShockDensityRatio γ M =
      ((γ + 1) * normalShockPressureRatio γ M + (γ - 1)) /
        ((γ - 1) * normalShockPressureRatio γ M + (γ + 1)) := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hγp : 0 < γ + 1 := by linarith
  have hγ0 : γ ≠ 0 := by linarith
  have hden1 : (γ - 1) * M ^ 2 + 2 ≠ 0 := by positivity
  rw [normalShockDensityRatio, normalShockPressureRatio]
  have hnum : (γ + 1) * ((2 * γ * M ^ 2 - (γ - 1)) / (γ + 1)) + (γ - 1) = 2 * γ * M ^ 2 := by
    field_simp
    ring
  have hden : (γ - 1) * ((2 * γ * M ^ 2 - (γ - 1)) / (γ + 1)) + (γ + 1) =
      2 * γ * ((γ - 1) * M ^ 2 + 2) / (γ + 1) := by
    field_simp
    ring
  rw [hnum, hden]
  field_simp

theorem normalShockEntropyLogJump_strictMono {γ M₁ M₂ : ℝ}
    (hγ : 1 < γ) (hM₁ : 1 ≤ M₁) (h12 : M₁ < M₂) :
    normalShockEntropyLogJump γ M₁ < normalShockEntropyLogJump γ M₂ := by
  have hs₁ : 1 ≤ M₁ ^ 2 := by nlinarith [sq M₁]
  have hs₁₂ : M₁ ^ 2 < M₂ ^ 2 := by nlinarith [sq M₁, sq M₂]
  set f : ℝ → ℝ := fun s =>
    Real.log ((2 * γ * s - (γ - 1)) / (γ + 1)) -
      γ * Real.log ((γ + 1) * s / ((γ - 1) * s + 2))
  set f' : ℝ → ℝ := fun s =>
    2 * γ * (γ - 1) * (s - 1) ^ 2 / ((2 * γ * s - (γ - 1)) * s * ((γ - 1) * s + 2))
  have hf_deriv : ∀ s ∈ Set.Icc (M₁ ^ 2) (M₂ ^ 2), HasDerivAt f (f' s) s := by
    intro s hs
    have hs1 : 1 ≤ s := le_trans hs₁ hs.1
    have hγ1 : 0 < γ - 1 := by linarith
    have hγp : 0 < γ + 1 := by linarith
    have hs0 : 0 < s := by linarith
    have hPnum : 0 < 2 * γ * s - (γ - 1) := by nlinarith
    have hRden : 0 < (γ - 1) * s + 2 := by positivity
    have hPpos : 0 < (2 * γ * s - (γ - 1)) / (γ + 1) := div_pos hPnum hγp
    have hRpos : 0 < (γ + 1) * s / ((γ - 1) * s + 2) := div_pos (mul_pos hγp hs0) hRden
    have hP : HasDerivAt (fun x => (2 * γ * x - (γ - 1)) / (γ + 1)) (2 * γ * 1 / (γ + 1)) s :=
      (((hasDerivAt_id s).const_mul (2 * γ)).sub_const (γ - 1)).div_const (γ + 1)
    have hNum : HasDerivAt (fun x => (γ + 1) * x) ((γ + 1) * 1) s :=
      (hasDerivAt_id s).const_mul (γ + 1)
    have hDen : HasDerivAt (fun x => (γ - 1) * x + 2) ((γ - 1) * 1) s :=
      ((hasDerivAt_id s).const_mul (γ - 1)).add_const 2
    have hR : HasDerivAt (fun x => (γ + 1) * x / ((γ - 1) * x + 2))
        (((γ + 1) * 1 * ((γ - 1) * s + 2) - (γ + 1) * s * ((γ - 1) * 1)) /
          ((γ - 1) * s + 2) ^ 2) s :=
      hNum.div hDen hRden.ne'
    have hraw := (hP.log hPpos.ne').sub ((hR.log hRpos.ne').const_mul γ)
    have heq :
        (2 * γ * 1 / (γ + 1)) / ((2 * γ * s - (γ - 1)) / (γ + 1)) -
          γ * ((((γ + 1) * 1 * ((γ - 1) * s + 2) - (γ + 1) * s * ((γ - 1) * 1)) /
            ((γ - 1) * s + 2) ^ 2) / ((γ + 1) * s / ((γ - 1) * s + 2))) = f' s := by
      simp only [f']
      field_simp
      ring
    exact heq ▸ hraw
  have hfc : ContinuousOn f (Set.Icc (M₁ ^ 2) (M₂ ^ 2)) :=
    fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' hs₁₂ hfc (fun s hs => hf_deriv s (Set.Ioo_subset_Icc_self hs))
  have hc1 : 1 < c := lt_of_le_of_lt hs₁ hc.1
  have hγ1 : 0 < γ - 1 := by linarith
  have hc0 : 0 < c := by linarith
  have hcP : 0 < 2 * γ * c - (γ - 1) := by nlinarith
  have hcR : 0 < (γ - 1) * c + 2 := by positivity
  have hcsq : 0 < (c - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hc1)
  have hf'_pos : 0 < f' c := by
    simp only [f']
    positivity
  have hflt : f (M₁ ^ 2) < f (M₂ ^ 2) := by
    have hmul := mul_pos (hslope ▸ hf'_pos) (sub_pos.mpr hs₁₂)
    rw [div_mul_cancel₀ _ (sub_pos.mpr hs₁₂).ne'] at hmul
    linarith
  rw [normalShockEntropyLogJump, normalShockEntropyLogJump, normalShockPressureRatio,
    normalShockPressureRatio, normalShockDensityRatio, normalShockDensityRatio]
  exact hflt

theorem normalShockEntropyLogJump_pos {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    0 < normalShockEntropyLogJump γ M := by
  have h1 : normalShockEntropyLogJump γ 1 = 0 := by
    have hγp : γ + 1 ≠ 0 := by linarith
    have hP1 : normalShockPressureRatio γ 1 = 1 := by
      rw [normalShockPressureRatio]
      field_simp
      ring
    have hR1 : normalShockDensityRatio γ 1 = 1 := by
      have hden : (γ - 1) * (1 : ℝ) ^ 2 + 2 ≠ 0 := by linarith
      rw [normalShockDensityRatio]
      field_simp
      ring
    rw [normalShockEntropyLogJump, hP1, hR1, Real.log_one, mul_zero, sub_zero]
  rw [← h1]
  exact normalShockEntropyLogJump_strictMono hγ le_rfl hM

theorem idealGasSpecificEntropy_normalShock_lt {γ ρ₁ p₁ M : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hp₁ : 0 < p₁) (hM : 1 < M) :
    idealGasSpecificEntropy γ (ρ₁ * normalShockDensityRatio γ M)
        (p₁ * normalShockPressureRatio γ M) <
      idealGasSpecificEntropy γ ρ₁ p₁ := by
  have hR : 0 < normalShockDensityRatio γ M :=
    lt_trans zero_lt_one (normalShockDensityRatio_gt_one hγ hM)
  have hP : 0 < normalShockPressureRatio γ M :=
    lt_trans zero_lt_one (normalShockPressureRatio_gt_one hγ hM)
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hρ₁γ : 0 < ρ₁ ^ γ := Real.rpow_pos_of_pos hρ₁ γ
  have h1 : idealGasSpecificEntropy γ ρ₁ p₁ =
      -(Real.log p₁ - (Real.log (γ - 1) + γ * Real.log ρ₁)) := by
    rw [idealGasSpecificEntropy, Real.log_div hp₁.ne' (mul_pos hγ1 hρ₁γ).ne',
      Real.log_mul hγ1.ne' hρ₁γ.ne', Real.log_rpow hρ₁ γ]
  have h2 : idealGasSpecificEntropy γ (ρ₁ * normalShockDensityRatio γ M)
      (p₁ * normalShockPressureRatio γ M) =
      -((Real.log p₁ + Real.log (normalShockPressureRatio γ M)) -
        (Real.log (γ - 1) + γ * (Real.log ρ₁ + Real.log (normalShockDensityRatio γ M)))) := by
    have hρ₂ : 0 < ρ₁ * normalShockDensityRatio γ M := mul_pos hρ₁ hR
    have hp₂ : 0 < p₁ * normalShockPressureRatio γ M := mul_pos hp₁ hP
    have hρ₂γ : 0 < (ρ₁ * normalShockDensityRatio γ M) ^ γ := Real.rpow_pos_of_pos hρ₂ γ
    rw [idealGasSpecificEntropy, Real.log_div hp₂.ne' (mul_pos hγ1 hρ₂γ).ne',
      Real.log_mul hp₁.ne' hP.ne', Real.log_mul hγ1.ne' hρ₂γ.ne',
      Real.log_rpow hρ₂ γ, Real.log_mul hρ₁.ne' hR.ne']
  have hjump : 0 < normalShockEntropyLogJump γ M := normalShockEntropyLogJump_pos hγ hM
  rw [normalShockEntropyLogJump] at hjump
  linarith

end NormalShockEntropy

end CompressibleEuler
