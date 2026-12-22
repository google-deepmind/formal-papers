module

public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Octadic Bandpass de la Vallée Poussin Kernels and Torus Young Inequality

Octadic bandpass de la Vallée Poussin kernels on `UnitAddCircle` and `UnitAddTorus (Fin d)`,
Young's `L^q * L^1 → L^q` convolution inequality on the unit torus, and a Nikolskii-projection
bound for octadic frequency blocks of trigonometric polynomials:

1. Vanishing of `unitVPKernel` Fourier coefficients outside `[-2(N + 1), 2(N + 1)]`
   (`fourierCoeff_unitVPKernel_eq_zero`).
2. 1D and tensorized multivariate octadic bandpass kernels (`bandpassVPKernel1D`,
   `bandpassVPKernel`) with uniform `L^1` bounds (`6` and `6^d`), unit action on the target
   octadic band `[4 * 8^a, 8^(a + 1))`, and vanishing on all other octadic bands.
3. Young's `L^q * L^1 → L^q` convolution inequality (`eLpNorm_torusConvolution_le`) for
   continuous functions on `UnitAddTorus (Fin d)` and `1 ≤ q`.
4. Exact Fourier multiplier action of `bandpassVPKernel` on trigonometric polynomials
   (`torusConvolution_trigPoly_bandpassVPKernel`) and the pointwise-to-`L^q` projection bound
   for octadic blocks inside a hyperbolic shell (`norm_octadicBlock_eval_le_eLpNorm`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, arXiv:2611.12558
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped ENNReal NNReal

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

private lemma cont_int {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma memLp_of_continuous {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [SecondCountableTopologyEither X E]
    {f : X → E} (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p μ :=
  (memLp_const ‖(⟨f, hf⟩ : C(X, E))‖).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (⟨f, hf⟩ : C(X, E)).norm_coe_le_norm x)

/-! ### 1. Vanishing of 1D de la Vallée Poussin Fourier Coefficients -/

/-- The 1D de la Vallée Poussin kernel `unitVPKernel N` has vanishing Fourier coefficients
whenever `|k| ≥ 2 * (N + 1)`. -/
theorem fourierCoeff_unitVPKernel_eq_zero {N : ℕ} {k : ℤ}
    (hk : 2 * ((N : ℝ) + 1) ≤ |(k : ℝ)|) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitVPKernel N t : ℂ)) k = 0 := by
  have hfc : AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitVPKernel N t : ℂ)) k =
      2 * AddCircle.fourierCoeff
          (fun t : UnitAddCircle ↦ (unitFejerKernel (2 * (N + 1)) t : ℂ)) k -
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitFejerKernel (N + 1) t : ℂ)) k := by
    simp only [AddCircle.fourierCoeff, unitVPKernel_def, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, smul_sub]
    rw [integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop))]
    congr 1
    rw [show (fun t : UnitAddCircle ↦
        AddCircle.fourier (-k) t • ((2 : ℂ) * (unitFejerKernel (2 * (N + 1)) t : ℂ))) =
        fun t ↦ (2 : ℂ) *
          (AddCircle.fourier (-k) t • (unitFejerKernel (2 * (N + 1)) t : ℂ)) from
      funext fun t ↦ by simp [smul_eq_mul]; ring, integral_const_mul]
  rw [hfc, fourierCoeff_unitFejerKernel (by omega), fourierCoeff_unitFejerKernel (by omega)]
  have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hge1 : 1 ≤ |(k : ℝ)| / ((N : ℝ) + 1) := (one_le_div hNp).2 (by linarith)
  have hge2 : 1 ≤ |(k : ℝ)| / (2 * ((N : ℝ) + 1)) := (one_le_div (by positivity)).2 hk
  have hreal : 2 * max (1 - |(k : ℝ)| / (2 * ((N : ℝ) + 1))) 0 -
      max (1 - |(k : ℝ)| / ((N : ℝ) + 1)) 0 = 0 := by
    rw [max_eq_right (sub_nonpos.2 hge2), max_eq_right (sub_nonpos.2 hge1)]
    ring
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    congrArg Complex.ofReal hreal

/-! ### 2. 1D and Multivariate Octadic Bandpass Kernels -/

/-- 1D octadic bandpass de la Vallée Poussin kernel isolating the frequency band
`[4 * 8^a, 8^(a + 1))` on `UnitAddCircle`. -/
def bandpassVPKernel1D (a : ℕ) (t : UnitAddCircle) : ℝ :=
  unitVPKernel (8 ^ (a + 1) - 1) t - unitVPKernel (2 * 8 ^ a - 1) t

/-- Definitional unfolding of `PaperLib.UnitAddTorus.bandpassVPKernel1D`. -/
theorem bandpassVPKernel1D_def (a : ℕ) (t : UnitAddCircle) :
    bandpassVPKernel1D a t =
      unitVPKernel (8 ^ (a + 1) - 1) t - unitVPKernel (2 * 8 ^ a - 1) t := by rfl

/-- Continuity of `bandpassVPKernel1D`. -/
@[fun_prop]
theorem continuous_bandpassVPKernel1D (a : ℕ) : Continuous (bandpassVPKernel1D a) := by
  rw [show bandpassVPKernel1D a =
      fun t ↦ unitVPKernel (8 ^ (a + 1) - 1) t - unitVPKernel (2 * 8 ^ a - 1) t from
    funext (bandpassVPKernel1D_def a)]
  fun_prop

/-- Uniform `L^1` norm bound `∫ |W_a| ≤ 6` on `UnitAddCircle`. -/
theorem integral_abs_bandpassVPKernel1D_le (a : ℕ) :
    ∫ t : UnitAddCircle, |bandpassVPKernel1D a t| ≤ 6 := by
  have hint1 : Integrable (fun t : UnitAddCircle ↦ |unitVPKernel (8 ^ (a + 1) - 1) t|) :=
    cont_int (continuous_unitVPKernel _).abs
  have hint2 : Integrable (fun t : UnitAddCircle ↦ |unitVPKernel (2 * 8 ^ a - 1) t|) :=
    cont_int (continuous_unitVPKernel _).abs
  refine (integral_mono
    (g := fun t ↦ |unitVPKernel (8 ^ (a + 1) - 1) t| + |unitVPKernel (2 * 8 ^ a - 1) t|)
    (cont_int (continuous_bandpassVPKernel1D a).abs) (hint1.add hint2) fun t ↦ ?_).trans ?_
  · rw [bandpassVPKernel1D_def]
    exact abs_sub _ _
  · rw [integral_add hint1 hint2]
    linarith [integral_abs_unitVPKernel_le (8 ^ (a + 1) - 1),
      integral_abs_unitVPKernel_le (2 * 8 ^ a - 1)]

private lemma fourierCoeff_bandpassVPKernel1D_eq_sub (a : ℕ) (k : ℤ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (bandpassVPKernel1D a t : ℂ)) k =
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitVPKernel (8 ^ (a + 1) - 1) t : ℂ)) k -
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitVPKernel (2 * 8 ^ a - 1) t : ℂ)) k := by
  simp only [AddCircle.fourierCoeff, bandpassVPKernel1D_def, Complex.ofReal_sub, smul_sub]
  exact integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop))

private lemma natCast_pow8_sub_one_add_one (a : ℕ) :
    (((8 ^ (a + 1) - 1 : ℕ) : ℝ) + 1) = (8 : ℝ) ^ (a + 1) := by
  have h1 : 1 ≤ 8 ^ (a + 1) := one_le_pow₀ (by norm_num)
  rw [Nat.cast_sub h1]; push_cast; ring

private lemma natCast_two_mul_pow8_sub_one_add_one (a : ℕ) :
    (((2 * 8 ^ a - 1 : ℕ) : ℝ) + 1) = 2 * (8 : ℝ) ^ a := by
  have h1 : 1 ≤ 2 * 8 ^ a := by have := one_le_pow₀ (a := (8 : ℕ)) (n := a) (by norm_num); omega
  rw [Nat.cast_sub h1]; push_cast; ring

/-- The 1D octadic bandpass kernel reproduces all frequencies in `[4 * 8^a, 8^(a + 1))`. -/
theorem fourierCoeff_bandpassVPKernel1D_eq_one {a : ℕ} {k : ℤ}
    (hk1 : (4 : ℤ) * 8 ^ a ≤ k) (hk2 : k < 8 ^ (a + 1)) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (bandpassVPKernel1D a t : ℂ)) k = 1 := by
  rw [fourierCoeff_bandpassVPKernel1D_eq_sub]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by
    have : (0 : ℤ) ≤ k := le_trans (by positivity) hk1
    exact_mod_cast this
  have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg hk_nonneg
  have h1 : |(k : ℝ)| ≤ (((8 ^ (a + 1) - 1 : ℕ) : ℝ) + 1) := by
    rw [hk_abs, natCast_pow8_sub_one_add_one]
    exact_mod_cast hk2.le
  have h2 : 2 * (((2 * 8 ^ a - 1 : ℕ) : ℝ) + 1) ≤ |(k : ℝ)| := by
    rw [hk_abs, natCast_two_mul_pow8_sub_one_add_one]
    have hk1R : (4 : ℝ) * (8 : ℝ) ^ a ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  rw [fourierCoeff_unitVPKernel_eq_one h1, fourierCoeff_unitVPKernel_eq_zero h2, sub_zero]

/-- The 1D octadic bandpass kernel of scale `a` annihilates all frequencies in any distinct
octadic band `[4 * 8^b, 8^(b + 1))` with `b ≠ a`. -/
theorem fourierCoeff_bandpassVPKernel1D_eq_zero_of_ne {a b : ℕ} (hab : b ≠ a) {k : ℤ}
    (hk1 : (4 : ℤ) * 8 ^ b ≤ k) (hk2 : k < 8 ^ (b + 1)) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (bandpassVPKernel1D a t : ℂ)) k = 0 := by
  rw [fourierCoeff_bandpassVPKernel1D_eq_sub]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by
    have : (0 : ℤ) ≤ k := le_trans (by positivity) hk1
    exact_mod_cast this
  have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg hk_nonneg
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hpow : (8 : ℝ) ^ (b + 1) ≤ (8 : ℝ) ^ a :=
      pow_le_pow_right₀ (by norm_num) hlt
    have hk_le : (k : ℝ) ≤ (8 : ℝ) ^ a :=
      le_trans (by exact_mod_cast hk2.le) hpow
    have h8pos : (0 : ℝ) ≤ (8 : ℝ) ^ a := by positivity
    have h1 : |(k : ℝ)| ≤ (((8 ^ (a + 1) - 1 : ℕ) : ℝ) + 1) := by
      rw [hk_abs, natCast_pow8_sub_one_add_one, pow_succ]
      linarith
    have h2 : |(k : ℝ)| ≤ (((2 * 8 ^ a - 1 : ℕ) : ℝ) + 1) := by
      rw [hk_abs, natCast_two_mul_pow8_sub_one_add_one]
      linarith
    rw [fourierCoeff_unitVPKernel_eq_one h1, fourierCoeff_unitVPKernel_eq_one h2, sub_self]
  · have hpow : (8 : ℝ) ^ (a + 1) ≤ (8 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) hgt
    have hk_ge : (4 : ℝ) * (8 : ℝ) ^ (a + 1) ≤ (k : ℝ) := by
      have hk1R : (4 : ℝ) * (8 : ℝ) ^ b ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have h8pos : (0 : ℝ) ≤ (8 : ℝ) ^ a := by positivity
    have h1 : 2 * (((8 ^ (a + 1) - 1 : ℕ) : ℝ) + 1) ≤ |(k : ℝ)| := by
      rw [hk_abs, natCast_pow8_sub_one_add_one]
      have : (0 : ℝ) ≤ (8 : ℝ) ^ (a + 1) := by positivity
      linarith
    have h2 : 2 * (((2 * 8 ^ a - 1 : ℕ) : ℝ) + 1) ≤ |(k : ℝ)| := by
      rw [hk_abs, natCast_two_mul_pow8_sub_one_add_one]
      rw [pow_succ] at hk_ge
      linarith
    rw [fourierCoeff_unitVPKernel_eq_zero h1, fourierCoeff_unitVPKernel_eq_zero h2, sub_self]

/-- Multivariate octadic bandpass de la Vallée Poussin kernel on `UnitAddTorus (Fin d)`, formed
as the coordinatewise tensor product of 1D octadic bandpass kernels. -/
def bandpassVPKernel {d : ℕ} (r : Fin d → ℕ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∏ i : Fin d, bandpassVPKernel1D (r i) (x i)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.bandpassVPKernel`. -/
theorem bandpassVPKernel_def {d : ℕ} (r : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    bandpassVPKernel r x = ∏ i : Fin d, bandpassVPKernel1D (r i) (x i) := by rfl

/-- Continuity of `bandpassVPKernel`. -/
@[fun_prop]
theorem continuous_bandpassVPKernel {d : ℕ} (r : Fin d → ℕ) :
    Continuous (bandpassVPKernel r) := by
  rw [show bandpassVPKernel r = fun x ↦ ∏ i : Fin d, bandpassVPKernel1D (r i) (x i) from
    funext (bandpassVPKernel_def r)]
  fun_prop

/-- Uniform `L^1` norm bound `∫ |W_r| ≤ 6^d` on `UnitAddTorus (Fin d)`. -/
theorem integral_abs_bandpassVPKernel_le {d : ℕ} (r : Fin d → ℕ) :
    ∫ x : UnitAddTorus (Fin d), |bandpassVPKernel r x| ≤ (6 : ℝ) ^ d := by
  change ∫ x : Fin d → UnitAddCircle, |bandpassVPKernel r x| ≤ _
  simp_rw [bandpassVPKernel_def, Finset.abs_prod]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (t : UnitAddCircle) ↦ |bandpassVPKernel1D (r i) t|)]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    fun i _ ↦ integral_abs_bandpassVPKernel1D_le (r i)).trans_eq (by simp)

/-! ### 3. Young's `L^q * L^1 → L^q` Convolution Inequality on the Unit Torus -/

private lemma continuous_torusConvolution {d : ℕ}
    {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f)
    {K : UnitAddTorus (Fin d) → ℝ} (hK : Continuous K) :
    Continuous (fun x : UnitAddTorus (Fin d) ↦
      ∫ y : UnitAddTorus (Fin d), f (x - y) * (K y : ℂ)) := by
  set Mf := ‖(⟨f, hf⟩ : C(UnitAddTorus (Fin d), ℂ))‖
  set MK := ‖(⟨K, hK⟩ : C(UnitAddTorus (Fin d), ℝ))‖
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ Mf * MK)
    (fun x ↦ (show Continuous fun y : UnitAddTorus (Fin d) ↦ f (x - y) * (K y : ℂ) by
      fun_prop).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    (integrable_const _)
    (Filter.Eventually.of_forall fun y ↦ by fun_prop)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul ((⟨f, hf⟩ : C(UnitAddTorus (Fin d), ℂ)).norm_coe_le_norm (x - y))
    ((⟨K, hK⟩ : C(UnitAddTorus (Fin d), ℝ)).norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _)

private lemma eLpNorm_eq_ofReal_rpow_integral {d : ℕ} {q : ℝ} (hq : 0 < q)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f) :
    eLpNorm f (ENNReal.ofReal q) volume =
      ENNReal.ofReal ((∫ x : UnitAddTorus (Fin d), ‖f x‖ ^ q) ^ (1 / q)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  have hcont : Continuous (fun x : UnitAddTorus (Fin d) ↦ ‖f x‖ ^ q) :=
    hf.norm.rpow_const fun _ ↦ Or.inr hq.le
  rw [← ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (one_div_pos.2 hq).le,
    ofReal_integral_eq_lintegral_ofReal (cont_int hcont)
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  exact lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

private lemma integral_rpow_torusConvolution_le_of_one_lt {d : ℕ} {q : ℝ} (hq : 1 < q)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f)
    {K : UnitAddTorus (Fin d) → ℝ} (hK : Continuous K) :
    (∫ x : UnitAddTorus (Fin d),
        ‖∫ y : UnitAddTorus (Fin d), f (x - y) * (K y : ℂ)‖ ^ q) ≤
      (∫ x : UnitAddTorus (Fin d), ‖f x‖ ^ q) * (∫ y : UnitAddTorus (Fin d), |K y|) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  set p := q.conjExponent
  have hpq : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hp0 : 0 < p := hpq.symm.pos
  set g : UnitAddTorus (Fin d) → ℂ := fun x ↦ ∫ y : UnitAddTorus (Fin d), f (x - y) * (K y : ℂ)
  have hg_cont : Continuous g := continuous_torusConvolution hf hK
  have hI_nonneg : 0 ≤ ∫ y : UnitAddTorus (Fin d), |K y| := integral_nonneg fun _ ↦ abs_nonneg _
  have hpt (x : UnitAddTorus (Fin d)) :
      ‖g x‖ ^ q ≤ (∫ y : UnitAddTorus (Fin d), ‖f (x - y)‖ ^ q * |K y|) *
        (∫ y : UnitAddTorus (Fin d), |K y|) ^ (q / p) := by
    have hnorm : ‖g x‖ ≤ ∫ y : UnitAddTorus (Fin d), ‖f (x - y)‖ * |K y| :=
      (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
    set u : UnitAddTorus (Fin d) → ℝ := fun y ↦ ‖f (x - y)‖ * |K y| ^ (1 / q)
    set v : UnitAddTorus (Fin d) → ℝ := fun y ↦ |K y| ^ (1 / p)
    have hu_cont : Continuous u := by
      have h1 : Continuous (fun y : UnitAddTorus (Fin d) ↦ ‖f (x - y)‖) := by fun_prop
      have h2 : Continuous (fun y : UnitAddTorus (Fin d) ↦ |K y| ^ (1 / q)) :=
        hK.abs.rpow_const fun _ ↦ Or.inr (one_div_pos.2 hq0).le
      exact h1.mul h2
    have hv_cont : Continuous v := hK.abs.rpow_const fun _ ↦ Or.inr (one_div_pos.2 hp0).le
    have huv_eq : ∀ y : UnitAddTorus (Fin d), ‖f (x - y)‖ * |K y| = u y * v y := fun y ↦ by
      simp only [u, v, mul_assoc]
      congr 1
      by_cases hKy : |K y| = 0
      · rw [hKy, Real.zero_rpow (one_div_pos.2 hq0).ne', zero_mul]
      · have hpos : 0 < |K y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hKy)
        rw [← Real.rpow_add hpos, hpq.one_div_add_one_div, div_one, Real.rpow_one]
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Filter.Eventually.of_forall fun y ↦ mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (abs_nonneg _) _))
      (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (memLp_of_continuous (μ := volume) hu_cont _) (memLp_of_continuous (μ := volume) hv_cont _)
    have hu_pow : (fun y ↦ u y ^ q) = fun y ↦ ‖f (x - y)‖ ^ q * |K y| := funext fun y ↦ by
      simp only [u]
      rw [Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hv_pow : (fun y ↦ v y ^ p) = fun y ↦ |K y| := funext fun y ↦ by
      simp only [v]
      rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [hu_pow, hv_pow] at hholder
    have hle1 : ‖g x‖ ≤ (∫ y : UnitAddTorus (Fin d), ‖f (x - y)‖ ^ q * |K y|) ^ (1 / q) *
        (∫ y : UnitAddTorus (Fin d), |K y|) ^ (1 / p) := by
      refine hnorm.trans ?_
      rw [show (fun y ↦ ‖f (x - y)‖ * |K y|) = fun y ↦ u y * v y from funext huv_eq]
      exact hholder
    have hJ_nonneg : 0 ≤ ∫ y : UnitAddTorus (Fin d), ‖f (x - y)‖ ^ q * |K y| :=
      integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)
    calc ‖g x‖ ^ q
        ≤ ((∫ y, ‖f (x - y)‖ ^ q * |K y|) ^ (1 / q) *
            (∫ y, |K y|) ^ (1 / p)) ^ q := Real.rpow_le_rpow (norm_nonneg _) hle1 hq0.le
      _ = ((∫ y, ‖f (x - y)‖ ^ q * |K y|) ^ (1 / q)) ^ q *
            ((∫ y, |K y|) ^ (1 / p)) ^ q :=
          Real.mul_rpow (Real.rpow_nonneg hJ_nonneg _) (Real.rpow_nonneg hI_nonneg _)
      _ = (∫ y, ‖f (x - y)‖ ^ q * |K y|) * (∫ y, |K y|) ^ (q / p) := by
          rw [← Real.rpow_mul hJ_nonneg, one_div_mul_cancel hq0.ne', Real.rpow_one,
            ← Real.rpow_mul hI_nonneg, one_div_mul_eq_div]
  have hF_cont : Continuous (fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      ‖f (z.1 - z.2)‖ ^ q * |K z.2|) := by
    have h1 : Continuous (fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
        ‖f (z.1 - z.2)‖ ^ q) :=
      ((hf.comp (continuous_fst.sub continuous_snd)).norm).rpow_const fun _ ↦ Or.inr hq0.le
    exact h1.mul (hK.comp continuous_snd).abs
  have hJ_cont : Continuous (fun x : UnitAddTorus (Fin d) ↦
      ∫ y : UnitAddTorus (Fin d), ‖f (x - y)‖ ^ q * |K y|) := by
    set M := ‖(⟨_, hF_cont⟩ : C(UnitAddTorus (Fin d) × UnitAddTorus (Fin d), ℝ))‖
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ M)
      (fun x ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x ↦ Filter.Eventually.of_forall fun y ↦
        (⟨_, hF_cont⟩ : C(UnitAddTorus (Fin d) × UnitAddTorus (Fin d), ℝ)).norm_coe_le_norm (x, y))
      (integrable_const _)
      (Filter.Eventually.of_forall fun y ↦
        hF_cont.comp (continuous_id.prodMk continuous_const))
  have hswap : ∫ x : UnitAddTorus (Fin d), ∫ y : UnitAddTorus (Fin d), ‖f (x - y)‖ ^ q * |K y| =
      (∫ x : UnitAddTorus (Fin d), ‖f x‖ ^ q) * (∫ y : UnitAddTorus (Fin d), |K y|) := by
    rw [MeasureTheory.integral_integral_swap_of_hasCompactSupport
      (f := fun x y : UnitAddTorus (Fin d) ↦ ‖f (x - y)‖ ^ q * |K y|)
      hF_cont (.of_compactSpace _)]
    simp_rw [integral_mul_const]
    have htrans (y : UnitAddTorus (Fin d)) :
        ∫ x : UnitAddTorus (Fin d), ‖f (x - y)‖ ^ q = ∫ x : UnitAddTorus (Fin d), ‖f x‖ ^ q :=
      MeasureTheory.integral_sub_right_eq_self (fun x ↦ ‖f x‖ ^ q) y
    simp_rw [htrans]
    rw [integral_const_mul]
  have hrhs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (∫ y : UnitAddTorus (Fin d), ‖f (x - y)‖ ^ q * |K y|) *
        (∫ y : UnitAddTorus (Fin d), |K y|) ^ (q / p)) :=
    cont_int (hJ_cont.mul continuous_const)
  have hlhs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦ ‖g x‖ ^ q) :=
    cont_int (hg_cont.norm.rpow_const fun _ ↦ Or.inr hq0.le)
  calc ∫ x, ‖g x‖ ^ q
      ≤ ∫ x, (∫ y, ‖f (x - y)‖ ^ q * |K y|) * (∫ y, |K y|) ^ (q / p) :=
        integral_mono hlhs_int hrhs_int hpt
    _ = (∫ x, ∫ y, ‖f (x - y)‖ ^ q * |K y|) * (∫ y, |K y|) ^ (q / p) := integral_mul_const _ _
    _ = (∫ x, ‖f x‖ ^ q) * ((∫ y, |K y|) * (∫ y, |K y|) ^ (q / p)) := by rw [hswap, mul_assoc]
    _ = (∫ x, ‖f x‖ ^ q) * (∫ y, |K y|) ^ q := by
        congr 1
        by_cases hI : ∫ y : UnitAddTorus (Fin d), |K y| = 0
        · rw [hI, zero_mul, Real.zero_rpow hq0.ne']
        · have hIpos : 0 < ∫ y : UnitAddTorus (Fin d), |K y| :=
            lt_of_le_of_ne hI_nonneg (Ne.symm hI)
          conv_lhs => lhs; rw [← Real.rpow_one (∫ y, |K y|)]
          rw [← Real.rpow_add hIpos]
          congr 1
          have h1 := hpq.one_div_add_one_div
          field_simp [hq0.ne', hp0.ne'] at h1 ⊢
          linarith

/-- **Young's `L^q * L^1 → L^q` convolution inequality** on `UnitAddTorus (Fin d)` for
continuous functions `f`, `K` and `1 ≤ q`. -/
theorem eLpNorm_torusConvolution_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f)
    {K : UnitAddTorus (Fin d) → ℝ} (hK : Continuous K) :
    eLpNorm (fun x ↦ ∫ y : UnitAddTorus (Fin d), f (x - y) * (K y : ℂ))
        (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (∫ y : UnitAddTorus (Fin d), |K y|) *
        eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set g : UnitAddTorus (Fin d) → ℂ := fun x ↦ ∫ y : UnitAddTorus (Fin d), f (x - y) * (K y : ℂ)
  have hg_cont : Continuous g := continuous_torusConvolution hf hK
  have hI_nonneg : 0 ≤ ∫ y : UnitAddTorus (Fin d), |K y| := integral_nonneg fun _ ↦ abs_nonneg _
  rw [eLpNorm_eq_ofReal_rpow_integral hq0 hg_cont, eLpNorm_eq_ofReal_rpow_integral hq0 hf,
    ← ENNReal.ofReal_mul hI_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp only [Real.rpow_one, div_one]
    have hF_cont : Continuous (fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
        ‖f (z.1 - z.2)‖ * |K z.2|) :=
      (hf.comp (continuous_fst.sub continuous_snd)).norm.mul (hK.comp continuous_snd).abs
    have hJ_cont : Continuous (fun x : UnitAddTorus (Fin d) ↦
        ∫ y : UnitAddTorus (Fin d), ‖f (x - y)‖ * |K y|) := by
      set M := ‖(⟨_, hF_cont⟩ : C(UnitAddTorus (Fin d) × UnitAddTorus (Fin d), ℝ))‖
      refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ M)
        (fun x ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun x ↦ Filter.Eventually.of_forall fun y ↦
          (⟨_, hF_cont⟩ : C(UnitAddTorus (Fin d) × UnitAddTorus (Fin d), ℝ)).norm_coe_le_norm (x,
            y))
        (integrable_const _)
        (Filter.Eventually.of_forall fun y ↦
          hF_cont.comp (continuous_id.prodMk continuous_const))
    have hpt (x : UnitAddTorus (Fin d)) :
        ‖g x‖ ≤ ∫ y : UnitAddTorus (Fin d), ‖f (x - y)‖ * |K y| :=
      (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
    calc ∫ x, ‖g x‖
        ≤ ∫ x, ∫ y, ‖f (x - y)‖ * |K y| :=
          integral_mono (cont_int hg_cont.norm) (cont_int hJ_cont) hpt
      _ = ∫ y, ∫ x, ‖f (x - y)‖ * |K y| :=
          MeasureTheory.integral_integral_swap_of_hasCompactSupport
            (f := fun x y : UnitAddTorus (Fin d) ↦ ‖f (x - y)‖ * |K y|)
            hF_cont (.of_compactSpace _)
      _ = (∫ y, |K y|) * (∫ x, ‖f x‖) := by
          simp_rw [integral_mul_const]
          have htrans (y : UnitAddTorus (Fin d)) :
              ∫ x : UnitAddTorus (Fin d), ‖f (x - y)‖ = ∫ x : UnitAddTorus (Fin d), ‖f x‖ :=
            MeasureTheory.integral_sub_right_eq_self (fun x ↦ ‖f x‖) y
          simp_rw [htrans]
          rw [integral_const_mul, mul_comm]
  · have hstep := integral_rpow_torusConvolution_le_of_one_lt hq1 hf hK
    have hfq_nonneg : 0 ≤ ∫ x : UnitAddTorus (Fin d), ‖f x‖ ^ q :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc (∫ x, ‖g x‖ ^ q) ^ (1 / q)
        ≤ ((∫ x, ‖f x‖ ^ q) * (∫ y, |K y|) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hstep (one_div_pos.2 hq0).le
      _ = (∫ x, ‖f x‖ ^ q) ^ (1 / q) * ((∫ y, |K y|) ^ q) ^ (1 / q) :=
          Real.mul_rpow hfq_nonneg (Real.rpow_nonneg hI_nonneg _)
      _ = (∫ y, |K y|) * (∫ x, ‖f x‖ ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul hI_nonneg, mul_one_div_cancel hq0.ne', Real.rpow_one, mul_comm]

/-! ### 4. Action on Trigonometric Polynomials and Octadic Block Projection Bound -/

/-- Convolving a trigonometric polynomial with `bandpassVPKernel r` multiplies each Fourier
mode `k` by the product of 1D Fourier coefficients of `bandpassVPKernel1D (r i)` at `k i`. -/
theorem torusConvolution_trigPoly_bandpassVPKernel {d : ℕ} (r : Fin d → ℕ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    (∫ y : UnitAddTorus (Fin d),
        (∑ k ∈ S, c k * mFourier k (x - y)) * (bandpassVPKernel r y : ℂ)) =
      ∑ k ∈ S, c k *
        (∏ i : Fin d,
          AddCircle.fourierCoeff
            (fun t : UnitAddCircle ↦ (bandpassVPKernel1D (r i) t : ℂ)) (k i)) *
        mFourier k x := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun _ _ ↦ cont_int (by fun_prop)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun y : UnitAddTorus (Fin d) ↦
        c k * mFourier k (x - y) * (bandpassVPKernel r y : ℂ)) =
      fun y ↦ c k * ∏ i : Fin d,
        (AddCircle.fourier (k i) (x i - y i) * (bandpassVPKernel1D (r i) (y i) : ℂ)) from
    funext fun y ↦ by
      rw [bandpassVPKernel_def, Complex.ofReal_prod, mul_assoc]
      congr 1
      change (∏ i : Fin d, AddCircle.fourier (k i) (x i - y i)) *
          (∏ i : Fin d, (bandpassVPKernel1D (r i) (y i) : ℂ)) = _
      rw [← Finset.prod_mul_distrib],
    integral_const_mul, mul_assoc]
  congr 1
  change (∫ y : Fin d → UnitAddCircle,
      ∏ i : Fin d,
        (AddCircle.fourier (k i) (x i - y i) * (bandpassVPKernel1D (r i) (y i) : ℂ))) = _
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (t : UnitAddCircle) ↦
      AddCircle.fourier (k i) (x i - t) * (bandpassVPKernel1D (r i) t : ℂ))]
  have h1d (i : Fin d) :
      (∫ t : UnitAddCircle,
          AddCircle.fourier (k i) (x i - t) * (bandpassVPKernel1D (r i) t : ℂ)) =
        AddCircle.fourierCoeff
            (fun t : UnitAddCircle ↦ (bandpassVPKernel1D (r i) t : ℂ)) (k i) *
          AddCircle.fourier (k i) (x i) := by
    rw [show (fun t : UnitAddCircle ↦
          AddCircle.fourier (k i) (x i - t) * (bandpassVPKernel1D (r i) t : ℂ)) =
        fun t ↦ AddCircle.fourier (k i) (x i) *
          (AddCircle.fourier (-(k i)) t • (bandpassVPKernel1D (r i) t : ℂ)) from funext fun t ↦ by
        rw [AddCircle.fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, AddCircle.toCircle_add,
          ← neg_zsmul, Circle.coe_mul, ← AddCircle.fourier_apply, ← AddCircle.fourier_apply,
          smul_eq_mul]
        ring,
      integral_const_mul, mul_comm,
      show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
        simp [AddCircle.volume_eq_smul_haarAddCircle]]
    rfl
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib]
  rfl

/-- **Octadic block Nikolskii–projection bound**: for any `1 ≤ q`, hyperbolic shell level `R`,
octadic scale vector `r₀` with `∑ i, r₀ i = R`, and trigonometric polynomial `f` supported on
the union of octadic blocks of level `R`, the `r₀`-th octadic block satisfies a pointwise bound
in terms of the `L^q` norm of the full shell polynomial `f`. -/
theorem norm_octadicBlock_eval_le_eLpNorm {d : ℕ} {q : ℝ} (hq : 1 ≤ q) (R : ℕ)
    (r₀ : Fin d → ℕ) (hr₀ : ∑ i, r₀ i = R) (c : (Fin d → ℤ) → ℂ) (x₀ : UnitAddTorus (Fin d)) :
    ‖∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Ico ((4 : ℤ) * 8 ^ (r₀ i)) (8 ^ (r₀ i + 1))),
        c k * mFourier k x₀‖ ≤
      (270 : ℝ) ^ d * (4 : ℝ) ^ ((d : ℝ) / q) * ((8 : ℝ) ^ R) ^ (1 / q) *
        (eLpNorm (fun x ↦
          ∑ k ∈ ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (R + 1)).filter
            fun r ↦ ∑ i, r i = R).biUnion
            (fun r ↦ Fintype.piFinset fun i ↦
              Finset.Ico ((4 : ℤ) * 8 ^ (r i)) (8 ^ (r i + 1))),
            c k * mFourier k x) (ENNReal.ofReal q) volume).toReal := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let block : (Fin d → ℕ) → Finset (Fin d → ℤ) :=
    fun r ↦ Fintype.piFinset fun i ↦ Finset.Ico ((4 : ℤ) * 8 ^ (r i)) (8 ^ (r i + 1))
  let indexSet : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (R + 1)).filter fun r ↦ ∑ i, r i = R
  let S : Finset (Fin d → ℤ) := indexSet.biUnion block
  let f : UnitAddTorus (Fin d) → ℂ := fun x ↦ ∑ k ∈ S, c k * mFourier k x
  let g : UnitAddTorus (Fin d) → ℂ := fun x ↦ ∑ k ∈ block r₀, c k * mFourier k x
  have hf_cont : Continuous f := by fun_prop
  have hr₀_mem : r₀ ∈ indexSet := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_range.2 ?_, hr₀⟩
    have hle : r₀ i ≤ ∑ j : Fin d, r₀ j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hsub_S : block r₀ ⊆ S := Finset.subset_biUnion_of_mem block hr₀_mem
  have hg_conv : g =
    fun x ↦ ∫ y : UnitAddTorus (Fin d), f (x - y) * (bandpassVPKernel r₀ y : ℂ) := by
    funext x
    rw [torusConvolution_trigPoly_bandpassVPKernel r₀ S c x]
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
      (Finset.sum_subset hsub_S fun k hkS hknot ↦ ?_)
    · have hprod : (∏ i : Fin d,
          AddCircle.fourierCoeff
            (fun t : UnitAddCircle ↦ (bandpassVPKernel1D (r₀ i) t : ℂ)) (k i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          have hki := Finset.mem_Ico.1 ((Fintype.mem_piFinset.1 hk) i)
          exact fourierCoeff_bandpassVPKernel1D_eq_one hki.1 hki.2
      rw [hprod, mul_one]
    · rw [Finset.mem_biUnion] at hkS
      obtain ⟨r, -, hkr⟩ := hkS
      have hne : r ≠ r₀ := fun h ↦ hknot (h ▸ hkr)
      obtain ⟨i, hi⟩ : ∃ i : Fin d, r i ≠ r₀ i := Function.ne_iff.1 hne
      have hki := Finset.mem_Ico.1 ((Fintype.mem_piFinset.1 hkr) i)
      have hzero :
          AddCircle.fourierCoeff
            (fun t : UnitAddCircle ↦ (bandpassVPKernel1D (r₀ i) t : ℂ)) (k i) = 0 :=
        fourierCoeff_bandpassVPKernel1D_eq_zero_of_ne hi hki.1 hki.2
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero, zero_mul]
  let m : Fin d → ℕ := fun i ↦ 3 * r₀ i + 2
  have hsub_box : block r₀ ⊆ mixedFreqBox m := fun k hk ↦ by
    rw [mem_mixedFreqBox]
    intro i
    have hki := Finset.mem_Ico.1 ((Fintype.mem_piFinset.1 hk) i)
    have hpow : (8 : ℤ) ^ (r₀ i + 1) = (2 : ℤ) ^ (m i + 1) := by
      rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num, ← pow_mul,
        show 3 * (r₀ i + 1) = m i + 1 by dsimp only [m]; omega]
    have hnonneg : (0 : ℤ) ≤ 4 * 8 ^ (r₀ i) := by positivity
    have hpow_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (m i + 1) := by positivity
    exact ⟨by linarith, by linarith⟩
  let c' : (Fin d → ℤ) → ℂ := fun k ↦ if k ∈ block r₀ then c k else 0
  have hg_eq_box (x : UnitAddTorus (Fin d)) : g x = ∑ k ∈ mixedFreqBox m, c' k * mFourier k x :=
    (Finset.sum_congr rfl fun k hk ↦ by simp [c', hk]).trans
      (Finset.sum_subset hsub_box fun k _ hknot ↦ by simp [c', hknot])
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hbern := norm_trigPoly_le_eLpNorm hp_ge1 m c' x₀
  simp only [ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hq0.le] at hbern
  have hbern' : ‖g x₀‖ ≤ (45 : ℝ) ^ d *
      (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * (1 / q)) *
      (eLpNorm g (ENNReal.ofReal q) volume).toReal := by
    simpa [← hg_eq_box] using hbern
  have hyoung_enn : eLpNorm g (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((6 : ℝ) ^ d) * eLpNorm f (ENNReal.ofReal q) volume := by
    rw [hg_conv]
    refine (eLpNorm_torusConvolution_le hq hf_cont (continuous_bandpassVPKernel r₀)).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (integral_abs_bandpassVPKernel_le r₀)) _
  have hyoung : (eLpNorm g (ENNReal.ofReal q) volume).toReal ≤
      (6 : ℝ) ^ d * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
    have hne : ENNReal.ofReal ((6 : ℝ) ^ d) * eLpNorm f (ENNReal.ofReal q) volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_of_continuous hf_cont _).eLpNorm_ne_top
    have htr := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hne hyoung_enn) hne).2 hyoung_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  have hexp : (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * (1 / q)) =
      (4 : ℝ) ^ ((d : ℝ) / q) * ((8 : ℝ) ^ R) ^ (1 / q) := by
    have hsum : ∑ i : Fin d, (m i : ℝ) = 3 * (R : ℝ) + 2 * (d : ℝ) := by
      have h1 : ∑ i : Fin d, (m i : ℝ) =
          3 * (∑ i : Fin d, (r₀ i : ℝ)) + ∑ _i : Fin d, (2 : ℝ) := by
        simp only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib,
          Finset.mul_sum]
      have h2 : ∑ i : Fin d, (r₀ i : ℝ) = (R : ℝ) := by exact_mod_cast hr₀
      rw [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    have h4 : (4 : ℝ) ^ ((d : ℝ) / q) = (2 : ℝ) ^ (2 * (d : ℝ) * (1 / q)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have h8 : ((8 : ℝ) ^ R) ^ (1 / q) = (2 : ℝ) ^ (3 * (R : ℝ) * (1 / q)) := by
      rw [← Real.rpow_natCast (8 : ℝ) R, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
    rw [h4, h8, ← Real.rpow_add two_pos]
    congr 1; ring
  have hconst : (45 : ℝ) ^ d * (6 : ℝ) ^ d = (270 : ℝ) ^ d := by
    rw [← mul_pow]; norm_num
  calc ‖g x₀‖
      ≤ (45 : ℝ) ^ d * (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * (1 / q)) *
          (eLpNorm g (ENNReal.ofReal q) volume).toReal := hbern'
    _ ≤ (45 : ℝ) ^ d * (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * (1 / q)) *
          ((6 : ℝ) ^ d * (eLpNorm f (ENNReal.ofReal q) volume).toReal) :=
        mul_le_mul_of_nonneg_left hyoung (by positivity)
    _ = (270 : ℝ) ^ d * (4 : ℝ) ^ ((d : ℝ) / q) * ((8 : ℝ) ^ R) ^ (1 / q) *
          (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
        rw [hexp, ← hconst]; ring

end PaperLib.UnitAddTorus
