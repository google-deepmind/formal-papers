module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Centered Angular Fourier Grids, Sample DFTs, Non-Resonant Submanifolds, and Torus Riemann Sums

This module formalizes discrete-time spectral Fourier grid theory over centered angular frequencies
in $(-\pi, \pi]$ under standard Lean axioms:
1. Centered angular Fourier grids (`fourierGridIdx`, `angularFourierFreq`, `angularFourierGrid`),
   modular bijection `fourierGridIdxEquivZMod`, and torus representative `torusMod2Pi`.
2. One-sided Dirichlet kernel `oneSidedDirichlet`, trigonometric bounds, and dual character
   orthogonality `sum_angularFourierGrid_cexp_sub`.
3. Sample DFT `sampleDFT`, inversion, Plancherel identity, higher-order periodograms
   `higherPeriodogram` (`zeroSumAugment`), and non-resonant frequency geometry (`isNonResonantFreq`,
   `nonResonantIndicator`, `card_filter_not_isNonResonantFreq_le`,
   `volume_pi_Icc_not_isNonResonantFreq_zero`).
4. Multidimensional torus step approximations (`torusGridCell`, `torusStepApprox`), dominated
   Riemann-sum convergence `tendsto_angularFourierGrid_riemannSum`, and $O(T^{-1})$ discretization
   bounds (`setIntegral_Ioc_mul_sub_sum_le`, `setIntegral_Ioc_eq_setIntegral_Icc`).

## References

* Dhrubajyoti Ghosh, Tucker McElroy, Soumendra Lahiri, *Polyspectral Mean Estimation of General
  Nonlinear Processes*, arXiv:2410.15187 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ComplexConjugate Filter Finset MeasureTheory
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Centered Angular Fourier Grid, Modular Bijection, and Torus Reduction -/
section CenteredFourierGrid

/-- Centered integer index set $\{-\lfloor (T-1)/2\rfloor, \dots, \lfloor T/2\rfloor\}$. -/
def fourierGridIdx (T : ℕ) : Finset ℤ :=
  if T = 0 then ∅ else Finset.Icc (-(((T - 1) / 2 : ℕ) : ℤ)) (((T / 2 : ℕ) : ℤ))

theorem fourierGridIdx_def (T : ℕ) : fourierGridIdx T =
    if T = 0 then ∅ else Finset.Icc (-(((T - 1) / 2 : ℕ) : ℤ)) (((T / 2 : ℕ) : ℤ)) := rfl

/-- Centered angular Fourier frequency $\theta_{T,\ell} = 2\pi \ell / T$. -/
noncomputable def angularFourierFreq (T : ℕ) (ℓ : ℤ) : ℝ := 2 * Real.pi * (ℓ : ℝ) / (T : ℝ)

theorem angularFourierFreq_def (T : ℕ) (ℓ : ℤ) :
    angularFourierFreq T ℓ = 2 * Real.pi * (ℓ : ℝ) / (T : ℝ) := rfl

/-- Centered angular Fourier frequency grid $\{\theta_{T,\ell} : \ell \in \mathcal{J}_T\}$. -/
noncomputable def angularFourierGrid (T : ℕ) : Finset ℝ :=
  (fourierGridIdx T).image (angularFourierFreq T)

theorem angularFourierGrid_def (T : ℕ) :
    angularFourierGrid T = (fourierGridIdx T).image (angularFourierFreq T) := rfl

@[simp, grind =] theorem fourierGridIdx_zero : fourierGridIdx 0 = ∅ := by simp [fourierGridIdx_def]

@[simp, grind =] theorem angularFourierGrid_zero : angularFourierGrid 0 = ∅ := by
  simp [angularFourierGrid_def]

@[simp, grind =] theorem angularFourierFreq_zero_right (T : ℕ) : angularFourierFreq T 0 = 0 := by
  simp [angularFourierFreq_def]

@[simp, grind =] theorem angularFourierFreq_neg (T : ℕ) (ℓ : ℤ) :
    angularFourierFreq T (-ℓ) = -angularFourierFreq T ℓ := by
  simp only [angularFourierFreq_def, Int.cast_neg]; ring

/-- The centered integer grid `fourierGridIdx T` has exact cardinality `T`. -/
@[simp, grind =] theorem card_fourierGridIdx (T : ℕ) : (fourierGridIdx T).card = T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT; · simp
  rw [fourierGridIdx_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hT.ne'), Int.card_Icc,
    show ((T / 2 : ℕ) : ℤ) + 1 - -(((T - 1) / 2 : ℕ) : ℤ) = (T : ℤ) by omega, Int.toNat_natCast]

/-- For $1 \le T$, `angularFourierFreq T` is injective on $\mathbb{Z}$. -/
theorem angularFourierFreq_injective {T : ℕ} (hT : 1 ≤ T) :
    Function.Injective (angularFourierFreq T) := fun a b hab ↦ by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  simp only [angularFourierFreq_def, div_eq_div_iff hT_pos.ne' hT_pos.ne'] at hab
  exact Int.cast_injective <| mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) <|
    mul_right_cancel₀ hT_pos.ne' hab

/-- The centered angular Fourier grid `angularFourierGrid T` has exact cardinality `T`. -/
@[simp, grind =] theorem card_angularFourierGrid (T : ℕ) : (angularFourierGrid T).card = T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT; · simp
  rw [angularFourierGrid_def, Finset.card_image_of_injective _ (angularFourierFreq_injective hT),
    card_fourierGridIdx]

theorem mem_fourierGridIdx_iff {T : ℕ} (hT : 1 ≤ T) {ℓ : ℤ} :
    ℓ ∈ fourierGridIdx T ↔ -(T : ℤ) < 2 * ℓ ∧ 2 * ℓ ≤ (T : ℤ) := by
  rw [fourierGridIdx_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Finset.mem_Icc]; omega

theorem angularFourierFreq_mem_Ioc {T : ℕ} (hT : 1 ≤ T) {ℓ : ℤ} (hℓ : ℓ ∈ fourierGridIdx T) :
    angularFourierFreq T ℓ ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [mem_fourierGridIdx_iff hT] at hℓ; have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hl : -(T : ℝ) < 2 * (ℓ : ℝ) ∧ 2 * (ℓ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hℓ
  exact ⟨(lt_div_iff₀ hT_pos).2 (by nlinarith [Real.pi_pos]),
    (div_le_iff₀ hT_pos).2 (by nlinarith [Real.pi_pos])⟩

/-- Membership in `angularFourierGrid T` ($1 \le T$) gives $(-\pi, \pi] \cap (2\pi/T)\mathbb{Z}$. -/
theorem mem_angularFourierGrid_iff {T : ℕ} (hT : 1 ≤ T) {θ : ℝ} :
    θ ∈ angularFourierGrid T ↔
      θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ ∃ ℓ : ℤ, θ = angularFourierFreq T ℓ := by
  refine ⟨fun hθ ↦ ?_, fun ⟨hθ_Ioc, ℓ, hℓ⟩ ↦ ?_⟩
  · rcases Finset.mem_image.1 hθ with ⟨ℓ, hℓ, rfl⟩; exact ⟨angularFourierFreq_mem_Ioc hT hℓ, ℓ, rfl⟩
  · subst hℓ; refine Finset.mem_image.2 ⟨ℓ, (mem_fourierGridIdx_iff hT).2 ?_, rfl⟩
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
    rw [angularFourierFreq_def, Set.mem_Ioc] at hθ_Ioc
    have h1 := (lt_div_iff₀ hT_pos).1 hθ_Ioc.1; have h2 := (div_le_iff₀ hT_pos).1 hθ_Ioc.2
    exact ⟨by exact_mod_cast (by nlinarith [Real.pi_pos] : -(T : ℝ) < 2 * (ℓ : ℝ)),
      by exact_mod_cast (by nlinarith [Real.pi_pos] : 2 * (ℓ : ℝ) ≤ (T : ℝ))⟩

theorem zero_mem_angularFourierGrid {T : ℕ} (hT : 1 ≤ T) : (0 : ℝ) ∈ angularFourierGrid T :=
  (mem_angularFourierGrid_iff hT).2 ⟨⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩, 0, by simp⟩

/-- Frequencies $\theta, \mu \in \mathcal{F}_T$ ($1 \le T$) agree mod $2\pi$ iff $\theta = \mu$. -/
theorem angularFourierGrid_sub_mem_two_pi_int_iff {T : ℕ} (hT : 1 ≤ T) {θ μ : ℝ}
    (hθ : θ ∈ angularFourierGrid T) (hμ : μ ∈ angularFourierGrid T) :
    (∃ m : ℤ, θ - μ = 2 * Real.pi * (m : ℝ)) ↔ θ = μ := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ⟨0, by simp [h]⟩⟩
  have hθI := ((mem_angularFourierGrid_iff hT).1 hθ).1
  have hμI := ((mem_angularFourierGrid_iff hT).1 hμ).1
  have hm_int : (-1 : ℤ) < m ∧ m < 1 :=
    ⟨by exact_mod_cast (by nlinarith [Real.pi_pos, hθI.1, hμI.2] : (-1 : ℝ) < m),
      by exact_mod_cast (by nlinarith [Real.pi_pos, hθI.2, hμI.1] : (m : ℝ) < 1)⟩
  rw [show m = 0 by omega, Int.cast_zero, mul_zero] at hm; exact sub_eq_zero.mp hm

private lemma fourierGrid_int_eq_of_dvd {T : ℕ} {a b : ℤ}
    (ha : -(T : ℤ) < 2 * a ∧ 2 * a ≤ (T : ℤ))
    (hb : -(T : ℤ) < 2 * b ∧ 2 * b ≤ (T : ℤ)) (hdvd : (T : ℤ) ∣ a - b) : a = b := by
  rcases hdvd with ⟨k, hk⟩; obtain rfl : k = 0 := by nlinarith [show (0 : ℤ) < T by omega]
  simp at hk; omega

/-- Modular bijection $\ell \mapsto (\ell \bmod T)$ between `fourierGridIdx T` and `ZMod T`. -/
noncomputable def fourierGridIdxEquivZMod {T : ℕ} [NeZero T] : fourierGridIdx T ≃ ZMod T :=
  have hinj : Function.Injective (fun ℓ : fourierGridIdx T ↦ (ℓ.val : ZMod T)) := fun a b hab ↦ by
    have hT : 1 ≤ T := Nat.pos_of_ne_zero (NeZero.ne T)
    exact Subtype.ext <| fourierGrid_int_eq_of_dvd ((mem_fourierGridIdx_iff hT).1 a.property)
      ((mem_fourierGridIdx_iff hT).1 b.property)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub]; exact sub_eq_zero.mpr hab))
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [ZMod.card]⟩)

@[simp] theorem fourierGridIdxEquivZMod_apply {T : ℕ} [NeZero T] (ℓ : fourierGridIdx T) :
    fourierGridIdxEquivZMod ℓ = (ℓ.val : ZMod T) := by simp [fourierGridIdxEquivZMod]

/-- Canonical modular representative in $(-\pi, \pi]$ modulo $2\pi$. -/
noncomputable def torusMod2Pi (x : ℝ) : ℝ := toIocMod Real.two_pi_pos (-Real.pi) x

theorem torusMod2Pi_def (x : ℝ) : torusMod2Pi x = toIocMod Real.two_pi_pos (-Real.pi) x := rfl

theorem torusMod2Pi_mem_Ioc (x : ℝ) : torusMod2Pi x ∈ Set.Ioc (-Real.pi) Real.pi := by
  simpa [torusMod2Pi_def, neg_add_eq_sub, two_mul] using
    toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) x

theorem exists_int_sub_torusMod2Pi (x : ℝ) :
    ∃ m : ℤ, x - torusMod2Pi x = 2 * Real.pi * (m : ℝ) :=
  ⟨toIocDiv Real.two_pi_pos (-Real.pi) x, by
    rw [torusMod2Pi_def, self_sub_toIocMod, zsmul_eq_mul]; ring⟩

@[simp] theorem torusMod2Pi_eq_self {x : ℝ} :
    torusMod2Pi x = x ↔ x ∈ Set.Ioc (-Real.pi) Real.pi := by
  simpa [torusMod2Pi_def, neg_add_eq_sub, two_mul] using
    (toIocMod_eq_self (hp := Real.two_pi_pos) (a := -Real.pi) (b := x))

@[simp, grind =] theorem torusMod2Pi_add_two_pi_int (x : ℝ) (m : ℤ) :
    torusMod2Pi (x + 2 * Real.pi * (m : ℝ)) = torusMod2Pi x := by
  simpa [torusMod2Pi_def, zsmul_eq_mul, mul_comm (m : ℝ)] using
    toIocMod_add_zsmul Real.two_pi_pos (-Real.pi) x m

/-- Reducing $\theta_{T,\ell}$ modulo $2\pi$ lands in `angularFourierGrid T` ($1 \le T$). -/
theorem torusMod2Pi_mem_angularFourierGrid {T : ℕ} (hT : 1 ≤ T) (ℓ : ℤ) :
    torusMod2Pi (angularFourierFreq T ℓ) ∈ angularFourierGrid T := by
  obtain ⟨m, hm⟩ := exists_int_sub_torusMod2Pi (angularFourierFreq T ℓ)
  have hT_ne : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  refine (mem_angularFourierGrid_iff hT).2 ⟨torusMod2Pi_mem_Ioc _, ℓ - (T : ℤ) * m, ?_⟩
  rw [show torusMod2Pi (angularFourierFreq T ℓ) = angularFourierFreq T ℓ - 2 * Real.pi * (m : ℝ)
    by linarith, angularFourierFreq_def, angularFourierFreq_def]
  push_cast; field_simp [hT_ne]

theorem measurable_torusMod2Pi : Measurable torusMod2Pi := by
  rw [show torusMod2Pi = fun x : ℝ ↦
      Real.pi - Int.fract ((Real.pi - x) / (2 * Real.pi)) * (2 * Real.pi) by
    ext x; rw [torusMod2Pi_def, toIocMod_eq_sub_fract_mul Real.two_pi_pos (-Real.pi) x]; ring_nf]
  exact measurable_const.sub (((measurable_const.sub measurable_id).div_const _).fract.mul_const _)

theorem ae_continuousAt_torusMod2Pi :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)),
      ContinuousAt torusMod2Pi x := by
  have hmem : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)),
      x ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))).symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem] with x hx
  refine continuousAt_toIocMod Real.two_pi_pos (-Real.pi) fun hmod ↦ ?_
  rcases AddCommGroup.modEq_iff_zsmul'.1 hmod with ⟨m, hm⟩; rw [zsmul_eq_mul] at hm
  have : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith [Real.pi_pos, hx.1, hx.2] : (-1 : ℝ) < m)
  have : m < 0 := by exact_mod_cast (by nlinarith [Real.pi_pos, hx.1] : (m : ℝ) < 0)
  omega
end CenteredFourierGrid

/-! ### 2. One-Sided Dirichlet Kernel and Dual Character Orthogonality -/
section OneSidedDirichlet

/-- One-sided Dirichlet kernel $\Delta_T(\theta) = \sum_{t = 1}^{T} e^{-i \theta t}$. -/
noncomputable def oneSidedDirichlet (T : ℕ) (θ : ℝ) : ℂ :=
  ∑ t ∈ Finset.Icc 1 T, Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ))

theorem oneSidedDirichlet_def (T : ℕ) (θ : ℝ) : oneSidedDirichlet T θ =
    ∑ t ∈ Finset.Icc 1 T, Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ)) := rfl

@[simp, grind =] theorem oneSidedDirichlet_zero (θ : ℝ) : oneSidedDirichlet 0 θ = 0 := by
  simp [oneSidedDirichlet_def]

@[simp, grind =] theorem oneSidedDirichlet_add_two_pi_int (T : ℕ) (θ : ℝ) (m : ℤ) :
    oneSidedDirichlet T (θ + 2 * Real.pi * (m : ℝ)) = oneSidedDirichlet T θ := by
  simp only [oneSidedDirichlet_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show -Complex.I * ((θ + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (t : ℂ) =
      (-Complex.I * (θ : ℂ) * (t : ℂ)) + ((-(m * t) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp, grind =] theorem conj_oneSidedDirichlet (T : ℕ) (θ : ℝ) :
    conj (oneSidedDirichlet T θ) = oneSidedDirichlet T (-θ) := by
  simp only [oneSidedDirichlet_def, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← Complex.exp_conj]; congr 1; simp

theorem oneSidedDirichlet_of_mem_two_pi_int (T : ℕ) {θ : ℝ}
    (hθ : ∃ m : ℤ, θ = 2 * Real.pi * (m : ℝ)) : oneSidedDirichlet T θ = (T : ℂ) := by
  rcases hθ with ⟨m, rfl⟩
  rw [show 2 * Real.pi * (m : ℝ) = 0 + 2 * Real.pi * (m : ℝ) by ring,
    oneSidedDirichlet_add_two_pi_int, oneSidedDirichlet_def]; simp

private lemma oneSidedDirichlet_eq_geom_sum (T : ℕ) (θ : ℝ) :
    let w : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    oneSidedDirichlet T θ = w * ∑ j ∈ Finset.range T, w ^ j := by
  intro w; rw [oneSidedDirichlet_def, Finset.mul_sum]
  refine Finset.sum_nbij (fun t ↦ t - 1)
    (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
    (fun a ha b hb hab ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      (by have := Finset.mem_range.mp hj; omega)), by simp⟩)
    (fun t ht ↦ by
      rw [Finset.mem_Icc] at ht; rw [← pow_succ', show t - 1 + 1 = t by omega]
      dsimp only [w]; rw [← Complex.exp_natCast_mul]; congr 1; ring)

private lemma one_sub_exp_neg_I_mul_eq (u : ℝ) :
    1 - Complex.exp (-Complex.I * ((2 * u : ℝ) : ℂ)) =
      2 * Complex.I * Complex.exp (-Complex.I * (u : ℂ)) * (Real.sin u : ℂ) := by
  have h1 : Complex.exp (-Complex.I * (u : ℂ)) * Complex.exp (Complex.I * (u : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : Complex.exp (-Complex.I * (u : ℂ)) * Complex.exp (-Complex.I * (u : ℂ)) =
      Complex.exp (-Complex.I * ((2 * u : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← h1, ← h2, ← mul_sub, show Complex.exp (Complex.I * (u : ℂ)) -
      Complex.exp (-Complex.I * (u : ℂ)) = 2 * Complex.I * (Real.sin u : ℂ) by
    rw [show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring,
      show -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_sin, Complex.ofReal_neg, Complex.sin_neg, Complex.cos_neg]; ring]
  ring

/-- Closed-form trigonometric identity for `oneSidedDirichlet` off $2\pi\mathbb{Z}$. -/
theorem oneSidedDirichlet_of_notMem_two_pi_int (T : ℕ) {θ : ℝ}
    (hθ : ¬ ∃ m : ℤ, θ = 2 * Real.pi * (m : ℝ)) :
    Real.sin (θ / 2) ≠ 0 ∧
      oneSidedDirichlet T θ =
        Complex.exp (-Complex.I * (((T : ℝ) + 1) * θ / 2)) *
          ((Real.sin ((T : ℝ) * θ / 2) : ℂ) / (Real.sin (θ / 2) : ℂ)) := by
  refine ⟨fun hsin ↦ ?_, ?_⟩
  · rcases Real.sin_eq_zero_iff.1 hsin with ⟨m, hm⟩; exact hθ ⟨m, by linarith⟩
  · set w : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    have hw_ne : w ≠ 1 := fun h1 ↦ by
      rcases Complex.exp_eq_one_iff.1 h1 with ⟨m, hm⟩
      have him := congrArg Complex.im hm
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show (m : ℂ) * (2 * Real.pi * Complex.I) = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring] at him
      simp only [Complex.mul_I_im, Complex.ofReal_re] at him; exact hθ ⟨-m, by push_cast; linarith⟩
    rw [oneSidedDirichlet_eq_geom_sum, geom_sum_eq hw_ne, ← neg_div_neg_eq, neg_sub, neg_sub,
      show w ^ T = Complex.exp (-Complex.I * ((2 * ((T : ℝ) * θ / 2) : ℝ) : ℂ)) by
        dsimp only [w]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring,
      show w = Complex.exp (-Complex.I * ((2 * (θ / 2) : ℝ) : ℂ)) by
        dsimp only [w]; congr 1; push_cast; ring,
      one_sub_exp_neg_I_mul_eq (θ / 2), one_sub_exp_neg_I_mul_eq ((T : ℝ) * θ / 2),
      mul_div_mul_comm, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero),
      ← mul_assoc]
    congr 1; rw [mul_div_assoc', ← Complex.exp_add, ← Complex.exp_sub]; congr 1; push_cast; ring

theorem norm_oneSidedDirichlet_of_notMem_two_pi_int (T : ℕ) {θ : ℝ}
    (hθ : ¬ ∃ m : ℤ, θ = 2 * Real.pi * (m : ℝ)) :
    ‖oneSidedDirichlet T θ‖ = |Real.sin ((T : ℝ) * θ / 2)| / |Real.sin (θ / 2)| := by
  obtain ⟨_, hform⟩ := oneSidedDirichlet_of_notMem_two_pi_int T hθ
  rw [hform, norm_mul, show -Complex.I * (((T : ℝ) + 1) * θ / 2 : ℂ) =
      ((-(((T : ℝ) + 1) * θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

theorem norm_oneSidedDirichlet_le (T : ℕ) {θ : ℝ}
    (hθ : ¬ ∃ m : ℤ, θ = 2 * Real.pi * (m : ℝ)) :
    ‖oneSidedDirichlet T θ‖ ≤ 1 / |Real.sin (θ / 2)| := by
  rw [norm_oneSidedDirichlet_of_notMem_two_pi_int T hθ]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)

/-- Evaluation of `oneSidedDirichlet T` at angular Fourier frequencies $\theta_{T,\ell}$. -/
theorem oneSidedDirichlet_angularFourierFreq {T : ℕ} (hT : 1 ≤ T) (ℓ : ℤ) :
    oneSidedDirichlet T (angularFourierFreq T ℓ) = if (T : ℤ) ∣ ℓ then (T : ℂ) else 0 := by
  have hT_ne : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  by_cases hdvd : (T : ℤ) ∣ ℓ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]; rcases hdvd with ⟨m, rfl⟩
    exact oneSidedDirichlet_of_mem_two_pi_int T ⟨m, by
      rw [angularFourierFreq_def]; push_cast; field_simp [hT_ne]⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd)]
    have hnot : ¬ ∃ m : ℤ, angularFourierFreq T ℓ = 2 * Real.pi * (m : ℝ) := fun ⟨m, hm⟩ ↦ by
      rw [angularFourierFreq_def] at hm
      have hdiv : (ℓ : ℝ) / (T : ℝ) = (m : ℝ) := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
        (by linarith [show 2 * Real.pi * (ℓ : ℝ) / (T : ℝ) =
          2 * Real.pi * ((ℓ : ℝ) / (T : ℝ)) by ring])
      exact hdvd ⟨m, Int.cast_injective (α := ℝ) (by
        push_cast; linarith [(div_eq_iff hT_ne).1 hdiv])⟩
    obtain ⟨_, hform⟩ := oneSidedDirichlet_of_notMem_two_pi_int T hnot
    have hsinT : Real.sin ((T : ℝ) * angularFourierFreq T ℓ / 2) = 0 := by
      rw [angularFourierFreq_def, show (T : ℝ) * (2 * Real.pi * (ℓ : ℝ) / (T : ℝ)) / 2 =
        (ℓ : ℝ) * Real.pi by field_simp [hT_ne]]; exact Real.sin_int_mul_pi ℓ
    simp [hform, hsinT]

/-- Dual character orthogonality
$\sum_{\theta \in \mathcal{F}_T} e^{i \theta s} = T \mathbf{1}_{T \mid s}$. -/
theorem sum_angularFourierGrid_cexp {T : ℕ} (hT : 1 ≤ T) (s : ℤ) :
    ∑ θ ∈ angularFourierGrid T, Complex.exp (Complex.I * (θ : ℂ) * (s : ℂ)) =
      if (T : ℤ) ∣ s then (T : ℂ) else 0 := by
  have hT_c : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a : ℕ := (T - 1) / 2
  rw [angularFourierGrid_def, Finset.sum_image (fun x _ y _ h ↦ angularFourierFreq_injective hT h)]
  have hreindex : (∑ ℓ ∈ fourierGridIdx T,
        Complex.exp (Complex.I * (angularFourierFreq T ℓ : ℂ) * (s : ℂ))) =
      Complex.exp (-Complex.I * (angularFourierFreq T ((a : ℤ) + 1) : ℂ) * (s : ℂ)) *
        oneSidedDirichlet T (angularFourierFreq T (-s)) := by
    rw [oneSidedDirichlet_def, Finset.mul_sum]
    refine (Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ℤ) - 1 - (a : ℤ))
      (fun t ht ↦ (mem_fourierGridIdx_iff hT).2 (by rw [Finset.mem_Icc] at ht; dsimp [a]; omega))
      (fun t₁ _ t₂ _ h ↦ by omega)
      (fun ℓ hℓ ↦ ⟨(ℓ + (a : ℤ) + 1).toNat, Finset.mem_Icc.2 (by
        rw [mem_fourierGridIdx_iff hT] at hℓ; dsimp [a]; omega),
        by rw [mem_fourierGridIdx_iff hT] at hℓ; dsimp [a]; omega⟩)
      (fun t _ ↦ by
        rw [← Complex.exp_add]; congr 1
        simp only [angularFourierFreq_def, Int.cast_neg, Int.cast_sub, Int.cast_add,
          Int.cast_natCast, Int.cast_one, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_intCast,
          Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
        field_simp [hT_c]; ring)).symm
  rw [hreindex, oneSidedDirichlet_angularFourierFreq hT (-s)]; simp only [dvd_neg]
  by_cases hdvd : (T : ℤ) ∣ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]; rcases hdvd with ⟨m, rfl⟩
    rw [angularFourierFreq_def, show -Complex.I *
        ((2 * Real.pi * (((a : ℤ) + 1 : ℤ) : ℝ) / (T : ℝ) : ℝ) : ℂ) * (((T : ℤ) * m : ℤ) : ℂ) =
        ((-(((a : ℤ) + 1) * m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [hT_c], Complex.exp_int_mul_two_pi_mul_I, one_mul]
  · simp [hdvd]

theorem sum_angularFourierGrid_cexp_neg {T : ℕ} (hT : 1 ≤ T) (s : ℤ) :
    ∑ θ ∈ angularFourierGrid T, Complex.exp (-Complex.I * (θ : ℂ) * (s : ℂ)) =
      if (T : ℤ) ∣ s then (T : ℂ) else 0 := by
  have h := sum_angularFourierGrid_cexp hT (-s); simp only [Int.cast_neg, dvd_neg] at h
  convert h using 2 with θ; congr 1; ring

theorem sum_angularFourierGrid_cexp_sub {T : ℕ} (hT : 1 ≤ T) (t s : ℤ) :
    ∑ θ ∈ angularFourierGrid T, Complex.exp (-Complex.I * (θ : ℂ) * ((t - s : ℤ) : ℂ)) =
      if (T : ℤ) ∣ (t - s) then (T : ℂ) else 0 :=
  sum_angularFourierGrid_cexp_neg hT (t - s)
end OneSidedDirichlet

/-! ### 3. Sample DFT, Higher-Order Periodograms, and Non-Resonant Submanifolds -/
section SampleDFTAndPeriodogram

/-- Unnormalized sample DFT $d_T(X; \theta) = \sum_{t = 1}^T X_t(\omega) e^{-i \theta t}$. -/
noncomputable def sampleDFT {Ω : Type*} (T : ℕ) (X : ℤ → Ω → ℝ) (θ : ℝ) (ω : Ω) : ℂ :=
  ∑ t ∈ Finset.Icc 1 T, (X t ω : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ))

theorem sampleDFT_def {Ω : Type*} (T : ℕ) (X : ℤ → Ω → ℝ) (θ : ℝ) (ω : Ω) :
    sampleDFT T X θ ω =
      ∑ t ∈ Finset.Icc 1 T, (X t ω : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ)) := rfl

@[simp, grind =] theorem sampleDFT_zero {Ω : Type*} (X : ℤ → Ω → ℝ) (θ : ℝ) (ω : Ω) :
    sampleDFT 0 X θ ω = 0 := by simp [sampleDFT_def]

@[simp, grind =] theorem sampleDFT_zero_process {Ω : Type*} (T : ℕ) (θ : ℝ) (ω : Ω) :
    sampleDFT T (fun _ _ ↦ (0 : ℝ)) θ ω = 0 := by simp [sampleDFT_def]

@[simp, grind =] theorem sampleDFT_add_two_pi_int {Ω : Type*} (T : ℕ) (X : ℤ → Ω → ℝ)
    (θ : ℝ) (m : ℤ) (ω : Ω) : sampleDFT T X (θ + 2 * Real.pi * (m : ℝ)) ω = sampleDFT T X θ ω := by
  simp only [sampleDFT_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show -Complex.I * ((θ + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (t : ℂ) =
      (-Complex.I * (θ : ℂ) * (t : ℂ)) + ((-(m * t) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp, grind =] theorem conj_sampleDFT {Ω : Type*} (T : ℕ) (X : ℤ → Ω → ℝ) (θ : ℝ) (ω : Ω) :
    conj (sampleDFT T X θ ω) = sampleDFT T X (-θ) ω := by
  simp only [sampleDFT_def, map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← Complex.exp_conj]; congr 2; simp

theorem sampleDFT_add {Ω : Type*} (T : ℕ) (X Y : ℤ → Ω → ℝ) (θ : ℝ) (ω : Ω) :
    sampleDFT T (fun t ω' ↦ X t ω' + Y t ω') θ ω = sampleDFT T X θ ω + sampleDFT T Y θ ω := by
  simp only [sampleDFT_def, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

theorem sampleDFT_smul {Ω : Type*} (T : ℕ) (c : ℝ) (X : ℤ → Ω → ℝ) (θ : ℝ) (ω : Ω) :
    sampleDFT T (fun t ω' ↦ c * X t ω') θ ω = (c : ℂ) * sampleDFT T X θ ω := by
  simp only [sampleDFT_def, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]

theorem sampleDFT_const {Ω : Type*} (T : ℕ) (c : ℝ) (θ : ℝ) (ω : Ω) :
    sampleDFT T (fun _ _ ↦ c) θ ω = (c : ℂ) * oneSidedDirichlet T θ := by
  simp only [sampleDFT_def, oneSidedDirichlet_def, Finset.mul_sum]

/-- Mean-shift invariance of `sampleDFT` at nonzero frequencies of `angularFourierGrid T`. -/
theorem sampleDFT_sub_const {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) (X : ℤ → Ω → ℝ) (c : ℝ)
    {θ : ℝ} (hθ : θ ∈ angularFourierGrid T) (hθ0 : θ ≠ 0) (ω : Ω) :
    sampleDFT T (fun t ω' ↦ X t ω' - c) θ ω = sampleDFT T X θ ω := by
  rcases Finset.mem_image.1 (angularFourierGrid_def T ▸ hθ) with ⟨ℓ, hℓ, rfl⟩
  have hndvd : ¬ (T : ℤ) ∣ ℓ := fun hdvd ↦ hθ0 <| by
    rw [fourierGrid_int_eq_of_dvd (b := 0) ((mem_fourierGridIdx_iff hT).1 hℓ)
      (by omega) (by simpa)]; simp
  rw [show (fun t ω' ↦ X t ω' - c) = fun t ω' ↦ X t ω' + (-c) * 1 by ext; ring,
    sampleDFT_add, sampleDFT_smul, show (fun _ : ℤ ↦ fun _ : Ω ↦ (1 : ℝ)) = fun _ _ ↦ 1 from rfl,
    sampleDFT_const, oneSidedDirichlet_angularFourierFreq hT]; simp [hndvd]

private lemma not_dvd_sub_of_mem_Icc {T u t : ℕ} (hu : u ∈ Finset.Icc 1 T)
    (ht : t ∈ Finset.Icc 1 T) (hut : u ≠ t) : ¬ (T : ℤ) ∣ ((u : ℤ) - (t : ℤ)) := by
  rw [Finset.mem_Icc] at hu ht; rintro ⟨k, hk⟩
  obtain rfl : k = 0 := by nlinarith [show (0 : ℤ) < T by omega]
  simp at hk; omega

/-- Discrete Fourier inversion on $\{1, \dots, T\}$. -/
theorem sampleDFT_inversion {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) (X : ℤ → Ω → ℝ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) (ω : Ω) :
    ((T : ℂ)⁻¹) * ∑ θ ∈ angularFourierGrid T,
        sampleDFT T X θ ω * Complex.exp (Complex.I * (θ : ℂ) * (t : ℂ)) =
      (X (t : ℤ) ω : ℂ) := by
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hswap : ∑ θ ∈ angularFourierGrid T,
        sampleDFT T X θ ω * Complex.exp (Complex.I * (θ : ℂ) * (t : ℂ)) =
      ∑ u ∈ Finset.Icc 1 T, (X (u : ℤ) ω : ℂ) * ∑ θ ∈ angularFourierGrid T,
        Complex.exp (-Complex.I * (θ : ℂ) * (((u : ℤ) - (t : ℤ) : ℤ) : ℂ)) := by
    simp_rw [sampleDFT_def, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hswap, Finset.sum_eq_single t (fun u hu hut ↦ by
      rw [sum_angularFourierGrid_cexp_sub hT]; simp [not_dvd_sub_of_mem_Icc hu ht hut])
    (fun hnt ↦ absurd ht hnt), sum_angularFourierGrid_cexp_sub hT, sub_self,
    ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_zero _) h)]; field_simp [hT_ne]

/-- Discrete Plancherel identity on `angularFourierGrid T`. -/
theorem sampleDFT_plancherel {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) (X : ℤ → Ω → ℝ) (ω : Ω) :
    ∑ θ ∈ angularFourierGrid T, ‖sampleDFT T X θ ω‖ ^ 2 =
      (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, (X (t : ℤ) ω) ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  have hexpand (θ : ℝ) : (‖sampleDFT T X θ ω‖ : ℂ) ^ 2 =
      ∑ u ∈ Finset.Icc 1 T, ∑ v ∈ Finset.Icc 1 T, (X (u : ℤ) ω : ℂ) * (X (v : ℤ) ω : ℂ) *
        Complex.exp (-Complex.I * (θ : ℂ) * (((u : ℤ) - (v : ℤ) : ℤ) : ℂ)) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [sampleDFT_def, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Complex.exp_conj]
    trans (X (u : ℤ) ω : ℂ) * (X (v : ℤ) ω : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ) * (u : ℂ)) *
      Complex.exp (conj (-Complex.I * (θ : ℂ) * (v : ℂ))))
    · ring
    · rw [← Complex.exp_add]; congr 2; simp; ring
  rw [Finset.sum_congr rfl fun θ _ ↦ hexpand θ, Finset.sum_comm]
  have hinner (u : ℕ) (hu : u ∈ Finset.Icc 1 T) :
      (∑ θ ∈ angularFourierGrid T, ∑ v ∈ Finset.Icc 1 T, (X (u : ℤ) ω : ℂ) * (X (v : ℤ) ω : ℂ) *
          Complex.exp (-Complex.I * (θ : ℂ) * (((u : ℤ) - (v : ℤ) : ℤ) : ℂ))) =
        (T : ℂ) * ((X (u : ℤ) ω : ℂ) ^ 2) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ ↦ by
      rw [← Finset.mul_sum, sum_angularFourierGrid_cexp_sub hT], Finset.sum_eq_single u
      (fun v hv hvu ↦ by simp [not_dvd_sub_of_mem_Icc hu hv hvu.symm]) (fun hnu ↦ absurd hu hnu),
      sub_self, ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_zero _) h)]; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- Zero-sum augmentation $\{\theta\} = (\theta_1, \dots, \theta_k, -\sum_{j=1}^k \theta_j)$. -/
def zeroSumAugment {k : ℕ} (θ : Fin k → ℝ) : Fin (k + 1) → ℝ := Fin.snoc θ (-∑ j : Fin k, θ j)

theorem zeroSumAugment_def {k : ℕ} (θ : Fin k → ℝ) :
    zeroSumAugment θ = Fin.snoc θ (-∑ j : Fin k, θ j) := rfl

@[simp, grind =] theorem zeroSumAugment_castSucc {k : ℕ} (θ : Fin k → ℝ) (j : Fin k) :
    zeroSumAugment θ j.castSucc = θ j := by simp [zeroSumAugment_def]

@[simp, grind =] theorem zeroSumAugment_last {k : ℕ} (θ : Fin k → ℝ) :
    zeroSumAugment θ (Fin.last k) = -∑ j : Fin k, θ j := by simp [zeroSumAugment_def]

@[simp, grind =] theorem sum_zeroSumAugment {k : ℕ} (θ : Fin k → ℝ) :
    ∑ j : Fin (k + 1), zeroSumAugment θ j = 0 := by rw [Fin.sum_univ_castSucc]; simp

@[simp, grind =] theorem zeroSumAugment_neg {k : ℕ} (θ : Fin k → ℝ) :
    zeroSumAugment (-θ) = -zeroSumAugment θ := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Finset.sum_neg_distrib]

/-- Unnormalized $k$-th order periodogram
$I_{T,k}(X; \theta) = T^{-1} \prod_{j=1}^{k+1} d_T(X; \{\theta\}_j)$. -/
noncomputable def higherPeriodogram {Ω : Type*} (T k : ℕ) (X : ℤ → Ω → ℝ)
    (θ : Fin k → ℝ) (ω : Ω) : ℂ :=
  ((T : ℂ)⁻¹) * ∏ j : Fin (k + 1), sampleDFT T X (zeroSumAugment θ j) ω

theorem higherPeriodogram_def {Ω : Type*} (T k : ℕ) (X : ℤ → Ω → ℝ) (θ : Fin k → ℝ) (ω : Ω) :
    higherPeriodogram T k X θ ω =
      ((T : ℂ)⁻¹) * ∏ j : Fin (k + 1), sampleDFT T X (zeroSumAugment θ j) ω := rfl

theorem higherPeriodogram_eq_mul_last {Ω : Type*} (T k : ℕ) (X : ℤ → Ω → ℝ)
    (θ : Fin k → ℝ) (ω : Ω) :
    higherPeriodogram T k X θ ω =
      ((T : ℂ)⁻¹) * (∏ j : Fin k, sampleDFT T X (θ j) ω) *
        sampleDFT T X (-∑ j : Fin k, θ j) ω := by
  rw [higherPeriodogram_def, Fin.prod_univ_castSucc]
  simp only [zeroSumAugment_castSucc, zeroSumAugment_last]; ring

@[simp, grind =] theorem conj_higherPeriodogram {Ω : Type*} (T k : ℕ) (X : ℤ → Ω → ℝ)
    (θ : Fin k → ℝ) (ω : Ω) :
    conj (higherPeriodogram T k X θ ω) = higherPeriodogram T k X (-θ) ω := by
  simp only [higherPeriodogram_def, map_mul, map_inv₀, Complex.conj_natCast, map_prod,
    conj_sampleDFT, zeroSumAugment_neg, Pi.neg_apply]

/-- Proper-submanifold non-resonance condition on $\mathbb{R}^k$. -/
def isNonResonantFreq {k : ℕ} (θ : Fin k → ℝ) : Prop :=
  ∀ J : Finset (Fin k), J.Nonempty → ¬ ∃ m : ℤ, ∑ j ∈ J, θ j = 2 * Real.pi * (m : ℝ)

theorem isNonResonantFreq_def {k : ℕ} (θ : Fin k → ℝ) : isNonResonantFreq θ ↔
    ∀ J : Finset (Fin k), J.Nonempty → ¬ ∃ m : ℤ, ∑ j ∈ J, θ j = 2 * Real.pi * (m : ℝ) := Iff.rfl

/-- Classical $\{0, 1\}$-valued non-resonant frequency indicator $\Phi_k(\theta)$. -/
noncomputable def nonResonantIndicator {k : ℕ} (θ : Fin k → ℝ) : ℝ := by
  classical exact if isNonResonantFreq θ then 1 else 0

theorem nonResonantIndicator_def {k : ℕ} (θ : Fin k → ℝ) :
    nonResonantIndicator θ = by classical exact if isNonResonantFreq θ then 1 else 0 := rfl

@[simp, grind =] theorem nonResonantIndicator_of_pos {k : ℕ} {θ : Fin k → ℝ}
    (hθ : isNonResonantFreq θ) : nonResonantIndicator θ = 1 := by
  classical simp [nonResonantIndicator_def, hθ]

@[simp, grind =] theorem nonResonantIndicator_of_neg {k : ℕ} {θ : Fin k → ℝ}
    (hθ : ¬ isNonResonantFreq θ) : nonResonantIndicator θ = 0 := by
  classical simp [nonResonantIndicator_def, hθ]

@[simp, grind =] theorem isNonResonantFreq_neg_iff {k : ℕ} (θ : Fin k → ℝ) :
    isNonResonantFreq (-θ) ↔ isNonResonantFreq θ := by
  simp only [isNonResonantFreq_def, Pi.neg_apply, Finset.sum_neg_distrib]
  constructor <;> intro h J hJ ⟨m, hm⟩ <;> exact h J hJ ⟨-m, by push_cast; linarith⟩

@[simp, grind =] theorem nonResonantIndicator_neg {k : ℕ} (θ : Fin k → ℝ) :
    nonResonantIndicator (-θ) = nonResonantIndicator θ := by
  classical simp [nonResonantIndicator_def]

/-- Non-resonance of $\theta \in \mathbb{R}^k$ via nonempty proper subsets of `zeroSumAugment θ`. -/
theorem isNonResonantFreq_iff_forall_proper_zeroSumAugment {k : ℕ} (θ : Fin k → ℝ) :
    isNonResonantFreq θ ↔
      ∀ J : Finset (Fin (k + 1)), J.Nonempty → J ≠ Finset.univ →
        ¬ ∃ m : ℤ, ∑ j ∈ J, zeroSumAugment θ j = 2 * Real.pi * (m : ℝ) := by
  let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  refine ⟨fun hθ J hJne hJnu ⟨m, hm⟩ ↦ ?_, fun h J ⟨i, hi⟩ ⟨m, hm⟩ ↦ ?_⟩
  · have hsplit : ∑ j ∈ J, zeroSumAugment θ j =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.castSucc ∈ J), θ i) +
          if Fin.last k ∈ J then -∑ i : Fin k, θ i else 0 := by
      have h1 : (∑ j ∈ J, zeroSumAugment θ j) = ∑ j, if j ∈ J then zeroSumAugment θ j else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, Fin.sum_univ_castSucc]; simp [Finset.sum_filter]
    by_cases hlast : Fin.last k ∈ J
    · let J' : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.castSucc ∉ J)
      have hJ'_ne : J'.Nonempty := by
        by_contra hE; apply hJnu; ext x; simp only [Finset.mem_univ, iff_true]
        refine Fin.lastCases hlast (fun i ↦ by_contra fun hi ↦ ?_) x
        exact Finset.notMem_empty i (Finset.not_nonempty_iff_eq_empty.mp hE ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have hsum : ∑ j ∈ J, zeroSumAugment θ j = -∑ i ∈ J', θ i := by
        rw [hsplit, ite_eq_left_iff.mpr (fun h ↦ absurd hlast h), Finset.sum_filter,
          Finset.sum_filter, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
      exact hθ J' hJ'_ne ⟨-m, by push_cast; linarith⟩
    · rcases hJne with ⟨x, hx⟩
      have hJ₀ : (Finset.univ.filter (fun i : Fin k ↦ i.castSucc ∈ J)).Nonempty :=
        Fin.lastCases (fun h ↦ absurd h hlast)
          (fun i hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩) x hx
      rw [hsplit, ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), add_zero] at hm
      exact hθ _ hJ₀ ⟨m, hm⟩
  · refine h (J.map emb) ⟨emb i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩ (fun hu ↦ ?_)
      ⟨m, by simp [Finset.sum_map, emb, hm]⟩
    rcases Finset.mem_map.mp (hu ▸ Finset.mem_univ (Fin.last k)) with ⟨j, _, hj⟩
    exact (Fin.castSucc_lt_last j).ne hj

private lemma card_grid_slice_le {k T : ℕ} (s : Finset (Fin k → ℝ)) (j₀ : Fin k)
    (hs : s ⊆ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T)
    (hdet : ∀ x ∈ s, ∀ y ∈ s, (∀ j : Fin k, j ≠ j₀ → x j = y j) → x j₀ = y j₀) :
    s.card ≤ T ^ (k - 1) := by
  let f : (Fin k → ℝ) → ({j : Fin k // j ≠ j₀} → ℝ) := fun x j ↦ x j.val
  have hinj : Set.InjOn f (s : Set (Fin k → ℝ)) := fun x hx y hy hf ↦ by
    ext j; by_cases hj : j = j₀
    · subst hj; exact hdet x hx y hy fun i hi ↦ congr_fun hf ⟨i, hi⟩
    · exact congr_fun hf ⟨j, hj⟩
  have himg : s.image f ⊆
      Fintype.piFinset fun _ : {j : Fin k // j ≠ j₀} ↦ angularFourierGrid T := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp (hs hx) j.val
  refine (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card himg).trans_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_angularFourierGrid,
    Fintype.card_subtype_compl, Fintype.card_fin]; simp

/-- On `(angularFourierGrid T)^k` ($1 \le T$), at most $(2^k - 1) T^{k - 1}$ tuples
fail `isNonResonantFreq`. -/
theorem card_filter_not_isNonResonantFreq_le {T k : ℕ} (hT : 1 ≤ T) : by
    classical exact ((Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T).filter
      (fun θ ↦ ¬ isNonResonantFreq θ)).card ≤ (2 ^ k - 1) * T ^ (k - 1) := by
  classical
  let G := Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T
  let bad (J : Finset (Fin k)) := G.filter fun θ ↦ ∃ m : ℤ, ∑ j ∈ J, θ j = 2 * Real.pi * (m : ℝ)
  let nonEmpty := (Finset.univ : Finset (Finset (Fin k))).erase ∅
  have hsub : G.filter (fun θ ↦ ¬ isNonResonantFreq θ) ⊆ nonEmpty.biUnion bad := fun θ hθ ↦ by
    rw [Finset.mem_filter, isNonResonantFreq_def] at hθ; push Not at hθ
    rcases hθ.2 with ⟨J, hJ, hm⟩
    exact Finset.mem_biUnion.mpr ⟨J, Finset.mem_erase.mpr ⟨hJ.ne_empty, Finset.mem_univ J⟩,
      Finset.mem_filter.mpr ⟨hθ.1, hm⟩⟩
  have hcard_J : ∀ J ∈ nonEmpty, (bad J).card ≤ T ^ (k - 1) := fun J hJ ↦ by
    obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hJ).1
    refine card_grid_slice_le (bad J) j₀ (Finset.filter_subset _ _) fun θ₁ hθ₁ θ₂ hθ₂ hcoord ↦ ?_
    rcases Finset.mem_filter.mp hθ₁ with ⟨hθ₁G, m₁, hm₁⟩
    rcases Finset.mem_filter.mp hθ₂ with ⟨hθ₂G, m₂, hm₂⟩
    have hsum_er : ∑ j ∈ J.erase j₀, θ₁ j = ∑ j ∈ J.erase j₀, θ₂ j :=
      Finset.sum_congr rfl fun j hj ↦ hcoord j (Finset.ne_of_mem_erase hj)
    exact (angularFourierGrid_sub_mem_two_pi_int_iff hT ((Fintype.mem_piFinset.mp hθ₁G) j₀)
      ((Fintype.mem_piFinset.mp hθ₂G) j₀)).1 ⟨m₁ - m₂, by
      rw [← Finset.add_sum_erase J θ₁ hj₀] at hm₁
      rw [← Finset.add_sum_erase J θ₂ hj₀] at hm₂; push_cast; linarith⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hcard_J).trans_eq (by simp [nonEmpty, Finset.card_erase_of_mem])))

/-- The resonant frequency set on $[-\pi, \pi]^k$ has zero $k$-dimensional Lebesgue measure. -/
theorem volume_pi_Icc_not_isNonResonantFreq_zero (k : ℕ) :
    Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))
      {θ | (∀ j : Fin k, θ j ∈ Set.Icc (-Real.pi) Real.pi) ∧ ¬ isNonResonantFreq θ} = 0 := by
  let H (J : Finset (Fin k)) (m : ℤ) : AffineSubspace ℝ (Fin k → ℝ) :=
    { carrier := {θ | ∑ j ∈ J, θ j = 2 * Real.pi * (m : ℝ)}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃ ⊢
        simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hp₁, hp₂, hp₃]; ring }
  have hS_sub : {θ | (∀ j : Fin k, θ j ∈ Set.Icc (-Real.pi) Real.pi) ∧ ¬ isNonResonantFreq θ} ⊆
      ⋃ (J : {J : Finset (Fin k) // J.Nonempty}) (m : ℤ),
        (H J.val m : Set (Fin k → ℝ)) := fun θ hθ ↦ by
    rw [Set.mem_ofPred_eq, isNonResonantFreq_def] at hθ; push Not at hθ
    rcases hθ.2 with ⟨J, hJ, m, hm⟩
    exact Set.mem_iUnion.mpr ⟨⟨J, hJ⟩, Set.mem_iUnion.mpr ⟨m, hm⟩⟩
  refine measure_mono_null hS_sub <| measure_iUnion_null fun J ↦ measure_iUnion_null fun m ↦
    Measure.addHaar_affineSubspace (volume : Measure (Fin k → ℝ)) (H J.val m) fun htop ↦ ?_
  obtain ⟨j₀, hj₀⟩ := J.property
  let x₁ : Fin k → ℝ := fun j ↦ if j = j₀ then 2 * Real.pi * (m : ℝ) + 1 else 0
  have hx₁ : ∑ j ∈ J.val, x₁ j = 2 * Real.pi * (m : ℝ) := by
    change x₁ ∈ (H J.val m : Set (Fin k → ℝ)); rw [htop]; trivial
  have hx₁_val : ∑ j ∈ J.val, x₁ j = 2 * Real.pi * (m : ℝ) + 1 := by
    rw [← Finset.add_sum_erase J.val x₁ hj₀, Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj), add_zero]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  linarith
end SampleDFTAndPeriodogram

/-! ### 4. Multidimensional Torus Grid Riemann Sums and Step Discretization -/
section TorusGridRiemannSums

/-- Half-open multidimensional torus grid cell $\prod_{j=1}^k (x_j, x_j + 2\pi / T]$. -/
def torusGridCell {k : ℕ} (T : ℕ) (x : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {ω | ∀ j : Fin k, ω j ∈ Set.Ioc (x j) (x j + 2 * Real.pi / (T : ℝ))}

theorem torusGridCell_def {k : ℕ} (T : ℕ) (x : Fin k → ℝ) : torusGridCell T x =
    {ω | ∀ j : Fin k, ω j ∈ Set.Ioc (x j) (x j + 2 * Real.pi / (T : ℝ))} := rfl

theorem torusGridCell_eq_pi {k : ℕ} (T : ℕ) (x : Fin k → ℝ) :
    torusGridCell T x = Set.pi Set.univ (fun j ↦ Set.Ioc (x j) (x j + 2 * Real.pi / (T : ℝ))) := by
  ext ω; simp [torusGridCell_def, Set.mem_pi]

theorem measurableSet_torusGridCell {k : ℕ} (T : ℕ) (x : Fin k → ℝ) :
    MeasurableSet (torusGridCell T x) := by
  rw [torusGridCell_eq_pi]; exact MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioc

/-- Step-discretized torus approximation $\sum_{x \in \mathcal{F}_T^k} \mathbf{1}_{C_T(x)} g(x)$. -/
noncomputable def torusStepApprox {E : Type*} [AddCommMonoid E] {k : ℕ} (T : ℕ)
    (g : (Fin k → ℝ) → E) (ω : Fin k → ℝ) : E := by
  classical exact ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
    if ω ∈ torusGridCell T x then g x else 0

theorem torusStepApprox_def {E : Type*} [AddCommMonoid E] {k : ℕ} (T : ℕ)
    (g : (Fin k → ℝ) → E) (ω : Fin k → ℝ) : torusStepApprox T g ω = by
      classical exact ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
        if ω ∈ torusGridCell T x then g x else 0 := rfl

private lemma disjoint_Ioc_angularFourierFreq {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (ha : a ∈ angularFourierGrid T) (hb : b ∈ angularFourierGrid T) (hab : a ≠ b) :
    Disjoint (Set.Ioc a (a + 2 * Real.pi / (T : ℝ))) (Set.Ioc b (b + 2 * Real.pi / (T : ℝ))) := by
  rw [angularFourierGrid_def, Finset.mem_image] at ha hb
  rcases ha with ⟨ℓ₁, _, rfl⟩; rcases hb with ⟨ℓ₂, _, rfl⟩
  have hℓ : ℓ₁ ≠ ℓ₂ := fun h ↦ hab (congrArg _ h); have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hstep {p q : ℤ} (hpq : p < q) :
      angularFourierFreq T p + 2 * Real.pi / (T : ℝ) ≤ angularFourierFreq T q := by
    rw [angularFourierFreq_def, angularFourierFreq_def, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hT_pos.le
    have : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show p + 1 ≤ q by omega)
    nlinarith [Real.pi_pos]
  rw [Set.disjoint_left]; intro ω hω1 hω2
  rcases lt_or_gt_of_ne hℓ with hlt | hlt <;> linarith [hstep hlt, hω1.1, hω1.2, hω2.1, hω2.2]

/-- Distinct grid points $x \ne y$ in $\mathcal{F}_T^k$ ($1 \le T$) yield disjoint cells. -/
theorem pairwiseDisjoint_torusGridCell {k T : ℕ} (hT : 1 ≤ T) :
    Set.Pairwise (Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T) : Set (Fin k → ℝ))
      (fun x y ↦ Disjoint (torusGridCell T x) (torusGridCell T y)) := fun x hx y hy hxy ↦ by
  obtain ⟨j, hj⟩ : ∃ j : Fin k, x j ≠ y j := by
    by_contra hnot; push Not at hnot; exact hxy (funext hnot)
  have hdisj := disjoint_Ioc_angularFourierFreq hT
    ((Fintype.mem_piFinset.mp (Finset.mem_coe.mp hx)) j)
    ((Fintype.mem_piFinset.mp (Finset.mem_coe.mp hy)) j) hj
  exact Set.disjoint_left.mpr fun ω hωx hωy ↦ (Set.disjoint_left.mp hdisj) (hωx j) (hωy j)

/-- Exact $k$-dimensional Lebesgue measure $(2\pi/T)^k$ of `torusGridCell T x` ($1 \le T$). -/
@[simp, grind =] theorem volume_torusGridCell {k T : ℕ} (hT : 1 ≤ T) (x : Fin k → ℝ) :
    Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)) (torusGridCell T x) =
      ENNReal.ofReal ((2 * Real.pi / (T : ℝ)) ^ k) := by
  rw [torusGridCell_eq_pi, Measure.pi_pi]
  simp only [Real.volume_Ioc, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.pi / (T : ℝ))]

@[simp, grind =] theorem volumeReal_torusGridCell {k T : ℕ} (hT : 1 ≤ T) (x : Fin k → ℝ) :
    (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))).real (torusGridCell T x) =
      (2 * Real.pi / (T : ℝ)) ^ k := by
  rw [measureReal_def, volume_torusGridCell hT, ENNReal.toReal_ofReal (by positivity)]

private def isInteriorGridPoint {k : ℕ} (T : ℕ) (x : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, x j + 2 * Real.pi / (T : ℝ) ≤ Real.pi

private lemma torusGridCell_subset_pi_Ioc_of_interior {k T : ℕ} (hT : 1 ≤ T)
    {x : Fin k → ℝ} (hx : x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T))
    (hint : isInteriorGridPoint T x) :
    torusGridCell T x ⊆ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi) :=
  fun _ hω j _ ↦ ⟨(((mem_angularFourierGrid_iff hT).1
    ((Fintype.mem_piFinset.mp hx) j)).1).1.trans (hω j).1, (hω j).2.trans (hint j)⟩

private lemma card_nonInterior_grid_le {k T : ℕ} (hT : 1 ≤ T) : by
    classical exact ((Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T)).filter
      (fun x ↦ ¬ isInteriorGridPoint T x)).card ≤ k * T ^ (k - 1) := by
  classical
  let G := Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T
  let slice (j₀ : Fin k) := G.filter fun x ↦ x j₀ = angularFourierFreq T ((T / 2 : ℕ) : ℤ)
  have hsub : G.filter (fun x ↦ ¬ isInteriorGridPoint T x) ⊆ Finset.univ.biUnion slice :=
    fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxG, hnot⟩
      simp only [isInteriorGridPoint, not_forall, not_le] at hnot; rcases hnot with ⟨j₀, hj₀⟩
      rcases Finset.mem_image.mp (angularFourierGrid_def T ▸
        (Fintype.mem_piFinset.mp hxG) j₀) with ⟨ℓ, hℓ, hx_eq⟩
      rw [mem_fourierGridIdx_iff hT] at hℓ; have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
      rw [← hx_eq, angularFourierFreq_def] at hj₀
      have h1 := (mul_lt_mul_iff_of_pos_right hT_pos).mpr hj₀
      rw [add_mul, div_mul_cancel₀ _ hT_pos.ne', div_mul_cancel₀ _ hT_pos.ne'] at h1
      have hlt_int : (T : ℤ) < 2 * ℓ + 2 :=
        by exact_mod_cast (by nlinarith [Real.pi_pos] : (T : ℝ) < 2 * ℓ + 2)
      exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hxG, by rw [← hx_eq, show ℓ = ((T / 2 : ℕ) : ℤ) by omega]⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_le_sum fun j₀ _ ↦ card_grid_slice_le _ j₀ (Finset.filter_subset _ _)
    fun _ hx _ hy _ ↦ (Finset.mem_filter.mp hx).2.trans
      (Finset.mem_filter.mp hy).2.symm).trans_eq (by simp)

private lemma exists_gridFreq_mem_Ioc {T : ℕ} (hT : 1 ≤ T) {ω : ℝ}
    (hω : ω ∈ Set.Ioc (-Real.pi + 2 * Real.pi / (T : ℝ)) Real.pi) :
    ∃ x ∈ angularFourierGrid T, ω ∈ Set.Ioc x (x + 2 * Real.pi / (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let ℓ : ℤ := ⌈ω * (T : ℝ) / (2 * Real.pi)⌉ - 1
  have hceil1 : ω * (T : ℝ) / (2 * Real.pi) ≤ (ℓ : ℝ) + 1 := by
    simpa [ℓ] using Int.le_ceil (ω * (T : ℝ) / (2 * Real.pi))
  have hceil2 : (ℓ : ℝ) < ω * (T : ℝ) / (2 * Real.pi) := by
    simp only [ℓ, Int.cast_sub, Int.cast_one]
    linarith [Int.ceil_lt_add_one (ω * (T : ℝ) / (2 * Real.pi))]
  have hω_lt1 : angularFourierFreq T ℓ < ω := by
    rw [angularFourierFreq_def, div_lt_iff₀ hT_pos]; linarith [(lt_div_iff₀ h2pi_pos).mp hceil2]
  have hω_le2 : ω ≤ angularFourierFreq T ℓ + 2 * Real.pi / (T : ℝ) := by
    rw [angularFourierFreq_def, ← add_div, le_div_iff₀ hT_pos]
    linarith [(div_le_iff₀ h2pi_pos).mp hceil1]
  exact ⟨angularFourierFreq T ℓ, (mem_angularFourierGrid_iff hT).2
    ⟨⟨by linarith [hω.1], hω_lt1.le.trans hω.2⟩, ℓ, rfl⟩, ⟨hω_lt1, hω_le2⟩⟩

private lemma exists_unique_gridPoint_of_mem_interior {k T : ℕ} (hT : 1 ≤ T) {ω : Fin k → ℝ}
    (hω : ∀ j : Fin k, ω j ∈ Set.Ioc (-Real.pi + 2 * Real.pi / (T : ℝ)) Real.pi) :
    ∃! x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T), ω ∈ torusGridCell T x := by
  choose x hx_mem hx_Ioc using fun j : Fin k ↦ exists_gridFreq_mem_Ioc hT (hω j)
  refine ⟨x, ⟨Fintype.mem_piFinset.mpr hx_mem, hx_Ioc⟩, fun y ⟨hy_mem, hy_cell⟩ ↦ by_contra fun h ↦
    (Set.disjoint_left.mp (pairwiseDisjoint_torusGridCell hT (Finset.mem_coe.mpr hy_mem)
      (Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr hx_mem)) h)) hy_cell hx_Ioc⟩

theorem torusStepApprox_eq_of_mem {E : Type*} [AddCommMonoid E] {k T : ℕ} (hT : 1 ≤ T)
    (g : (Fin k → ℝ) → E) {x : Fin k → ℝ}
    (hx : x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T))
    {ω : Fin k → ℝ} (hω : ω ∈ torusGridCell T x) : torusStepApprox T g ω = g x := by
  classical
  rw [torusStepApprox_def, Finset.sum_eq_single x (fun y hy hyx ↦ ite_eq_right_iff.mpr fun hωy ↦
    absurd hω <| Set.disjoint_left.mp (pairwiseDisjoint_torusGridCell hT (Finset.mem_coe.mpr hy)
      (Finset.mem_coe.mpr hx) hyx) hωy) (fun hnx ↦ absurd hx hnx)]
  simp [hω]

theorem torusStepApprox_eq_zero_of_notMem {E : Type*} [AddCommMonoid E] {k T : ℕ}
    (g : (Fin k → ℝ) → E) {ω : Fin k → ℝ}
    (hω : ∀ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T), ω ∉ torusGridCell T x) :
    torusStepApprox T g ω = 0 := by
  classical
  rw [torusStepApprox_def]
  exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (hω x hx))

/-- Norm bound on `torusStepApprox T g ω` when `g` is bounded by `B` on $[-\pi, \pi]^k$. -/
theorem torusStepApprox_norm_le {E : Type*} [NormedAddCommGroup E] {k : ℕ} (T : ℕ)
    (g : (Fin k → ℝ) → E) {B : ℝ} (hB_nn : 0 ≤ B)
    (hg : ∀ x : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (-Real.pi) Real.pi) → ‖g x‖ ≤ B)
    (ω : Fin k → ℝ) : ‖torusStepApprox T g ω‖ ≤ B := by
  classical
  by_cases hmem : ∃ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
      ω ∈ torusGridCell T x
  · rcases hmem with ⟨x, hx, hω⟩; rcases Nat.eq_zero_or_pos T with rfl | hT
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [torusStepApprox_def, Finset.sum_eq_single x
          (fun y _ hyx ↦ absurd (Subsingleton.elim y x) hyx) (fun hnx ↦ absurd hx hnx)]
        simp only [hω, ↓reduceIte]; exact hg x fun j ↦ Fin.elim0 j
      · exact (Finset.notMem_empty (x ⟨0, hk⟩)
          (by simpa using Fintype.mem_piFinset.mp hx ⟨0, hk⟩)).elim
    · rw [torusStepApprox_eq_of_mem hT g hx hω]
      exact hg x fun j ↦ Set.Ioc_subset_Icc_self
        ((mem_angularFourierGrid_iff hT).1 ((Fintype.mem_piFinset.mp hx) j)).1
  · push Not at hmem; rw [torusStepApprox_eq_zero_of_notMem g hmem, norm_zero]; exact hB_nn

private lemma torusStepApprox_eq_sum_indicator {E : Type*} [AddCommMonoid E] {k : ℕ} (T : ℕ)
    (g : (Fin k → ℝ) → E) : torusStepApprox T g = fun ω ↦
      ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
        (torusGridCell T x).indicator (fun _ ↦ g x) ω := by
  classical ext ω; simp [torusStepApprox_def, Set.indicator_apply]

theorem stronglyMeasurable_torusStepApprox {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (T : ℕ) (g : (Fin k → ℝ) → E) : StronglyMeasurable (torusStepApprox T g) := by
  classical
  rw [show torusStepApprox T g = ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
      fun ω ↦ (torusGridCell T x).indicator (fun _ ↦ g x) ω by
    ext ω; simp [torusStepApprox_def, Set.indicator_apply]]
  exact Finset.stronglyMeasurable_sum _ fun x _ ↦
    (stronglyMeasurable_const : StronglyMeasurable fun _ : Fin k → ℝ ↦ g x).indicator
      (measurableSet_torusGridCell T x)

private lemma measure_pi_Ioc_lt_top (k : ℕ) :
    Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi)) < ∞ := by
  rw [Measure.pi_pi]; simp only [Real.volume_Ioc, sub_neg_eq_add, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

private lemma integrable_indicator_torusGridCell {E : Type*} [NormedAddCommGroup E]
    {k T : ℕ} (hT : 1 ≤ T) (g : (Fin k → ℝ) → E) (x : Fin k → ℝ) :
    Integrable (fun ω ↦ (torusGridCell T x).indicator (fun _ ↦ g x) ω)
      (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))) :=
  (integrable_indicator_iff (measurableSet_torusGridCell T x)).mpr
    (integrableOn_const (by rw [volume_torusGridCell hT]; exact ENNReal.ofReal_ne_top))

/-- `torusStepApprox T g` is integrable on $(-\pi, \pi]^k$ for every normed group codomain `E`. -/
theorem integrableOn_torusStepApprox {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (T : ℕ) (g : (Fin k → ℝ) → E) :
    IntegrableOn (torusStepApprox T g)
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi))
      (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))) := by
  refine IntegrableOn.of_bound (measure_pi_Ioc_lt_top k)
    (stronglyMeasurable_torusStepApprox T g).aestronglyMeasurable
    (∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T), ‖g x‖) ?_
  filter_upwards with ω; classical rw [torusStepApprox_def]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ by split_ifs <;> simp [norm_nonneg])

/-- Whole-space Bochner integral of `torusStepApprox T g` equals `(2π / T)^k` times the grid sum. -/
theorem integral_torusStepApprox_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k T : ℕ} (hT : 1 ≤ T) (g : (Fin k → ℝ) → E) :
    ∫ ω, torusStepApprox T g ω ∂(Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))) =
      ((2 * Real.pi / (T : ℝ)) ^ k) •
        ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T), g x := by
  rw [torusStepApprox_eq_sum_indicator,
    integral_finsetSum _ fun x _ ↦ integrable_indicator_torusGridCell hT g x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_torusGridCell T x), volumeReal_torusGridCell hT]

/-- Set integral of `torusStepApprox T g` over `(-π, π]^k` differs from the full grid sum by at
most $O(T^{-1})$ from boundary cells sticking past $\pi$. -/
theorem norm_setIntegral_torusStepApprox_sub_sum_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {k T : ℕ} (hT : 1 ≤ T) (g : (Fin k → ℝ) → E) {B : ℝ}
    (hB_nn : 0 ≤ B)
    (hg : ∀ x : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (-Real.pi) Real.pi) → ‖g x‖ ≤ B) :
    ‖(∫ ω in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi),
          torusStepApprox T g ω ∂(Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)))) -
        ((2 * Real.pi / (T : ℝ)) ^ k) •
          ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T), g x‖ ≤
      (k : ℝ) * (2 * Real.pi) ^ k * B / (T : ℝ) := by
  classical
  let μ : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))
  let Q : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi)
  let G := Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T
  have hint_whole : Integrable (torusStepApprox T g) μ := (torusStepApprox_eq_sum_indicator T g) ▸
    integrable_finsetSum _ fun x _ ↦ integrable_indicator_torusGridCell hT g x
  have hQ_meas : MeasurableSet Q :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioc
  rw [← integral_torusStepApprox_eq_sum hT g, show (∫ ω in Q, torusStepApprox T g ω ∂μ) -
      (∫ ω, torusStepApprox T g ω ∂Measure.pi fun _ ↦ volume) =
      -(∫ ω in Qᶜ, torusStepApprox T g ω ∂μ) by
    change (∫ ω in Q, torusStepApprox T g ω ∂μ) - (∫ ω, torusStepApprox T g ω ∂μ) = _
    rw [setIntegral_compl hQ_meas hint_whole]; abel, norm_neg]
  have hcompl_eq : ∫ ω in Qᶜ, torusStepApprox T g ω ∂μ =
      ∑ x ∈ G.filter (fun x ↦ ¬ isInteriorGridPoint T x),
        ∫ ω in Qᶜ ∩ torusGridCell T x, g x ∂μ := by
    rw [torusStepApprox_eq_sum_indicator,
      integral_finsetSum _ fun x _ ↦ (integrable_indicator_torusGridCell hT g x).integrableOn,
      Finset.sum_congr rfl fun x _ ↦ setIntegral_indicator (measurableSet_torusGridCell T x)]
    refine (Finset.sum_filter_of_ne (p := fun x ↦ ¬ isInteriorGridPoint T x)
      fun x hx hne hnot ↦ hne ?_).symm
    rw [show Qᶜ ∩ torusGridCell T x = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
      hω.1 (torusGridCell_subset_pi_Ioc_of_interior hT hx hnot hω.2), setIntegral_empty]
  rw [hcompl_eq]; have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  refine (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ (2 * Real.pi / (T : ℝ)) ^ k * B) fun x hx ↦ ?_).trans ?_
  · have hbd_gx : ‖g x‖ ≤ B := hg x fun j ↦ Set.Ioc_subset_Icc_self
      ((mem_angularFourierGrid_iff hT).1
        ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1) j)).1
    rw [setIntegral_const, norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      ← volumeReal_torusGridCell hT x]
    exact mul_le_mul (measureReal_mono Set.inter_subset_right
      (by rw [volume_torusGridCell hT]; exact ENNReal.ofReal_ne_top))
      hbd_gx (norm_nonneg _) measureReal_nonneg
  · simp only [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast card_nonInterior_grid_le hT :
      ((G.filter _).card : ℝ) ≤ ((k * T ^ (k - 1) : ℕ) : ℝ)) (by positivity)).trans_eq ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
    push_cast; rw [div_pow, show (T : ℝ) ^ k = (T : ℝ) ^ (k - 1) * (T : ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
    field_simp [hT_pos.ne', pow_ne_zero (k - 1) hT_pos.ne']

/-- Equality of set integrals over `(-π, π]^k` and `[-π, π]^k` under `Measure.pi`. -/
theorem setIntegral_Ioc_eq_setIntegral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : (Fin k → ℝ) → E) :
    ∫ ω in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi), f ω
        ∂(Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))) =
      ∫ ω in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi), f ω
        ∂(Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))) :=
  setIntegral_congr_set Measure.pi_Ioc_ae_eq_pi_Icc

/-- Pointwise convergence of `torusStepApprox T G ω` to `G ω` at interior continuity points. -/
theorem tendsto_torusStepApprox_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} {G : (Fin k → ℝ) → E} {ω : Fin k → ℝ}
    (hω : ∀ j : Fin k, ω j ∈ Set.Ioo (-Real.pi) Real.pi) (hcont : ContinuousAt G ω) :
    Tendsto (fun T : ℕ ↦ torusStepApprox T G ω) Filter.atTop (𝓝 (G ω)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun T hT ↦ ?_)
    exact (torusStepApprox_eq_of_mem hT G
      (Fintype.mem_piFinset.mpr fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)).symm
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let η : ℝ := min δ (Finset.univ.inf' Finset.univ_nonempty fun j : Fin k ↦ ω j + Real.pi)
    have hη_pos : 0 < η := lt_min hδ_pos ((Finset.lt_inf'_iff _).2 fun j _ ↦ by linarith [(hω j).1])
    obtain ⟨T₀, hT₀⟩ := exists_nat_gt (2 * Real.pi / η); let T₁ := max T₀ 1
    have hT₁_pos : (0 : ℝ) < T₁ := by exact_mod_cast (le_max_right T₀ 1)
    have hT₀_le : (T₀ : ℝ) ≤ (T₁ : ℝ) := Nat.cast_le.mpr (le_max_left T₀ 1)
    have hdiv : 2 * Real.pi / (T₁ : ℝ) < η := (div_lt_iff₀ hT₁_pos).mpr (by
      linarith [(div_lt_iff₀ hη_pos).mp (hT₀.trans_le hT₀_le)])
    refine ⟨T₁, fun T hT_ge ↦ ?_⟩; have hT1 : 1 ≤ T := (le_max_right T₀ 1).trans hT_ge
    have hstep_η : 2 * Real.pi / (T : ℝ) < η :=
      (div_le_div_of_nonneg_left (by positivity) hT₁_pos (by exact_mod_cast hT_ge)).trans_lt hdiv
    have hω_int (j : Fin k) : ω j ∈ Set.Ioc (-Real.pi + 2 * Real.pi / (T : ℝ)) Real.pi := by
      have hle := (min_le_right δ _).trans
        (Finset.inf'_le (fun i : Fin k ↦ ω i + Real.pi) (Finset.mem_univ j))
      exact ⟨by linarith, (hω j).2.le⟩
    obtain ⟨x, ⟨hx_mem, hx_cell⟩, _⟩ := exists_unique_gridPoint_of_mem_interior hT1 hω_int
    rw [torusStepApprox_eq_of_mem hT1 G hx_mem hx_cell]
    refine hδ ((dist_pi_lt_iff hδ_pos).2 fun j ↦ ?_); rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [(hx_cell j).1, hδ_pos],
      by linarith [(hx_cell j).2, hstep_η.trans_le (min_le_left _ _)]⟩

/-- **Dominated Riemann-sum convergence on `angularFourierGrid T`**: bounded a.e.-continuous
$G : \mathbb{R}^k \to \mathbb{C}$ satisfies $(2\pi/T)^k \sum_{x \in \mathcal{F}_T^k} G(x) \to
\int_{[-\pi, \pi]^k} G$. -/
theorem tendsto_angularFourierGrid_riemannSum (k : ℕ) (G : (Fin k → ℝ) → ℂ)
    {B : ℝ} (hG_bdd : ∀ x : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (-Real.pi) Real.pi) → ‖G x‖ ≤ B)
    (hG_ae : ∀ᵐ x ∂((Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))).restrict
        (Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi))), ContinuousAt G x) :
    Tendsto (fun T : ℕ ↦ ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T), G x) Filter.atTop
      (𝓝 (∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi),
        G x ∂(Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))))) := by
  let μ : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))
  let Q_ioc : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi)
  have hB_nn : 0 ≤ B := (norm_nonneg (G 0)).trans
    (hG_bdd 0 fun _ ↦ ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩)
  have h_ae_cont : ∀ᵐ x ∂(μ.restrict Q_ioc), ContinuousAt G x := by
    rwa [Measure.restrict_congr_set Measure.pi_Ioc_ae_eq_pi_Icc]
  have h_ae_ioo : ∀ᵐ x ∂(μ.restrict Q_ioc),
      x ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioo (-Real.pi) Real.pi) := by
    rw [Measure.restrict_congr_set Measure.pi_Ioo_ae_eq_pi_Ioc.symm]
    exact ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioo)
  have h_step_tendsto : Tendsto (fun T : ℕ ↦ ∫ x in Q_ioc, torusStepApprox T G x ∂μ)
      Filter.atTop (𝓝 (∫ x in Q_ioc, G x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun T ↦ (stronglyMeasurable_torusStepApprox T G).aestronglyMeasurable)
      (integrableOn_const (measure_pi_Ioc_lt_top k).ne)
      (fun T ↦ Eventually.of_forall fun ω ↦ torusStepApprox_norm_le T G hB_nn hG_bdd ω)
      ((h_ae_cont.and h_ae_ioo).mono fun x ⟨hc, hx⟩ ↦
        tendsto_torusStepApprox_of_continuousAt (fun j ↦ hx j trivial) hc)
  rw [← setIntegral_Ioc_eq_setIntegral_Icc k G]
  have hzero : Tendsto (fun T : ℕ ↦ ((k : ℝ) * (2 * Real.pi) ^ k * B) * (T : ℝ)⁻¹)
      Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (k : ℝ) * (2 * Real.pi) ^ k * B)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  have hdiff : Tendsto (fun T : ℕ ↦ ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
      (∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T), G x) -
      ∫ x in Q_ioc, torusStepApprox T G x ∂μ) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop 1).mono fun T hT ↦ ?_)
    let G_T := Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T)
    rw [show ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) * (∑ x ∈ G_T, G x) =
      ((2 * Real.pi / (T : ℝ)) ^ k) • ∑ x ∈ G_T, G x by rw [Complex.real_smul]; push_cast; rfl,
      norm_sub_rev, show ((k : ℝ) * (2 * Real.pi) ^ k * B) * (T : ℝ)⁻¹ =
        (k : ℝ) * (2 * Real.pi) ^ k * B / (T : ℝ) by ring]
    exact norm_setIntegral_torusStepApprox_sub_sum_le hT G hB_nn hG_bdd
  simpa only [zero_add, sub_add_cancel] using hdiff.add h_step_tendsto

private lemma norm_sub_torusStepApprox_of_lip {k T : ℕ} (hT : 1 ≤ T)
    (f : (Fin k → ℝ) → ℂ) {Mf Lf : ℝ} (hLf_nn : 0 ≤ Lf)
    (hf_bdd : ∀ x : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (-Real.pi) Real.pi) → ‖f x‖ ≤ Mf)
    (hf_lip : ∀ x y : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (-Real.pi) Real.pi) →
      (∀ j : Fin k, y j ∈ Set.Icc (-Real.pi) Real.pi) → ‖f x - f y‖ ≤ Lf * ∑ j : Fin k, |x j - y j|)
    {ω : Fin k → ℝ} (hω : ω ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi)) :
    ‖f ω - torusStepApprox T f ω‖ ≤
      if (∀ j : Fin k, -Real.pi + 2 * Real.pi / (T : ℝ) < ω j) then
        Lf * (k : ℝ) * (2 * Real.pi) * (T : ℝ)⁻¹ else 2 * Mf := by
  have hω_Icc (j : Fin k) : ω j ∈ Set.Icc (-Real.pi) Real.pi :=
    Set.Ioc_subset_Icc_self (hω j trivial)
  have hMf_nn : 0 ≤ Mf := (norm_nonneg (f ω)).trans (hf_bdd ω hω_Icc)
  by_cases hint : ∀ j : Fin k, -Real.pi + 2 * Real.pi / (T : ℝ) < ω j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hint h)]
    obtain ⟨x, ⟨hx_mem, hx_cell⟩, _⟩ := exists_unique_gridPoint_of_mem_interior hT
      fun j ↦ ⟨hint j, (hω j trivial).2⟩
    rw [torusStepApprox_eq_of_mem hT f hx_mem hx_cell]
    refine (hf_lip ω x hω_Icc fun j ↦ Set.Ioc_subset_Icc_self
      ((mem_angularFourierGrid_iff hT).1 ((Fintype.mem_piFinset.mp hx_mem) j)).1).trans ?_
    have hsum_le : ∑ j : Fin k, |ω j - x j| ≤ (k : ℝ) * (2 * Real.pi) * (T : ℝ)⁻¹ :=
      (Finset.sum_le_sum (g := fun _ : Fin k ↦ 2 * Real.pi / (T : ℝ)) fun j _ ↦ by
        rw [abs_of_pos (sub_pos.mpr (hx_cell j).1)]; linarith [(hx_cell j).2]).trans_eq
        (by simp; ring)
    exact (mul_le_mul_of_nonneg_left hsum_le hLf_nn).trans_eq (by ring)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hint)]
    exact (norm_sub_le _ _).trans ((add_le_add (hf_bdd ω hω_Icc)
      (torusStepApprox_norm_le T f hMf_nn hf_bdd ω)).trans_eq (by ring))

private lemma measureReal_torusBoundary_le (k T : ℕ) :
    (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))).real
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi) \
        Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (-Real.pi + 2 * Real.pi / (T : ℝ)))) ≤
      (k : ℝ) * (2 * Real.pi) ^ k / (T : ℝ) := by
  let μ : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))
  let Q : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi)
  let Bnd (j₀ : Fin k) : Set (Fin k → ℝ) := Set.pi Set.univ fun j ↦
    if j = j₀ then Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / (T : ℝ))
    else Set.Ioc (-Real.pi) Real.pi
  have hsub : Q \ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (-Real.pi + 2 * Real.pi / (T : ℝ))) ⊆
      ⋃ j₀ ∈ (Finset.univ : Finset (Fin k)), Bnd j₀ := fun ω ⟨hωQ, hωnot⟩ ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, ω j₀ ≤ -Real.pi + 2 * Real.pi / (T : ℝ) := by
      by_contra h; push Not at h; exact hωnot fun j _ ↦ h j
    refine Set.mem_iUnion₂.mpr ⟨j₀, Finset.mem_univ j₀, fun j _ ↦ ?_⟩
    by_cases hjj₀ : j = j₀; · subst hjj₀; simp [Set.mem_Ioc, (hωQ j trivial).1, hj₀]
    · simp [hjj₀, hωQ j trivial]
  have hBnd_meas (j₀ : Fin k) : μ (Bnd j₀) ≤ ENNReal.ofReal ((2 * Real.pi) ^ k / (T : ℝ)) := by
    have hk : 0 < k := Fin.pos j₀
    rw [show Bnd j₀ = Set.pi Set.univ _ from rfl, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [↓reduceIte, Real.volume_Ioc, add_sub_cancel_left]
    have her : (∏ j ∈ Finset.univ.erase j₀, (volume : Measure ℝ)
          (if j = j₀ then Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / (T : ℝ))
            else Set.Ioc (-Real.pi) Real.pi)) =
        (ENNReal.ofReal (2 * Real.pi)) ^ (k - 1) := by
      rw [Finset.prod_congr rfl fun j hj ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hj)), Real.volume_Ioc,
          show Real.pi - -Real.pi = 2 * Real.pi by ring]]; simp [Finset.card_erase_of_mem]
    rw [her, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.pi),
      ← ENNReal.ofReal_mul (by positivity),
      show 2 * Real.pi / (T : ℝ) * (2 * Real.pi) ^ (k - 1) = (2 * Real.pi) ^ k / (T : ℝ) by
        rw [show (2 * Real.pi) ^ k = 2 * Real.pi * (2 * Real.pi) ^ (k - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hk]]; ring]
  rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun j₀ _ ↦ hBnd_meas j₀).trans_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]; congr 1; ring

private lemma continuousOn_of_lip {k : ℕ} (f : (Fin k → ℝ) → ℂ) {Lf : ℝ} (hLf_nn : 0 ≤ Lf)
    (hf_lip : ∀ x y : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (-Real.pi) Real.pi) →
      (∀ j : Fin k, y j ∈ Set.Icc (-Real.pi) Real.pi) →
      ‖f x - f y‖ ≤ Lf * ∑ j : Fin k, |x j - y j|) :
    ContinuousOn f (Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi)) := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  let D : ℝ := (Lf + 1) * ((k : ℝ) + 1); have hD : 0 < D := by positivity
  refine ⟨ε / D, div_pos hε hD, fun y hy hxy ↦ ?_⟩; rw [dist_eq_norm]
  have hsum : ∑ j : Fin k, |y j - x j| ≤ (k : ℝ) * (ε / D) :=
    (Finset.sum_le_sum (g := fun _ : Fin k ↦ ε / D) fun j _ ↦ by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist y x j).trans hxy.le).trans_eq (by simp)
  have hlt : Lf * ((k : ℝ) * (ε / D)) < D * (ε / D) := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by dsimp [D]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
      (div_pos hε hD)
  exact (hf_lip y x (fun j ↦ hy j trivial) (fun j ↦ hx j trivial)).trans_lt
    ((mul_le_mul_of_nonneg_left hsum hLf_nn).trans_lt (hlt.trans_eq (mul_div_cancel₀ _ hD.ne')))

/-- Quantitative $O(T^{-1})$ step-discretization bound for products $f(\omega) g(\omega)$ where
$f$ is bounded Lipschitz on $[-\pi, \pi]^k$ and $g$ is bounded integrable on $(-\pi, \pi]^k$. -/
theorem setIntegral_Ioc_mul_sub_sum_le {k T : ℕ} (hT : 1 ≤ T)
    (f g : (Fin k → ℝ) → ℂ) {Mf Lf Bg : ℝ} (hLf_nn : 0 ≤ Lf)
    (hf_bdd : ∀ x : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (-Real.pi) Real.pi) → ‖f x‖ ≤ Mf)
    (hf_lip : ∀ x y : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (-Real.pi) Real.pi) →
      (∀ j : Fin k, y j ∈ Set.Icc (-Real.pi) Real.pi) → ‖f x - f y‖ ≤ Lf * ∑ j : Fin k, |x j - y j|)
    (hg_bdd : ∀ x : Fin k → ℝ, (∀ j : Fin k, x j ∈ Set.Icc (-Real.pi) Real.pi) → ‖g x‖ ≤ Bg)
    (hfg_int : IntegrableOn (fun ω ↦ f ω * g ω)
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi))
      (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))))
    (hg_int : IntegrableOn g (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi))
      (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)))) :
    ‖((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
          (∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T), f x * g x) -
        ∫ ω in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi), f ω * g ω
          ∂(Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)))‖ ≤
      Mf * (∫ ω in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi),
          ‖g ω - torusStepApprox T g ω‖ ∂(Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)))) +
        ((k : ℝ) * (2 * Real.pi) ^ k * (3 * Mf * Bg + Lf * (2 * Real.pi) * Bg)) * (T : ℝ)⁻¹ := by
  classical
  let μ : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))
  let Q : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi)
  let G := Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T
  have h0 (j : Fin k) : (0 : Fin k → ℝ) j ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  have hMf_nn : 0 ≤ Mf := (norm_nonneg _).trans (hf_bdd 0 h0)
  have hBg_nn : 0 ≤ Bg := (norm_nonneg _).trans (hg_bdd 0 h0)
  have hstep1 : ‖((2 * Real.pi / (T : ℝ)) ^ k : ℂ) * (∑ x ∈ G, f x * g x) -
      ∫ ω in Q, torusStepApprox T (fun x ↦ f x * g x) ω ∂μ‖ ≤
      (k : ℝ) * (2 * Real.pi) ^ k * (Mf * Bg) / (T : ℝ) := by
    rw [show ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) * (∑ x ∈ G, f x * g x) =
        ((2 * Real.pi / (T : ℝ)) ^ k) • ∑ x ∈ G, f x * g x by
      rw [Complex.real_smul]; push_cast; rfl, norm_sub_rev]
    exact norm_setIntegral_torusStepApprox_sub_sum_le hT (fun x ↦ f x * g x)
      (mul_nonneg hMf_nn hBg_nn) fun x hx ↦
        (norm_mul_le _ _).trans (mul_le_mul (hf_bdd x hx) (hg_bdd x hx) (norm_nonneg _) hMf_nn)
  have hstep_mul : torusStepApprox T (fun x ↦ f x * g x) =
      fun ω ↦ torusStepApprox T f ω * torusStepApprox T g ω := by
    ext ω; by_cases hmem : ∃ x ∈ G, ω ∈ torusGridCell T x
    · rcases hmem with ⟨x, hx, hω⟩
      rw [torusStepApprox_eq_of_mem hT _ hx hω, torusStepApprox_eq_of_mem hT f hx hω,
        torusStepApprox_eq_of_mem hT g hx hω]
    · push Not at hmem
      rw [torusStepApprox_eq_zero_of_notMem _ hmem, torusStepApprox_eq_zero_of_notMem f hmem,
        torusStepApprox_eq_zero_of_notMem g hmem, mul_zero]
  have hQ_meas : MeasurableSet Q :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioc
  have hQ_lt : μ Q < ∞ := measure_pi_Ioc_lt_top k
  have hQ_real : μ.real Q = (2 * Real.pi) ^ k := by
    have hcell : Q = torusGridCell 1 (fun _ : Fin k ↦ -Real.pi) := by
      dsimp only [Q]; rw [torusGridCell_eq_pi]
      exact congrArg (Set.pi Set.univ) (funext fun _ ↦ congrArg (Set.Ioc (-Real.pi)) (by ring))
    rw [hcell, volumeReal_torusGridCell le_rfl (fun _ : Fin k ↦ -Real.pi)]; simp
  have hmeas_f : AEStronglyMeasurable f (μ.restrict Q) :=
    ((continuousOn_of_lip f hLf_nn hf_lip).mono fun x hx ↦ Set.mem_univ_pi.mpr fun j ↦
      Set.Ioc_subset_Icc_self (Set.mem_univ_pi.mp hx j)).aestronglyMeasurable hQ_meas
  have hint_f_step_g : IntegrableOn (fun ω ↦ f ω * torusStepApprox T g ω) Q μ :=
    Integrable.bdd_mul (c := Mf) (integrableOn_torusStepApprox T g) hmeas_f
      (ae_restrict_of_forall_mem hQ_meas fun ω hω ↦
        hf_bdd ω fun j ↦ Set.Ioc_subset_Icc_self (hω j trivial))
  have hint_fg_step : IntegrableOn (fun ω ↦ torusStepApprox T f ω * torusStepApprox T g ω) Q μ :=
    hstep_mul ▸ integrableOn_torusStepApprox T _
  have htermA : ‖∫ ω in Q, torusStepApprox T (fun x ↦ f x * g x) ω ∂μ -
      ∫ ω in Q, f ω * torusStepApprox T g ω ∂μ‖ ≤
      ((k : ℝ) * (2 * Real.pi) ^ k * (2 * Mf * Bg + Lf * (2 * Real.pi) * Bg)) * (T : ℝ)⁻¹ := by
    rw [hstep_mul, ← integral_sub hint_fg_step hint_f_step_g,
      show (∫ ω in Q, torusStepApprox T f ω * torusStepApprox T g ω -
          f ω * torusStepApprox T g ω ∂μ) =
        ∫ ω in Q, (torusStepApprox T f ω - f ω) * torusStepApprox T g ω ∂μ from
        integral_congr_ae (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ by ring))]
    let Q_bnd := Q \ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (-Real.pi + 2 * Real.pi / (T : ℝ)))
    let C₀ : ℝ := Lf * (k : ℝ) * (2 * Real.pi) * (T : ℝ)⁻¹ * Bg
    have hQ_bnd_meas : MeasurableSet Q_bnd :=
      hQ_meas.diff (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioi)
    have hmaj : ∀ ω ∈ Q, ‖(torusStepApprox T f ω - f ω) * torusStepApprox T g ω‖ ≤
        C₀ + Q_bnd.indicator (fun _ ↦ 2 * Mf * Bg) ω := fun ω hω ↦ by
      refine (norm_mul_le _ _).trans ?_
      have hg_le : ‖torusStepApprox T g ω‖ ≤ Bg := torusStepApprox_norm_le T g hBg_nn hg_bdd ω
      have hf_diff := norm_sub_torusStepApprox_of_lip hT f hLf_nn hf_bdd hf_lip hω
      rw [norm_sub_rev] at hf_diff
      by_cases hint : ∀ j : Fin k, -Real.pi + 2 * Real.pi / (T : ℝ) < ω j
      · rw [Set.indicator_of_notMem (fun hb ↦ hb.2 fun j _ ↦ hint j : ω ∉ Q_bnd), add_zero]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hint h)] at hf_diff
        exact mul_le_mul hf_diff hg_le (norm_nonneg _) (by positivity)
      · rw [Set.indicator_of_mem (⟨hω, fun hs ↦ hint fun j ↦ hs j trivial⟩ : ω ∈ Q_bnd)]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hint)] at hf_diff
        exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul hf_diff hg_le (norm_nonneg _) (by positivity))
    have hmaj_int : IntegrableOn (fun ω ↦ C₀ + Q_bnd.indicator (fun _ ↦ 2 * Mf * Bg) ω) Q μ :=
      IntegrableOn.add (integrableOn_const hQ_lt.ne)
        (IntegrableOn.indicator (integrableOn_const hQ_lt.ne) hQ_bnd_meas)
    refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hmaj_int
      (ae_restrict_of_forall_mem hQ_meas hmaj)).trans ?_
    rw [integral_add (integrableOn_const hQ_lt.ne)
        (IntegrableOn.indicator (integrableOn_const hQ_lt.ne) hQ_bnd_meas),
      integral_indicator hQ_bnd_meas, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, hQ_real, measureReal_def, Measure.restrict_apply hQ_bnd_meas,
      Set.inter_eq_left.mpr Set.sdiff_subset, ← measureReal_def]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (measureReal_torusBoundary_le k T)
      (by positivity)) ((2 * Real.pi) ^ k * C₀)).trans_eq (by dsimp only [C₀]; ring)
  have htermB : ‖∫ ω in Q, f ω * torusStepApprox T g ω ∂μ - ∫ ω in Q, f ω * g ω ∂μ‖ ≤
      Mf * ∫ ω in Q, ‖g ω - torusStepApprox T g ω‖ ∂μ := by
    rw [← integral_sub hint_f_step_g hfg_int,
      show (∫ ω in Q, f ω * torusStepApprox T g ω - f ω * g ω ∂μ) =
        ∫ ω in Q, f ω * (torusStepApprox T g ω - g ω) ∂μ from
        integral_congr_ae (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ by ring))]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hg_int.sub (integrableOn_torusStepApprox T g)).norm.const_mul Mf)
        (ae_restrict_of_forall_mem hQ_meas fun ω hω ↦ (norm_mul_le _ _).trans <| by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right
            (hf_bdd ω fun j ↦ Set.Ioc_subset_Icc_self (hω j trivial)) (norm_nonneg _))).trans_eq
      (integral_const_mul Mf _)
  have htri := (norm_sub_le_norm_sub_add_norm_sub
    (((2 * Real.pi / (T : ℝ)) ^ k : ℂ) * ∑ x ∈ G, f x * g x)
    (∫ ω in Q, torusStepApprox T (fun x ↦ f x * g x) ω ∂μ)
    (∫ ω in Q, f ω * g ω ∂μ)).trans (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub
      (∫ ω in Q, torusStepApprox T (fun x ↦ f x * g x) ω ∂μ)
      (∫ ω in Q, f ω * torusStepApprox T g ω ∂μ) (∫ ω in Q, f ω * g ω ∂μ)) _)
  exact (htri.trans (add_le_add hstep1 (add_le_add htermA htermB))).trans_eq (by ring)
end TorusGridRiemannSums
end ProbabilityTheory
