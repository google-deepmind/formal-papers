module

public import PaperLib.Analysis.Fourier.TorusMultiplier
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Sobolev Spaces on Scaled Tori: Basic Theory

This module constructs the scaled periodic box measure `periodicBoxMeasure d L`, the squared
periodic frequency weights `periodicFreqSq L k = |2π k / L|²`, and the general $d$-dimensional
periodic Sobolev Hilbert spaces `PeriodicSobolev d L m` ($H^m_{\mathrm{per}}([0, L]^d)$) for
arbitrary dimension `d : ℕ`, period `L > 0`, and integer regularity order `m : ℕ`, modeled directly
on `UnitAddTorus (Fin d) = Fin d → AddCircle (1 : ℝ)`.

It also provides real Fourier synthesis (`ofRealFourierCoeffs`, `ofRealFourierCoeffsSobolev`) and
finite-frequency truncation (`freqTrunc`) establishing density of finite trigonometric polynomials
in `PeriodicSobolev d L m`.

## Main declarations

* `UnitAddTorus.periodicBoxMeasure`, `UnitAddTorus.periodicBoxMeasure_def`,
  `UnitAddTorus.periodicBoxMeasure_univ`, `UnitAddTorus.integral_periodicBoxMeasure`,
  `UnitAddTorus.periodicFreqSq`: scaled box measure on `UnitAddTorus (Fin d)` and squared periodic
  frequency weights `|2π k / L|²`.
* `UnitAddTorus.periodicL2ToVolCLE`, `UnitAddTorus.hasSum_inner_periodicBoxMeasure`,
  `UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure`, `UnitAddTorus.eq_of_torusCoeff_eq_periodic`:
  $L^2([0, L]^d)$ scaling, Parseval/Plancherel identities, and Fourier uniqueness.
* `UnitAddTorus.ofRealFourierCoeffs`: Fourier synthesis of real-valued $L^2([0, L]^d)$ functions
  from square-summable even cosine and odd sine coefficient sequences.
* `UnitAddTorus.MemPeriodicSobolev`, `UnitAddTorus.memPeriodicSobolev_iff`,
  `UnitAddTorus.PeriodicSobolev`, `UnitAddTorus.PeriodicSobolev.toL2`,
  `UnitAddTorus.PeriodicSobolev.toLower`, `UnitAddTorus.PeriodicSobolev.hasSum_norm_sq`,
  `UnitAddTorus.PeriodicSobolev.norm_sq_eq_tsum`, `UnitAddTorus.PeriodicSobolev.cosCoeffCLM`,
  `UnitAddTorus.PeriodicSobolev.sinCoeffCLM`,
  `UnitAddTorus.PeriodicSobolev.ofRealFourierCoeffs`,
  `UnitAddTorus.PeriodicSobolev.freqTrunc`, `UnitAddTorus.PeriodicSobolev.tendsto_freqTrunc`:
  periodic Sobolev Hilbert spaces $H^m_{\mathrm{per}}([0, L]^d)$, continuous inclusions, real
  Fourier synthesis, and finite-frequency approximation.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Scaled Periodic Box Measure and Frequency Weights -/

section BoxMeasure

/-- **Scaled periodic box measure** on `UnitAddTorus (Fin d)` representing integration over the
$d$-dimensional periodic box $[0, L]^d$:
`periodicBoxMeasure d L = (ENNReal.ofReal (L ^ d)) • volume`. -/
def periodicBoxMeasure (d : ℕ) (L : ℝ) : Measure (UnitAddTorus (Fin d)) :=
  (ENNReal.ofReal (L ^ d)) • (volume : Measure (UnitAddTorus (Fin d)))

/-- Definitional unfolding of `periodicBoxMeasure`. -/
theorem periodicBoxMeasure_def (d : ℕ) (L : ℝ) :
    periodicBoxMeasure d L = (ENNReal.ofReal (L ^ d)) • (volume : Measure (UnitAddTorus (Fin d))) :=
  by rfl

/-- `periodicBoxMeasure d L` is a finite measure for every `d` and `L`. -/
instance instIsFiniteMeasurePeriodicBoxMeasure (d : ℕ) (L : ℝ) :
    IsFiniteMeasure (periodicBoxMeasure d L) :=
  ⟨by
    rw [periodicBoxMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top⟩

/-- Total measure of `UnitAddTorus (Fin d)` under `periodicBoxMeasure d L`. -/
@[simp]
theorem periodicBoxMeasure_univ (d : ℕ) (L : ℝ) :
    periodicBoxMeasure d L Set.univ = ENNReal.ofReal (L ^ d) := by
  simp [periodicBoxMeasure_def]

/-- Real-valued total volume of `UnitAddTorus (Fin d)` under `periodicBoxMeasure d L` when
`0 ≤ L`. -/
@[simp]
theorem periodicBoxMeasure_real_univ (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (periodicBoxMeasure d L).real Set.univ = L ^ d := by
  rw [Measure.real, periodicBoxMeasure_univ, ENNReal.toReal_ofReal (pow_nonneg hL d)]

/-- Scaling identity for Bochner integrals against `periodicBoxMeasure d L` when `0 ≤ L`. -/
theorem integral_periodicBoxMeasure {d : ℕ} {L : ℝ} (hL : 0 ≤ L) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : UnitAddTorus (Fin d) → E) :
    ∫ x, f x ∂(periodicBoxMeasure d L) = (L ^ d) • ∫ x, f x := by
  rw [periodicBoxMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hL d)]

/-- Real-valued integral scaling identity against `periodicBoxMeasure d L` when `0 ≤ L`. -/
theorem integral_periodicBoxMeasure_real {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (f : UnitAddTorus (Fin d) → ℝ) :
    ∫ x, f x ∂(periodicBoxMeasure d L) = L ^ d * ∫ x, f x := by
  simpa only [smul_eq_mul] using integral_periodicBoxMeasure hL f

/-- For `0 < L`, `periodicBoxMeasure d L` and `volume` share the same null sets. -/
theorem ae_periodicBoxMeasure_iff {d : ℕ} {L : ℝ} (hL : 0 < L)
    {p : UnitAddTorus (Fin d) → Prop} :
    (∀ᵐ x ∂(periodicBoxMeasure d L), p x) ↔
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), p x := by
  have hne : ENNReal.ofReal (L ^ d) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.2 (pow_pos hL d)
  rw [periodicBoxMeasure_def, Measure.ae_ennreal_smul_measure_iff hne]

/-- Squared periodic frequency weight `|2π k / L|²` for wavevector `k : Fin d → ℤ` on $[0, L]^d$. -/
def periodicFreqSq {d : ℕ} (L : ℝ) (k : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, (2 * Real.pi * (k i : ℝ) / L) ^ 2

/-- Definitional unfolding of `periodicFreqSq`. -/
theorem periodicFreqSq_def {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    periodicFreqSq L k = ∑ i : Fin d, (2 * Real.pi * (k i : ℝ) / L) ^ 2 := by rfl

/-- `periodicFreqSq L k` is nonnegative. -/
theorem periodicFreqSq_nonneg {d : ℕ} (L : ℝ) (k : Fin d → ℤ) : 0 ≤ periodicFreqSq L k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `periodicFreqSq L 0 = 0`. -/
@[simp]
theorem periodicFreqSq_zero {d : ℕ} (L : ℝ) : periodicFreqSq (d := d) L 0 = 0 := by
  simp [periodicFreqSq_def]

/-- `periodicFreqSq L (-k) = periodicFreqSq L k`. -/
@[simp]
theorem periodicFreqSq_neg {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    periodicFreqSq L (-k) = periodicFreqSq L k := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.neg_apply, Int.cast_neg]
  ring

/-- `periodicFreqSq L k` is strictly positive for `k ≠ 0` when `L ≠ 0`. -/
theorem periodicFreqSq_pos_of_ne_zero {d : ℕ} {L : ℝ} (hL : L ≠ 0) {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < periodicFreqSq L k := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have hterm : 0 < (2 * Real.pi * (k i : ℝ) / L) ^ 2 := by
    have hnum : 2 * Real.pi * (k i : ℝ) / L ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.2 hi)) hL
    exact sq_pos_of_ne_zero hnum
  rw [periodicFreqSq_def]
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun j : Fin d ↦ (2 * Real.pi * (k j : ℝ) / L) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Lower bound `(2π / L)² ≤ periodicFreqSq L k` for every nonzero wavevector `k ≠ 0`. -/
theorem two_pi_div_sq_le_periodicFreqSq {d : ℕ} (L : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    (2 * Real.pi / L) ^ 2 ≤ periodicFreqSq L k := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hsq : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hterm : (2 * Real.pi / L) ^ 2 ≤ (2 * Real.pi * (k i : ℝ) / L) ^ 2 := by
    have hmul : (2 * Real.pi * (k i : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * (k i : ℝ) ^ 2 := by
      ring
    rw [hmul]
    exact le_mul_of_one_le_right (sq_nonneg _) hsq
  rw [periodicFreqSq_def]
  exact hterm.trans
    (Finset.single_le_sum (f := fun j : Fin d ↦ (2 * Real.pi * (k j : ℝ) / L) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Lower bound by the squared sup norm: `(2π / L)² ‖k‖² ≤ periodicFreqSq L k`. -/
theorem two_pi_div_sq_mul_norm_sq_le_periodicFreqSq {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    (2 * Real.pi / L) ^ 2 * ‖k‖ ^ 2 ≤ periodicFreqSq L k := by
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · have hk : k = 0 := Subsingleton.elim k 0
    simp [hk]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i ↦ ‖k i‖₊
  have hnorm : ‖k‖ = |(k i : ℝ)| := by
    rw [← coe_nnNorm, Pi.nnNorm_def, hi, coe_nnNorm, Int.norm_eq_abs]
  have hterm : (2 * Real.pi / L) ^ 2 * ‖k‖ ^ 2 = (2 * Real.pi * (k i : ℝ) / L) ^ 2 := by
    rw [hnorm, sq_abs]
    ring
  rw [hterm, periodicFreqSq_def]
  exact Finset.single_le_sum (f := fun j : Fin d ↦ (2 * Real.pi * (k j : ℝ) / L) ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- The Sobolev weight `1 + periodicFreqSq L k` is at least `1`. -/
theorem one_le_one_add_periodicFreqSq {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    1 ≤ 1 + periodicFreqSq L k :=
  le_add_of_nonneg_right (a := (1 : ℝ)) (periodicFreqSq_nonneg L k)

/-- The Sobolev weight `(1 + periodicFreqSq L k) ^ m` is at least `1`. -/
theorem one_le_one_add_periodicFreqSq_pow {d : ℕ} (L : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    1 ≤ (1 + periodicFreqSq L k) ^ m :=
  one_le_pow₀ (one_le_one_add_periodicFreqSq L k)

/-- The Sobolev weight `(1 + periodicFreqSq L k) ^ m` is strictly positive. -/
theorem one_add_periodicFreqSq_pow_pos {d : ℕ} (L : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    0 < (1 + periodicFreqSq L k) ^ m :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq_pow L m k)

/-- The canonical continuous linear equivalence between `Lp ℝ 2 (periodicBoxMeasure d L)` and
`Lp ℝ 2 volume` for `0 < L`, preserving underlying functions almost everywhere. -/
def periodicL2ToVolCLE (d : ℕ) {L : ℝ} (hL : 0 < L) :
    Lp ℝ 2 (periodicBoxMeasure d L) ≃L[ℝ] Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) := by
  have hpos : 0 < L ^ d := pow_pos hL d
  have hinv_pos : 0 < (L ^ d)⁻¹ := inv_pos.2 hpos
  have hle₁ : (volume : Measure (UnitAddTorus (Fin d))) ≤
      ENNReal.ofReal (L ^ d)⁻¹ • periodicBoxMeasure d L := by
    rw [periodicBoxMeasure_def, smul_smul, ← ENNReal.ofReal_mul hinv_pos.le,
      inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]
  have hle₂ : periodicBoxMeasure d L ≤
      ENNReal.ofReal (L ^ d) • (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [periodicBoxMeasure_def]
  refine ContinuousLinearEquiv.ofContinuousLinearMap
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₁)
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₂)
    (ContinuousLinearMap.ext fun g ↦ Lp.ext ?_) (ContinuousLinearMap.ext fun f ↦ Lp.ext ?_)
  · have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₁
      (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₂ g)
    have h2 := (ae_periodicBoxMeasure_iff hL).1
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₂ g)
    exact h1.trans h2
  · have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₂
      (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₁ f)
    have h2 := (ae_periodicBoxMeasure_iff hL).2
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₁ f)
    exact h1.trans h2

/-- `periodicL2ToVolCLE` preserves underlying functions almost everywhere. -/
theorem coeFn_periodicL2ToVolCLE {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    (periodicL2ToVolCLE d hL u : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top _ u

/-- `(periodicL2ToVolCLE d hL).symm` preserves underlying functions almost everywhere. -/
theorem coeFn_periodicL2ToVolCLE_symm {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ((periodicL2ToVolCLE d hL).symm u : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top _ u

/-- Cosine Fourier coefficients are unchanged by `periodicL2ToVolCLE`. -/
@[simp]
theorem torusCosCoeff_periodicL2ToVolCLE {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusCosCoeff (periodicL2ToVolCLE d hL u) k = torusCosCoeff u k :=
  torusCosCoeff_congr_ae (coeFn_periodicL2ToVolCLE hL u) k

/-- Sine Fourier coefficients are unchanged by `periodicL2ToVolCLE`. -/
@[simp]
theorem torusSinCoeff_periodicL2ToVolCLE {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusSinCoeff (periodicL2ToVolCLE d hL u) k = torusSinCoeff u k :=
  torusSinCoeff_congr_ae (coeFn_periodicL2ToVolCLE hL u) k

/-- Cosine Fourier coefficients are unchanged by `(periodicL2ToVolCLE d hL).symm`. -/
@[simp]
theorem torusCosCoeff_periodicL2ToVolCLE_symm {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    torusCosCoeff ((periodicL2ToVolCLE d hL).symm u) k = torusCosCoeff u k :=
  torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (coeFn_periodicL2ToVolCLE_symm hL u)) k

/-- Sine Fourier coefficients are unchanged by `(periodicL2ToVolCLE d hL).symm`. -/
@[simp]
theorem torusSinCoeff_periodicL2ToVolCLE_symm {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    torusSinCoeff ((periodicL2ToVolCLE d hL).symm u) k = torusSinCoeff u k :=
  torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (coeFn_periodicL2ToVolCLE_symm hL u)) k

/-- Inner-product scaling between `Lp ℝ 2 (periodicBoxMeasure d L)` and `Lp ℝ 2 volume`. -/
theorem inner_periodicBoxMeasure_eq {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) :
    ⟪u, v⟫_ℝ = L ^ d * ⟪periodicL2ToVolCLE d hL u, periodicL2ToVolCLE d hL v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, integral_periodicBoxMeasure_real hL.le]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_periodicL2ToVolCLE hL u, coeFn_periodicL2ToVolCLE hL v] with x hu hv
  rw [hu, hv]

/-- Squared-norm scaling between `Lp ℝ 2 (periodicBoxMeasure d L)` and `Lp ℝ 2 volume`. -/
theorem norm_sq_periodicBoxMeasure_eq {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    ‖u‖ ^ 2 = L ^ d * ‖periodicL2ToVolCLE d hL u‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_periodicBoxMeasure_eq hL u u

/-- Real Parseval identity on `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem hasSum_inner_periodicBoxMeasure {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (torusCosCoeff u k * torusCosCoeff v k + torusSinCoeff u k * torusSinCoeff v k))
      ⟪u, v⟫_ℝ := by
  rw [inner_periodicBoxMeasure_eq hL u v]
  have h := (hasSum_inner_torusCoeff (periodicL2ToVolCLE d hL u)
    (periodicL2ToVolCLE d hL v)).mul_left (L ^ d)
  simpa only [torusCosCoeff_periodicL2ToVolCLE, torusSinCoeff_periodicL2ToVolCLE,
    RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- Real Plancherel identity on `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem hasSum_norm_sq_periodicBoxMeasure {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2))
      (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, sq] using hasSum_inner_periodicBoxMeasure hL u u

/-- Two elements of `Lp ℝ 2 (periodicBoxMeasure d L)` (`0 < L`) with identical real Fourier
coefficients are equal. -/
theorem eq_of_torusCoeff_eq_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    {u v : Lp ℝ 2 (periodicBoxMeasure d L)}
    (hcos : ∀ k : Fin d → ℤ, torusCosCoeff u k = torusCosCoeff v k)
    (hsin : ∀ k : Fin d → ℤ, torusSinCoeff u k = torusSinCoeff v k) : u = v := by
  apply (periodicL2ToVolCLE d hL).injective
  refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
  · simpa only [torusCosCoeff_periodicL2ToVolCLE] using hcos k
  · simpa only [torusSinCoeff_periodicL2ToVolCLE] using hsin k

/-- Cosine Fourier coefficients of `u + v` in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem torusCosCoeff_add_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusCosCoeff (u + v) k = torusCosCoeff u k + torusCosCoeff v k := by
  have hu : Integrable (u : UnitAddTorus (Fin d) → ℝ) volume :=
    ((Lp.memLp (periodicL2ToVolCLE d hL u)).integrable one_le_two).congr
      (coeFn_periodicL2ToVolCLE hL u)
  have hv : Integrable (v : UnitAddTorus (Fin d) → ℝ) volume :=
    ((Lp.memLp (periodicL2ToVolCLE d hL v)).integrable one_le_two).congr
      (coeFn_periodicL2ToVolCLE hL v)
  rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (Lp.coeFn_add u v)),
    torusCosCoeff_add hu hv]

/-- Sine Fourier coefficients of `u + v` in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem torusSinCoeff_add_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusSinCoeff (u + v) k = torusSinCoeff u k + torusSinCoeff v k := by
  have hu : Integrable (u : UnitAddTorus (Fin d) → ℝ) volume :=
    ((Lp.memLp (periodicL2ToVolCLE d hL u)).integrable one_le_two).congr
      (coeFn_periodicL2ToVolCLE hL u)
  have hv : Integrable (v : UnitAddTorus (Fin d) → ℝ) volume :=
    ((Lp.memLp (periodicL2ToVolCLE d hL v)).integrable one_le_two).congr
      (coeFn_periodicL2ToVolCLE hL v)
  rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (Lp.coeFn_add u v)),
    torusSinCoeff_add hu hv]

/-- Cosine Fourier coefficients of `c • u` in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem torusCosCoeff_smul_periodic {d : ℕ} {L : ℝ} (hL : 0 < L) (c : ℝ)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusCosCoeff (c • u) k = c * torusCosCoeff u k := by
  rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (Lp.coeFn_smul c u)),
    torusCosCoeff_smul, smul_eq_mul]

/-- Sine Fourier coefficients of `c • u` in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem torusSinCoeff_smul_periodic {d : ℕ} {L : ℝ} (hL : 0 < L) (c : ℝ)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusSinCoeff (c • u) k = c * torusSinCoeff u k := by
  rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (Lp.coeFn_smul c u)),
    torusSinCoeff_smul, smul_eq_mul]

/-- Cosine Fourier coefficients of `0` in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem torusCosCoeff_zero_periodic {d : ℕ} {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    torusCosCoeff (0 : Lp ℝ 2 (periodicBoxMeasure d L)) k = 0 := by
  rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (Lp.coeFn_zero ℝ 2 _))]
  simp [torusCosCoeff_def]

/-- Sine Fourier coefficients of `0` in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem torusSinCoeff_zero_periodic {d : ℕ} {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    torusSinCoeff (0 : Lp ℝ 2 (periodicBoxMeasure d L)) k = 0 := by
  rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (Lp.coeFn_zero ℝ 2 _))]
  simp [torusSinCoeff_def]

/-- Cosine Fourier coefficients of `-u` in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem torusCosCoeff_neg_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusCosCoeff (-u) k = -torusCosCoeff u k := by
  simpa only [neg_one_smul, neg_one_mul] using torusCosCoeff_smul_periodic hL (-1) u k

/-- Sine Fourier coefficients of `-u` in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem torusSinCoeff_neg_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusSinCoeff (-u) k = -torusSinCoeff u k := by
  simpa only [neg_one_smul, neg_one_mul] using torusSinCoeff_smul_periodic hL (-1) u k

/-- Cosine Fourier coefficients of `u - v` in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem torusCosCoeff_sub_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusCosCoeff (u - v) k = torusCosCoeff u k - torusCosCoeff v k := by
  rw [sub_eq_add_neg, torusCosCoeff_add_periodic hL, torusCosCoeff_neg_periodic hL, sub_eq_add_neg]

/-- Sine Fourier coefficients of `u - v` in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem torusSinCoeff_sub_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusSinCoeff (u - v) k = torusSinCoeff u k - torusSinCoeff v k := by
  rw [sub_eq_add_neg, torusSinCoeff_add_periodic hL, torusSinCoeff_neg_periodic hL, sub_eq_add_neg]

end BoxMeasure

/-! ### 2. Real Fourier Synthesis on `Lp ℝ 2 (periodicBoxMeasure d L)` -/

section FourierSynthesis

private def lpCastMeasure {d : ℕ} {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {d : ℕ}
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂)
    (f : Lp ℂ 2 μ₁) (k : Fin d → ℤ) :
    mFourierCoeff (lpCastMeasure h f) k = mFourierCoeff f k := by
  subst h
  rfl

private def mFourierReprVol (d : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))).trans
    mFourierBasis.repr

private theorem mFourierReprVol_apply {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    mFourierReprVol d f k = mFourierCoeff f k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastMeasure _ f k)

private def complexOfCoeffs {d : ℕ} (c s : (Fin d → ℤ) → ℝ)
    (hsum : Summable fun k : Fin d → ℤ ↦ c k ^ 2 + s k ^ 2) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  have hmem : Memℓp (fun k : Fin d → ℤ ↦ ((c k : ℂ) + (s k : ℂ) * I)) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine hsum.congr fun k ↦ ?_
    have hnorm : ‖(c k : ℂ) + (s k : ℂ) * I‖ ^ 2 = c k ^ 2 + s k ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hnorm.symm
  (mFourierReprVol d).symm ⟨fun k ↦ (c k : ℂ) + (s k : ℂ) * I, hmem⟩

private theorem mFourierCoeff_complexOfCoeffs {d : ℕ} (c s : (Fin d → ℤ) → ℝ)
    (hsum : Summable fun k : Fin d → ℤ ↦ c k ^ 2 + s k ^ 2) (k : Fin d → ℤ) :
    mFourierCoeff (complexOfCoeffs c s hsum) k = (c k : ℂ) + (s k : ℂ) * I := by
  rw [← mFourierReprVol_apply, complexOfCoeffs, LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]

private theorem complexOfCoeffs_im_eq_zero_ae {d : ℕ} (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ c k ^ 2 + s k ^ 2) :
    ∀ᵐ x : UnitAddTorus (Fin d), (complexOfCoeffs c s hsum x).im = 0 := by
  let g := complexOfCoeffs c s hsum
  let gConj := (Complex.conjCLE.toContinuousLinearMap).compLpL 2 volume g
  have hEq : gConj = g := eq_of_mFourierCoeff_eq fun k ↦ by
    have hconj : mFourierCoeff gConj k = conj (mFourierCoeff g (-k)) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have h1 : ∫ x, mFourier (-k) x • gConj x = ∫ x, conj (mFourier (- -k) x • g x) :=
        integral_congr_ae (((Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL g).mono
          fun x hx ↦ by
            dsimp only at hx ⊢
            rw [show gConj x = conj (g x) from hx, neg_neg, smul_eq_mul, smul_eq_mul, map_mul,
              ← mFourier_neg])
      rw [h1]
      exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (((Lp.memLp g).integrable one_le_two).bdd_smul 1
          (mFourier (- -k)).continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ (norm_mFourier_apply _ x).le))
    rw [hconj, mFourierCoeff_complexOfCoeffs, mFourierCoeff_complexOfCoeffs, hc k, hs k]
    simp only [ofReal_neg, map_add, map_neg, map_mul, conj_ofReal, conj_I, neg_mul, mul_neg,
      neg_neg]
  have hae : (gConj : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] g := by rw [hEq]
  filter_upwards [hae, (Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL g] with x h1 h2
  have him : -(g x).im = (g x).im := by simpa using congrArg Complex.im (h2.symm.trans h1)
  linarith

/-- Synthesize a real-valued `Lp ℝ 2 (periodicBoxMeasure d L)` function from square-summable even
cosine coefficients `c` and odd sine coefficients `s`. -/
def ofRealFourierCoeffs {d : ℕ} {L : ℝ} (hL : 0 < L) (c s : (Fin d → ℤ) → ℝ)
    (hsum : Summable fun k : Fin d → ℤ ↦ c k ^ 2 + s k ^ 2) :
    Lp ℝ 2 (periodicBoxMeasure d L) :=
  (periodicL2ToVolCLE d hL).symm
    (Complex.reCLM.compLpL 2 volume (complexOfCoeffs c s hsum))

private theorem complex_torusCoeff_ofRealFourierCoeffs {d : ℕ} {L : ℝ} (hL : 0 < L)
    (c s : (Fin d → ℤ) → ℝ) (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ c k ^ 2 + s k ^ 2) (k : Fin d → ℤ) :
    ((torusCosCoeff (ofRealFourierCoeffs hL c s hsum) k : ℝ) : ℂ) +
        ((torusSinCoeff (ofRealFourierCoeffs hL c s hsum) k : ℝ) : ℂ) * I =
      (c k : ℂ) + (s k : ℂ) * I := by
  let g := complexOfCoeffs c s hsum
  let h : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) := Complex.reCLM.compLpL 2 volume g
  have hcos_eq : torusCosCoeff (ofRealFourierCoeffs hL c s hsum) k = torusCosCoeff h k := by
    rw [ofRealFourierCoeffs, torusCosCoeff_periodicL2ToVolCLE_symm]
  have hsin_eq : torusSinCoeff (ofRealFourierCoeffs hL c s hsum) k = torusSinCoeff h k := by
    rw [ofRealFourierCoeffs, torusSinCoeff_periodicL2ToVolCLE_symm]
  rw [hcos_eq, hsin_eq]
  have hg_real : ∀ᵐ x : UnitAddTorus (Fin d), ((h x : ℝ) : ℂ) = g x := by
    filter_upwards [Complex.reCLM.coeFn_compLpL g, complexOfCoeffs_im_eq_zero_ae c s hc hs hsum]
      with x hre him
    apply Complex.ext
    · simpa [h, Complex.reCLM_apply] using hre
    · simpa using him.symm
  have hm : mFourierCoeff (fun x ↦ ((h x : ℝ) : ℂ)) k = mFourierCoeff g k := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    filter_upwards [hg_real] with x hx
    rw [hx]
  rw [← mFourierCoeff_complexOfCoeffs c s hsum k, ← hm]
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusCosCoeff_def, torusSinCoeff_def]
  have hfun : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x • ((h x : ℝ) : ℂ)) =
      fun x ↦ (((mFourier (-k) x).re * h x : ℝ) : ℂ) +
        (((mFourier (-k) x).im * h x : ℝ) : ℂ) * I := by
    funext x
    apply Complex.ext <;> simp [smul_eq_mul]
  rw [hfun]
  have hint : Integrable (h : UnitAddTorus (Fin d) → ℝ) volume := (Lp.memLp h).integrable one_le_two
  have h1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (mFourier (-k) x).re * h x) volume :=
    hint.bdd_mul (Complex.continuous_re.comp (mFourier (-k)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        calc
          ‖(mFourier (-k) x).re‖ ≤ ‖mFourier (-k) x‖ := Complex.abs_re_le_norm _
          _ = 1 := norm_mFourier_apply _ x)
  have h2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (mFourier (-k) x).im * h x) volume :=
    hint.bdd_mul (Complex.continuous_im.comp (mFourier (-k)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        calc
          ‖(mFourier (-k) x).im‖ ≤ ‖mFourier (-k) x‖ := Complex.abs_im_le_norm _
          _ = 1 := norm_mFourier_apply _ x)
  have h1c : Integrable (fun x : UnitAddTorus (Fin d) ↦ (((mFourier (-k) x).re * h x : ℝ) : ℂ))
      volume := Complex.ofRealCLM.integrable_comp h1
  have h2c : Integrable (fun x : UnitAddTorus (Fin d) ↦ (((mFourier (-k) x).im * h x : ℝ) : ℂ))
      volume := Complex.ofRealCLM.integrable_comp h2
  rw [integral_add h1c (h2c.mul_const I), integral_mul_const]
  have hi1 : ∫ x, (((mFourier (-k) x).re * h x : ℝ) : ℂ) =
      ((∫ x, (mFourier (-k) x).re * h x : ℝ) : ℂ) := Complex.ofRealCLM.integral_comp_comm h1
  have hi2 : ∫ x, (((mFourier (-k) x).im * h x : ℝ) : ℂ) =
      ((∫ x, (mFourier (-k) x).im * h x : ℝ) : ℂ) := Complex.ofRealCLM.integral_comp_comm h2
  rw [hi1, hi2]
  simp only [smul_eq_mul]

/-- Cosine Fourier coefficients of `ofRealFourierCoeffs` when `c` is even and `s` is odd. -/
theorem torusCosCoeff_ofRealFourierCoeffs {d : ℕ} {L : ℝ} (hL : 0 < L) (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ c k ^ 2 + s k ^ 2) (k : Fin d → ℤ) :
    torusCosCoeff (ofRealFourierCoeffs hL c s hsum) k = c k := by
  simpa using congrArg Complex.re (complex_torusCoeff_ofRealFourierCoeffs hL c s hc hs hsum k)

/-- Sine Fourier coefficients of `ofRealFourierCoeffs` when `c` is even and `s` is odd. -/
theorem torusSinCoeff_ofRealFourierCoeffs {d : ℕ} {L : ℝ} (hL : 0 < L) (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ c k ^ 2 + s k ^ 2) (k : Fin d → ℤ) :
    torusSinCoeff (ofRealFourierCoeffs hL c s hsum) k = s k := by
  simpa using congrArg Complex.im (complex_torusCoeff_ofRealFourierCoeffs hL c s hc hs hsum k)

end FourierSynthesis

/-! ### 3. Periodic Sobolev Predicate and Hilbert Space `PeriodicSobolev d L m` -/

section PeriodicSobolevSpace

/-- Membership predicate for the $m$-th order periodic Sobolev space $H^m_{\mathrm{per}}([0, L]^d)$:
an element `u ∈ L²(periodicBoxMeasure d L)` belongs to $H^m_{\mathrm{per}}([0, L]^d)$ iff
`(1 + periodicFreqSq L k) ^ m * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)` is summable
over `k : Fin d → ℤ`. -/
def MemPeriodicSobolev {d : ℕ} (L : ℝ) (m : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) : Prop :=
  Summable fun k : Fin d → ℤ ↦
    (1 + periodicFreqSq L k) ^ m * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)

/-- Definitional unfolding of `MemPeriodicSobolev`. -/
theorem memPeriodicSobolev_def {d : ℕ} (L : ℝ) (m : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    MemPeriodicSobolev L m u ↔
      Summable fun k : Fin d → ℤ ↦
        (1 + periodicFreqSq L k) ^ m * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) := by
  rfl

/-- Characterization of `MemPeriodicSobolev`. -/
@[simp]
theorem memPeriodicSobolev_iff {d : ℕ} (L : ℝ) (m : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    MemPeriodicSobolev L m u ↔
      Summable fun k : Fin d → ℤ ↦
        (1 + periodicFreqSq L k) ^ m * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) := by
  rfl

/-- Every `L²` function belongs to `H^0_per([0, L]^d)` for `0 < L`. -/
theorem memPeriodicSobolev_zero_order {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) : MemPeriodicSobolev L 0 u := by
  rw [memPeriodicSobolev_iff]
  have h := (hasSum_norm_sq_periodicBoxMeasure hL u).summable.mul_left (L ^ d)⁻¹
  have hpos : L ^ d ≠ 0 := (pow_pos hL d).ne'
  refine h.congr fun k ↦ ?_
  simp only [pow_zero, one_mul]
  field_simp [hpos]

/-- `0` belongs to `H^m_per([0, L]^d)` for `0 < L`. -/
theorem memPeriodicSobolev_zero {d : ℕ} {L : ℝ} (hL : 0 < L) (m : ℕ) :
    MemPeriodicSobolev L m (0 : Lp ℝ 2 (periodicBoxMeasure d L)) := by
  rw [memPeriodicSobolev_iff]
  have hfun : (fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ m *
      (torusCosCoeff (0 : Lp ℝ 2 (periodicBoxMeasure d L)) k ^ 2 +
        torusSinCoeff (0 : Lp ℝ 2 (periodicBoxMeasure d L)) k ^ 2)) = fun _ ↦ 0 := by
    funext k
    rw [torusCosCoeff_zero_periodic hL, torusSinCoeff_zero_periodic hL]
    ring
  rw [hfun]
  exact summable_zero

/-- `MemPeriodicSobolev` is closed under addition for `0 < L`. -/
theorem MemPeriodicSobolev.add {d : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ}
    {u v : Lp ℝ 2 (periodicBoxMeasure d L)}
    (hu : MemPeriodicSobolev L m u) (hv : MemPeriodicSobolev L m v) :
    MemPeriodicSobolev L m (u + v) := by
  rw [memPeriodicSobolev_iff] at hu hv ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity [one_add_periodicFreqSq_pow_pos L m k])
    (fun k ↦ ?_) ((hu.add hv).mul_left 2)
  rw [torusCosCoeff_add_periodic hL, torusSinCoeff_add_periodic hL]
  have hw : 0 ≤ (1 + periodicFreqSq L k) ^ m := (one_add_periodicFreqSq_pow_pos L m k).le
  have h1 : (torusCosCoeff u k + torusCosCoeff v k) ^ 2 ≤
      2 * (torusCosCoeff u k ^ 2 + torusCosCoeff v k ^ 2) := by
    nlinarith [sq_nonneg (torusCosCoeff u k - torusCosCoeff v k)]
  have h2 : (torusSinCoeff u k + torusSinCoeff v k) ^ 2 ≤
      2 * (torusSinCoeff u k ^ 2 + torusSinCoeff v k ^ 2) := by
    nlinarith [sq_nonneg (torusSinCoeff u k - torusSinCoeff v k)]
  nlinarith

/-- `MemPeriodicSobolev` is closed under scalar multiplication for `0 < L`. -/
theorem MemPeriodicSobolev.smul {d : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (c : ℝ)
    {u : Lp ℝ 2 (periodicBoxMeasure d L)} (hu : MemPeriodicSobolev L m u) :
    MemPeriodicSobolev L m (c • u) := by
  rw [memPeriodicSobolev_iff] at hu ⊢
  refine (hu.mul_left (c ^ 2)).congr fun k ↦ ?_
  rw [torusCosCoeff_smul_periodic hL, torusSinCoeff_smul_periodic hL]
  ring

/-- `MemPeriodicSobolev` is closed under negation for `0 < L`. -/
theorem MemPeriodicSobolev.neg {d : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ}
    {u : Lp ℝ 2 (periodicBoxMeasure d L)} (hu : MemPeriodicSobolev L m u) :
    MemPeriodicSobolev L m (-u) := by
  simpa only [neg_one_smul] using hu.smul hL (-1)

/-- `MemPeriodicSobolev` is closed under subtraction for `0 < L`. -/
theorem MemPeriodicSobolev.sub {d : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ}
    {u v : Lp ℝ 2 (periodicBoxMeasure d L)}
    (hu : MemPeriodicSobolev L m u) (hv : MemPeriodicSobolev L m v) :
    MemPeriodicSobolev L m (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hL (hv.neg hL)

/-- Regularity monotonicity: `m₁ ≤ m₂` implies
`MemPeriodicSobolev L m₂ u → MemPeriodicSobolev L m₁ u`. -/
theorem MemPeriodicSobolev.of_le {d : ℕ} {L : ℝ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    {u : Lp ℝ 2 (periodicBoxMeasure d L)} (hu : MemPeriodicSobolev L m₂ u) :
    MemPeriodicSobolev L m₁ u := by
  rw [memPeriodicSobolev_iff] at hu ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity [one_add_periodicFreqSq_pow_pos L m₁ k])
    (fun k ↦ ?_) hu
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_one_add_periodicFreqSq L k) h) (by positivity)

/-- **Periodic Sobolev Hilbert space** $H^m_{\mathrm{per}}([0, L]^d)$ of real-valued periodic
functions of regularity order `m : ℕ` on the $d$-dimensional torus of period `L : ℝ`, represented as
`Lp ℝ 2 (periodicBoxMeasure d L)` elements with finite weighted Fourier energy. -/
@[ext]
structure PeriodicSobolev (d : ℕ) (L : ℝ) (m : ℕ) where
  /-- The underlying `L²([0, L]^d)` function. -/
  val : Lp ℝ 2 (periodicBoxMeasure d L)
  /-- Weighted Fourier summability of order `m`. -/
  mem : MemPeriodicSobolev L m val

namespace PeriodicSobolev

/-- Injectivity of the forgetful map `PeriodicSobolev.val`. -/
theorem val_injective {d : ℕ} {L : ℝ} {m : ℕ} :
    Function.Injective
      (PeriodicSobolev.val : PeriodicSobolev d L m → Lp ℝ 2 (periodicBoxMeasure d L)) :=
  fun _ _ h ↦ PeriodicSobolev.ext h

/-- Fourier weight scalar `(L ^ d * (1 + periodicFreqSq L k) ^ m) ^ (1/2)` encoding the
$H^m_{\mathrm{per}}([0, L]^d)$ Hilbert norm on real Fourier coefficient pairs. -/
def modeScale (d : ℕ) (L : ℝ) (m : ℕ) (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ m)

/-- Definitional unfolding of `modeScale`. -/
theorem modeScale_def (d : ℕ) (L : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    modeScale d L m k = Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ m) := by rfl

/-- `modeScale` is nonnegative. -/
theorem modeScale_nonneg (d : ℕ) (L : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    0 ≤ modeScale d L m k :=
  Real.sqrt_nonneg _

/-- `modeScale` is strictly positive when `0 < L`. -/
theorem modeScale_pos {d : ℕ} {L : ℝ} (hL : 0 < L) (m : ℕ) (k : Fin d → ℤ) :
    0 < modeScale d L m k :=
  Real.sqrt_pos.2 (mul_pos (pow_pos hL d) (one_add_periodicFreqSq_pow_pos L m k))

/-- Squared `modeScale` equals `L ^ d * (1 + periodicFreqSq L k) ^ m` when `0 ≤ L`. -/
theorem modeScale_sq {d : ℕ} {L : ℝ} (hL : 0 ≤ L) (m : ℕ) (k : Fin d → ℤ) :
    modeScale d L m k ^ 2 = L ^ d * (1 + periodicFreqSq L k) ^ m :=
  Real.sq_sqrt (mul_nonneg (pow_nonneg hL d) (one_add_periodicFreqSq_pow_pos L m k).le)

section Instances

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}

instance instZero : Zero (PeriodicSobolev d L m) :=
  ⟨⟨0, memPeriodicSobolev_zero hL.out m⟩⟩

instance instAdd : Add (PeriodicSobolev d L m) :=
  ⟨fun u v ↦ ⟨u.val + v.val, u.mem.add hL.out v.mem⟩⟩

instance instNeg : Neg (PeriodicSobolev d L m) :=
  ⟨fun u ↦ ⟨-u.val, u.mem.neg hL.out⟩⟩

instance instSub : Sub (PeriodicSobolev d L m) :=
  ⟨fun u v ↦ ⟨u.val - v.val, u.mem.sub hL.out v.mem⟩⟩

instance instSMulReal : SMul ℝ (PeriodicSobolev d L m) :=
  ⟨fun c u ↦ ⟨c • u.val, u.mem.smul hL.out c⟩⟩

instance instSMulNat : SMul ℕ (PeriodicSobolev d L m) :=
  ⟨fun n u ↦ (n : ℝ) • u⟩

instance instSMulInt : SMul ℤ (PeriodicSobolev d L m) :=
  ⟨fun n u ↦ (n : ℝ) • u⟩

/-- Underlying `L²` value of `0` in `PeriodicSobolev`. -/
@[simp] theorem val_zero : (0 : PeriodicSobolev d L m).val = 0 := by rfl

/-- Underlying `L²` value of `u + v` in `PeriodicSobolev`. -/
@[simp] theorem val_add (u v : PeriodicSobolev d L m) : (u + v).val = u.val + v.val := by rfl

/-- Underlying `L²` value of `-u` in `PeriodicSobolev`. -/
@[simp] theorem val_neg (u : PeriodicSobolev d L m) : (-u).val = -u.val := by rfl

/-- Underlying `L²` value of `u - v` in `PeriodicSobolev`. -/
@[simp] theorem val_sub (u v : PeriodicSobolev d L m) : (u - v).val = u.val - v.val := by rfl

/-- Underlying `L²` value of `c • u` in `PeriodicSobolev`. -/
@[simp] theorem val_smul (c : ℝ) (u : PeriodicSobolev d L m) : (c • u).val = c • u.val := by rfl

instance instAddCommGroup : AddCommGroup (PeriodicSobolev d L m) :=
  val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by change (n : ℝ) • u.val = n • u.val; exact Nat.cast_smul_eq_nsmul ℝ n u.val)
    (fun u n ↦ by change (n : ℝ) • u.val = n • u.val; exact Int.cast_smul_eq_zsmul ℝ n u.val)

instance instModuleReal : Module ℝ (PeriodicSobolev d L m) :=
  val_injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

private theorem memℓp_weightedCoeffs (u : PeriodicSobolev d L m) :
    Memℓp (fun k : Fin d → ℤ ↦
      (WithLp.toLp 2 (modeScale d L m k * torusCosCoeff u.val k,
        modeScale d L m k * torusSinCoeff u.val k) : WithLp 2 (ℝ × ℝ))) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hsum : Summable fun k : Fin d → ℤ ↦
      L ^ d * ((1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) :=
    u.mem.mul_left (L ^ d)
  refine hsum.congr fun k ↦ ?_
  have hsq : ‖(WithLp.toLp 2 (modeScale d L m k * torusCosCoeff u.val k,
      modeScale d L m k * torusSinCoeff u.val k) : WithLp 2 (ℝ × ℝ))‖ ^ 2 =
      L ^ d * ((1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
      modeScale_sq hL.out.le]
    ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear isometric embedding of `PeriodicSobolev d L m` into the real `ℓ²` sequence space of
weighted cosine/sine Fourier coefficient pairs. -/
def toSeq : PeriodicSobolev d L m →ₗ[ℝ] lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 where
  toFun u := ⟨fun k ↦ WithLp.toLp 2
      (modeScale d L m k * torusCosCoeff u.val k, modeScale d L m k * torusSinCoeff u.val k),
    memℓp_weightedCoeffs u⟩
  map_add' u v := by
    ext k
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScale d L m k * torusCosCoeff (u + v).val k =
        modeScale d L m k * torusCosCoeff u.val k + modeScale d L m k * torusCosCoeff v.val k
      rw [val_add, torusCosCoeff_add_periodic hL.out, mul_add]
    · change modeScale d L m k * torusSinCoeff (u + v).val k =
        modeScale d L m k * torusSinCoeff u.val k + modeScale d L m k * torusSinCoeff v.val k
      rw [val_add, torusSinCoeff_add_periodic hL.out, mul_add]
  map_smul' c u := by
    ext k
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScale d L m k * torusCosCoeff (c • u).val k =
        c * (modeScale d L m k * torusCosCoeff u.val k)
      rw [val_smul, torusCosCoeff_smul_periodic hL.out]
      ring
    · change modeScale d L m k * torusSinCoeff (c • u).val k =
        c * (modeScale d L m k * torusSinCoeff u.val k)
      rw [val_smul, torusSinCoeff_smul_periodic hL.out]
      ring

/-- Injectivity of `toSeq`. -/
theorem toSeq_injective : Function.Injective (toSeq (d := d) (L := L) (m := m)) := by
  intro u v huv
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk := congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦
      (WithLp.ofLp (x k)).1) huv
    exact mul_left_cancel₀ (modeScale_pos hL.out m k).ne' hk
  · have hk := congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦
      (WithLp.ofLp (x k)).2) huv
    exact mul_left_cancel₀ (modeScale_pos hL.out m k).ne' hk

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicSobolev d L m) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

instance instNormedSpace : NormedSpace ℝ (PeriodicSobolev d L m) :=
  fast_instance% NormedSpace.induced ℝ _ _ toSeq

instance instInnerProductSpace : InnerProductSpace ℝ (PeriodicSobolev d L m) :=
  fast_instance% InnerProductSpace.induced (toSeq (d := d) (L := L) (m := m))

/-- Real Fourier Parseval formula for the inner product on `PeriodicSobolev d L m`. -/
theorem hasSum_inner (u v : PeriodicSobolev d L m) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff u.val k * torusCosCoeff v.val k +
            torusSinCoeff u.val k * torusSinCoeff v.val k))
      ⟪u, v⟫_ℝ := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (toSeq u) (toSeq v)
  refine h.congr_fun fun k ↦ ?_
  symm
  change ⟪(WithLp.toLp 2 (modeScale d L m k * torusCosCoeff u.val k,
      modeScale d L m k * torusSinCoeff u.val k) : WithLp 2 (ℝ × ℝ)),
    (WithLp.toLp 2 (modeScale d L m k * torusCosCoeff v.val k,
      modeScale d L m k * torusSinCoeff v.val k) : WithLp 2 (ℝ × ℝ))⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsq := modeScale_sq hL.out.le m k
  calc
    modeScale d L m k * torusCosCoeff v.val k * (modeScale d L m k * torusCosCoeff u.val k) +
        modeScale d L m k * torusSinCoeff v.val k * (modeScale d L m k * torusSinCoeff u.val k)
        = modeScale d L m k ^ 2 *
            (torusCosCoeff u.val k * torusCosCoeff v.val k +
              torusSinCoeff u.val k * torusSinCoeff v.val k) := by ring
    _ = L ^ d * (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff u.val k * torusCosCoeff v.val k +
            torusSinCoeff u.val k * torusSinCoeff v.val k) := by rw [hsq]

/-- Inner product on `PeriodicSobolev d L m` as an infinite series over wavevectors. -/
theorem inner_eq_tsum (u v : PeriodicSobolev d L m) :
    ⟪u, v⟫_ℝ = ∑' k : Fin d → ℤ,
      L ^ d * (1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff u.val k * torusCosCoeff v.val k +
          torusSinCoeff u.val k * torusSinCoeff v.val k) :=
  (hasSum_inner u v).tsum_eq.symm

/-- Real Fourier Plancherel formula for `‖u‖²` on `PeriodicSobolev d L m`. -/
theorem hasSum_norm_sq (u : PeriodicSobolev d L m) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
      (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, sq] using hasSum_inner u u

/-- Squared-norm series formula on `PeriodicSobolev d L m`:
`‖u‖² = L^d * ∑' k, (1 + periodicFreqSq L k)^m * (cos_k² + sin_k²)`. -/
theorem norm_sq_eq_tsum (u : PeriodicSobolev d L m) :
    ‖u‖ ^ 2 = L ^ d * ∑' k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
  rw [← tsum_mul_left, ← (hasSum_norm_sq u).tsum_eq]
  exact tsum_congr fun k ↦ by ring

/-- The `L²` norm is bounded by the `H^m` norm: `‖u.val‖ ≤ ‖u‖`. -/
theorem norm_val_le (u : PeriodicSobolev d L m) : ‖u.val‖ ≤ ‖u‖ := by
  have hsq : ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq_periodicBoxMeasure hL.out u.val)
      (hasSum_norm_sq u)
    have h1 : 1 ≤ (1 + periodicFreqSq L k) ^ m := one_le_one_add_periodicFreqSq_pow L m k
    have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    calc
      L ^ d * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
          = L ^ d * 1 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
      _ ≤ L ^ d * (1 + periodicFreqSq L k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hLd) hcs
  nlinarith [norm_nonneg u.val, norm_nonneg u]

/-- Continuous linear inclusion `H^m_per([0, L]^d) →L[ℝ] L²([0, L]^d)`. -/
def toL2 : PeriodicSobolev d L m →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  LinearMap.mkContinuous
    { toFun := PeriodicSobolev.val
      map_add' := fun _ _ ↦ val_add _ _
      map_smul' := fun _ _ ↦ val_smul _ _ }
    1 (fun u ↦ by rw [one_mul]; exact norm_val_le u)

/-- Evaluation of `toL2` returns the underlying `L²` element `u.val`. -/
@[simp]
theorem toL2_apply (u : PeriodicSobolev d L m) : toL2 u = u.val := by rfl

/-- `toL2` is injective. -/
theorem toL2_injective : Function.Injective (toL2 (d := d) (L := L) (m := m)) :=
  val_injective

/-- Norm bound `‖toL2 u‖ ≤ ‖u‖`. -/
theorem norm_toL2_le (u : PeriodicSobolev d L m) : ‖toL2 u‖ ≤ ‖u‖ :=
  norm_val_le u

/-- At order `0`, `‖u‖ = ‖toL2 u‖`. -/
@[simp]
theorem norm_zero_order (u : PeriodicSobolev d L 0) : ‖u‖ = ‖toL2 u‖ := by
  have h1 := hasSum_norm_sq u
  have h2 := hasSum_norm_sq_periodicBoxMeasure hL.out u.val
  have heq : ‖u‖ ^ 2 = ‖u.val‖ ^ 2 := by
    refine h1.unique ?_
    simpa only [pow_zero, mul_one] using h2
  rw [toL2_apply]
  nlinarith [norm_nonneg u, norm_nonneg u.val]

private theorem tendsto_torusCoeff_of_tendsto_L2 {u : ℕ → Lp ℝ 2 (periodicBoxMeasure d L)}
    {v : Lp ℝ 2 (periodicBoxMeasure d L)} (hv : Tendsto u atTop (𝓝 v)) (k : Fin d → ℤ) :
    Tendsto (fun n ↦ torusCosCoeff (u n) k) atTop (𝓝 (torusCosCoeff v k)) ∧
      Tendsto (fun n ↦ torusSinCoeff (u n) k) atTop (𝓝 (torusSinCoeff v k)) := by
  have hbound (w : Lp ℝ 2 (periodicBoxMeasure d L)) :
      L ^ d * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2) ≤ ‖w‖ ^ 2 := by
    have hts := hasSum_norm_sq_periodicBoxMeasure hL.out w
    rw [← hts.tsum_eq]
    exact hts.summable.le_tsum k fun _ _ ↦ mul_nonneg (pow_nonneg hL.out.le d) (by positivity)
  have hstep : ∀ {c : Lp ℝ 2 (periodicBoxMeasure d L) → ℝ},
      (∀ w, L ^ d * c w ^ 2 ≤ ‖w‖ ^ 2) → (∀ w₁ w₂, c (w₁ - w₂) = c w₁ - c w₂) →
      Tendsto (fun n ↦ c (u n)) atTop (𝓝 (c v)) := by
    intro c hc hsub
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hLd : 0 < Real.sqrt (L ^ d) := Real.sqrt_pos.2 (pow_pos hL.out d)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv (ε * Real.sqrt (L ^ d)) (mul_pos hε hLd)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, ← hsub]
    have hdist : ‖u n - v‖ < ε * Real.sqrt (L ^ d) := by simpa [dist_eq_norm] using hN n hn
    have hsq : L ^ d * |c (u n - v)| ^ 2 < L ^ d * ε ^ 2 := by
      rw [sq_abs]
      have h1 := hc (u n - v)
      have h2 : ‖u n - v‖ ^ 2 < (ε * Real.sqrt (L ^ d)) ^ 2 := by
        nlinarith [norm_nonneg (u n - v), mul_pos hε hLd]
      have h3 : (ε * Real.sqrt (L ^ d)) ^ 2 = L ^ d * ε ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hL.out.le d), mul_comm]
      linarith
    have hsq' : |c (u n - v)| ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hsq (pow_nonneg hL.out.le d)
    nlinarith [abs_nonneg (c (u n - v))]
  refine ⟨hstep (c := fun w ↦ torusCosCoeff w k) (fun w ↦ ?_)
      (fun w₁ w₂ ↦ torusCosCoeff_sub_periodic hL.out w₁ w₂ k),
    hstep (c := fun w ↦ torusSinCoeff w k) (fun w ↦ ?_)
      (fun w₁ w₂ ↦ torusSinCoeff_sub_periodic hL.out w₁ w₂ k)⟩
  · nlinarith [hbound w, pow_pos hL.out d, sq_nonneg (torusSinCoeff w k)]
  · nlinarith [hbound w, pow_pos hL.out d, sq_nonneg (torusCosCoeff w k)]

private theorem isClosed_range_toSeq :
    IsClosed (Set.range (toSeq (d := d) (L := L) (m := m))) := by
  refine IsSeqClosed.isClosed fun f y hf hfy ↦ ?_
  choose u hu using hf
  have hucauchy : CauchySeq u := by
    have hiso : Isometry (toSeq (d := d) (L := L) (m := m)) :=
      AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
    have hf_cauchy : CauchySeq f := hfy.cauchySeq
    rw [Metric.cauchySeq_iff] at hf_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf_cauchy ε hε
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    rw [← hiso.dist_eq, hu a, hu b]
    exact hN a ha b hb
  have hL2cauchy : CauchySeq (fun n ↦ (u n).val) :=
    (toL2 (d := d) (L := L) (m := m)).uniformContinuous.comp_cauchySeq hucauchy
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hL2cauchy
  have hcoeff (k : Fin d → ℤ) :
      Tendsto (fun n ↦ toSeq (u n) k) atTop
        (𝓝 (WithLp.toLp 2 (modeScale d L m k * torusCosCoeff v k,
          modeScale d L m k * torusSinCoeff v k) : WithLp 2 (ℝ × ℝ))) := by
    obtain ⟨hcos, hsin⟩ := tendsto_torusCoeff_of_tendsto_L2 hv k
    have hpair := (hcos.const_mul (modeScale d L m k)).prodMk_nhds
      (hsin.const_mul (modeScale d L m k))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto _).comp hpair
  have hy_eq (k : Fin d → ℤ) : y k =
      WithLp.toLp 2 (modeScale d L m k * torusCosCoeff v k,
        modeScale d L m k * torusSinCoeff v k) := by
    have h1 : Tendsto (fun n ↦ toSeq (u n) k) atTop (𝓝 (y k)) := by
      have heval : Continuous (fun z : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ z k) := by
        rw [Metric.continuous_iff]
        intro z ε hε
        refine ⟨ε, hε, fun w hw ↦ ?_⟩
        rw [dist_eq_norm] at hw ⊢
        calc
          ‖w k - z k‖ = ‖(w - z) k‖ := rfl
          _ ≤ ‖w - z‖ := lp.norm_apply_le_norm (by norm_num) (w - z) k
          _ < ε := hw
      simpa only [Function.comp_def, hu] using (heval.tendsto y).comp hfy
    exact tendsto_nhds_unique h1 (hcoeff k)
  have hv_mem : MemPeriodicSobolev L m v := by
    rw [memPeriodicSobolev_iff]
    have hy_sum := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.memℓp
    have hpos : L ^ d ≠ 0 := (pow_pos hL.out d).ne'
    refine (hy_sum.mul_left (L ^ d)⁻¹).congr fun k ↦ ?_
    rw [hy_eq k, ENNReal.toReal_ofNat, Real.rpow_two, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
      modeScale_sq hL.out.le]
    field_simp [hpos]
  refine ⟨⟨v, hv_mem⟩, ?_⟩
  ext k
  exact (hy_eq k).symm

/-- `PeriodicSobolev d L m` is a complete real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (PeriodicSobolev d L m) := by
  have hiso : Isometry (toSeq (d := d) (L := L) (m := m)) :=
    AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
  exact (completeSpace_iff_isComplete_range hiso.isUniformInducing).2
    isClosed_range_toSeq.isComplete

/-- Continuous linear inclusion `PeriodicSobolev d L m₂ →L[ℝ] PeriodicSobolev d L m₁` for
`m₁ ≤ m₂`, preserving the underlying `L²` function and contracting the norm. -/
def toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    PeriodicSobolev d L m₂ →L[ℝ] PeriodicSobolev d L m₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val, u.mem.of_le h⟩
      map_add' := fun _ _ ↦ PeriodicSobolev.ext (val_add _ _)
      map_smul' := fun _ _ ↦ PeriodicSobolev.ext (val_smul _ _) }
    1 fun u ↦ by
      rw [one_mul]
      let u' : PeriodicSobolev d L m₁ := ⟨u.val, u.mem.of_le h⟩
      have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq u') (hasSum_norm_sq u)
        have hpow : (1 + periodicFreqSq L k) ^ m₁ ≤ (1 + periodicFreqSq L k) ^ m₂ :=
          pow_le_pow_right₀ (one_le_one_add_periodicFreqSq L k) h
        have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
        have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hLd) hcs
      change ‖u'‖ ≤ ‖u‖
      nlinarith [norm_nonneg u', norm_nonneg u]

/-- `toLower` preserves the underlying `L²` function on `.val`. -/
@[simp]
theorem val_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : PeriodicSobolev d L m₂) :
    (toLower h u).val = u.val := by rfl

/-- `toLower` preserves the underlying `L²` function. -/
theorem toL2_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : PeriodicSobolev d L m₂) :
    toL2 (toLower h u) = toL2 u := by rfl

/-- `toLower` is injective. -/
theorem toLower_injective {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Function.Injective (toLower (d := d) (L := L) h) := by
  intro u v huv
  have hL2 : toL2 u = toL2 v := by
    rw [← toL2_toLower h u, ← toL2_toLower h v, huv]
  exact toL2_injective hL2

/-- `toLower` is contractive: `‖toLower h u‖ ≤ ‖u‖`. -/
theorem norm_toLower_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : PeriodicSobolev d L m₂) :
    ‖toLower h u‖ ≤ ‖u‖ := by
  have hsq : ‖toLower h u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (toLower h u)) (hasSum_norm_sq u)
    have hpow : (1 + periodicFreqSq L k) ^ m₁ ≤ (1 + periodicFreqSq L k) ^ m₂ :=
      pow_le_pow_right₀ (one_le_one_add_periodicFreqSq L k) h
    have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hLd) hcs
  nlinarith [norm_nonneg (toLower h u), norm_nonneg u]

/-- `toLower` at `le_rfl` is the identity. -/
@[simp]
theorem toLower_refl (u : PeriodicSobolev d L m) : toLower le_rfl u = u := by rfl

/-- Composition of `toLower` inclusions is transitive. -/
@[simp]
theorem toLower_toLower {m₁ m₂ m₃ : ℕ} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃)
    (u : PeriodicSobolev d L m₃) :
    toLower h₁ (toLower h₂ u) = toLower (h₁.trans h₂) u := by rfl

/-- The `k`-th cosine Fourier coefficient is a continuous linear functional on
`PeriodicSobolev d L m`. -/
def cosCoeffCLM (k : Fin d → ℤ) : PeriodicSobolev d L m →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ torusCosCoeff u.val k
      map_add' := fun u v ↦ by rw [val_add, torusCosCoeff_add_periodic hL.out]
      map_smul' := fun c u ↦ by
        rw [val_smul, RingHom.id_apply, smul_eq_mul, torusCosCoeff_smul_periodic hL.out] }
    (modeScale d L m k)⁻¹ fun u ↦ by
      have hpos : 0 < modeScale d L m k := modeScale_pos hL.out m k
      have hts := hasSum_norm_sq u
      have hle : modeScale d L m k ^ 2 * torusCosCoeff u.val k ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [modeScale_sq hL.out.le]
        have h1 := hts.summable.le_tsum k fun j _ ↦
          mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d)
            (one_add_periodicFreqSq_pow_pos L m j).le) (by positivity)
        rw [hts.tsum_eq] at h1
        have hw : 0 ≤ L ^ d * (1 + periodicFreqSq L k) ^ m :=
          mul_nonneg (pow_nonneg hL.out.le d) (one_add_periodicFreqSq_pow_pos L m k).le
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hw).trans h1
      have habs : modeScale d L m k * |torusCosCoeff u.val k| ≤ ‖u‖ := by
        have hsq' : (modeScale d L m k * |torusCosCoeff u.val k|) ^ 2 ≤ ‖u‖ ^ 2 := by
          rw [mul_pow, sq_abs]
          exact hle
        nlinarith [norm_nonneg u, mul_nonneg hpos.le (abs_nonneg (torusCosCoeff u.val k))]
      rw [Real.norm_eq_abs]
      exact (le_inv_mul_iff₀ hpos).2 habs

/-- The `k`-th sine Fourier coefficient is a continuous linear functional on
`PeriodicSobolev d L m`. -/
def sinCoeffCLM (k : Fin d → ℤ) : PeriodicSobolev d L m →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ torusSinCoeff u.val k
      map_add' := fun u v ↦ by rw [val_add, torusSinCoeff_add_periodic hL.out]
      map_smul' := fun c u ↦ by
        rw [val_smul, RingHom.id_apply, smul_eq_mul, torusSinCoeff_smul_periodic hL.out] }
    (modeScale d L m k)⁻¹ fun u ↦ by
      have hpos : 0 < modeScale d L m k := modeScale_pos hL.out m k
      have hts := hasSum_norm_sq u
      have hle : modeScale d L m k ^ 2 * torusSinCoeff u.val k ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [modeScale_sq hL.out.le]
        have h1 := hts.summable.le_tsum k fun j _ ↦
          mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d)
            (one_add_periodicFreqSq_pow_pos L m j).le) (by positivity)
        rw [hts.tsum_eq] at h1
        have hw : 0 ≤ L ^ d * (1 + periodicFreqSq L k) ^ m :=
          mul_nonneg (pow_nonneg hL.out.le d) (one_add_periodicFreqSq_pow_pos L m k).le
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hw).trans h1
      have habs : modeScale d L m k * |torusSinCoeff u.val k| ≤ ‖u‖ := by
        have hsq' : (modeScale d L m k * |torusSinCoeff u.val k|) ^ 2 ≤ ‖u‖ ^ 2 := by
          rw [mul_pow, sq_abs]
          exact hle
        nlinarith [norm_nonneg u, mul_nonneg hpos.le (abs_nonneg (torusSinCoeff u.val k))]
      rw [Real.norm_eq_abs]
      exact (le_inv_mul_iff₀ hpos).2 habs

/-- Evaluation of `cosCoeffCLM`. -/
@[simp]
theorem cosCoeffCLM_apply (k : Fin d → ℤ) (u : PeriodicSobolev d L m) :
    cosCoeffCLM k u = torusCosCoeff u.val k := by rfl

/-- Evaluation of `sinCoeffCLM`. -/
@[simp]
theorem sinCoeffCLM_apply (k : Fin d → ℤ) (u : PeriodicSobolev d L m) :
    sinCoeffCLM k u = torusSinCoeff u.val k := by rfl

/-- Synthesize an element of `PeriodicSobolev d L m` from even cosine coefficients `c` and odd sine
coefficients `s` with finite $H^m$ weighted energy. -/
def ofRealFourierCoeffs (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ m * (c k ^ 2 + s k ^ 2)) :
    PeriodicSobolev d L m :=
  have hsum0 : Summable fun k : Fin d → ℤ ↦ c k ^ 2 + s k ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ le_mul_of_one_le_left (by positivity) (one_le_one_add_periodicFreqSq_pow L m k)) hsum
  ⟨UnitAddTorus.ofRealFourierCoeffs hL.out c s hsum0, by
    rw [memPeriodicSobolev_iff]
    refine hsum.congr fun k ↦ ?_
    rw [UnitAddTorus.torusCosCoeff_ofRealFourierCoeffs hL.out c s hc hs hsum0 k,
      UnitAddTorus.torusSinCoeff_ofRealFourierCoeffs hL.out c s hc hs hsum0 k]⟩

/-- Cosine Fourier coefficients of `PeriodicSobolev.ofRealFourierCoeffs`. -/
@[simp]
theorem torusCosCoeff_ofRealFourierCoeffs (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ m * (c k ^ 2 + s k ^ 2))
    (k : Fin d → ℤ) :
    torusCosCoeff (ofRealFourierCoeffs (d := d) (L := L) (m := m) c s hc hs hsum).val k = c k :=
  UnitAddTorus.torusCosCoeff_ofRealFourierCoeffs hL.out c s hc hs _ k

/-- Sine Fourier coefficients of `PeriodicSobolev.ofRealFourierCoeffs`. -/
@[simp]
theorem torusSinCoeff_ofRealFourierCoeffs (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ m * (c k ^ 2 + s k ^ 2))
    (k : Fin d → ℤ) :
    torusSinCoeff (ofRealFourierCoeffs (d := d) (L := L) (m := m) c s hc hs hsum).val k = s k :=
  UnitAddTorus.torusSinCoeff_ofRealFourierCoeffs hL.out c s hc hs _ k

private theorem mem_symmClosure_iff (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hk | ⟨j, hj, hjk⟩)
    · exact Or.inr ⟨-k, hk, neg_neg k⟩
    · have hjeq : j = k := neg_inj.1 hjk
      exact Or.inl (hjeq ▸ hj)
  · rintro (hk | ⟨j, hj, hjk⟩)
    · exact Or.inr ⟨k, hk, rfl⟩
    · rw [← hjk, neg_neg]
      exact Or.inl hj

/-- Finite-frequency symmetric truncation of `u : PeriodicSobolev d L m` to the symmetric closure
`S ∪ (-S)` of a finite set of wavevectors `S : Finset (Fin d → ℤ)`. -/
def freqTrunc (S : Finset (Fin d → ℤ)) (u : PeriodicSobolev d L m) : PeriodicSobolev d L m :=
  ofRealFourierCoeffs
    (fun k ↦ if k ∈ S ∪ S.image Neg.neg then torusCosCoeff u.val k else 0)
    (fun k ↦ if k ∈ S ∪ S.image Neg.neg then torusSinCoeff u.val k else 0)
    (fun k ↦ by
      by_cases hk : k ∈ S ∪ S.image Neg.neg
      · simp [hk, (mem_symmClosure_iff S k).2 hk, torusCosCoeff_neg]
      · have hnk : -k ∉ S ∪ S.image Neg.neg := mt (mem_symmClosure_iff S k).1 hk
        simp [hk, hnk])
    (fun k ↦ by
      by_cases hk : k ∈ S ∪ S.image Neg.neg
      · simp [hk, (mem_symmClosure_iff S k).2 hk, torusSinCoeff_neg]
      · have hnk : -k ∉ S ∪ S.image Neg.neg := mt (mem_symmClosure_iff S k).1 hk
        simp [hk, hnk])
    (summable_of_ne_finset_zero (s := S ∪ S.image Neg.neg) fun k hk ↦ by simp [hk])

/-- Cosine Fourier coefficients of `freqTrunc S u`. -/
theorem torusCosCoeff_freqTrunc (S : Finset (Fin d → ℤ)) (u : PeriodicSobolev d L m)
    (k : Fin d → ℤ) :
    torusCosCoeff (freqTrunc S u).val k =
      if k ∈ S ∪ S.image Neg.neg then torusCosCoeff u.val k else 0 := by
  unfold freqTrunc
  exact torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `freqTrunc S u`. -/
theorem torusSinCoeff_freqTrunc (S : Finset (Fin d → ℤ)) (u : PeriodicSobolev d L m)
    (k : Fin d → ℤ) :
    torusSinCoeff (freqTrunc S u).val k =
      if k ∈ S ∪ S.image Neg.neg then torusSinCoeff u.val k else 0 := by
  unfold freqTrunc
  exact torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Finite-frequency truncations `freqTrunc S u` converge to `u` in `PeriodicSobolev d L m` along
the directed set of finite wavevector subsets `Finset (Fin d → ℤ)`. -/
theorem tendsto_freqTrunc (u : PeriodicSobolev d L m) :
    Tendsto (fun S : Finset (Fin d → ℤ) ↦ freqTrunc S u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hts := hasSum_norm_sq u
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.1 hts (ε ^ 2) hε2
  refine ⟨S₀, fun S hS ↦ ?_⟩
  rw [dist_eq_norm]
  have hdiff_sq : ‖freqTrunc S u - u‖ ^ 2 < ε ^ 2 := by
    let T := S ∪ S.image Neg.neg
    have hST : S₀ ⊆ T := hS.trans Finset.subset_union_left
    let a : (Fin d → ℤ) → ℝ := fun k ↦
      L ^ d * (1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
    have hsum_diff : HasSum (fun k : Fin d → ℤ ↦ if k ∈ T then (0 : ℝ) else a k)
        (‖freqTrunc S u - u‖ ^ 2) := by
      refine (hasSum_norm_sq (freqTrunc S u - u)).congr_fun fun k ↦ ?_
      rw [val_sub, torusCosCoeff_sub_periodic hL.out, torusSinCoeff_sub_periodic hL.out,
        torusCosCoeff_freqTrunc, torusSinCoeff_freqTrunc]
      by_cases hk : k ∈ T <;> simp [T, a, hk]
    have hfin : HasSum (fun k : Fin d → ℤ ↦ if k ∈ T then a k else 0) (∑ k ∈ T, a k) := by
      have h : HasSum (fun k : Fin d → ℤ ↦ if k ∈ T then a k else 0)
          (∑ k ∈ T, if k ∈ T then a k else 0) :=
        hasSum_sum_of_ne_finset_zero (s := T) (fun k hk ↦ by simp [hk])
      simpa only [Finset.sum_ite_mem, Finset.inter_self] using h
    have hsplit : ∑ k ∈ T, a k + ‖freqTrunc S u - u‖ ^ 2 = ‖u‖ ^ 2 := by
      have hadd : HasSum a (∑ k ∈ T, a k + ‖freqTrunc S u - u‖ ^ 2) :=
        (hfin.add hsum_diff).congr_fun fun k ↦ by by_cases hk : k ∈ T <;> simp [hk]
      exact hadd.unique hts
    have hclose := hS₀ T hST
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hnorm_nonneg : 0 ≤ ‖freqTrunc S u - u‖ := norm_nonneg _
  nlinarith

end Instances

end PeriodicSobolev

end PeriodicSobolevSpace

end UnitAddTorus
