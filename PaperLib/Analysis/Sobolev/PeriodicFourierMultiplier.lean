/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Fourier Multipliers, Transference, and Littlewood–Paley Theory

Multidimensional periodic Fourier multipliers on `UnitAddTorus (Fin n) = (ℝ / ℤ)^n` with Haar
probability measure `volume`: frequency embedding `freqVec`, periodic Schwartz multipliers
`schwartzMultiplier` (smoothness, Fourier coefficients, Poisson summation convolution identity,
Young's `L^p` bound), box-windowed de Leeuw transference, periodic Mihlin–Hörmander theorem, and
periodic inhomogeneous Littlewood–Paley theory (`lpBump`, `lpPieceSym`, `lpPartialSym`, `lpBlock`,
`lpPartial`, dyadic maximal bounds, square function, and Bessel-weighted `besselWeightedBlock`).

* References: Grafakos, *Classical Fourier Analysis* (3rd ed., Ch. 3–6); Stein–Weiss, Ch. VII.

## References

* Alexei A. Belyaev, Andrei A. Shkalikov, *Multipliers in the scale of periodic Bessel potential
  spaces with smoothness indices of different signs*, arXiv:2212.05681 (2022) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap

namespace UnitAddTorus

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Tor (n : ℕ) := UnitAddTorus (Fin n)
private abbrev toLpS (n : ℕ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
private abbrev stdDom (n : ℕ) : Set (Euc n) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
private abbrev stdLattice (n : ℕ) : Submodule ℤ (Euc n) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
private def freqVecLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ₗ[ℤ] stdLattice n :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.restrictScalars ℤ).equivFun.symm
private def eucToTorus {n : ℕ} (x : Euc n) : Tor n := fun i ↦ (x.ofLp i : UnitAddCircle)
private theorem continuous_eucToTorus (n : ℕ) : Continuous (eucToTorus (n := n)) :=
  isOpenQuotientMap_coe.continuous.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous
private theorem rpow_two_half (a : ℝ≥0∞) : (a ^ 2) ^ (2⁻¹ : ℝ) = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
private theorem nontrivial_euc {n : ℕ} (hn : n ≠ 0) : Nontrivial (Euc n) :=
  ⟨⟨WithLp.toLp 2 fun _ ↦ (1 : ℝ), 0, fun h ↦ by
    simpa using congrArg (fun v : Euc n ↦ v.ofLp ⟨0, Nat.pos_of_ne_zero hn⟩) h⟩⟩
private theorem iteratedFDeriv_le_of_ev_zero {n : ℕ} {f : Euc n → ℂ} {ξ : Euc n} {k : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : f =ᶠ[𝓝 ξ] fun _ ↦ 0) : ‖iteratedFDeriv ℝ k f ξ‖ ≤ c := by
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]; rcases eq_or_ne k 0 with rfl | hk0 <;> simp [*]
private theorem mem_stdDom_iff {n : ℕ} (u : Euc n) :
    u ∈ stdDom n ↔ ∀ i : Fin n, u.ofLp i ∈ Ico (0 : ℝ) 1 := by
  simp [stdDom, ZSpan.mem_fundamentalDomain, EuclideanSpace.basisFun_repr]
private theorem smooth_aesm {n : ℕ} {f : Tor n → ℂ} (hf : f ∈ smoothFunctions (Fin n))
    {μ : Measure (Tor n)} : AEStronglyMeasurable f μ :=
  (continuous_of_mem_smoothFunctions hf).aestronglyMeasurable
private theorem smooth_enorm_m {n : ℕ} {f : Tor n → ℂ} (hf : f ∈ smoothFunctions (Fin n)) :
    Measurable fun z ↦ ‖f z‖ₑ := (continuous_of_mem_smoothFunctions hf).eNorm.measurable
private theorem summable_mFourierCoeff {n : ℕ} (f : smoothFunctions (Fin n)) :
    Summable fun k : Fin n → ℤ ↦ ‖mFourierCoeff f.val k‖ := by
  simpa using summable_norm_mFourierCoeff_mul_pow f.property le_rfl 0
/-! ### 1. Euclidean Frequency Embedding -/
/-- Embed `k : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)` with Euclidean `ℓ²` norm. -/
@[expose] def freqVec {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (k i : ℝ)
theorem freqVec_def {n : ℕ} (k : Fin n → ℤ) : freqVec k = WithLp.toLp 2 fun i ↦ (k i : ℝ) := by rfl
@[simp, grind =] theorem freqVec_apply {n : ℕ} (k : Fin n → ℤ) (i : Fin n) :
    (freqVec k).ofLp i = (k i : ℝ) := by rfl
@[simp] theorem freqVec_zero (n : ℕ) : freqVec (0 : Fin n → ℤ) = 0 := by ext i; simp [freqVec_def]
@[simp] theorem freqVec_neg {n : ℕ} (k : Fin n → ℤ) : freqVec (-k) = -freqVec k := by
  ext i; simp [freqVec_def]
@[simp] theorem freqVec_add {n : ℕ} (k m : Fin n → ℤ) :
    freqVec (k + m) = freqVec k + freqVec m := by ext i; simp [freqVec_def]
/-- The squared Euclidean norm of `freqVec k` is `∑ i, (k i : ℝ) ^ 2`. -/
theorem norm_sq_freqVec {n : ℕ} (k : Fin n → ℤ) : ‖freqVec k‖ ^ 2 = ∑ i : Fin n, (k i : ℝ) ^ 2 :=
  (EuclideanSpace.norm_sq_eq _).trans <| Finset.sum_congr rfl fun _ _ ↦ by
    simp [freqVec_apply, Real.norm_eq_abs, sq_abs]
/-- The frequency embedding `UnitAddTorus.freqVec` is injective. -/
theorem freqVec_injective (n : ℕ) : Function.Injective (freqVec (n := n)) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective <| congrArg (fun v : Euc n ↦ v.ofLp i) h
/-- The `ℓ^∞` norm of `k : Fin n → ℤ` is bounded by the Euclidean norm of `freqVec k`. -/
theorem norm_le_norm_freqVec {n : ℕ} (k : Fin n → ℤ) : ‖k‖ ≤ ‖freqVec k‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
    simpa [freqVec_apply, Int.norm_eq_abs, Real.norm_eq_abs] using PiLp.norm_apply_le (freqVec k) i
/-- Every nonzero integer frequency has Euclidean norm at least `1`. -/
theorem one_le_norm_freqVec_of_ne_zero {n : ℕ} {k : Fin n → ℤ} (hk : k ≠ 0) : 1 ≤ ‖freqVec k‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  exact (show (1 : ℝ) ≤ |(k i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans <| by
    simpa [freqVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (freqVec k) i

/-! ### 2. Periodic Schwartz Multipliers, Poisson Summation, and Young's Inequality -/

/-- The periodic Fourier multiplier on `UnitAddTorus (Fin n)` with Schwartz symbol `σ`. -/
@[expose] def schwartzMultiplier (n : ℕ) (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : UnitAddTorus (Fin n) → ℂ) (z : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, σ (freqVec k) * mFourierCoeff f k * mFourier k z
theorem schwartzMultiplier_def (n : ℕ) (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : UnitAddTorus (Fin n) → ℂ) (z : UnitAddTorus (Fin n)) :
    schwartzMultiplier n σ f z =
      ∑' k : Fin n → ℤ, σ (freqVec k) * mFourierCoeff f k * mFourier k z := by rfl
@[simp] theorem schwartzMultiplier_zero_symbol (n : ℕ) (f : UnitAddTorus (Fin n) → ℂ) :
    schwartzMultiplier n 0 f = 0 := funext fun _ ↦ by simp [schwartzMultiplier_def]
@[simp] theorem schwartzMultiplier_zero (n : ℕ) (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzMultiplier n σ 0 = 0 := funext fun _ ↦ by simp [schwartzMultiplier_def, mFourierCoeff]
private theorem exists_one_add_norm_pow_mul_norm_le {n : ℕ} (S : 𝓢(Euc n, ℂ)) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euc n, (1 + ‖x‖) ^ d * ‖S x‖ ≤ C := by
  have h (x : Euc n) :=
    S.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (d, 0)) (k := d) (n := 0) le_rfl le_rfl x
  simp only [norm_iteratedFDeriv_zero] at h
  exact ⟨_, (by positivity : 0 ≤ (1 + ‖(0 : Euc n)‖) ^ d * ‖S 0‖).trans (h 0), h⟩
private theorem norm_mFourierCoeff_le_integral_norm {n : ℕ} (f : Tor n → ℂ) (k : Fin n → ℤ) :
    ‖mFourierCoeff f k‖ ≤ ∫ z, ‖f z‖ := by
  rw [mFourierCoeff_eq_integral_volume]; by_cases hf : Integrable f volume
  · exact (norm_integral_le_integral_norm _).trans_eq <|
      integral_congr_ae (.of_forall fun z ↦ by simp [norm_mFourier_apply])
  · rw [integral_undef fun hi ↦ hf <| (hi.bdd_smul 1 (mFourier k).continuous.aestronglyMeasurable
      (.of_forall fun z ↦ (norm_mFourier_apply k z).le)).congr (.of_forall fun z ↦ by
        change mFourier k z • (mFourier (-k) z • f z) = f z
        rw [smul_smul, ← mFourier_add, add_neg_cancel, mFourier_zero]; simp), norm_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _
private theorem smooth_eq_of_mFourierCoeff_eq {n : ℕ} {f g : Tor n → ℂ}
    (hf : f ∈ smoothFunctions (Fin n)) (hg : g ∈ smoothFunctions (Fin n))
    (h : ∀ k, mFourierCoeff f k = mFourierCoeff g k) : f = g :=
  (hasSum_mFourierCoeff_smul_mFourier hf).unique <| by
    simpa only [h] using hasSum_mFourierCoeff_smul_mFourier hg
private theorem summable_norm_schwartz_freqVec (n : ℕ) (σ : 𝓢(Euc n, ℂ)) :
    Summable fun k : Fin n → ℤ ↦ ‖σ (freqVec k)‖ := by
  obtain ⟨C, _, hC⟩ := exists_one_add_norm_pow_mul_norm_le σ (n + 1)
  refine ((TauCeti.summable_pi_int_one_add_norm_pow_inv (d := Fin n) (r := n + 1)
    (by simp)).mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (norm_le_norm_freqVec k) 1) (n + 1)) (norm_nonneg _)).trans (hC (freqVec k))
private theorem summable_norm_schwartz_mul_mFourierCoeff (n : ℕ) (σ : 𝓢(Euc n, ℂ))
    (f : Tor n → ℂ) : Summable fun k : Fin n → ℤ ↦ ‖σ (freqVec k) * mFourierCoeff f k‖ :=
  ((summable_norm_schwartz_freqVec n σ).mul_right (∫ z, ‖f z‖)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_mFourierCoeff_le_integral_norm f k)
        (norm_nonneg _)
/-- Applying a Schwartz multiplier produces a smooth function on `UnitAddTorus (Fin n)`. -/
theorem schwartzMultiplier_mem_smoothFunctions (n : ℕ) (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : UnitAddTorus (Fin n) → ℂ) : schwartzMultiplier n σ f ∈ smoothFunctions (Fin n) := by
  simpa only [smul_eq_mul, ← schwartzMultiplier_def] using
    tsum_smul_mFourier_mem_smoothFunctions_of_bounded (d := Fin n)
      (c := fun k ↦ σ (freqVec k) * mFourierCoeff f k) fun m ↦
      ⟨SchwartzMap.seminorm ℝ m 0 σ * ∫ z, ‖f z‖, fun k ↦ by
        have h1 : ‖freqVec k‖ ^ m * ‖σ (freqVec k)‖ ≤ SchwartzMap.seminorm ℝ m 0 σ := by
          simpa [norm_iteratedFDeriv_zero] using σ.le_seminorm ℝ m 0 (freqVec k)
        rw [norm_mul, ← mul_assoc]
        exact mul_le_mul ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_norm_freqVec k) m) (norm_nonneg _)).trans h1)
          (norm_mFourierCoeff_le_integral_norm f k) (norm_nonneg _)
          ((mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans h1)⟩
/-- Fourier coefficients of `schwartzMultiplier n σ f`. -/
@[simp] theorem mFourierCoeff_schwartzMultiplier (n : ℕ) (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : UnitAddTorus (Fin n) → ℂ) (k : Fin n → ℤ) :
    mFourierCoeff (schwartzMultiplier n σ f) k = σ (freqVec k) * mFourierCoeff f k := by
  simpa only [smul_eq_mul, ← schwartzMultiplier_def] using
    mFourierCoeff_tsum_smul_mFourier (d := Fin n) (c := fun m ↦ σ (freqVec m) * mFourierCoeff f m)
      (summable_norm_schwartz_mul_mFourierCoeff n σ f) k
/-- Linearity of `schwartzMultiplier` in the symbol (addition). -/
theorem schwartzMultiplier_symbol_add (n : ℕ) (σ₁ σ₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : UnitAddTorus (Fin n) → ℂ) :
    schwartzMultiplier n (σ₁ + σ₂) f = schwartzMultiplier n σ₁ f + schwartzMultiplier n σ₂ f :=
  smooth_eq_of_mFourierCoeff_eq (schwartzMultiplier_mem_smoothFunctions n _ f)
    ((smoothFunctions (Fin n)).add_mem (schwartzMultiplier_mem_smoothFunctions n σ₁ f)
      (schwartzMultiplier_mem_smoothFunctions n σ₂ f)) fun k ↦ by
    rw [mFourierCoeff_add (integrable_of_mem_smoothFunctions
      (schwartzMultiplier_mem_smoothFunctions n σ₁ f)) (integrable_of_mem_smoothFunctions
        (schwartzMultiplier_mem_smoothFunctions n σ₂ f))]; simp [add_mul]
/-- Linearity of `schwartzMultiplier` in the symbol (finite sums). -/
theorem schwartzMultiplier_symbol_sum {ι : Type*} (n : ℕ) (s : Finset ι)
    (σ : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (f : UnitAddTorus (Fin n) → ℂ) :
    schwartzMultiplier n (∑ i ∈ s, σ i) f = ∑ i ∈ s, schwartzMultiplier n (σ i) f := by
  let _ := Classical.decEq ι; exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, schwartzMultiplier_symbol_add, ih]
private theorem coe_freqVecLatticeEquiv (n : ℕ) (k : Fin n → ℤ) :
    ((freqVecLatticeEquiv n k : stdLattice n) : Euc n) = freqVec k := by
  ext i; set o := EuclideanSpace.basisFun (Fin n) ℝ
  simpa [o, freqVec_apply] using show o.repr ((freqVecLatticeEquiv n k : stdLattice n) : Euc n) i =
    (k i : ℝ) by rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ,
      freqVecLatticeEquiv, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]; simp
private theorem eucToTorus_add_lattice {n : ℕ} (x : Euc n) (ℓ : stdLattice n) :
    eucToTorus (x + (ℓ : Euc n)) = eucToTorus x := by
  obtain ⟨k, rfl⟩ := (freqVecLatticeEquiv n).surjective ℓ
  ext i; simp [eucToTorus, coe_freqVecLatticeEquiv, freqVec_apply]
private theorem mFourier_eucToTorus {n : ℕ} (k : Fin n → ℤ) (x : Euc n) :
    mFourier k (eucToTorus x) = cexp (2 * π * I * ⟪x, freqVec k⟫) := by
  change mFourier k (fun i ↦ (x.ofLp i : UnitAddCircle)) = _
  rw [mFourier_coe_apply, EuclideanSpace.inner_eq_star_dotProduct]
  congr 1; simp only [star_trivial, dotProduct, freqVec_apply]; push_cast; simp [Finset.mul_sum]
private theorem stdDom_ae_eq_pi_Ioc (n : ℕ) :
    stdDom n =ᵐ[volume] toLpS n ⁻¹' {y : Fin n → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) (0 + 1)} := by
  rw [show stdDom n = toLpS n ⁻¹' (Set.univ.pi fun _ : Fin n ↦ Ico (0 : ℝ) 1) from Set.ext fun x ↦
    by simp [stdDom, toLpS, ZSpan.mem_fundamentalDomain, EuclideanSpace.basisFun_repr]]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin n)).quasiMeasurePreserving.preimage_ae_eq <| by
    simpa [Set.pi, volume_pi] using (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin n ↦
      (volume : Measure ℝ)) (f := 0) (g := 1)).trans
      (Measure.univ_pi_Ioc_ae_eq_Icc (f := 0) (g := 1)).symm
private theorem setLIntegral_stdDom (n : ℕ) (g : Tor n → ℝ≥0∞) :
    ∫⁻ u in stdDom n, g (eucToTorus u) = ∫⁻ z : Tor n, g z := by
  rw [setLIntegral_congr (stdDom_ae_eq_pi_Ioc n), volume_eq_pi_haarAddCircle]
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin n)).setLIntegral_comp_preimage_emb (toLpS n).measurableEmbedding
    (fun y : Fin n → ℝ ↦ g fun i ↦ (y i : UnitAddCircle)) _).trans (lintegral_preimage g 0).symm
private theorem setIntegral_stdDom (n : ℕ) (g : Tor n → ℂ) :
    ∫ u in stdDom n, g (eucToTorus u) = ∫ z : Tor n, g z := by
  rw [setIntegral_congr_set (stdDom_ae_eq_pi_Ioc n), show (fun u : Euc n ↦ g (eucToTorus u)) =
      fun u ↦ g fun i ↦ ((toLpS n u) i : UnitAddCircle) from rfl,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).setIntegral_preimage_emb
      (toLpS n).measurableEmbedding (fun y : Fin n → ℝ ↦ g fun i ↦ (y i : UnitAddCircle)) _,
    volume_eq_pi_haarAddCircle]; exact (integral_preimage g 0).symm
private theorem lintegral_eq_tsum_stdDom (n : ℕ) (g : Euc n → ℝ≥0∞) :
    ∫⁻ y : Euc n, g y = ∑' ℓ : stdLattice n, ∫⁻ u in stdDom n, g (u + (ℓ : Euc n)) := by
  have : VAddInvariantMeasure (stdLattice n) (Euc n) volume :=
    inferInstanceAs (VAddInvariantMeasure (stdLattice n).toAddSubgroup _ volume)
  rw [(ZSpan.isAddFundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    volume).lintegral_eq_tsum' g, ← (Equiv.neg (stdLattice n)).tsum_eq]
  exact tsum_congr fun ℓ ↦ setLIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet _)
    fun u _ ↦ by simp only [Equiv.neg_apply, neg_neg, Submodule.vadd_def, vadd_eq_add, add_comm]
private theorem qmp_eucToTorus (n : ℕ) :
    QuasiMeasurePreserving (eucToTorus (n := n)) volume volume :=
  ⟨(continuous_eucToTorus n).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ by
    rw [Measure.map_apply (continuous_eucToTorus n).measurable hs,
      ← lintegral_indicator_one ((continuous_eucToTorus n).measurable hs)]
    change ∫⁻ y, s.indicator (1 : Tor n → ℝ≥0∞) (eucToTorus y) = 0
    rw [lintegral_eq_tsum_stdDom n]
    simp [eucToTorus_add_lattice, setLIntegral_stdDom n, lintegral_indicator_one hs, hvol]⟩

/-- **Poisson summation convolution identity** for periodic Schwartz multipliers. -/
theorem schwartzMultiplier_eq_integral (n : ℕ) (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume) (x : Fin n → ℝ) :
    schwartzMultiplier n σ f (fun i ↦ (x i : UnitAddCircle)) =
      ∫ y : EuclideanSpace ℝ (Fin n), (𝓕⁻ (σ : EuclideanSpace ℝ (Fin n) → ℂ) y) *
        f (fun i ↦ ((x i - y.ofLp i : ℝ) : UnitAddCircle)) := by
  set o := EuclideanSpace.basisFun (Fin n) ℝ; set D := stdDom n
  set K : 𝓢(Euc n, ℂ) := 𝓕⁻ σ; set z₀ : Tor n := fun i ↦ (x i : UnitAddCircle)
  have hDm : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet o.toBasis
  have hf_shift : Integrable (fun z : Tor n ↦ f (z₀ - z)) volume :=
    ((Measure.measurePreserving_sub_left volume z₀).integrable_comp_emb
      (MeasurableEquiv.subLeft z₀).measurableEmbedding).2 hf
  have hf_D : Integrable (fun u ↦ f (z₀ - eucToTorus u)) (volume.restrict D) :=
    ⟨(hf_shift.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_eucToTorus n)).restrict, by
      rw [HasFiniteIntegral, setLIntegral_stdDom n fun z ↦ ‖f (z₀ - z)‖ₑ]
      exact hf_shift.hasFiniteIntegral⟩
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded o.toBasis).subset_closedBall 0
  obtain ⟨uB, huB, hle⟩ := ZLattice.exists_summable_forall_norm_poisson_left_le (stdLattice n) K R
  have hterm_int (ℓ : stdLattice n) :
      Integrable (fun u ↦ K (u + (ℓ : Euc n)) * f (z₀ - eucToTorus u)) (volume.restrict D) :=
    hf_D.bdd_mul (c := uB ℓ) (K.continuous.comp (continuous_add_const _)).aestronglyMeasurable
      ((ae_restrict_mem hDm).mono fun u hu ↦ hle ℓ u (hR hu))
  have hterm_sum : Summable fun ℓ : stdLattice n ↦
      ∫ u in D, ‖K (u + (ℓ : Euc n)) * f (z₀ - eucToTorus u)‖ :=
    (huB.mul_right (∫ u in D, ‖f (z₀ - eucToTorus u)‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun ℓ ↦
      (setIntegral_mono_on (hterm_int ℓ).norm (hf_D.norm.const_mul _) hDm fun u hu ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hle ℓ u (hR hu)) (norm_nonneg _)).trans_eq
        (integral_const_mul _ _)
  have hglob_int : Integrable (fun y ↦ K y * f (z₀ - eucToTorus y)) volume :=
    ⟨K.continuous.aestronglyMeasurable.mul
      (hf_shift.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_eucToTorus n)), by
      rw [HasFiniteIntegral, lintegral_eq_tsum_stdDom n, tsum_congr fun ℓ ↦
        (setLIntegral_congr_fun hDm fun u _ ↦ by rw [eucToTorus_add_lattice]).trans
          (ofReal_integral_norm_eq_lintegral_eNorm (hterm_int ℓ)).symm,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hterm_sum]
      exact ENNReal.ofReal_lt_top⟩
  have : VAddInvariantMeasure (stdLattice n) (Euc n) volume :=
    inferInstanceAs (VAddInvariantMeasure (stdLattice n).toAddSubgroup _ volume)
  have hfreq_int (k : Fin n → ℤ) :
      Integrable (fun u ↦ σ (freqVec k) * mFourier k (eucToTorus u) * f (z₀ - eucToTorus u))
        (volume.restrict D) :=
    hf_D.bdd_mul (continuous_const.mul ((mFourier k).continuous.comp
      (continuous_eucToTorus n))).aestronglyMeasurable
      (.of_forall fun u ↦ by rw [norm_mul, norm_mFourier_apply, mul_one])
  rw [show (fun y : Euc n ↦ (𝓕⁻ (σ : Euc n → ℂ) y) * f (fun i ↦
        ((x i - y.ofLp i : ℝ) : UnitAddCircle))) = fun y ↦ K y * f (z₀ - eucToTorus y) from
        funext fun y ↦ by rw [SchwartzMap.fourierInv_coe]; rfl,
    (ZSpan.isAddFundamentalDomain o.toBasis volume).integral_eq_tsum'' _ hglob_int]
  simp only [Submodule.vadd_def, vadd_eq_add]
  rw [tsum_congr fun ℓ ↦ setIntegral_congr_fun hDm fun u _ ↦ by
        rw [add_comm (ℓ : Euc n) u, eucToTorus_add_lattice],
    integral_tsum_of_summable_integral_norm hterm_int hterm_sum,
    show ∫ u in D, ∑' ℓ : stdLattice n, K (u + (ℓ : Euc n)) * f (z₀ - eucToTorus u) =
      ∑' k : Fin n → ℤ, ∫ u in D, σ (freqVec k) * mFourier k (eucToTorus u) * f (z₀ - eucToTorus u)
      by rw [integral_tsum_of_summable_integral_norm hfreq_int
           (((summable_norm_schwartz_freqVec n σ).mul_right
             (∫ u in D, ‖f (z₀ - eucToTorus u)‖)).congr fun k ↦ by
             rw [← integral_const_mul]; exact setIntegral_congr_fun hDm fun u _ ↦ by
               rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one])]
         exact setIntegral_congr_fun hDm fun u _ ↦ by
           have hp := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis K o u
           rw [← o.coe_toBasis] at hp
           rw [tsum_mul_right, hp, ← (freqVecLatticeEquiv n).toEquiv.tsum_eq]
           simp only [LinearEquiv.coe_toEquiv, coe_freqVecLatticeEquiv, ← SchwartzMap.fourier_coe,
             show 𝓕 K = σ from FourierInvPair.fourier_fourierInv_eq σ, ← mFourier_eucToTorus,
             ← tsum_mul_right], schwartzMultiplier_def]
  refine tsum_congr fun k ↦ ?_
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun w : Tor n ↦ σ (freqVec k) * mFourier k (z₀ - w) * f w) volume z₀
  simp only [sub_sub_cancel] at hsub
  rw [setIntegral_stdDom n fun z ↦ σ (freqVec k) * mFourier k z * f (z₀ - z), hsub,
    mFourierCoeff_eq_integral_volume, show
    (fun w : Tor n ↦ σ (freqVec k) * mFourier k (z₀ - w) * f w) =
    fun w ↦ (σ (freqVec k) * mFourier k z₀) * (mFourier (-k) w • f w) from
    funext fun w ↦ by rw [mFourier_apply_sub, smul_eq_mul]; ring, integral_const_mul]; ring

/-- **Young's `L^p` bound** for periodic Schwartz multipliers (`1 ≤ p ≤ ∞`). -/
theorem eLpNorm_schwartzMultiplier_le (n : ℕ) (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : UnitAddTorus (Fin n) → ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (schwartzMultiplier n σ f) p volume ≤
      eLpNorm (𝓕⁻ (σ : EuclideanSpace ℝ (Fin n) → ℂ)) 1 volume * eLpNorm f p volume := by
  set K : 𝓢(Euc n, ℂ) := 𝓕⁻ σ; set A := eLpNorm (𝓕⁻ (σ : Euc n → ℂ)) 1 volume
  have hKcoe : (K : Euc n → ℂ) = 𝓕⁻ (σ : Euc n → ℂ) := SchwartzMap.fourierInv_coe σ
  have hA_eq : A = ∫⁻ y : Euc n, ‖K y‖ₑ := by rw [show A = eLpNorm (K : Euc n → ℂ) 1 volume by
    rw [hKcoe], eLpNorm_one_eq_lintegral_eNorm K.continuous.aestronglyMeasurable]
  by_cases hftop : eLpNorm f p volume = ⊤
  · by_cases hA0 : A = 0
    · have hK0 : K = 0 := by ext y; exact congrFun ((K.continuous.ae_eq_iff_eq volume
        continuous_const).1 (hKcoe ▸ (eLpNorm_eq_zero_iff (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)).1 hA0)) y
      simp [show σ = 0 by
        simpa [K] using congrArg (FourierTransform.fourier (E := 𝓢(Euc n, ℂ))) hK0]
    · rw [hftop, ENNReal.mul_top hA0]; exact le_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hf_mem : MemLp f p volume := (memLp_iff_eLpNorm_of_ne_zero hp0).2 (lt_top_iff_ne_top.2 hftop)
  have hmeas_sm := smooth_aesm (schwartzMultiplier_mem_smoothFunctions n σ f) (μ := volume)
  have hpt (z : Tor n) : ‖schwartzMultiplier n σ f z‖ₑ ≤
      ∫⁻ y : Euc n, ‖K y‖ₑ * ‖f (z - eucToTorus y)‖ₑ := by
    obtain ⟨x, rfl⟩ := surjective_coe z
    rw [schwartzMultiplier_eq_integral n σ (hf_mem.integrable hp) x]
    exact (eNorm_integral_le_lintegral_eNorm (μ := volume) _).trans_eq
      (lintegral_congr fun y ↦ by rw [← hKcoe, eNorm_mul]; congr 2)
  set ν : Measure (Euc n) := volume.withDensity fun y ↦ ‖K y‖ₑ
  have hν_univ : ν Set.univ = A := by rw [withDensity_apply _ .univ, Measure.restrict_univ, hA_eq]
  have hν_lt_top : ν Set.univ < ⊤ := (hν_univ.trans (by rw [hA_eq, ← eLpNorm_one_eq_lintegral_eNorm
    K.continuous.aestronglyMeasurable])).trans_lt (K.memLp 1 one_ne_zero volume).eLpNorm_lt_top
  have : IsFiniteMeasure ν := ⟨hν_lt_top⟩
  have hν_eq (g : Euc n → ℝ≥0∞) (hg : AEMeasurable g volume) : ∫⁻ y, ‖K y‖ₑ * g y = ∫⁻ y, g y ∂ν :=
    (lintegral_withDensity_eq_lintegral_mul₀ K.continuous.eNorm.measurable.aemeasurable hg).symm
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [eLpNorm_exponent_top hmeas_sm, eLpNorm_exponent_top hf_mem.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun z ↦ (hpt z).trans ?_)
    exact (lintegral_mono_ae (((qmp_eucToTorus n).ae ((Measure.measurePreserving_sub_left volume
      z).quasiMeasurePreserving.ae (ae_le_eLpNormEssSup (f := f) (μ := volume)))).mono
        fun _ hy ↦ mul_le_mul_right hy _)).trans_eq
      (by rw [lintegral_mul_const _ K.continuous.eNorm.measurable, hA_eq])
  set q := p.toReal; have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas_sm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_mem.aestronglyMeasurable]
  have hf_mv (z : Tor n) : AEMeasurable (fun y : Euc n ↦ ‖f (z - eucToTorus y)‖ₑ) volume :=
    ((hf_mem.aestronglyMeasurable.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume z)).comp_quasiMeasurePreserving
        (qmp_eucToTorus n)).eNorm
  have hpow_pt (z : Tor n) : (∫⁻ y, ‖K y‖ₑ * ‖f (z - eucToTorus y)‖ₑ) ^ q ≤
      A ^ (q - 1) * ∫⁻ y, ‖K y‖ₑ * ‖f (z - eucToTorus y)‖ₑ ^ q := by
    rw [hν_eq _ (hf_mv z), hν_eq _ ((hf_mv z).pow_const q)]
    rcases hq1.eq_or_lt with hqeq | hqlt
    · simp [← hqeq]
    · have hconj : q.HolderConjugate q.conjExponent := Real.HolderConjugate.conjExponent hqlt
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj ((hf_mv z).mono_ac
        (withDensity_absolutelyContinuous volume _)) (aemeasurable_const (b := 1))
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, hν_univ] at hhol
      refine (ENNReal.rpow_le_rpow hhol hq0.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one, mul_comm]
      congr 2; have := hconj.mul_eq_add; field_simp [hconj.symm.pos.ne']; linarith
  have hjoint : AEMeasurable (fun zw : Tor n × Euc n ↦ ‖f (zw.1 - eucToTorus zw.2)‖ₑ ^ q)
      (volume.prod ν) := by
    have hsm : Measurable (fun zw : Tor n × Euc n ↦ zw.1 - eucToTorus zw.2) :=
      measurable_fst.sub ((continuous_eucToTorus n).measurable.comp measurable_snd)
    refine (hf_mem.aestronglyMeasurable.comp_quasiMeasurePreserving ⟨hsm.aemeasurable,
      Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩).eNorm.pow_const q
    rw [Measure.map_apply hsm hs, ← lintegral_indicator_one (hsm hs),
      lintegral_prod_symm _ (measurable_one.indicator (hsm hs)).aemeasurable]
    exact (lintegral_congr fun y ↦ by
      change ∫⁻ z, s.indicator (1 : Tor n → ℝ≥0∞) (z - eucToTorus y) = 0
      rw [lintegral_sub_right_eq_self (s.indicator 1) (eucToTorus y),
        lintegral_indicator_one hs, hvol]).trans lintegral_zero
  have hmain : ∫⁻ z, ‖schwartzMultiplier n σ f z‖ₑ ^ q ≤ A ^ q * ∫⁻ w, ‖f w‖ₑ ^ q := by
    refine (lintegral_mono fun z ↦ (ENNReal.rpow_le_rpow (hpt z) hq0.le).trans
      (hpow_pt z)).trans_eq ?_; simp_rw [fun z ↦ hν_eq _ ((hf_mv z).pow_const q)]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq1)
        (hν_univ ▸ hν_lt_top.ne)), lintegral_lintegral_swap hjoint,
      lintegral_congr fun y ↦ lintegral_sub_right_eq_self (fun w ↦ ‖f w‖ₑ ^ q) (eucToTorus y),
      lintegral_const, hν_univ, ← mul_assoc, mul_right_comm]
    congr 1; simpa [ENNReal.rpow_one, sub_add_cancel] using
      (ENNReal.rpow_add_of_nonneg (x := A) (q - 1) 1 (sub_nonneg.2 hq1) zero_le_one).symm
  exact (ENNReal.rpow_le_rpow hmain (by positivity)).trans_eq <| by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-! ### 3. Box-Windowed de Leeuw Transference -/
private def eucBox (n L : ℕ) : Set (Euc n) := {x | ∀ i : Fin n, x.ofLp i ∈ Ico (-(L : ℝ)) (L : ℝ)}
private theorem measurableSet_eucBox (n L : ℕ) : MeasurableSet (eucBox n L) :=
  (show eucBox n L = ⋂ i : Fin n, (fun x : Euc n ↦ x.ofLp i) ⁻¹' Ico (-(L : ℝ)) (L : ℝ) from
    Set.ext fun _ ↦ by simp [eucBox]) ▸ MeasurableSet.iInter fun i ↦
      measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
private theorem setLIntegral_eucBox_eucToTorus (n L : ℕ) (g : Tor n → ℝ≥0∞) :
    ∫⁻ x in eucBox n L, g (eucToTorus x) = ((2 * L : ℕ) ^ n : ℝ≥0∞) * ∫⁻ z, g z := by
  set I : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Ico (-(L : ℤ)) (L : ℤ)
  set S : (Fin n → ℤ) → Set (Euc n) := fun k ↦ (· - freqVec k) ⁻¹' stdDom n
  have hunion : eucBox n L = ⋃ k ∈ I, S k := by
    ext x; simp only [eucBox, mem_ofPred_eq, mem_iUnion, S, mem_preimage, mem_stdDom_iff,
      PiLp.sub_apply, freqVec_apply, I, Fintype.mem_piFinset, Finset.mem_Ico]
    refine ⟨fun hx ↦ ⟨fun i ↦ ⌊x.ofLp i⌋, fun i ↦ ⟨Int.le_floor.2 (by exact_mod_cast (hx i).1),
      Int.floor_lt.2 (by exact_mod_cast (hx i).2)⟩, fun i ↦ ⟨by linarith [Int.floor_le (x.ofLp i)],
      by linarith [Int.lt_floor_add_one (x.ofLp i)]⟩⟩, fun ⟨k, hk, hD⟩ i ↦ ?_⟩
    have h1 : (-(L : ℤ) : ℝ) ≤ (k i : ℝ) := by exact_mod_cast (hk i).1
    have h2 : (k i : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast Int.add_one_le_of_lt (hk i).2
    exact ⟨by push_cast at h1; linarith [(hD i).1], by linarith [(hD i).2]⟩
  have hdisj : (I : Set (Fin n → ℤ)).PairwiseDisjoint S := fun k₁ _ k₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
    have h1 := (mem_stdDom_iff _).1 hx₁ i; have h2 := (mem_stdDom_iff _).1 hx₂ i
    simp only [PiLp.sub_apply, freqVec_apply, mem_Ico] at h1 h2
    have : k₁ i < k₂ i + 1 := by exact_mod_cast (by linarith : (k₁ i : ℝ) < (k₂ i : ℝ) + 1)
    have : k₂ i < k₁ i + 1 := by exact_mod_cast (by linarith : (k₂ i : ℝ) < (k₁ i : ℝ) + 1)
    omega
  have hterm (k : Fin n → ℤ) : ∫⁻ x in S k, g (eucToTorus x) = ∫⁻ z, g z := by
    have h1 := (MeasureTheory.measurePreserving_sub_right (volume : Measure (Euc n))
      (freqVec k)).setLIntegral_comp_preimage_emb (MeasurableEquiv.subRight
        (freqVec k)).measurableEmbedding (fun u ↦ g (eucToTorus (u + freqVec k))) (stdDom n)
    simp only [sub_add_cancel] at h1
    rw [h1, show (fun u ↦ g (eucToTorus (u + freqVec k))) = fun u ↦ g (eucToTorus u) from
      funext fun u ↦ by rw [← coe_freqVecLatticeEquiv n k, eucToTorus_add_lattice],
      setLIntegral_stdDom n g]
  rw [hunion, lintegral_biUnion_finset hdisj fun _ _ ↦
    (ZSpan.fundamentalDomain_measurableSet _).preimage (measurable_id.sub measurable_const)]
  simp only [hterm, Finset.sum_const, nsmul_eq_mul]; congr 1
  rw [show I.card = (2 * L) ^ n by
    simp only [I, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; congr 1; omega]; norm_cast
private theorem eLpNorm_indicator_eucBox_eucToTorus {E : Type*} [NormedAddCommGroup E]
    (n L : ℕ) {f : Tor n → E} (hf : AEStronglyMeasurable f volume)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) :
    eLpNorm ((eucBox n L).indicator (fun x ↦ f (eucToTorus x))) p volume =
      ((2 * L : ℕ) ^ n : ℝ≥0∞) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hm_ind : AEStronglyMeasurable ((eucBox n L).indicator (fun x ↦ f (eucToTorus x))) volume :=
    (hf.comp_quasiMeasurePreserving (qmp_eucToTorus n)).indicator (measurableSet_eucBox n L)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm_ind,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf,
    show (fun x ↦ ‖(eucBox n L).indicator (fun x ↦ f (eucToTorus x)) x‖ₑ ^ p.toReal) =
      (eucBox n L).indicator (fun x ↦ ‖f (eucToTorus x)‖ₑ ^ p.toReal) from funext fun x ↦ by
        by_cases hx : x ∈ eucBox n L <;>
          simp [hx, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp_top)],
    lintegral_indicator (measurableSet_eucBox n L),
    setLIntegral_eucBox_eucToTorus n L fun z ↦ ‖f z‖ₑ ^ p.toReal,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

/-- **Vector-valued `ℓ²` de Leeuw transference** (`1 ≤ p < ∞`, all `n : ℕ`). -/
theorem eLpNorm_sqFun_schwartzMultiplier_le_of_euclidean (n : ℕ)
    (m : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) {A : ℝ≥0∞}
    (hA : ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      eLpNorm (fun x ↦ (∑' j : ℕ, ‖Lp.fourierMultiplierCLM ℂ ((m j).toLp ⊤ volume) F x‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≤ A * eLpNorm (F : EuclideanSpace ℝ (Fin n) → ℂ) p volume)
    (f : smoothFunctions (Fin n)) :
    eLpNorm (fun z ↦ (∑' j : ℕ, ‖schwartzMultiplier n (m j) (f : UnitAddTorus (Fin n) → ℂ) z‖ₑ ^
        2) ^ (2⁻¹ : ℝ)) p volume ≤ A * eLpNorm (f : UnitAddTorus (Fin n) → ℂ) p volume := by
  set fc : Tor n → ℂ := f.val
  by_cases htop : A * eLpNorm fc p volume = ⊤
  · rw [htop]; exact le_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'; set q := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos hp0 hp_top
  have hfc_cont := continuous_of_mem_smoothFunctions f.property
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn hfc_cont.continuousOn
  let T : ℕ → Tor n → ℂ := fun j ↦ schwartzMultiplier n (m j) fc
  let Mop : ℕ → Lp ℂ 2 volume → Lp ℂ 2 volume :=
    fun j F ↦ Lp.fourierMultiplierCLM ℂ ((m j).toLp ⊤ volume) F
  set S : ℕ → Tor n → ℝ≥0∞ := fun J z ↦ (∑ j ∈ Finset.range J, ‖T j z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hS_m (J : ℕ) : Measurable (S J) := (Finset.measurable_sum _ fun j _ ↦
    (smooth_enorm_m (schwartzMultiplier_mem_smoothFunctions n (m j) fc)).pow_const 2).pow_const _
  rw [show (fun z ↦ (∑' j : ℕ, ‖T j z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) = fun z ↦ ⨆ J : ℕ, S J z from
      funext fun z ↦ by
        rw [ENNReal.tsum_eq_iSup_nat]; exact (ENNReal.orderIsoRpow 2⁻¹ (by positivity)).map_iSup _,
    eLpNorm_iSup_eq_iSup_eLpNorm (fun J ↦ (hS_m J).aemeasurable) (.of_forall fun z _ _ h ↦
      ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono h)) (by positivity))]
  refine iSup_le fun J ↦ ?_
  set tail : ℕ → ℕ → ℝ≥0∞ := fun R j ↦
    ENNReal.ofReal Bf * ∫⁻ y in (closedBall (0 : Euc n) (R : ℝ))ᶜ, ‖(𝓕⁻ (m j)) y‖ₑ
  set tailSum : ℕ → ℝ≥0∞ := fun R ↦ (∑ j ∈ Finset.range J, (tail R j) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ)
  have hbound_R (R : ℕ) : eLpNorm (S J) p volume ≤ A * eLpNorm fc p volume + tailSum R := by
    have hbound_M (M : ℕ) (hM : 1 ≤ M) : eLpNorm (S J) p volume ≤
        ENNReal.ofReal ((((M + R : ℕ) : ℝ) / (M : ℝ)) ^ ((n : ℝ) / q)) *
          (A * eLpNorm fc p volume) + tailSum R := by
      set L := M + R; set F : Euc n → ℂ := (eucBox n L).indicator fun x ↦ fc (eucToTorus x)
      have hF_m : AEStronglyMeasurable F volume :=
        (hfc_cont.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_eucToTorus n)).indicator
          (measurableSet_eucBox n L)
      have hF_mem2 : MemLp F 2 volume :=
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <| lt_top_iff_ne_top.2 <| by
        rw [eLpNorm_indicator_eucBox_eucToTorus n L hfc_cont.aestronglyMeasurable two_ne_zero
          ENNReal.ofNat_ne_top]
        exact ENNReal.mul_ne_top (by finiteness) (MemLp.of_bound (p := 2)
          hfc_cont.aestronglyMeasurable Bf (.of_forall fun z ↦ hBf z (mem_univ _))).eLpNorm_ne_top
      set FLp : Lp ℂ 2 volume := hF_mem2.toLp F
      have hcmp (j : ℕ) : ∀ᵐ x : Euc n ∂volume, x ∈ eucBox n M →
          ‖T j (eucToTorus x) - Mop j FLp x‖ₑ ≤ tail R j := by
        filter_upwards [SchwartzMap.coeFn_fourierMultiplierCLM_toLp (m j) FLp] with x hx hxM
        set K : 𝓢(Euc n, ℂ) := 𝓕⁻ (m j)
        have hi1 : Integrable (fun y ↦ K y * fc (eucToTorus (x - y))) volume :=
          (K.integrable.bdd_mul (hfc_cont.comp ((continuous_eucToTorus n).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
            (.of_forall fun _ ↦ hBf _ (mem_univ _))).congr (.of_forall fun _ ↦ mul_comm _ _)
        have hi2 : Integrable (fun y ↦ K y * F (x - y)) volume := (K.integrable.bdd_mul (c := Bf)
          (hF_m.comp_measurePreserving (Measure.measurePreserving_sub_left volume x))
          (.of_forall fun y ↦ by
            by_cases hxy : x - y ∈ eucBox n L
            · simpa [F, hxy] using hBf _ (mem_univ _)
            · simp [F, hxy, (norm_nonneg _).trans (hBf 0 (mem_univ _))])).congr
          (.of_forall fun _ ↦ mul_comm _ _)
        rw [show T j (eucToTorus x) = ∫ y, K y * fc (eucToTorus (x - y)) by
            rw [show T j (eucToTorus x) = schwartzMultiplier n (m j) f.val
                (fun i ↦ (x.ofLp i : UnitAddCircle)) from rfl,
              schwartzMultiplier_eq_integral n (m j)
                  (integrable_of_mem_smoothFunctions f.property) x.ofLp]
            congr 1; ext y; rw [← SchwartzMap.fourierInv_coe]; rfl,
          show Mop j FLp x = ∫ y, K y * F (x - y) by
            change Lp.fourierMultiplierCLM ℂ ((m j).toLp ⊤ volume) FLp x = _
            rw [hx, integral_congr_ae (hF_mem2.coeFn_toLp.mono fun y hy ↦ by
              change K (x - y) * FLp y = K (x - y) * F y; rw [hy])]
            simpa only [sub_sub_cancel] using
              MeasureTheory.integral_sub_left_eq_self (fun y ↦ K y * F (x - y)) volume x,
          ← integral_sub hi1 hi2]
        refine (eNorm_integral_le_lintegral_eNorm _).trans <|
          (lintegral_mono (g := (closedBall (0 : Euc n) (R : ℝ))ᶜ.indicator
            fun y ↦ ENNReal.ofReal Bf * ‖K y‖ₑ) fun y ↦ ?_).trans_eq <| by
            rw [lintegral_indicator isClosed_closedBall.measurableSet.compl,
              lintegral_const_mul _ K.continuous.eNorm.measurable]
        by_cases hy : y ∈ closedBall (0 : Euc n) (R : ℝ)
        · have hxy : x - y ∈ eucBox n L := fun i ↦ by
            have hyi : |y.ofLp i| ≤ (R : ℝ) := by
              simpa [Real.norm_eq_abs] using
                (PiLp.norm_apply_le y i).trans (mem_closedBall_zero_iff.1 hy)
            have hxi := hxM i; simp only [PiLp.sub_apply, mem_Ico, L] at hxi ⊢; push_cast
            exact ⟨by linarith [(abs_le.1 hyi).2], by linarith [(abs_le.1 hyi).1]⟩
          simp [F, hxy]
        · simp only [mem_compl_iff, hy, not_false_eq_true, indicator_of_mem, ← mul_sub, eNorm_mul,
            mul_comm (ENNReal.ofReal Bf)]; refine mul_le_mul_right ?_ _
          by_cases hxy : x - y ∈ eucBox n L
          · simp [F, hxy]
          · simp only [F, hxy, not_false_eq_true, indicator_of_notMem, sub_zero, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hBf _ (mem_univ _))
      set G : Euc n → ℝ≥0∞ := fun x ↦ (∑' j : ℕ, ‖Mop j FLp x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
      have hae_J : ∀ᵐ x ∂volume, x ∈ eucBox n M → S J (eucToTorus x) ≤ G x + tailSum R := by
        filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).2 fun j _ ↦ hcmp j] with x hx hxM
        have hmink := ENNReal.Lp_add_le (Finset.range J) (fun j ↦ ‖Mop j FLp x‖ₑ) (tail R)
          (p := 2) one_le_two; simp only [one_div] at hmink
        refine (by simp only [S, ENNReal.rpow_two] : S J (eucToTorus x) = _).trans_le
          ((ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j hj ↦ ENNReal.rpow_le_rpow
            ((by ring_nf : ‖T j (eucToTorus x)‖ₑ =
                ‖Mop j FLp x + (T j (eucToTorus x) - Mop j FLp x)‖ₑ).trans_le
              ((eNorm_add_le _ _).trans (add_le_add_right (hx j hj hxM) _))) zero_le_two)
            (by positivity)).trans (hmink.trans (add_le_add_left (ENNReal.rpow_le_rpow
              (by simp only [ENNReal.rpow_two]; exact sum_le_tsum (Finset.range J))
              (by positivity)) _)))
      set μM : Measure (Euc n) := volume.restrict (eucBox n M)
      have hμM_univ : μM Set.univ = ((2 * M : ℕ) ^ n : ℝ≥0∞) := by
        rw [Measure.restrict_apply_univ, ← setLIntegral_one]
        simpa [Nat.cast_mul] using setLIntegral_eucBox_eucToTorus n M fun _ ↦ 1
      have hGadd : AEStronglyMeasurable (fun x ↦ G x + tailSum R) μM :=
        (((AEMeasurable.tsum fun j ↦ ((Lp.aestronglyMeasurable _).eNorm).pow_const 2).pow_const
          _).aestronglyMeasurable.restrict).add aestronglyMeasurable_const
      set cM : ℝ≥0∞ := ((2 * M : ℕ) ^ n : ℝ≥0∞) ^ (1 / q)
      have hstep : cM * eLpNorm (S J) p volume ≤
          ((2 * L : ℕ) ^ n : ℝ≥0∞) ^ (1 / q) * (A * eLpNorm fc p volume) + cM * tailSum R := by
        have h12 : cM * eLpNorm (S J) p volume ≤ eLpNorm (fun x ↦ G x + tailSum R) p μM := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hS_m J).aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hGadd,
            ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          simp only [eNorm_eq_self]; rw [← setLIntegral_eucBox_eucToTorus n M fun z ↦ (S J z) ^ q]
          exact ENNReal.rpow_le_rpow (lintegral_mono_ae <|
            ((ae_restrict_iff' (measurableSet_eucBox n M)).2 hae_J).mono fun _ hx ↦
              ENNReal.rpow_le_rpow hx hq0.le) (by positivity)
        refine (h12.trans ((eLpNorm_add_le (f := G) (g := fun _ ↦ tailSum R) hp1).trans
          (add_le_add ((eLpNorm_mono_measure G Measure.restrict_le_self).trans (hA FLp))
            (by rw [eLpNorm_const (tailSum R) hp0 fun h0 ↦ by
                have : (0 : ℝ≥0∞) < ((2 * M : ℕ) ^ n : ℝ≥0∞) := by norm_cast; positivity
                rw [← hμM_univ, h0] at this; exact lt_irrefl 0 this,
              eNorm_eq_self, hμM_univ])))).trans_eq ?_
        rw [eLpNorm_congr_ae hF_mem2.coeFn_toLp,
          eLpNorm_indicator_eucBox_eucToTorus n L hfc_cont.aestronglyMeasurable hp0 hp_top]; ring
      refine (ENNReal.mul_le_mul_iff_right
        (ENNReal.rpow_pos (by norm_cast; positivity) (by finiteness)).ne' (by finiteness)).1
        (hstep.trans_eq ?_)
      rw [show ((2 * L : ℕ) ^ n : ℝ≥0∞) ^ (1 / q) =
          cM * ENNReal.ofReal ((((M + R : ℕ) : ℝ) / (M : ℝ)) ^ ((n : ℝ) / q)) by
        have hcast (k : ℕ) : ((2 * k : ℕ) ^ n : ℝ≥0∞) ^ (1 / q) =
            ENNReal.ofReal ((((2 * k : ℕ) : ℝ) ^ (n : ℝ)) ^ (1 / q)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          simp [ENNReal.rpow_natCast]
        rw [hcast L, show cM = _ from hcast M, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_one_div,
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 2; push_cast [L]
        field_simp [(by exact_mod_cast (by omega : 0 < M) : (0 : ℝ) < M).ne']]; ring
    have hratio : Tendsto (fun M : ℕ ↦ ((M + R : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 1) :=
      Tendsto.congr' ((Filter.eventually_ge_atTop 1).mono fun M hM ↦ by
        push_cast; rw [add_div, div_self (by exact_mod_cast (by omega : M ≠ 0))]) <| by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (R : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine ge_of_tendsto ?_ ((Filter.eventually_ge_atTop 1).mono hbound_M)
    simpa [Real.one_rpow] using (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      ((Real.continuousAt_rpow_const 1 ((n : ℝ) / q) (Or.inl one_ne_zero)).tendsto.comp hratio))
      (Or.inr htop)).add (tendsto_const_nhds (x := tailSum R))
  have htend_tail (j : ℕ) : Tendsto (fun R : ℕ ↦ tail R j) atTop (𝓝 0) := by
    set K : 𝓢(Euc n, ℂ) := 𝓕⁻ (m j)
    have hdom := tendsto_lintegral_of_dominated_convergence (fun y ↦ ‖K y‖ₑ)
      (fun R ↦ K.continuous.eNorm.measurable.indicator isClosed_closedBall.measurableSet.compl)
      (fun _ ↦ .of_forall fun y ↦ indicator_le_self _ _ y)
      (by rw [← eLpNorm_one_eq_lintegral_eNorm K.continuous.aestronglyMeasurable]
          exact (K.memLp 1 one_ne_zero volume).eLpNorm_lt_top.ne)
      (.of_forall fun y ↦ tendsto_const_nhds (x := (0 : ℝ≥0∞)).congr' <|
        (Filter.eventually_ge_atTop (Nat.ceil ‖y‖)).mono fun R hR ↦
          (Set.indicator_of_notMem (Set.notMem_compl_iff.2 (mem_closedBall_zero_iff.2
            ((Nat.le_ceil ‖y‖).trans (Nat.cast_le.2 hR)))) _).symm)
    simp only [lintegral_zero] at hdom
    simpa [tail, K, lintegral_indicator isClosed_closedBall.measurableSet.compl] using
      ENNReal.Tendsto.const_mul hdom (Or.inr ENNReal.ofReal_ne_top)
  exact ge_of_tendsto (by
    have ht : ∀ K : ℕ, Tendsto (fun R ↦ ∑ j ∈ Finset.range K, tail R j ^ 2) atTop (𝓝 0) := by
      intro K; induction K with
      | zero => simp
      | succ K ih =>
        simpa [Finset.sum_range_succ] using ih.add
          ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp (htend_tail K))
    simpa [tailSum, Function.comp_def] using (tendsto_const_nhds (x := A * eLpNorm fc p volume)).add
      ((ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).continuousAt.tendsto.comp (ht J)))
    (.of_forall hbound_R)
/-- **Scalar de Leeuw transference** (`1 ≤ p < ∞`, all `n : ℕ`). -/
theorem eLpNorm_schwartzMultiplier_le_of_euclidean (n : ℕ)
    (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) {A : ℝ≥0∞}
    (hA : ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ (σ.toLp ⊤ volume) F) p volume ≤
        A * eLpNorm (F : EuclideanSpace ℝ (Fin n) → ℂ) p volume)
    (f : smoothFunctions (Fin n)) :
    eLpNorm (schwartzMultiplier n σ (f : UnitAddTorus (Fin n) → ℂ)) p volume ≤
      A * eLpNorm (f : UnitAddTorus (Fin n) → ℂ) p volume := by
  let m : ℕ → 𝓢(Euc n, ℂ) := fun j ↦ if j = 0 then σ else 0
  have hres := eLpNorm_sqFun_schwartzMultiplier_le_of_euclidean n m hp1 hp_top (fun F ↦ by
    have hall : ∀ᵐ x ∂volume, ∀ j : ℕ, j ≠ 0 →
        Lp.fourierMultiplierCLM ℂ ((m j).toLp ⊤ volume) F x = 0 := ae_all_iff.2 fun j ↦ by
      by_cases hj : j = 0
      · exact .of_forall fun _ h ↦ (h hj).elim
      · rw [show m j = 0 by simp [m, hj]]
        exact (SchwartzMap.coeFn_fourierMultiplierCLM_toLp (0 : 𝓢(Euc n, ℂ)) F).mono fun _ hx _ ↦
          by simpa using hx
    rw [eLpNorm_congr_ae (hall.mono fun x hx ↦ by
        rw [tsum_eq_single 0 fun j hj ↦ by simp [hx j hj], show m 0 = σ from rfl, rpow_two_half]),
      eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]; exact hA F) f
  rwa [show (fun z ↦ (∑' j : ℕ, ‖schwartzMultiplier n (m j) f.val z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =
      fun z ↦ ‖schwartzMultiplier n σ f.val z‖ₑ from funext fun z ↦ by
        rw [tsum_eq_single 0 fun j hj ↦ by simp [m, hj], show m 0 = σ from rfl, rpow_two_half],
    eLpNorm_eNorm _ (smooth_aesm (schwartzMultiplier_mem_smoothFunctions n σ f.val))] at hres

/-! ### 4. Periodic Mihlin–Hörmander Multiplier Theorem -/
private theorem exists_mihlin_bound_bump (n N : ℕ) (φ : ContDiffBump (0 : Euc n)) :
    ∃ B : ℝ≥0, ∀ t : ℝ, 0 < t → ∀ k ≤ N, ∀ ξ : Euc n, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun x ↦ (φ (t⁻¹ • x) : ℂ)) ξ‖ ≤ B / ‖ξ‖ ^ k := by
  have hφc : ContDiff ℝ ∞ (fun x : Euc n ↦ (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp φ.contDiff
  choose Bk hBk using fun k : ℕ ↦
    (isCompact_closedBall (0 : Euc n) φ.rOut).exists_bound_of_continuousOn
      (hφc.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨(Finset.range (N + 1)).sup fun k ↦ Real.toNNReal (φ.rOut ^ k * max (Bk k) 0),
    fun t ht k hk ξ hξ ↦ ?_⟩
  by_cases hmem : t⁻¹ • ξ ∈ tsupport (φ : Euc n → ℝ)
  · have htsub : tsupport (φ : Euc n → ℝ) ⊆ closedBall 0 φ.rOut := by
      rw [tsupport, φ.support_eq]; exact closure_minimal ball_subset_closedBall isClosed_closedBall
    have hnorm : t⁻¹ * ‖ξ‖ ≤ φ.rOut := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
        mem_closedBall_zero_iff.1 (htsub hmem)
    rw [congrFun (iteratedFDeriv_comp_const_smul (i := k) t⁻¹ (hφc.of_le (by simp))) ξ,
      norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.2 ht) k)]
    have hle := NNReal.coe_le_coe.2 (Finset.le_sup (f := fun j ↦
      Real.toNNReal (φ.rOut ^ j * max (Bk j) 0)) (Finset.mem_range.2 (by omega : k < N + 1)))
    rw [Real.coe_toNNReal _ (mul_nonneg (pow_nonneg φ.rOut_pos.le k) (le_max_right _ _))] at hle
    exact ((mul_le_mul (pow_le_pow_left₀ (inv_pos.2 ht).le ((le_div_iff₀ (norm_pos_iff.2 hξ)).2
      hnorm) k) ((hBk k _ (htsub hmem)).trans (le_max_left _ _)) (norm_nonneg _)
      (pow_nonneg (div_nonneg φ.rOut_pos.le (norm_nonneg ξ)) k)).trans_eq
      (by rw [div_pow, div_mul_eq_mul_div])).trans (div_le_div_of_nonneg_right hle (by positivity))
  · exact iteratedFDeriv_le_of_ev_zero (by positivity) <| Filter.eventually_of_mem
      (((isClosed_tsupport (φ : Euc n → ℝ)).isOpen_compl.preimage
        (continuous_const_smul t⁻¹)).mem_nhds hmem) fun _ hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx]
/-- **Periodic Mihlin–Hörmander multiplier theorem** (`n < 2 * N`, `1 < p < ∞`). -/
theorem exists_eLpNorm_periodicMihlin_le (n : ℕ) {N : ℕ} (hN : n < 2 * N)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin n) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) → ‖m 0‖ ≤ A →
      ∀ f : smoothFunctions (Fin n),
        eLpNorm (fun z ↦ ∑' k : Fin n → ℤ,
          m (freqVec k) * mFourierCoeff (f : UnitAddTorus (Fin n) → ℂ) k * mFourier k z)
          p volume ≤ C * A * eLpNorm (f : UnitAddTorus (Fin n) → ℂ) p volume := by
  by_cases hn0 : n = 0
  · subst hn0; refine ⟨1, fun {m} _ {A} _ hm0 f ↦ ?_⟩
    rw [show (fun z : Tor 0 ↦ ∑' k : Fin 0 →
        ℤ, m (freqVec k) * mFourierCoeff f.val k * mFourier k z)
        = m 0 • f.val from funext fun z ↦ by
      rw [tsum_eq_single (0 : Fin 0 → ℤ) fun k hk ↦ (hk (Subsingleton.elim k 0)).elim,
        mFourierCoeff_eq_integral_volume, show (fun w : Tor 0 ↦ mFourier (-0) w • f.val w) =
          fun _ ↦ f.val z from funext fun w ↦ by
            rw [neg_zero, mFourier_zero, Subsingleton.elim w z]; simp,
        integral_const, freqVec_zero, mFourier_zero]; simp,
      eLpNorm_const_smul (c := m 0) (f := f.val), ENNReal.coe_one, one_mul]
    exact mul_le_mul_left (by simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal hm0) _
  have := nontrivial_euc hn0
  obtain ⟨C_e, hC_e⟩ := TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := Euc n) (F := ℂ) (by simpa [finrank_euclideanSpace_fin] using hN) hp1 hp_top
  let φ : ContDiffBump (0 : Euc n) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  obtain ⟨Bφ, hBφ⟩ := exists_mihlin_bound_bump n N φ
  refine ⟨C_e * (2 * Bφ) * C_e + 1, fun {m} hm {A} hA hm0 f ↦ ?_⟩; set fc : Tor n → ℂ := f.val
  have hfc_sum := summable_mFourierCoeff f
  have hae_ne0 : ∀ᵐ ξ : Euc n ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
  have hm_bdd (ξ : Euc n) (hξ : ξ ≠ 0) : ‖m ξ‖ ≤ (A : ℝ) := by
    simpa [norm_iteratedFDeriv_zero] using hA 0 (Nat.zero_le N) ξ hξ
  have hne {k : Fin n → ℤ} (hk : k ≠ 0) : freqVec k ≠ 0 :=
    fun h ↦ hk (freqVec_injective n (h.trans (freqVec_zero n).symm))
  have hm_mem : MemLp m ⊤ volume := memLp_top_of_bound (by
    have hr := hm.continuousOn.aestronglyMeasurable (μ := volume)
      isOpen_compl_singleton.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hae_ne0] at hr) A (hae_ne0.mono hm_bdd)
  set m' : Lp ℂ ⊤ volume := hm_mem.toLp m
  let χ : ℕ → 𝓢(Euc n, ℂ) := fun M ↦
    ∑ j ∈ Finset.Ioc (-1 : ℤ) (M : ℤ), φ.littlewoodPaleyPiece (contDiffOn_const (c := (1 : ℂ))) j
  let σ : ℕ → 𝓢(Euc n, ℂ) := fun M ↦ ∑ j ∈ Finset.Ioc (-1 : ℤ) (M : ℤ), φ.littlewoodPaleyPiece hm j
  have hχ_apply (M : ℕ) (ξ : Euc n) :
      χ M ξ = (φ (((2 : ℝ) ^ (M : ℤ))⁻¹ • ξ) : ℂ) - (φ (((2 : ℝ) ^ (-1 : ℤ))⁻¹ • ξ) : ℂ) := by
    simpa [χ, sum_apply, Complex.real_smul] using φ.sum_littlewoodPaleyPiece_Ioc
      (contDiffOn_const (c := (1 : ℂ))) (a := -1) (b := (M : ℤ)) (by omega) ξ
  have hσ_apply (M : ℕ) (ξ : Euc n) : σ M ξ = χ M ξ * m ξ := by
    simpa [σ, hχ_apply M ξ, sum_apply, Complex.real_smul] using
      φ.sum_littlewoodPaleyPiece_Ioc hm (a := -1) (b := (M : ℤ)) (by omega) ξ
  set T₀ : Tor n → ℂ := fun z ↦
    ∑' k : Fin n → ℤ, (if k = 0 then 0 else m (freqVec k)) * mFourierCoeff fc k * mFourier k z
  have hlim (z : Tor n) :
      Tendsto (fun M : ℕ ↦ schwartzMultiplier n (σ M) fc z) atTop (𝓝 (T₀ z)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ (A : ℝ) * ‖mFourierCoeff fc k‖)
      (hfc_sum.mul_left (A : ℝ)) (fun k ↦ ?_) (.of_forall fun M k ↦ ?_)
    · by_cases hk : k = 0
      · subst hk; simp [hσ_apply, hχ_apply]
      · obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * ‖freqVec k‖)
        refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop M₀).mono fun M hM ↦ ?_)
        change (if k = 0 then 0 else m (freqVec k)) * mFourierCoeff fc k * mFourier k z =
          σ M (freqVec k) * mFourierCoeff fc k * mFourier k z
        rw [hσ_apply, hχ_apply, φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
              inv_mul_le_iff₀ (by positivity)]
            have : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
            have := hM₀.le.trans ((Nat.cast_le.2 hM).trans this)
            simpa [φ, zpow_natCast] using by linarith)),
          φ.zero_of_le_dist (by
            rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            norm_num [φ]; linarith [one_le_norm_freqVec_of_ne_zero hk])]; simp [hk]
    · by_cases hk : k = 0
      · subst hk; simp only [freqVec_zero, hσ_apply, hχ_apply, smul_zero, sub_self, zero_mul,
          norm_zero]; positivity
      · rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one, hσ_apply, norm_mul]
        have hχ1 : ‖χ M (freqVec k)‖ ≤ 1 := by
          rw [hχ_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [φ.nonneg (x := ((2 : ℝ) ^ (M : ℤ))⁻¹ • freqVec k),
              φ.le_one (x := ((2 : ℝ) ^ (-1 : ℤ))⁻¹ • freqVec k)],
            by linarith [φ.le_one (x := ((2 : ℝ) ^ (M : ℤ))⁻¹ • freqVec k),
              φ.nonneg (x := ((2 : ℝ) ^ (-1 : ℤ))⁻¹ • freqVec k)]⟩
        exact (mul_le_mul (mul_le_mul hχ1 (hm_bdd _ (hne hk)) (norm_nonneg _) zero_le_one) le_rfl
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT₀_le : eLpNorm T₀ p volume ≤ ↑(C_e * (2 * Bφ) * C_e) * ↑A * eLpNorm fc p volume := by
    have hsm (M) := smooth_aesm (schwartzMultiplier_mem_smoothFunctions n (σ M) fc) (μ := volume)
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hsm T₀
      (aestronglyMeasurable_of_tendsto_ae atTop hsm (.of_forall hlim)) (.of_forall hlim)).trans
      (liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun M ↦
        eLpNorm_schwartzMultiplier_le_of_euclidean n (σ M) hp1.le hp_top (fun F ↦ ?_) f))
    have hχ_mihlin : ∀ k ≤ N, ∀ ξ : Euc n, ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k (χ M : Euc n → ℂ) ξ‖ ≤ ↑(2 * Bφ) / ‖ξ‖ ^ k := fun k hk ξ hξ ↦ by
      have hcd (t : ℝ) : ContDiff ℝ ∞ (fun x : Euc n ↦ (φ (t • x) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul t))
      rw [show (χ M : Euc n → ℂ) = (fun x ↦ (φ (((2 : ℝ) ^ (M : ℤ))⁻¹ • x) : ℂ)) -
            (fun x ↦ (φ (((2 : ℝ) ^ (-1 : ℤ))⁻¹ • x) : ℂ)) from funext (hχ_apply M),
        iteratedFDeriv_sub ((hcd _).of_le (by simp)) ((hcd _).of_le (by simp))]
      refine (norm_sub_le _ _).trans ?_; push_cast; rw [two_mul, add_div]
      linarith [hBφ ((2 : ℝ) ^ (M : ℤ)) (by positivity) k hk ξ hξ,
        hBφ ((2 : ℝ) ^ (-1 : ℤ)) (by positivity) k hk ξ hξ]
    rw [show (σ M).toLp ⊤ volume = (χ M).toLp ⊤ volume • m' from Lp.ext <| by
        filter_upwards [(σ M).coeFn_toLp (p := ⊤) ENNReal.top_ne_zero volume,
          (χ M).coeFn_toLp (p := ⊤) ENNReal.top_ne_zero volume,
          Lp.coeFn_lpSMul (r := ⊤) ((χ M).toLp ⊤ volume) m', hm_mem.coeFn_toLp] with ξ h1 h2 h3 h4
        rw [h1, h3, Pi.smul_apply', h2, h4, smul_eq_mul, hσ_apply],
      ← Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
    exact ((hC_e ((χ M).smooth N).contDiffOn hχ_mihlin _
        ((χ M).coeFn_toLp (p := ⊤) ENNReal.top_ne_zero volume) _).trans
      (mul_le_mul_right (hC_e (hm.of_le (by simp)) hA m' hm_mem.coeFn_toLp F) _)).trans_eq
      (by push_cast; ring)
  rw [show (fun z : Tor n ↦ ∑' k : Fin n → ℤ, m (freqVec k) * mFourierCoeff fc k * mFourier k z) =
      T₀ + fun _ ↦ m 0 * mFourierCoeff fc 0 from funext fun z ↦ by
    have hsum0 : Summable fun k : Fin n → ℤ ↦
        (if k = 0 then 0 else m (freqVec k)) * mFourierCoeff fc k * mFourier k z :=
      Summable.of_norm ((hfc_sum.mul_left (A : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun k ↦ by
          by_cases hk : k = 0
          · simp only [hk, ↓reduceIte, zero_mul, norm_zero]; positivity
          · rw [ite_eq_right_iff.2 fun h ↦ (hk h).elim, norm_mul, norm_mul, norm_mFourier_apply,
              mul_one]; exact mul_le_mul_of_nonneg_right (hm_bdd _ (hne hk)) (norm_nonneg _))
    rw [tsum_congr fun k ↦ show m (freqVec k) * mFourierCoeff fc k * mFourier k z =
          (if k = 0 then 0 else m (freqVec k)) * mFourierCoeff fc k * mFourier k z +
            if k = 0 then m 0 * mFourierCoeff fc 0 else 0 by
          by_cases hk : k = 0 <;> simp [hk, mFourier_zero],
      hsum0.tsum_add (hasSum_ite_eq (0 : Fin n → ℤ) _).summable, tsum_ite_eq]; rfl]
  have h0_le : eLpNorm (fun _ : Tor n ↦ m 0 * mFourierCoeff fc 0) p volume ≤
      ↑A * eLpNorm fc p volume := by
    rw [eLpNorm_const _ (zero_lt_one.trans hp1).ne' (IsProbabilityMeasure.ne_zero volume),
      measure_univ, ENNReal.one_rpow, mul_one, eNorm_mul]
    exact mul_le_mul' (by simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal hm0)
      ((by rw [eLpNorm_one_eq_lintegral_eNorm (smooth_aesm f.property),
        ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_of_mem_smoothFunctions f.property),
        ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_mFourierCoeff_le_integral_norm fc 0) :
        ‖mFourierCoeff fc 0‖ₑ ≤ eLpNorm fc 1 volume).trans
          (eLpNorm_le_eLpNorm_of_exponent_le hp1.le))
  exact ((eLpNorm_add_le hp1.le).trans (add_le_add hT₀_le h0_le)).trans_eq (by push_cast; ring)

/-! ### 5. Periodic Inhomogeneous Littlewood–Paley Theory -/
/-- Canonical smooth radial bump function supported in `ball 0 2` and equal to `1` on
`closedBall 0 1`, used to build the periodic inhomogeneous Littlewood–Paley decomposition. -/
def lpBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
theorem lpBump_def (n : ℕ) : lpBump n = ⟨1, 2, one_pos, one_lt_two⟩ := by rfl
@[simp] theorem lpBump_rIn (n : ℕ) : (lpBump n).rIn = 1 := by rfl
@[simp] theorem lpBump_rOut (n : ℕ) : (lpBump n).rOut = 2 := by rfl
/-- The `j`-th inhomogeneous Littlewood–Paley symbol `ψ_j` as a complex Schwartz function. -/
def lpPieceSym (n j : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (((lpBump n).hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((lpBump n).contDiff_inhomogeneousLittlewoodPaley j))
@[simp] theorem lpPieceSym_apply (n j : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lpPieceSym n j ξ = ((lpBump n).inhomogeneousLittlewoodPaley j ξ : ℂ) := by rfl
/-- The `M`-th low-pass Littlewood–Paley partial-sum symbol `Φ_M = ∑_{j ≤ M} ψ_j`. -/
def lpPartialSym (n M : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ j ∈ Finset.range (M + 1), lpPieceSym n j
theorem lpPartialSym_def (n M : ℕ) :
    lpPartialSym n M = ∑ j ∈ Finset.range (M + 1), lpPieceSym n j := by rfl
@[simp] theorem lpPartialSym_apply (n M : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    lpPartialSym n M ξ = ((lpBump n) (((2 : ℝ) ^ M)⁻¹ • ξ) : ℂ) := by
  simp [lpPartialSym_def, sum_apply, ← Complex.ofReal_sum,
    (lpBump n).sum_inhomogeneousLittlewoodPaley_range]
/-- The `j`-th periodic inhomogeneous Littlewood–Paley block `Δ_j f`. -/
def lpBlock (n j : ℕ) (f : UnitAddTorus (Fin n) → ℂ) : UnitAddTorus (Fin n) → ℂ :=
  schwartzMultiplier n (lpPieceSym n j) f
theorem lpBlock_def (n j : ℕ) (f : UnitAddTorus (Fin n) → ℂ) :
    lpBlock n j f = schwartzMultiplier n (lpPieceSym n j) f := by rfl
theorem lpBlock_mem_smoothFunctions (n j : ℕ) (f : UnitAddTorus (Fin n) → ℂ) :
    lpBlock n j f ∈ smoothFunctions (Fin n) := schwartzMultiplier_mem_smoothFunctions n _ f
@[simp] theorem mFourierCoeff_lpBlock (n j : ℕ) (f : UnitAddTorus (Fin n) → ℂ) (k : Fin n → ℤ) :
    mFourierCoeff (lpBlock n j f) k = lpPieceSym n j (freqVec k) * mFourierCoeff f k :=
  mFourierCoeff_schwartzMultiplier n (lpPieceSym n j) f k
/-- The `M`-th periodic Littlewood–Paley partial sum `S_M f = ∑_{j ≤ M} Δ_j f`. -/
def lpPartial (n M : ℕ) (f : UnitAddTorus (Fin n) → ℂ) : UnitAddTorus (Fin n) → ℂ :=
  schwartzMultiplier n (lpPartialSym n M) f
theorem lpPartial_def (n M : ℕ) (f : UnitAddTorus (Fin n) → ℂ) :
    lpPartial n M f = schwartzMultiplier n (lpPartialSym n M) f := by rfl
theorem lpPartial_mem_smoothFunctions (n M : ℕ) (f : UnitAddTorus (Fin n) → ℂ) :
    lpPartial n M f ∈ smoothFunctions (Fin n) := schwartzMultiplier_mem_smoothFunctions n _ f
@[simp] theorem mFourierCoeff_lpPartial (n M : ℕ) (f : UnitAddTorus (Fin n) → ℂ) (k : Fin n → ℤ) :
    mFourierCoeff (lpPartial n M f) k = lpPartialSym n M (freqVec k) * mFourierCoeff f k :=
  mFourierCoeff_schwartzMultiplier n (lpPartialSym n M) f k
/-- The partial sum `lpPartial n M f` equals `∑_{j ≤ M} lpBlock n j f`. -/
theorem sum_lpBlock_range (n M : ℕ) (f : UnitAddTorus (Fin n) → ℂ) :
    ∑ j ∈ Finset.range (M + 1), lpBlock n j f = lpPartial n M f :=
  (schwartzMultiplier_symbol_sum n (Finset.range (M + 1)) (lpPieceSym n) f).symm
/-- Low-frequency vanishing of `lpBlock n (j + 1) f` for `‖freqVec k‖ ≤ 2 ^ j`. -/
theorem mFourierCoeff_lpBlock_eq_zero_of_lt (n j : ℕ) (f : UnitAddTorus (Fin n) → ℂ)
    {k : Fin n → ℤ} (hk : ‖freqVec k‖ ≤ (2 : ℝ) ^ j) : mFourierCoeff (lpBlock n (j + 1) f) k = 0 :=
  by simp [(lpBump n).inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (by simpa using hk)]
/-- High-frequency vanishing of `lpBlock n j f` for `2 ^ (j + 1) ≤ ‖freqVec k‖`. -/
theorem mFourierCoeff_lpBlock_eq_zero_of_gt (n j : ℕ) (f : UnitAddTorus (Fin n) → ℂ)
    {k : Fin n → ℤ} (hk : (2 : ℝ) ^ (j + 1) ≤ ‖freqVec k‖) : mFourierCoeff (lpBlock n j f) k = 0 :=
  by simp [(lpBump n).inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (by
    simpa [lpBump_rOut, pow_succ] using hk)]
/-- High-frequency vanishing of `lpPartial n M f` for `2 ^ (M + 1) ≤ ‖freqVec k‖`. -/
theorem mFourierCoeff_lpPartial_eq_zero_of_gt (n M : ℕ) (f : UnitAddTorus (Fin n) → ℂ)
    {k : Fin n → ℤ} (hk : (2 : ℝ) ^ (M + 1) ≤ ‖freqVec k‖) :
    mFourierCoeff (lpPartial n M f) k = 0 := by
  simp [mFourierCoeff_lpPartial, (lpBump n).zero_of_le_dist (show (lpBump n).rOut ≤
    dist (((2 : ℝ) ^ M)⁻¹ • freqVec k) 0 by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), lpBump_rOut,
        le_inv_mul_iff₀ (by positivity)]; simpa [pow_succ, mul_comm] using hk)]
/-- Smooth periodic functions are reconstructed uniformly by `lpPartial n M f`. -/
theorem tendsto_lpPartial_smooth (n : ℕ) (f : smoothFunctions (Fin n)) :
    TendstoUniformly (fun M ↦ lpPartial n M (f : UnitAddTorus (Fin n) → ℂ))
      (f : UnitAddTorus (Fin n) → ℂ) atTop := by
  set fc : Tor n → ℂ := f.val; set φ := lpBump n; have hsum := summable_mFourierCoeff f
  have herr : Tendsto (fun M ↦
      ∑' k : Fin n → ℤ, (1 - φ (((2 : ℝ) ^ M)⁻¹ • freqVec k)) * ‖mFourierCoeff fc k‖)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑' _k : Fin n → ℤ, (0 : ℝ) from tsum_zero.symm]
    refine tendsto_tsum_of_dominated_convergence hsum (fun k ↦ ?_) (.of_forall fun M k ↦ ?_)
    · obtain ⟨M₀, hM₀⟩ := exists_nat_gt ‖freqVec k‖
      refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop M₀).mono fun M hM ↦ ?_)
      simp [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show ‖((2 : ℝ) ^ M)⁻¹ • freqVec k‖ ≤
        φ.rIn by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀
          (by positivity), lpBump_rIn, mul_one]; exact hM₀.le.trans ((Nat.cast_le.2 hM).trans
            (by exact_mod_cast (Nat.lt_two_pow_self).le))))]
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.2 φ.le_one) (norm_nonneg _))]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 φ.nonneg)
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [(tendsto_order.1 herr).2 ε hε] with M hM z
  have hs0 : HasSum (fun k : Fin n → ℤ ↦ mFourierCoeff fc k * mFourier k z) (fc z) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      Pi.hasSum.1 (hasSum_mFourierCoeff_smul_mFourier f.property) z
  have hterm (k : Fin n → ℤ) :
      ‖(1 - lpPartialSym n M (freqVec k)) * mFourierCoeff fc k * mFourier k z‖ =
        (1 - φ (((2 : ℝ) ^ M)⁻¹ • freqVec k)) * ‖mFourierCoeff fc k‖ := by
    rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one, lpPartialSym_apply, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 φ.le_one)]
  rw [dist_eq_norm, lpPartial_def, schwartzMultiplier_def, ← hs0.tsum_eq,
    ← hs0.summable.tsum_sub (Summable.of_norm ((summable_norm_schwartz_mul_mFourierCoeff n
      (lpPartialSym n M) fc).congr fun k ↦ by
        rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one, norm_mul])),
    tsum_congr fun k ↦ show mFourierCoeff fc k * mFourier k z - lpPartialSym n M (freqVec k) *
      mFourierCoeff fc k * mFourier k z = (1 - lpPartialSym n M (freqVec k)) *
        mFourierCoeff fc k * mFourier k z by ring]
  exact ((norm_tsum_le_tsum_norm ((hsum.of_nonneg_of_le (fun _ ↦ mul_nonneg (sub_nonneg.2 φ.le_one)
    (norm_nonneg _)) fun _ ↦ mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 φ.nonneg)).congr
      fun k ↦ (hterm k).symm)).trans_eq (tsum_congr hterm)).trans_lt hM
private theorem exists_lpPartial_enorm_le_maximal (n : ℕ) :
    ∃ C₁ C₂ : ℝ≥0, ∀ (f : smoothFunctions (Fin n)) {x : Euc n}, x ∈ stdDom n → ∀ M : ℕ,
      ‖lpPartial n M f.val (eucToTorus x)‖ₑ ≤
        C₁ * TauCeti.maximalFunction volume ((eucBox n 2).indicator fun w ↦ f.val
            (eucToTorus w)) x +
          C₂ * eLpNorm f.val 1 volume := by
  set K₀ : 𝓢(Euc n, ℂ) := 𝓕⁻ (lpPartialSym n 0); set D := stdDom n
  have hDm : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet _
  obtain ⟨B, hB0, hB⟩ := exists_one_add_norm_pow_mul_norm_le K₀ (n + 1)
  refine ⟨(ENNReal.ofReal (B * (2 : ℝ) ^ (n + 1) * 2) * volume (ball (0 : Euc n) 1)).toNNReal,
    (ENNReal.ofReal (B * (2 * (1 + Real.sqrt n)) ^ (n + 1) *
      ∑' k : Fin n → ℤ, ((1 + ‖k‖) ^ (n + 1))⁻¹)).toNNReal, fun f {x} hx M ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne),
    ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  set R : ℝ := (2 : ℝ) ^ M; have hRpos : 0 < R := by positivity
  set F₂ : Euc n → ℂ := (eucBox n 2).indicator fun w ↦ f.val (eucToTorus w)
  have hF₂_meas : Measurable F₂ := ((continuous_of_mem_smoothFunctions f.property).comp
    (continuous_eucToTorus n)).measurable.indicator (measurableSet_eucBox n 2)
  have hstart : ‖lpPartial n M f.val (eucToTorus x)‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (R ^ n * ‖K₀ (R • y)‖) * ‖f.val (eucToTorus (x - y))‖ₑ := by
    refine (congrArg (‖·‖ₑ) (schwartzMultiplier_eq_integral n (lpPartialSym n M)
      (integrable_of_mem_smoothFunctions f.property) x.ofLp)).le.trans
        ((eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ ?_))
    rw [show (lpPartialSym n M : Euc n → ℂ) = fun ξ ↦ (lpPartialSym n 0 : Euc n → ℂ)
        (((2 : ℝ) ^ M)⁻¹ • ξ) from funext fun _ ↦ by simp, TauCeti.fourierInv_comp_smul,
      finrank_euclideanSpace_fin, inv_pow, abs_of_pos (by positivity), inv_inv, inv_inv,
      ← SchwartzMap.fourierInv_coe, eNorm_mul, ← ofReal_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; rfl
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : Euc n)) (ε := 1))] at hstart
  refine hstart.trans (add_le_add ?_ ?_)
  · let A : ℕ → Set (Euc n)
      | 0 => ball 0 R⁻¹ | j + 1 => ball 0 ((2 : ℝ) ^ (j + 1) * R⁻¹) \ ball 0 ((2 : ℝ) ^ j * R⁻¹)
    have huniv : (Set.univ : Set (Euc n)) = ⋃ k : ℕ, A k := (Set.eq_univ_of_forall fun y ↦
      Set.mem_iUnion.2 <| by
        by_cases hy0 : ‖y‖ < R⁻¹
        · exact ⟨0, mem_ball_zero_iff.2 hy0⟩
        · have hex : ∃ k : ℕ, ‖y‖ < (2 : ℝ) ^ k * R⁻¹ :=
            (pow_unbounded_of_one_lt (‖y‖ * R) one_lt_two).imp fun _ hk ↦
              (lt_mul_inv_iff₀ hRpos).2 hk
          classical
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
            (show Nat.find hex ≠ 0 from fun h0 ↦ hy0 (by simpa [h0] using Nat.find_spec hex))
          exact ⟨j + 1, mem_ball_zero_iff.2 (by simpa [hj] using Nat.find_spec hex), fun hm ↦
            Nat.find_min hex (by omega : j < Nat.find hex) (mem_ball_zero_iff.1 hm)⟩).symm
    have hshell (k : ℕ) : ∫⁻ y in A k, ENNReal.ofReal (R ^ n * ‖K₀ (R • y)‖) * ‖F₂ (x - y)‖ₑ ≤
        ENNReal.ofReal (B * (2 : ℝ) ^ (n + 1)) * (2⁻¹ : ℝ≥0∞) ^ k *
          volume (ball (0 : Euc n) 1) * TauCeti.maximalFunction volume F₂ x := by
      have hK_k (y : Euc n) (hy : y ∈ A k) :
          ‖K₀ (R • y)‖ ≤ B * (2 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ k) ^ (n + 1) := by
        have hlow : (2 : ℝ) ^ k ≤ 2 * (1 + ‖R • y‖) := by
          rcases k with _ | j
          · linarith [norm_nonneg (R • y)]
          · have := mul_le_mul_of_nonneg_left (not_lt.1 (by simpa [A, mem_ball_zero_iff] using hy.2)
              : (2 : ℝ) ^ j * R⁻¹ ≤ ‖y‖) hRpos.le
            rw [mul_left_comm, mul_inv_cancel₀ hRpos.ne', mul_one] at this
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRpos, pow_succ]; linarith
        refine (le_div_iff₀ (by positivity)).2 ?_
        have hp := pow_le_pow_left₀ (by positivity) hlow (n + 1); rw [mul_pow] at hp
        exact ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (by ring)).trans
          ((mul_le_mul_of_nonneg_left (hB _) (by positivity)).trans_eq (mul_comm _ _))
      have hch := (Measure.measurePreserving_sub_left (volume : Measure (Euc n))
        x).setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding
        (fun w ↦ ‖F₂ w‖ₑ) (ball x ((2 : ℝ) ^ k * R⁻¹))
      rw [show (fun y : Euc n ↦ x - y) ⁻¹' ball x ((2 : ℝ) ^ k * R⁻¹) =
          ball 0 ((2 : ℝ) ^ k * R⁻¹) from by ext y; simp [mem_ball, dist_eq_norm]] at hch
      have hAm : MeasurableSet (A k) := match k with
        | 0 => measurableSet_ball | _ + 1 => measurableSet_ball.diff measurableSet_ball
      have hAsub : A k ⊆ ball 0 ((2 : ℝ) ^ k * R⁻¹) := match k with
        | 0 => by simp [A] | _ + 1 => Set.sdiff_subset
      refine (((setLIntegral_mono_ae' hAm (.of_forall fun y hy ↦ mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hK_k y hy) (by positivity)))
        _)).trans_eq (lintegral_const_mul _ (hF₂_meas.comp (measurable_const.sub
          measurable_id)).eNorm)).trans (mul_le_mul_right ((lintegral_mono_set hAsub).trans
        (hch.trans_le ((TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
          measure_ball_lt_top.ne).trans_eq (by
            rw [Measure.addHaar_ball_of_pos volume x (by positivity),
              finrank_euclideanSpace_fin])))) _)).trans_eq ?_
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← show ENNReal.ofReal (B * (2 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ k) =
          ENNReal.ofReal (B * (2 : ℝ) ^ (n + 1)) * (2⁻¹ : ℝ≥0∞) ^ k by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
      congr 3; rw [mul_pow, inv_pow, pow_succ ((2 : ℝ) ^ k), inv_pow]; field_simp [hRpos.ne']
    refine (((setLIntegral_congr_fun measurableSet_ball
      (g := fun y ↦ ENNReal.ofReal (R ^ n * ‖K₀ (R • y)‖) * ‖F₂ (x - y)‖ₑ) fun y hy ↦ by
      have hxy : x - y ∈ eucBox n 2 := fun i ↦ by
        have hyi : |y.ofLp i| < 1 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y i).trans_lt (mem_ball_zero_iff.1 hy)
        have hxi := (mem_stdDom_iff x).1 hx i; simp only [PiLp.sub_apply, mem_Ico] at hxi ⊢
        exact ⟨by push_cast; linarith [(abs_lt.1 hyi).2], by push_cast; linarith [(abs_lt.1 hyi).1]⟩
      simp [F₂, hxy]).le.trans ((setLIntegral_le_lintegral _ _).trans_eq (by
        rw [← setLIntegral_univ, huniv]))).trans
      ((lintegral_iUnion_le A _).trans (tsum_le_tsum hshell))).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      ENNReal.tsum_geometric, show (1 - (2⁻¹ : ℝ≥0∞))⁻¹ = ENNReal.ofReal 2 by
        rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from ENNReal.sub_eq_of_eq_add (by norm_num) (by
          rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]), inv_inv]; norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
  · have htail_pt (y : Euc n) (hy : y ∈ (ball (0 : Euc n) 1)ᶜ) :
        R ^ n * ‖K₀ (R • y)‖ ≤ B * (2 : ℝ) ^ (n + 1) / (1 + ‖y‖) ^ (n + 1) := by
      have hy1 : 1 ≤ ‖y‖ := not_lt.1 (by simpa [mem_ball_zero_iff] using hy)
      have hK_y : ‖K₀ (R • y)‖ ≤ B / (R * ‖y‖) ^ (n + 1) := (le_div_iff₀ (by positivity)).2 <| by
        rw [mul_comm]; exact (mul_le_mul_of_nonneg_right (by
          gcongr; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]; linarith)
            (norm_nonneg _)).trans (hB _)
      have hR1 : (1 : ℝ) ≤ R := one_le_pow₀ one_le_two
      have h2y := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖y‖ ≤ 2 * ‖y‖) (n + 1)
      refine (((mul_le_mul_of_nonneg_left hK_y (by positivity)).trans_eq (by
        rw [mul_pow, pow_succ R]; field_simp [hRpos.ne'] :
        R ^ n * (B / (R * ‖y‖) ^ (n + 1)) = B / (R * ‖y‖ ^ (n + 1)))).trans (by
          gcongr : B / (R * ‖y‖ ^ (n + 1)) ≤ B / (1 * ‖y‖ ^ (n + 1)))).trans ?_
      rw [mul_pow] at h2y; rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left h2y hB0).trans_eq (by ring)
    have hlat_sum : Summable fun k : Fin n → ℤ ↦ ((1 + ‖k‖) ^ (n + 1))⁻¹ :=
      TauCeti.summable_pi_int_one_add_norm_pow_inv (d := Fin n) (r := n + 1) (by simp)
    have hm_fx : Measurable (fun u : Euc n ↦ ‖f.val (eucToTorus (x - u))‖ₑ) :=
      ((continuous_of_mem_smoothFunctions f.property).comp ((continuous_eucToTorus n).comp
        (continuous_const.sub continuous_id))).eNorm.measurable
    refine ((setLIntegral_mono_ae' measurableSet_ball.compl (.of_forall fun y hy ↦
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (htail_pt y hy)) _)).trans
      (setLIntegral_le_lintegral _ _)).trans ?_
    rw [lintegral_eq_tsum_stdDom n, ← (freqVecLatticeEquiv n).toEquiv.tsum_eq]
    have htri (u : Euc n) (hu : u ∈ D) (k : Fin n → ℤ) :
        1 + ‖k‖ ≤ (1 + Real.sqrt n) * (1 + ‖u + freqVec k‖) := by
      have : ‖freqVec k‖ ≤ ‖u + freqVec k‖ + ‖u‖ := by simpa using norm_sub_le (u + freqVec k) u
      have : ‖u‖ ≤ Real.sqrt n := by
        rw [Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_le_sum fun i _ ↦ (show ‖u.ofLp i‖ ^ 2 ≤ (1 : ℝ) by
          have hi := (mem_stdDom_iff u).1 hu i; rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
          nlinarith [hi.1, hi.2])).trans_eq (by simp)
      have := norm_le_norm_freqVec k; nlinarith [norm_nonneg (u + freqVec k), Real.sqrt_nonneg n]
    refine ((tsum_congr fun k ↦ setLIntegral_congr_fun hDm fun u _ ↦ by
      rw [show x - (u + ((freqVecLatticeEquiv n).toEquiv k : stdLattice n) : Euc n) =
          (x - u) + ((-freqVecLatticeEquiv n k : stdLattice n) : Euc n) by
            simp only [LinearEquiv.coe_toEquiv, Submodule.coe_neg]; abel,
        eucToTorus_add_lattice, LinearEquiv.coe_toEquiv, coe_freqVecLatticeEquiv]).le.trans
      (tsum_le_tsum fun k : Fin n → ℤ ↦ (setLIntegral_mono_ae' hDm (.of_forall fun u hu ↦
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (show B * (2 : ℝ) ^ (n + 1) /
            (1 + ‖u + freqVec k‖) ^ (n + 1) ≤
            B * (2 * (1 + Real.sqrt n)) ^ (n + 1) * ((1 + ‖k‖) ^ (n + 1))⁻¹ by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          have hp := pow_le_pow_left₀ (by positivity) (htri u hu k) (n + 1); rw [mul_pow] at hp
          exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by rw [mul_pow]; ring))) _
        )).trans_eq (lintegral_const_mul _ hm_fx))).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (hlat_sum.mul_left _), tsum_mul_left, show ∫⁻ u in D, ‖f.val (eucToTorus (x - u))‖ₑ =
        eLpNorm f.val 1 volume by
          rw [show (fun u : Euc n ↦ ‖f.val (eucToTorus (x - u))‖ₑ) =
              fun u ↦ ‖f.val (eucToTorus x - eucToTorus u)‖ₑ from funext fun u ↦
                congrArg (fun z ↦ ‖f.val z‖ₑ) (funext fun i ↦ by simp [eucToTorus]),
            setLIntegral_stdDom n (fun z ↦ ‖f.val (eucToTorus x - z)‖ₑ),
            lintegral_sub_left_eq_self (fun z ↦ ‖f.val z‖ₑ) (eucToTorus x),
            eLpNorm_one_eq_lintegral_eNorm (smooth_aesm f.property)]]
/-- **Uniform dyadic maximal bound for Littlewood–Paley partial sums**: for `1 < r ≤ ∞` and all
`n : ℕ`, `‖sup_M |S_M f|‖_r ≤ C ‖f‖_r`. -/
theorem exists_eLpNorm_iSup_lpPartial_le (n : ℕ) {r : ℝ≥0∞} (hr : 1 < r) :
    ∃ C : ℝ≥0, ∀ f : smoothFunctions (Fin n),
      eLpNorm (fun z ↦ ⨆ M : ℕ, ‖lpPartial n M (f : UnitAddTorus (Fin n) → ℂ) z‖ₑ) r volume ≤
        C * eLpNorm (f : UnitAddTorus (Fin n) → ℂ) r volume := by
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · set K₀ : 𝓢(Euc n, ℂ) := 𝓕⁻ (lpPartialSym n 0); set L₁ := eLpNorm (K₀ : Euc n → ℂ) 1 volume
    refine ⟨L₁.toNNReal, fun f ↦ ?_⟩; set fc : Tor n → ℂ := f.val
    rw [ENNReal.coe_toNNReal (K₀.memLp 1 one_ne_zero volume).eLpNorm_lt_top.ne, eLpNorm_exponent_top
      (Measurable.iSup fun M ↦ smooth_enorm_m (lpPartial_mem_smoothFunctions n M fc)
        ).aestronglyMeasurable, eLpNorm_exponent_top (smooth_aesm f.property)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_all_iff.2 fun M ↦ ?_).mono fun z hz ↦ by
      simpa [eNorm_eq_self] using iSup_le hz)
    have hM := eLpNorm_schwartzMultiplier_le n (lpPartialSym n M) fc le_top
    have hm1 (N : ℕ) : eLpNorm (𝓕⁻ (lpPartialSym n N : Euc n → ℂ)) 1 volume =
        ENNReal.ofReal (∫ y, ‖𝓕⁻ (lpPartialSym n N : Euc n → ℂ) y‖) := by
      rw [← SchwartzMap.fourierInv_coe, eLpNorm_one_eq_lintegral_eNorm
        (𝓕⁻ (lpPartialSym n N)).continuous.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (𝓕⁻ (lpPartialSym n N)).integrable]
    rw [← lpPartial_def, show eLpNorm (𝓕⁻ (lpPartialSym n M : Euc n → ℂ)) 1 volume = L₁ by
        rw [hm1 M, show (lpPartialSym n M : Euc n → ℂ) = fun ξ ↦ (lpPartialSym n 0 : Euc n → ℂ)
            (((2 : ℝ) ^ M)⁻¹ • ξ) from funext fun _ ↦ by simp,
          TauCeti.integral_norm_fourierInv_comp_smul _ (by positivity), ← hm1 0]
        simp [L₁, K₀, SchwartzMap.fourierInv_coe],
      eLpNorm_exponent_top (smooth_aesm (lpPartial_mem_smoothFunctions n M fc)),
      eLpNorm_exponent_top (smooth_aesm f.property)] at hM
    exact (ae_le_eLpNormEssSup (f := lpPartial n M fc) (μ := volume)).mono fun z hz ↦ hz.trans hM
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'; set q := r.toReal; set D := stdDom n
  have hDm : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet _
  have hvolD : (volume : Measure (Euc n)) D = 1 :=
    (setLIntegral_one D).symm.trans ((setLIntegral_stdDom n fun _ ↦ 1).trans (by simp))
  obtain ⟨C₁, C₂, hpt⟩ := exists_lpPartial_enorm_le_maximal n
  set C_hl : ℝ≥0∞ :=
    (ENNReal.ofReal (2 * q * (2 : ℝ) ^ (q - 1) / (q - 1)) * (4 : ℝ≥0∞) ^ n) ^ (1 / q)
  refine ⟨(C₁ * C_hl * ((2 * 2 : ℕ) ^ n : ℝ≥0∞) ^ (1 / q) + C₂).toNNReal, fun f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  set fc : Tor n → ℂ := f.val; set F₂ : Euc n → ℂ :=
      (eucBox n 2).indicator fun w ↦ fc (eucToTorus w)
  set S : Tor n → ℝ≥0∞ := fun z ↦ ⨆ M : ℕ, ‖lpPartial n M fc z‖ₑ
  have hstep1 : eLpNorm S r volume ≤ eLpNorm (fun x ↦ C₁ * TauCeti.maximalFunction volume F₂ x +
      C₂ * eLpNorm fc 1 volume) r (volume.restrict D) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top (Measurable.iSup fun M ↦ smooth_enorm_m
        (lpPartial_mem_smoothFunctions n M fc)).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top
        (((TauCeti.measurable_maximalFunction volume F₂).const_mul _).add_const
          _).aestronglyMeasurable]
    simp only [eNorm_eq_self]; rw [← setLIntegral_stdDom n fun z ↦ (S z) ^ q]
    exact ENNReal.rpow_le_rpow (setLIntegral_mono_ae' hDm (.of_forall fun x hx ↦
      ENNReal.rpow_le_rpow (iSup_le (hpt f hx)) (ENNReal.toReal_pos hr0 hr_top).le)) (by positivity)
  have hmulC₁ : eLpNorm (fun x ↦ (C₁ : ℝ≥0∞) * TauCeti.maximalFunction volume F₂ x) r volume ≤
      C₁ * eLpNorm (TauCeti.maximalFunction volume F₂) r volume := by
    simpa [ENNReal.smul_def, smul_eq_mul] using eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
      (c := C₁) ((TauCeti.measurable_maximalFunction volume F₂).const_mul _).aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [eNorm_eq_self]) r
  have hHL : eLpNorm (TauCeti.maximalFunction volume F₂) r volume ≤ C_hl * eLpNorm F₂ r volume := by
    simpa [F₂, Function.comp_def, C_hl, q, finrank_euclideanSpace_fin,
      TauCeti.maximalFunctionConst_def] using TauCeti.eLpNorm_maximalFunction_le volume
      (((continuous_of_mem_smoothFunctions f.property).comp
          (continuous_eucToTorus n)).measurable.indicator
        (measurableSet_eucBox n 2)).aestronglyMeasurable.eNorm hr hr_top
  refine (hstep1.trans ((eLpNorm_add_le hr.le).trans <| add_le_add
    (((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hmulC₁).trans
      (mul_le_mul_right hHL _))
    ((by rw [eLpNorm_const _ hr0 fun h0 ↦ by
        have : (volume.restrict D) Set.univ = 1 := by rw [Measure.restrict_apply_univ, hvolD]
        rw [h0] at this; simp at this, eNorm_eq_self, Measure.restrict_apply_univ, hvolD,
        ENNReal.one_rpow, mul_one] : eLpNorm (fun _ : Euc n ↦ (C₂ : ℝ≥0∞) * eLpNorm fc 1 volume) r
          (volume.restrict D) = C₂ * eLpNorm fc 1 volume).le.trans
      (mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le hr.le) C₂)))).trans_eq ?_
  rw [eLpNorm_indicator_eucBox_eucToTorus n 2 (smooth_aesm f.property) hr0 hr_top]; ring
/-- **Uniform dyadic maximal bound for Littlewood–Paley blocks**: for `1 < r ≤ ∞` and all
`n : ℕ`, `‖sup_j |Δ_j f|‖_r ≤ C ‖f‖_r`. -/
theorem exists_eLpNorm_iSup_lpBlock_le (n : ℕ) {r : ℝ≥0∞} (hr : 1 < r) :
    ∃ C : ℝ≥0, ∀ f : smoothFunctions (Fin n),
      eLpNorm (fun z ↦ ⨆ j : ℕ, ‖lpBlock n j (f : UnitAddTorus (Fin n) → ℂ) z‖ₑ) r volume ≤
        C * eLpNorm (f : UnitAddTorus (Fin n) → ℂ) r volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_iSup_lpPartial_le n hr
  refine ⟨2 * C, fun f ↦ ?_⟩; set fc : Tor n → ℂ := f.val
  have h1 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (μ := volume) (c := (2 : ℝ≥0))
    (g := fun z ↦ ⨆ M : ℕ, ‖lpPartial n M fc z‖ₑ) (Measurable.iSup fun j ↦ smooth_enorm_m
      (lpBlock_mem_smoothFunctions n j fc)).aestronglyMeasurable (.of_forall fun z ↦ by
        simp only [eNorm_eq_self, ENNReal.coe_ofNat]; refine iSup_le fun j ↦ match j with
        | 0 => by
          rw [show lpBlock n 0 fc z = lpPartial n 0 fc z by
            simpa using congrFun (sum_lpBlock_range n 0 fc) z, two_mul]
          exact (le_iSup (fun M ↦ ‖lpPartial n M fc z‖ₑ) 0).trans le_self_add
        | j + 1 => by
          have hs := sum_lpBlock_range n (j + 1) fc
          rw [Finset.sum_range_succ, sum_lpBlock_range] at hs
          rw [show lpBlock n (j + 1) fc z = lpPartial n (j + 1) fc z - lpPartial n j fc z from
            eq_sub_of_add_eq' (congrFun hs z), two_mul]
          exact eNorm_sub_le.trans (add_le_add (le_iSup (fun M ↦ ‖lpPartial n M fc z‖ₑ) (j + 1))
            (le_iSup (fun M ↦ ‖lpPartial n M fc z‖ₑ) j))) r
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_ofNat] at h1
  exact (h1.trans (mul_le_mul_right (hC f) 2)).trans_eq (by push_cast; ring)
/-- **Periodic Littlewood–Paley square function estimate**: for `1 < p < ∞` and all `n : ℕ`,
`‖(∑_j |Δ_j f|²)^{1/2}‖_p ≤ C ‖f‖_p`. -/
theorem exists_eLpNorm_lpSquare_le (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : smoothFunctions (Fin n),
      eLpNorm (fun z ↦ (∑' j : ℕ, ‖lpBlock n j (f : UnitAddTorus (Fin n) → ℂ) z‖ₑ ^ 2) ^
        (2⁻¹ : ℝ)) p volume ≤ C * eLpNorm (f : UnitAddTorus (Fin n) → ℂ) p volume := by
  by_cases hn0 : n = 0
  · subst hn0; refine ⟨1, fun f ↦ ?_⟩
    have h0 : lpBlock 0 0 f.val = f.val :=
      smooth_eq_of_mFourierCoeff_eq (lpBlock_mem_smoothFunctions 0 0 f.val) f.property fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        rw [mFourierCoeff_lpBlock, freqVec_zero, lpPieceSym_apply,
          (lpBump 0).inhomogeneousLittlewoodPaley_zero,
          (lpBump 0).one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by simp))]; simp
    have hs (j : ℕ) : lpBlock 0 (j + 1) f.val = 0 :=
      smooth_eq_of_mFourierCoeff_eq (lpBlock_mem_smoothFunctions 0 (j + 1) f.val)
        (Submodule.zero_mem _) fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        rw [mFourierCoeff_lpBlock_eq_zero_of_lt 0 j f.val (by
          rw [freqVec_zero, norm_zero]; positivity)]; simp [mFourierCoeff]
    rw [show (fun z : Tor 0 ↦ (∑' j : ℕ, ‖lpBlock 0 j f.val z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) =
        fun z ↦ ‖f.val z‖ₑ from funext fun z ↦ by
          rw [tsum_eq_single 0 (fun j hj ↦ by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj; simp [hs]), h0, rpow_two_half],
      eLpNorm_eNorm _ (smooth_aesm f.property), ENNReal.coe_one, one_mul]
  have := nontrivial_euc hn0
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le
    (V := Euc n) (F := ℂ) (lpBump n) hp1 hp_top
  exact ⟨C, fun f ↦ eLpNorm_sqFun_schwartzMultiplier_le_of_euclidean n (lpPieceSym n) hp1.le hp_top
    (fun F ↦ hC (fun j ↦ (lpPieceSym n j).toLp ⊤ volume)
      (fun j ↦ (lpPieceSym n j).coeFn_toLp (p := ⊤) ENNReal.top_ne_zero volume) F) f⟩

/-! ### 6. Bessel-Weighted Periodic Littlewood–Paley Square Function -/
private def besselWeightedSym (n : ℕ) (s : ℝ) (j : ℕ) : 𝓢(Euc n, ℂ) :=
  ((((lpBump n).hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left
    Complex.ofReal_zero).mul_left (f := fun ξ : Euc n ↦
      (((2 : ℝ) ^ (-(j : ℝ) * s) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))).toSchwartzMap <|
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity))).mul
      (Complex.ofRealCLM.contDiff.comp ((lpBump n).contDiff_inhomogeneousLittlewoodPaley j))
/-- The `j`-th Bessel-weighted Littlewood–Paley block `2^{-js} J^s (Δ_j f)` on
`UnitAddTorus (Fin n)`. -/
def besselWeightedBlock (n : ℕ) (s : ℝ) (j : ℕ) (f : UnitAddTorus (Fin n) → ℂ)
    (z : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, (((2 : ℝ) ^ (-(j : ℝ) * s) * (1 + ‖freqVec k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
    lpPieceSym n j (freqVec k) * mFourierCoeff f k * mFourier k z
theorem besselWeightedBlock_def (n : ℕ) (s : ℝ) (j : ℕ) (f : UnitAddTorus (Fin n) → ℂ)
    (z : UnitAddTorus (Fin n)) : besselWeightedBlock n s j f z =
      ∑' k : Fin n → ℤ, (((2 : ℝ) ^ (-(j : ℝ) * s) * (1 + ‖freqVec k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        lpPieceSym n j (freqVec k) * mFourierCoeff f k * mFourier k z := by rfl
theorem besselWeightedBlock_mem_smoothFunctions (n : ℕ) (s : ℝ) (j : ℕ)
    (f : UnitAddTorus (Fin n) → ℂ) : besselWeightedBlock n s j f ∈ smoothFunctions (Fin n) :=
  schwartzMultiplier_mem_smoothFunctions n (besselWeightedSym n s j) f
@[simp] theorem mFourierCoeff_besselWeightedBlock (n : ℕ) (s : ℝ) (j : ℕ)
    (f : UnitAddTorus (Fin n) → ℂ) (k : Fin n → ℤ) :
    mFourierCoeff (besselWeightedBlock n s j f) k =
      (((2 : ℝ) ^ (-(j : ℝ) * s) * (1 + ‖freqVec k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        lpPieceSym n j (freqVec k) * mFourierCoeff f k :=
  mFourierCoeff_schwartzMultiplier n (besselWeightedSym n s j) f k
private theorem finset_sum_rpow_half_le {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) :
    (∑ i ∈ s, g i) ^ (2⁻¹ : ℝ) ≤ ∑ i ∈ s, (g i) ^ (2⁻¹ : ℝ) := by
  classical
  exact Finset.induction_on s (by simp) fun a t ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ (by positivity) (by norm_num)).trans
      (add_le_add_right ih _)
private theorem tsum_mod7_rpow_half_le (az : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, az j) ^ (2⁻¹ : ℝ) ≤ (az 0) ^ (2⁻¹ : ℝ) + (az 1) ^ (2⁻¹ : ℝ) +
      ∑ r : Fin 7, (∑' m : ℕ, az (7 * m + r.val + 2)) ^ (2⁻¹ : ℝ) := by
  have hrpow (a b : ℝ≥0∞) := ENNReal.rpow_add_le_add_rpow a b (by positivity : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)
  have htsum : ∑' j : ℕ, az j ≤ az 0 + az 1 + ∑ r : Fin 7, ∑' m : ℕ, az (7 * m + r.val + 2) := by
    rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun K ↦ ?_
    have hK (M : ℕ) : ∑ j ∈ Finset.range (7 * M + 2), az j =
        az 0 + az 1 + ∑ r : Fin 7, ∑ m ∈ Finset.range M, az (7 * m + r.val + 2) := by
      induction M with
      | zero => simp [Finset.sum_range_succ, add_comm]
      | succ M ih =>
        rw [show 7 * (M + 1) + 2 = (7 * M + 2) + 7 by omega, Finset.sum_range_add, ih,
          show ∑ r ∈ Finset.range 7, az (7 * M + 2 + r) = ∑ r : Fin 7, az (7 * M + r.val + 2) from
            (Fin.sum_univ_eq_sum_range (fun r ↦ az (7 * M + 2 + r)) 7).symm.trans
              (Finset.sum_congr rfl fun r _ ↦ congrArg az (by omega))]
        simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib, add_assoc]
    exact ((Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : K ≤ 7 * K + 2))).trans_eq
      (hK K)).trans (add_le_add_right (Finset.sum_le_sum fun r _ ↦ sum_le_tsum (Finset.range K)) _)
  exact (ENNReal.rpow_le_rpow htsum (by positivity)).trans
    ((hrpow _ _).trans (add_le_add (hrpow _ _) (finset_sum_rpow_half_le Finset.univ _)))
private theorem exists_besselWeighted_mihlin_family (n : ℕ) (s : ℝ) :
    ∃ (A : ℝ≥0) (M : Fin 7 → Euc n → ℂ), (∀ r, ContDiffOn ℝ ∞ (M r) {0}ᶜ) ∧
      (∀ r, ∀ k ≤ n + 1, ∀ ξ : Euc n, ξ ≠ 0 → ‖iteratedFDeriv ℝ k (M r) ξ‖ ≤ A / ‖ξ‖ ^ k) ∧
      (∀ r, M r 0 = 0) ∧ (∀ (r : Fin 7) (m : ℕ) (ξ : Euc n),
        lpPieceSym n (7 * m + r.val + 2) ξ * M r ξ =
          (((2 : ℝ) ^ (-((7 * m + r.val + 2 : ℕ) : ℝ) * s) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            lpPieceSym n (7 * m + r.val + 2) ξ) := by
  set φ := lpBump n; set N := n + 1; let idx : Fin 7 → ℕ → ℕ := fun r m ↦ 7 * m + r.val + 2
  set eL := φ.enlargedLittlewoodPaley 2; set iL := φ.inhomogeneousLittlewoodPaley
  obtain ⟨a, b, ha, hab⟩ := φ.exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley 2
  choose B _ hB using fun k ↦ φ.exists_norm_iteratedFDeriv_enlargedLittlewoodPaley_le 2 k
  obtain ⟨W, hW⟩ := TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_one_add_norm_sq_rpow
    (w := fun ξ : Euc n ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2)) (m := s) (N := N) fun i _ ↦ by
      obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := Euc n)
        (s / 2) i; exact ⟨C, fun ξ ↦ by simpa [sub_div] using hC ξ⟩
  obtain ⟨K₀, hK₀0, hK₀⟩ := TauCeti.exists_norm_iteratedFDeriv_cutoff_smul_le (E := Euc n) (G := ℝ)
    N s (b := b) ha B
  set K := K₀ * W; have hK0 : 0 ≤ K := mul_nonneg hK₀0
    (TauCeti.nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hW 0 (Nat.zero_le _)))
  have hK := hK₀ _ W (TauCeti.contDiff_one_add_norm_sq_rpow (s / 2)) hW
  set A : ℝ≥0 := Real.toNNReal (K * (8 : ℝ) ^ N)
  have hL : ∀ j k : ℕ, j + 2 ≤ k → ∀ ξ : Euc n, iL j ξ * iL k ξ = 0 := fun _ _ hjk ξ ↦
    φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul φ (by simp [φ]) hjk ξ
  let term : Fin 7 → ℕ → Euc n → ℂ := fun r m ξ ↦
    (((2 : ℝ) ^ (-(idx r m : ℝ) * s) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) * eL (idx r m) ξ : ℝ) : ℂ)
  let M : Fin 7 → Euc n → ℂ := fun r ξ ↦ ∑' m : ℕ, term r m ξ
  have hdisj_U (r : Fin 7) {ξ y₁ y₂ : Euc n} {m₁ m₂ : ℕ}
      (hy₁ : ‖ξ‖ / 2 < ‖y₁‖ ∧ ‖y₁‖ < 2 * ‖ξ‖) (hy₂ : ‖ξ‖ / 2 < ‖y₂‖ ∧ ‖y₂‖ < 2 * ‖ξ‖)
      (hs₁ : y₁ ∈ tsupport (eL (idx r m₁))) (hs₂ : y₂ ∈ tsupport (eL (idx r m₂))) : m₁ = m₂ := by
    by_contra hne
    suffices ∀ {a b : ℕ} {u v : Euc n}, a < b → ‖ξ‖ / 2 < ‖u‖ → ‖v‖ < 2 * ‖ξ‖ →
        u ∈ tsupport (eL (idx r a)) → v ∈ tsupport (eL (idx r b)) → False from
      (lt_or_gt_of_ne hne).elim (fun h ↦ this h hy₁.1 hy₂.2 hs₁ hs₂)
        (fun h ↦ this h hy₂.1 hy₁.2 hs₂ hs₁)
    intro a b u v hab hu hv hsu hsv
    have hu_le : ‖u‖ ≤ (2 : ℝ) ^ (idx r a + 3) := by
      simpa [φ, pow_succ] using
        mem_closedBall_zero_iff.1 (φ.tsupport_enlargedLittlewoodPaley_subset 2 (idx r a) hsu)
    have hv_ge : (2 : ℝ) ^ (idx r b - 2) ≤ ‖v‖ := by
      simpa [φ] using φ.tsupport_enlargedLittlewoodPaley_subset_of_le (by dsimp only [idx]; omega)
        hsv
    have : 4 * (2 : ℝ) ^ (idx r a + 3) ≤ (2 : ℝ) ^ (idx r b - 2) :=
      (show 4 * (2 : ℝ) ^ (idx r a + 3) = (2 : ℝ) ^ (idx r a + 5) by
        rw [show idx r a + 5 = idx r a + 3 + 2 by omega, pow_add]; ring).symm ▸
        pow_le_pow_right₀ one_le_two (by dsimp only [idx]; omega); linarith
  have hM_loc (r : Fin 7) {ξ : Euc n} (hξ : ξ ≠ 0) :
      (M r =ᶠ[𝓝 ξ] fun _ ↦ 0) ∨ ∃ m₀ : ℕ, M r =ᶠ[𝓝 ξ] term r m₀ := by
    set U : Set (Euc n) := {y | ‖ξ‖ / 2 < ‖y‖ ∧ ‖y‖ < 2 * ‖ξ‖}
    have hU : U ∈ 𝓝 ξ := IsOpen.mem_nhds ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
      ⟨half_lt_self (norm_pos_iff.2 hξ), lt_two_mul_self (norm_pos_iff.2 hξ)⟩
    by_cases hex : ∃ m₀ : ℕ, ∃ y₀ ∈ U, y₀ ∈ tsupport (eL (idx r m₀))
    · obtain ⟨m₀, y₀, hy₀U, hy₀s⟩ := hex
      exact Or.inr ⟨m₀, Filter.eventually_of_mem hU fun y hy ↦ tsum_eq_single m₀ fun m hm ↦ by
        simp [term, image_eq_zero_of_notMem_tsupport fun hmem ↦ hm (hdisj_U r hy hy₀U hmem hy₀s)]⟩
    · push Not at hex; exact Or.inl (Filter.eventually_of_mem hU fun y hy ↦ (tsum_congr fun m ↦ by
        simp [term, image_eq_zero_of_notMem_tsupport (hex m y hy)]).trans tsum_zero)
  refine ⟨A, M, fun r ξ hξ ↦ (hM_loc r hξ).elim
    (fun h0 ↦ (contDiffAt_const.congr_of_eventuallyEq h0).contDiffWithinAt)
    (fun ⟨m₀, hm₀⟩ ↦ ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul ((contDiff_const.add
      (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity)).mul
      (φ.contDiff_enlargedLittlewoodPaley 2 (idx r m₀)))).contDiffAt.congr_of_eventuallyEq
      hm₀).contDiffWithinAt), fun r k hk ξ hξ ↦ ?_, fun r ↦ ?_, fun r m ξ ↦ ?_⟩
  · rcases hM_loc r hξ with h0 | ⟨m₀, hm₀⟩
    · exact iteratedFDeriv_le_of_ev_zero (by positivity) h0
    · rw [(hm₀.iteratedFDeriv ℝ k).eq_of_nhds]
      by_cases hmem : ξ ∈ tsupport (eL (idx r m₀))
      · set R : ℝ := (2 : ℝ) ^ idx r m₀; have hRpos : 0 < R := by positivity
        have hg_cd : ContDiff ℝ ∞ (fun y : Euc n ↦ eL (idx r m₀) y • (1 + ‖y‖ ^ 2) ^ (s / 2)) :=
          (φ.contDiff_enlargedLittlewoodPaley 2 (idx r m₀)).smul
            ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity)
        have hderiv : ‖iteratedFDeriv ℝ k (term r m₀) ξ‖ ≤ K / R ^ k := by
          rw [show term r m₀ = fun y ↦ Complex.ofRealCLM (R ^ (-s) • (eL (idx r m₀) y •
              (1 + ‖y‖ ^ 2) ^ (s / 2))) from funext fun y ↦ by
            have hRs : (2 : ℝ) ^ (-(idx r m₀ : ℝ) * s) = R ^ (-s) := by
              rw [show R = (2 : ℝ) ^ (idx r m₀ : ℝ) from (Real.rpow_natCast 2 _).symm,
                ← Real.rpow_mul two_pos.le]; congr 1; ring
            dsimp only [term]; rw [hRs]; simp [smul_eq_mul]; ring]
          have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (x := ξ)
            (hg_cd.const_smul (R ^ (-s))).contDiffAt (n := k) (by simp)
          rw [iteratedFDeriv_const_smul_apply' (hg_cd.of_le (by simp)).contDiffAt, norm_smul,
            Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hRpos _)] at h1
          refine (h1.trans (mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦
            by simp) (mul_le_mul_of_nonneg_left (hK R (eL (idx r m₀)) hRpos
              (φ.contDiff_enlargedLittlewoodPaley 2 (idx r m₀)) (hab (idx r m₀))
              (fun j _ y ↦ hB j (idx r m₀) y) k hk ξ) (by positivity))
            (by positivity) zero_le_one)).trans_eq ?_
          rw [one_mul, mul_div_assoc', ← mul_assoc, mul_comm (R ^ (-s)), mul_assoc,
            ← Real.rpow_add hRpos, neg_add_cancel, Real.rpow_zero, mul_one]
        refine hderiv.trans ?_
        have hξ_le : ‖ξ‖ ≤ 8 * R := by
          have := mem_closedBall_zero_iff.1 (φ.tsupport_enlargedLittlewoodPaley_subset 2 _ hmem)
          rw [show φ.rOut = 2 from rfl, pow_add] at this; norm_num [R] at this ⊢; linarith
        rw [show (A : ℝ) = K * (8 : ℝ) ^ N from Real.coe_toNNReal _ (by positivity),
          div_le_div_iff₀ (by positivity) (pow_pos (norm_pos_iff.2 hξ) k)]
        have hp1 := pow_le_pow_left₀ (norm_nonneg _) hξ_le k; rw [mul_pow] at hp1
        exact (mul_le_mul_of_nonneg_left (hp1.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hk) (by positivity))) (by positivity)).trans_eq (by ring)
      · exact iteratedFDeriv_le_of_ev_zero (by positivity) <|
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hmem) fun _ hy ↦ by
            simp [term, image_eq_zero_of_notMem_tsupport hy]
  · exact (tsum_congr fun m ↦ by
      have hz : eL (idx r m) 0 = 0 := φ.enlargedLittlewoodPaley_eq_zero_of_norm_le (L := 2)
        (j := idx r m) (by dsimp only [idx]; omega) (ξ := 0) (by
          rw [norm_zero, show φ.rIn = 1 from rfl, mul_one]; positivity)
      simp [term, hz]).trans tsum_zero
  · change lpPieceSym n (idx r m) ξ * M r ξ = _
    rw [← tsum_mul_left, tsum_eq_single m fun m' hm' ↦ ?_]
    · dsimp only [term]; rw [lpPieceSym_apply, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1; rw [mul_left_comm, mul_comm (iL _ _),
        φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL]
    · have hzero : eL (idx r m') ξ * iL (idx r m) ξ = 0 := by
        dsimp only [eL, iL]; rcases lt_or_gt_of_ne hm' with hlt | hgt
        · by_cases hle : ‖ξ‖ ≤ (2 : ℝ) ^ (idx r m - 1)
          · rw [show idx r m = (idx r m - 1) + 1 by dsimp only [idx]; omega,
              φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (by simpa [φ] using hle),
              mul_zero]
          · rw [φ.enlargedLittlewoodPaley_eq_zero_of_le_norm (by
              rw [show φ.rOut = 2 from rfl, ← pow_succ]
              exact (pow_le_pow_right₀ one_le_two (by dsimp only [idx]; omega)).trans
                (not_le.1 hle).le), zero_mul]
        · by_cases hge : (2 : ℝ) ^ (idx r m) * φ.rOut ≤ ‖ξ‖
          · rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hge, mul_zero]
          · rw [φ.enlargedLittlewoodPaley_eq_zero_of_norm_le (by dsimp only [idx]; omega) (by
              rw [show φ.rIn = 1 from rfl, mul_one]; refine (not_le.1 hge).le.trans ?_
              rw [show φ.rOut = 2 from rfl, ← pow_succ]
              exact pow_le_pow_right₀ one_le_two (by dsimp only [idx]; omega)), zero_mul]
      dsimp only [term]; rw [lpPieceSym_apply, ← Complex.ofReal_mul, show iL (idx r m) ξ *
        ((2 : ℝ) ^ (-(idx r m' : ℝ) * s) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) * eL (idx r m') ξ) = 0 by
        rw [mul_left_comm, mul_comm (iL _ _), hzero, mul_zero], Complex.ofReal_zero]
/-- **Bessel-weighted periodic Littlewood–Paley square function estimate**: for `1 < p < ∞`,
`s : ℝ`, and all `n : ℕ`, `‖(∑_j |2^{-js} J^s Δ_j f|²)^{1/2}‖_p ≤ C ‖f‖_p`. -/
theorem exists_eLpNorm_weighted_lpSquare_le (n : ℕ) (s : ℝ) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : smoothFunctions (Fin n),
      eLpNorm (fun z ↦ (∑' j : ℕ, ‖besselWeightedBlock n s j
        (f : UnitAddTorus (Fin n) → ℂ) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C * eLpNorm (f : UnitAddTorus (Fin n) → ℂ) p volume := by
  set bs := besselWeightedSym n s
  obtain ⟨C_mh, hC_mh⟩ := exists_eLpNorm_periodicMihlin_le n (N := n + 1) (by omega) hp1 hp_top
  obtain ⟨C_lp, hC_lp⟩ := exists_eLpNorm_lpSquare_le n hp1 hp_top
  obtain ⟨A, M, hM_cd, hM_mihlin, hM_0, hM_mul_psi⟩ := exists_besselWeighted_mihlin_family n s
  have hK_top (j : ℕ) : eLpNorm (𝓕⁻ (bs j : Euc n → ℂ)) 1 volume ≠ ⊤ := by
    rw [← SchwartzMap.fourierInv_coe]
    exact ((𝓕⁻ (bs j)).memLp 1 one_ne_zero volume).eLpNorm_lt_top.ne
  refine ⟨(eLpNorm (𝓕⁻ (bs 0 : Euc n → ℂ)) 1 volume + eLpNorm (𝓕⁻ (bs 1 : Euc n → ℂ)) 1 volume +
    7 * (C_lp * (C_mh * A))).toNNReal, fun f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hK_top 0, hK_top 1⟩,
    ENNReal.mul_ne_top (by norm_num) (by finiteness)⟩)]
  set fc : Tor n → ℂ := f.val; set bw := fun j ↦ besselWeightedBlock n s j fc
  let TM : Fin 7 → Tor n → ℂ := fun r z ↦
    ∑' k : Fin n → ℤ, M r (freqVec k) * mFourierCoeff fc k * mFourier k z
  have hM_bdd (r : Fin 7) (k : Fin n → ℤ) : ‖M r (freqVec k)‖ ≤ (A : ℝ) := by
    by_cases hk : k = 0
    · simp [hk, hM_0]
    · simpa [norm_iteratedFDeriv_zero] using hM_mihlin r 0 (Nat.zero_le _) (freqVec k)
        (fun h ↦ hk (freqVec_injective n (h.trans (freqVec_zero n).symm)))
  have hTM_norm (r : Fin 7) (k : Fin n → ℤ) :
      ‖M r (freqVec k) * mFourierCoeff fc k‖ ≤ A * ‖mFourierCoeff fc k‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM_bdd r k) (norm_nonneg _)
  have hTM_smooth (r : Fin 7) : TM r ∈ smoothFunctions (Fin n) := by
    simpa only [TM, smul_eq_mul] using
      tsum_smul_mFourier_mem_smoothFunctions_of_norm_le f.property (hTM_norm r)
  have hblk_eq (r : Fin 7) (m : ℕ) : bw (7 * m + r.val + 2) =
      lpBlock n (7 * m + r.val + 2) (TM r) :=
    smooth_eq_of_mFourierCoeff_eq (besselWeightedBlock_mem_smoothFunctions n s _ fc)
      (lpBlock_mem_smoothFunctions n _ (TM r)) fun k ↦ by
        rw [mFourierCoeff_besselWeightedBlock, mFourierCoeff_lpBlock, show mFourierCoeff (TM r) k =
          M r (freqVec k) * mFourierCoeff fc k by
            simpa only [TM, smul_eq_mul] using
              mFourierCoeff_tsum_smul_mFourier_of_norm_le f.property (hTM_norm r) k,
          ← mul_assoc, hM_mul_psi]
  set G : Fin 7 → Tor n → ℝ≥0∞ := fun r z ↦ (∑' j : ℕ, ‖lpBlock n j (TM r) z‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have hb01 (j : ℕ) : eLpNorm (fun z ↦ ‖bw j z‖ₑ) p volume ≤
      eLpNorm (𝓕⁻ (bs j : Euc n → ℂ)) 1 volume * eLpNorm fc p volume :=
    (eLpNorm_eNorm _ (smooth_aesm (besselWeightedBlock_mem_smoothFunctions n s j fc))).trans_le
      (eLpNorm_schwartzMultiplier_le n (bs j) fc hp1.le)
  have hG_le (r : Fin 7) : eLpNorm (G r) p volume ≤ C_lp * (C_mh * A) * eLpNorm fc p volume :=
    (hC_lp ⟨TM r, hTM_smooth r⟩).trans <| (mul_le_mul_right (hC_mh (hM_cd r) (hM_mihlin r)
      (by simp [hM_0]) f) C_lp).trans_eq (by ring)
  refine ((eLpNorm_mono_eNorm ((AEMeasurable.tsum fun j ↦ ((smooth_enorm_m
      (besselWeightedBlock_mem_smoothFunctions n s j fc)).pow_const 2).aemeasurable).pow_const
      _).aestronglyMeasurable fun z ↦ by
    simp only [eNorm_eq_self]
    refine (tsum_mod7_rpow_half_le fun j ↦ ‖bw j z‖ₑ ^ 2).trans ?_
    rw [rpow_two_half, rpow_two_half]
    refine add_le_add_right (Finset.sum_le_sum fun r _ ↦ ENNReal.rpow_le_rpow ?_ (by positivity)) _
    simp_rw [hblk_eq r]
    exact tsum_comp_le_tsum_of_injective (fun _ _ h ↦ by omega) fun j ↦
      ‖lpBlock n j (TM r) z‖ₑ ^ 2).trans <|
    (eLpNorm_add_le (f := fun z ↦ ‖bw 0 z‖ₑ + ‖bw 1 z‖ₑ) (g := fun z ↦ ∑ r : Fin 7, G r z)
      hp1.le).trans <| add_le_add ((eLpNorm_add_le (f := fun z ↦ ‖bw 0 z‖ₑ)
        (g := fun z ↦ ‖bw 1 z‖ₑ) hp1.le).trans (add_le_add (hb01 0) (hb01 1)))
      ((show eLpNorm (fun z ↦ ∑ r : Fin 7, G r z) p volume ≤ ∑ r : Fin 7, eLpNorm (G r) p volume by
        rw [← Finset.sum_fn]; exact eLpNorm_sum_le (f := G) (s := Finset.univ) hp1.le).trans
          (Finset.sum_le_sum fun r _ ↦ hG_le r))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end UnitAddTorus
