/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.NashSobolevPde
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Top-Order Sobolev Seminorms and Commutator Estimates for Günther's Bootstrap

This file establishes the `s`-independent top-order `L²` seminorm estimates used in the `C^∞`
regularity bootstrap of Günther's elliptic-perturbation solver for the Nash smooth isometric
embedding theorem.

## Main declarations

* `BoundedSmooth`: real-valued `C^∞` functions with globally bounded derivatives of every order,
  together with complexification and directional-derivative closure lemmas.
* `memSobolev_add_one_of_lineDerivOp`: stepping `H^s → H^{s+1}` from `H^s` membership of all
  basis directional derivatives.
* `memSobolev_prod` and `iterLineDeriv_mulH_decomp`: inductive Sobolev product regularity and
  top-order Leibniz decomposition for `mulH` and `smulSmoothH`.
* `topNormSq` / `topNorm`: top-order `L²` seminorm on `H^k(E, ℂ)` with `k`-independent estimates
  for `besselNegTwoH`, `laplacianH`, second derivatives, smooth multipliers `smulSmoothH`, and
  quadratic products `mulH`, plus `exists_norm_diffQuotH_le_of_topNorm`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Filter Module Topology ContinuousLinearMap TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace FourierTransform LineDeriv Laplacian Real
open scoped ContDiff

section BoundedSmoothHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth real-valued function on `E` whose iterated Fréchet derivatives of every order are
globally bounded. -/
@[expose] def BoundedSmooth (g : E → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ k g x‖ ≤ C

theorem BoundedSmooth.contDiff_ofReal {g : E → ℝ} (hg : BoundedSmooth g) :
    ContDiff ℝ ∞ (fun x : E ↦ (g x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hg.1

theorem BoundedSmooth.norm_iteratedFDeriv_ofReal {g : E → ℝ} (hg : BoundedSmooth g)
    (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y : E ↦ (g y : ℂ)) x‖ = ‖iteratedFDeriv ℝ k g x‖ := by
  change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ g) x‖ = ‖iteratedFDeriv ℝ k g x‖
  exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hg.1.contDiffAt (n := ∞)) (by simp)

theorem BoundedSmooth.iteratedFDeriv_ofReal_bdd {g : E → ℝ} (hg : BoundedSmooth g) (k : ℕ) :
    ∀ j ≤ k, ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j (fun y : E ↦ (g y : ℂ)) x‖ ≤ C := by
  intro j _
  obtain ⟨C, hC⟩ := hg.2 j
  exact ⟨C, fun x ↦ (hg.norm_iteratedFDeriv_ofReal j x).le.trans (hC x)⟩

theorem BoundedSmooth.hasTemperateGrowth {g : E → ℝ} (hg : BoundedSmooth g) :
    g.HasTemperateGrowth := by
  refine ⟨hg.1, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hg.2 k
  exact ⟨0, max C 0, fun x ↦ by
    simpa [pow_zero, mul_one] using (hC x).trans (le_max_left C 0)⟩

theorem BoundedSmooth.hasTemperateGrowth_ofReal {g : E → ℝ} (hg : BoundedSmooth g) :
    (fun x : E ↦ (g x : ℂ)).HasTemperateGrowth := by
  refine ⟨hg.contDiff_ofReal, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hg.2 k
  exact ⟨0, max C 0, fun x ↦ by
    rw [pow_zero, mul_one, hg.norm_iteratedFDeriv_ofReal]
    exact (hC x).trans (le_max_left C 0)⟩

theorem BoundedSmooth.fderiv_apply {g : E → ℝ} (hg : BoundedSmooth g) (v : E) :
    BoundedSmooth (fun x : E ↦ fderiv ℝ g x v) := by
  refine ⟨(hg.1.fderiv_right (by simp)).clm_apply contDiff_const, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hg.2 (k + 1)
  refine ⟨max C 0 * ‖v‖, fun x ↦ ?_⟩
  have hle := hg.1.norm_iteratedFDeriv_fderiv_apply_le (i := k) (by simp) v x
  exact hle.trans (mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0)) (norm_nonneg v))

theorem BoundedSmooth.exists_norm_le {g : E → ℝ} (hg : BoundedSmooth g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖(g x : ℂ)‖ ≤ M := by
  obtain ⟨C, hC⟩ := hg.2 0
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  have hx := hC x
  rw [norm_iteratedFDeriv_zero] at hx
  simpa [Complex.norm_real] using hx.trans (le_max_left C 0)

theorem BoundedSmooth.exists_norm_fderiv_le {g : E → ℝ} (hg : BoundedSmooth g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖fderiv ℝ (fun y : E ↦ (g y : ℂ)) x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hg.2 1
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  have hx := (hg.norm_iteratedFDeriv_ofReal 1 x).le.trans (hC x)
  rw [norm_iteratedFDeriv_one] at hx
  exact hx.trans (le_max_left C 0)

/-- Commuting a single distributional derivative past an iterated directional derivative. -/
theorem lineDerivOp_iteratedLineDerivOp_comm (k : ℕ) (m : Fin k → E) (v : E) (T : 𝓢'(E, ℂ)) :
    ∂_{v} (∂^{m} T) = ∂^{m} (∂_{v} T) := by
  induction k with
  | zero => simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      TemperedDistribution.lineDerivOp_comm, ih (Fin.tail m)]

private theorem iteratedLineDerivOp_add (k : ℕ) (m : Fin k → E) (S T : 𝓢'(E, ℂ)) :
    ∂^{m} (S + T) = ∂^{m} S + ∂^{m} T := by
  induction k with
  | zero => simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      LineDeriv.iteratedLineDerivOp_succ_left, ih (Fin.tail m), LineDeriv.lineDerivOp_add]

private theorem iteratedLineDerivOp_sum {ι : Type*} (s : Finset ι) (k : ℕ) (m : Fin k → E)
    (f : ι → 𝓢'(E, ℂ)) :
    ∂^{m} (∑ i ∈ s, f i) = ∑ i ∈ s, ∂^{m} (f i) := by
  induction k with
  | zero => simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ k ih =>
    simp only [LineDeriv.iteratedLineDerivOp_succ_left]
    rw [ih (Fin.tail m), LineDeriv.lineDerivOp_sum]

end BoundedSmoothHelpers

section SobolevRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem toDistr_copy' {s t : ℝ} (f : H^{s}(E, ℂ)) (h : s = t) :
    (f.copy t h).toDistr = f.toDistr := by
  subst h; exact BesselPotentialSpace.toDistr_copy f rfl

private theorem norm_copy' {s t : ℝ} (f : H^{s}(E, ℂ)) (h : s = t) :
    ‖f.copy t h‖ = ‖f‖ := by
  subst h
  congr 1
  exact BesselPotentialSpace.ext (toDistr_copy' f rfl)

private theorem copy_zero' {s t : ℝ} (h : s = t) :
    (0 : H^{s}(E, ℂ)).copy t h = 0 :=
  BesselPotentialSpace.ext (by rw [toDistr_copy']; rfl)

private theorem copy_neg' {s t : ℝ} (f : H^{s}(E, ℂ)) (h : s = t) :
    (-f).copy t h = -(f.copy t h) :=
  BesselPotentialSpace.ext (by simp [toDistr_copy'])

private theorem copy_add' {s t : ℝ} (f g : H^{s}(E, ℂ)) (h : s = t) :
    (f + g).copy t h = f.copy t h + g.copy t h :=
  BesselPotentialSpace.ext (by simp [toDistr_copy'])

private theorem copy_smul' {s t : ℝ} (c : ℂ) (f : H^{s}(E, ℂ)) (h : s = t) :
    (c • f).copy t h = c • f.copy t h :=
  BesselPotentialSpace.ext (by simp [toDistr_copy'])

private theorem lp_eq_of_toDistr_eq {f g : Lp ℂ 2 (volume : Measure E)}
    (h : (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) : f = g := by
  have h' : (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm f =
      (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm g :=
    BesselPotentialSpace.ext (by
      simpa [BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply] using h)
  exact (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm.injective h'

private theorem toLpZeroH_zero (u : H^{0}(E, ℂ)) : toLpZeroH le_rfl u = u.toLp := by
  refine lp_eq_of_toDistr_eq ?_
  rw [toDistr_toLpZeroH]
  simp

private theorem toLpZeroH_eq_inc_toLp {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    toLpZeroH hs u = (BesselPotentialSpace.inclusion hs u).toLp := by
  rw [← toLpZeroH_zero]
  exact toLpZeroH_eq_of_toDistr_eq hs le_rfl (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_besselWeight_ops (r : ℝ) :
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ r : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

/-- Fourier transform of a distributional directional derivative. -/
private theorem fourier_lineDerivOp_ops (m : E) (T : 𝓢'(E, ℂ)) :
    𝓕 (∂_{m} T) = (2 * π * Complex.I) •
      smulLeftCLM ℂ (fun ξ : E ↦ ((inner ℝ ξ m : ℝ) : ℂ)) (𝓕 T) := by
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, FourierSMul.fourier_smul,
    fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]

private theorem iteratedLineDerivOp_besselPotential_comm (k : ℕ) (m : Fin k → E) (r : ℝ)
    (T : 𝓢'(E, ℂ)) :
    ∂^{m} (besselPotential E ℂ r T) = besselPotential E ℂ r (∂^{m} T) := by
  induction k with
  | zero => simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ k ih =>
    have h1 : (fun ξ : E ↦ ((inner ℝ ξ (m 0) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    have h2 := hasTemperateGrowth_besselWeight_ops (E := E) (r / 2)
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      ih (Fin.tail m), besselPotential, TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
      TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, map_smul]
    congr 1
    simp only [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    rw [smulLeftCLM_smulLeftCLM_apply h2 h1, mul_comm, ← smulLeftCLM_smulLeftCLM_apply h1 h2]

/-- `H^s → H^{s+1}` regularity step: if `u ∈ H^s` and every orthonormal basis derivative
`∂_{b i} u` lies in `H^s`, then `u ∈ H^{s + 1}`. -/
theorem memSobolev_add_one_of_lineDerivOp {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {s : ℝ} (u : H^{s}(E, ℂ))
    (hderiv : ∀ i : Fin n, MemSobolev s 2 (∂_{b i} u.toDistr)) :
    MemSobolev (s + 1) 2 u.toDistr := by
  set G₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 u.toLp
  let w : Fin n → H^{s}(E, ℂ) := fun i ↦ (hderiv i).toBesselPotentialSpace
  let Gi : Fin n → Lp ℂ 2 (volume : Measure E) := fun i ↦ 𝓕 (w i).toLp
  have hws := hasTemperateGrowth_besselWeight_ops (E := E) (s / 2)
  have hw_neg := hasTemperateGrowth_besselWeight_ops (E := E) (-1 / 2 : ℝ)
  have hw_pos := hasTemperateGrowth_besselWeight_ops (E := E) (1 / 2 : ℝ)
  have hG₀ : smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) =
      (G₀ : 𝓢'(E, ℂ)) := by
    rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply, u.bessel_toDistr_eq_toLp,
      Lp.fourier_toTemperedDistribution_eq]
  have hGi_ae : ∀ i : Fin n, (Gi i : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (2 * π * Complex.I * ((inner ℝ ξ (b i) : ℝ) : ℂ)) * G₀ ξ := by
    intro i
    have hbi_tg : (fun ξ : E ↦ ((inner ℝ ξ (b i) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    have hw_eq : (w i).toDistr = ∂_{b i} u.toDistr := MemSobolev.toBesselPotentialSpace_toDistr _
    have hGi_eq : (Gi i : 𝓢'(E, ℂ)) = (2 * π * Complex.I) •
        smulLeftCLM ℂ (fun ξ : E ↦ ((inner ℝ ξ (b i) : ℝ) : ℂ)) (G₀ : 𝓢'(E, ℂ)) := by
      have h1 : smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
          (𝓕 (w i).toDistr) = (Gi i : 𝓢'(E, ℂ)) := by
        rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply, (w i).bessel_toDistr_eq_toLp,
          Lp.fourier_toTemperedDistribution_eq]
      rw [← h1, hw_eq, fourier_lineDerivOp_ops, map_smul,
        smulLeftCLM_smulLeftCLM_apply hbi_tg hws,
        mul_comm (fun ξ : E ↦ ((inner ℝ ξ (b i) : ℝ) : ℂ)),
        ← smulLeftCLM_smulLeftCLM_apply hws hbi_tg, hG₀]
    let d1 : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Gi i ξ
    let d2 : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      ((2 * π * Complex.I * ((inner ℝ ξ (b i) : ℝ) : ℂ)) * G₀ ξ)
    have hneg_le : ∀ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := fun ξ ↦
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (by norm_num)
    have hd1_mem : MemLp d1 2 (volume : Measure E) := by
      refine (Lp.memLp (Gi i)).norm.mono'
        (hw_neg.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (Gi i)))
        (ae_of_all _ fun ξ ↦ ?_)
      simp only [d1, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))]
      exact mul_le_of_le_one_left (norm_nonneg _) (hneg_le ξ)
    have hd2_mem : MemLp d2 2 (volume : Measure E) := by
      refine ((Lp.memLp G₀).norm.const_mul (2 * π)).mono'
        (hw_neg.1.continuous.aestronglyMeasurable.mul
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable G₀)))
        (ae_of_all _ fun ξ ↦ ?_)
      have hbi : |inner ℝ ξ (b i)| ≤ ‖ξ‖ := by
        simpa [b.orthonormal.1 i] using abs_real_inner_le_norm ξ (b i)
      have h1 : (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * |inner ℝ ξ (b i)| ≤ 1 := by
        refine le_of_sq_le_sq ?_ zero_le_one
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg_one]
        calc (1 + ‖ξ‖ ^ 2)⁻¹ * (inner ℝ ξ (b i)) ^ 2
            ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← sq_abs (inner ℝ ξ (b i))]
              exact pow_le_pow_left₀ (abs_nonneg _) hbi 2
          _ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith
      simp only [d2, norm_mul, Complex.norm_real, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)),
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
      have hmul : (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (2 * π * |inner ℝ ξ (b i)|) ≤ 2 * π := by
        nlinarith [Real.pi_pos]
      calc (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (2 * π * |inner ℝ ξ (b i)| * ‖G₀ ξ‖)
          = ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (2 * π * |inner ℝ ξ (b i)|)) * ‖G₀ ξ‖ := by ring
        _ ≤ (2 * π) * ‖G₀ ξ‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
        _ = 2 * π * ‖G₀ ξ‖ := by ring
    have hd_eq : hd1_mem.toLp d1 = hd2_mem.toLp d2 := by
      refine lp_eq_of_toDistr_eq ?_
      have h1 : ((hd1_mem.toLp d1 : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
          smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
            (Gi i : 𝓢'(E, ℂ)) := by
        ext φ
        simp only [Lp.toTemperedDistribution_apply, smulLeftCLM_apply_apply,
          SchwartzMap.smulLeftCLM_apply_apply hw_neg, smul_eq_mul]
        refine integral_congr_ae (hd1_mem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
        dsimp only
        rw [hξ]; simp only [d1]; ring
      have h2 : ((hd2_mem.toLp d2 : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
          (2 * π * Complex.I) •
            smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
              (smulLeftCLM ℂ (fun ξ : E ↦ ((inner ℝ ξ (b i) : ℝ) : ℂ)) (G₀ : 𝓢'(E, ℂ))) := by
        ext φ
        simp only [Lp.toTemperedDistribution_apply, smul_apply, smulLeftCLM_apply_apply,
          SchwartzMap.smulLeftCLM_apply_apply hw_neg, SchwartzMap.smulLeftCLM_apply_apply hbi_tg,
          smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (hd2_mem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
        dsimp only
        rw [hξ]; simp only [d2]; ring
      rw [h1, h2, hGi_eq, map_smul]
    filter_upwards [hd1_mem.coeFn_toLp, hd2_mem.coeFn_toLp,
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 volume ↦ (f : E → ℂ)) hd_eq)]
      with ξ h1 h2 h12
    have hmul_eq : d1 ξ = d2 ξ := by rw [← h1, h12, h2]
    have hpos : (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    exact mul_left_cancel₀ hpos hmul_eq
  let Ffun : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * G₀ ξ
  have hF_meas : AEStronglyMeasurable Ffun volume :=
    hw_pos.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G₀)
  have hsum_mem : MemLp (fun ξ : E ↦ ∑ i : Fin n, ‖Gi i ξ‖) 2 (volume : Measure E) := by
    have hgen : ∀ s : Finset (Fin n),
        MemLp (fun ξ : E ↦ ∑ i ∈ s, ‖Gi i ξ‖) 2 (volume : Measure E) := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (Lp.memLp (Gi a)).norm.add ih
    exact hgen Finset.univ
  have hF_mem : MemLp Ffun 2 (volume : Measure E) := by
    let Bfun : E → ℝ := fun ξ ↦ ‖G₀ ξ‖ + (2 * π)⁻¹ * ∑ i : Fin n, ‖Gi i ξ‖
    have hB_mem : MemLp Bfun 2 (volume : Measure E) :=
      (Lp.memLp G₀).norm.add (hsum_mem.const_mul _)
    refine hB_mem.mono' hF_meas ?_
    have hGi_all : ∀ᵐ ξ ∂(volume : Measure E), ∀ i : Fin n,
        Gi i ξ = (2 * π * Complex.I * ((inner ℝ ξ (b i) : ℝ) : ℂ)) * G₀ ξ :=
      ae_all_iff.mpr hGi_ae
    filter_upwards [hGi_all] with ξ hξ
    have hnorm_xi : ‖ξ‖ ^ 2 = ∑ i : Fin n, (inner ℝ ξ (b i)) ^ 2 := by
      have h0 := (b.sum_sq_inner_right ξ).symm
      simpa [real_inner_comm] using h0
    have hsqrt_le : (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ 1 + ∑ i : Fin n, |inner ℝ ξ (b i)| := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : ∑ i : Fin n, |inner ℝ ξ (b i)| ^ 2 ≤ (∑ i : Fin n, |inner ℝ ξ (b i)|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      have h1 : 1 + ‖ξ‖ ^ 2 ≤ 1 + (∑ i : Fin n, |inner ℝ ξ (b i)|) ^ 2 := by
        rw [hnorm_xi]
        have heq : ∑ i : Fin n, (inner ℝ ξ (b i)) ^ 2 = ∑ i : Fin n, |inner ℝ ξ (b i)| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
        linarith
      have hnonneg : 0 ≤ ∑ i : Fin n, |inner ℝ ξ (b i)| :=
        Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      nlinarith
    have hterm : ∀ i : Fin n, (2 * π)⁻¹ * ‖Gi i ξ‖ = |inner ℝ ξ (b i)| * ‖G₀ ξ‖ := fun i ↦ by
      rw [hξ i, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      field_simp [h2pi]
    simp only [Ffun, Bfun, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2))]
    calc (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖G₀ ξ‖
        ≤ (1 + ∑ i : Fin n, |inner ℝ ξ (b i)|) * ‖G₀ ξ‖ :=
          mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _)
      _ = ‖G₀ ξ‖ + ∑ i : Fin n, |inner ℝ ξ (b i)| * ‖G₀ ξ‖ := by
          rw [add_mul, one_mul, Finset.sum_mul]
      _ = ‖G₀ ξ‖ + (2 * π)⁻¹ * ∑ i : Fin n, ‖Gi i ξ‖ := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  refine ⟨hF_mem.toLp Ffun, ?_⟩
  have hfn_eq : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ)) =
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) *
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) := by
    ext ξ
    simp only [Pi.mul_apply, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
    congr 2; ring
  have hsplit : smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ))
      (𝓕 u.toDistr) =
      smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) (G₀ : 𝓢'(E, ℂ)) := by
    rw [hfn_eq, mul_comm, ← smulLeftCLM_smulLeftCLM_apply hws hw_pos, hG₀]
  rw [hsplit]
  ext φ
  simp only [Lp.toTemperedDistribution_apply, smulLeftCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply hw_pos, smul_eq_mul]
  refine integral_congr_ae ?_
  filter_upwards [hF_mem.coeFn_toLp] with ξ hξ
  rw [hξ]; simp only [Ffun]; ring

/-- Distributional invariance of `mulH`: if `u₁, u₂` and `v₁, v₂` represent the same distributions
(possibly at different Sobolev orders `r, s`), then `mulH hr u₁ v₁` and `mulH hs u₂ v₂` represent
the same distribution. -/
theorem toDistr_mulH_congr {r s : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (hs : Module.finrank ℝ E < 2 * s) {u₁ v₁ : H^{r}(E, ℂ)} {u₂ v₂ : H^{s}(E, ℂ)}
    (hu : u₁.toDistr = u₂.toDistr) (hv : v₁.toDistr = v₂.toDistr) :
    (mulH hr u₁ v₁).toDistr = (mulH hs u₂ v₂).toDistr := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  rw [← toDistr_toLpZeroH hr0, ← toDistr_toLpZeroH hs0]
  congr 1
  refine Lp.ext ?_
  filter_upwards [toLpZeroH_mulH_ae hr u₁ v₁, toLpZeroH_mulH_ae hs u₂ v₂] with x hx hy
  rw [hx, hy, toLpZeroH_eq_of_toDistr_eq hr0 hs0 hu, toLpZeroH_eq_of_toDistr_eq hr0 hs0 hv]

/-- Distributional equality `mulH` vs `mulLinfL2H` at possibly different orders. -/
theorem toDistr_mulH_eq_mulLinfL2H_of_toDistr_eq {r t : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (ht : Module.finrank ℝ E < 2 * t) (w : H^{r}(E, ℂ)) (z₁ : H^{r}(E, ℂ))
    (z₂ : H^{t}(E, ℂ)) (w₀ : H^{0}(E, ℂ)) (hz : z₁.toDistr = z₂.toDistr)
    (hw : w.toDistr = w₀.toDistr) :
    (mulH hr w z₁).toDistr = (mulLinfL2H ht z₂ w₀).toDistr := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have ht0 : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  rw [← toDistr_toLpZeroH hr0, ← toDistr_toLpZeroH le_rfl]
  congr 1
  refine Lp.ext ?_
  rw [toLpZeroH_zero]
  filter_upwards [toLpZeroH_mulH_ae hr w z₁, toLp_mulLinfL2H_ae ht z₂ w₀] with x hx hy
  rw [hx, hy, toLpZeroH_eq_of_toDistr_eq hr0 ht0 hz,
    toLpZeroH_eq_of_toDistr_eq hr0 le_rfl hw, toLpZeroH_zero, mul_comm]

/-- **Inductive Sobolev product regularity**: if `u ∈ H^a` and `w ∈ H^b` with `m ≤ a`, `m ≤ b`, and
`finrank E + 2 + m ≤ a + b`, then their pointwise product lies in `H^m(E, ℂ)`. -/
theorem memSobolev_prod (m : ℕ) :
    ∀ {a b : ℕ} (_hma : m ≤ a) (_hmb : m ≤ b)
      (_hsum : Module.finrank ℝ E + 2 + m ≤ a + b)
      (u : H^{(a : ℝ)}(E, ℂ)) (w : H^{(b : ℝ)}(E, ℂ)),
      ∃ p : H^{(m : ℝ)}(E, ℂ),
        (toLpZeroH (Nat.cast_nonneg m) p : E → ℂ) =ᵐ[volume]
          fun x : E ↦ toLpZeroH (Nat.cast_nonneg a) u x * toLpZeroH (Nat.cast_nonneg b) w x := by
  induction m with
  | zero =>
    intro a b _ _ hsum u w
    by_cases hab : b ≤ a
    · have ha : Module.finrank ℝ E < 2 * (a : ℝ) := by
        exact_mod_cast (by omega : Module.finrank ℝ E < 2 * a)
      let p0 : H^{0}(E, ℂ) := mulLinfL2H ha u (BesselPotentialSpace.inclusion (Nat.cast_nonneg b) w)
      refine ⟨p0.copy ((0 : ℕ) : ℝ) (by simp), ?_⟩
      have hp0 : toLpZeroH (Nat.cast_nonneg 0) (p0.copy ((0 : ℕ) : ℝ) (by simp)) = p0.toLp := by
        rw [← toLpZeroH_zero]; exact toLpZeroH_eq_of_toDistr_eq _ _ (toDistr_copy' _ _)
      rw [hp0]
      filter_upwards [toLp_mulLinfL2H_ae ha u
        (BesselPotentialSpace.inclusion (Nat.cast_nonneg b) w)] with x hx
      rw [hx, ← toLpZeroH_eq_inc_toLp]
    · have hb : Module.finrank ℝ E < 2 * (b : ℝ) := by
        exact_mod_cast (by omega : Module.finrank ℝ E < 2 * b)
      let p0 : H^{0}(E, ℂ) := mulLinfL2H hb w (BesselPotentialSpace.inclusion (Nat.cast_nonneg a) u)
      refine ⟨p0.copy ((0 : ℕ) : ℝ) (by simp), ?_⟩
      have hp0 : toLpZeroH (Nat.cast_nonneg 0) (p0.copy ((0 : ℕ) : ℝ) (by simp)) = p0.toLp := by
        rw [← toLpZeroH_zero]; exact toLpZeroH_eq_of_toDistr_eq _ _ (toDistr_copy' _ _)
      rw [hp0]
      filter_upwards [toLp_mulLinfL2H_ae hb w
        (BesselPotentialSpace.inclusion (Nat.cast_nonneg a) u)] with x hx
      rw [hx, ← toLpZeroH_eq_inc_toLp, mul_comm]
  | succ m ih =>
    intro a b hma hmb hsum u w
    obtain ⟨pm, hpm⟩ := ih (by omega : m ≤ a) (by omega : m ≤ b) (by omega) u w
    let bn := stdOrthonormalBasis ℝ E
    have hderiv : ∀ i : Fin (Module.finrank ℝ E), MemSobolev (m : ℝ) 2 (∂_{bn i} pm.toDistr) := by
      intro i
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      let du : H^{((a - 1 : ℕ) : ℝ)}(E, ℂ) :=
        (lineDerivH (a : ℝ) (bn i) u).copy ((a - 1 : ℕ) : ℝ) (by
          rw [Nat.cast_sub ha1, Nat.cast_one])
      let dw : H^{((b - 1 : ℕ) : ℝ)}(E, ℂ) :=
        (lineDerivH (b : ℝ) (bn i) w).copy ((b - 1 : ℕ) : ℝ) (by
          rw [Nat.cast_sub hb1, Nat.cast_one])
      obtain ⟨p1, hp1⟩ := ih (by omega : m ≤ a - 1) (by omega : m ≤ b) (by omega) du w
      obtain ⟨p2, hp2⟩ := ih (by omega : m ≤ a) (by omega : m ≤ b - 1) (by omega) u dw
      have hsum_eq : ∂_{bn i} pm.toDistr = (p1 + p2).toDistr := by
        by_cases hab : b ≤ a
        · have ha : Module.finrank ℝ E + 2 < 2 * (a : ℝ) := by
            exact_mod_cast (by omega : Module.finrank ℝ E + 2 < 2 * a)
          have hpm_eq : pm.toDistr =
              (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (a : ℝ)) u
                (BesselPotentialSpace.inclusion zero_le_one
                  (BesselPotentialSpace.inclusion (by exact_mod_cast hb1 : (1 : ℝ) ≤ (b : ℝ)) w))
                ).toDistr := by
            rw [← toDistr_toLpZeroH (Nat.cast_nonneg m), ← toDistr_toLpZeroH le_rfl]
            congr 1; refine Lp.ext ?_; rw [toLpZeroH_zero]
            filter_upwards [hpm, toLp_mulLinfL2H_ae
              (by linarith : Module.finrank ℝ E < 2 * (a : ℝ)) u
              (BesselPotentialSpace.inclusion zero_le_one
                (BesselPotentialSpace.inclusion (by exact_mod_cast hb1) w))] with x hx hy
            rw [hx, hy, ← toLpZeroH_zero]
            have hw_eq : toLpZeroH le_rfl (BesselPotentialSpace.inclusion zero_le_one
                (BesselPotentialSpace.inclusion (by exact_mod_cast hb1 : (1 : ℝ) ≤ (b : ℝ)) w)) =
                toLpZeroH (Nat.cast_nonneg b) w :=
              toLpZeroH_eq_of_toDistr_eq le_rfl (Nat.cast_nonneg b) (by simp)
            rw [hw_eq]
          rw [hpm_eq, lineDeriv_mulLinfL2H ha (bn i) u
            (BesselPotentialSpace.inclusion (by exact_mod_cast hb1) w),
            BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_add]
          congr 1
          · rw [← toDistr_toLpZeroH le_rfl, ← toDistr_toLpZeroH (Nat.cast_nonneg m)]
            congr 1; refine Lp.ext ?_; rw [toLpZeroH_zero]
            filter_upwards [toLp_mulLinfL2H_ae
              (by linarith : Module.finrank ℝ E < 2 * ((a : ℝ) - 1))
              (lineDerivH (a : ℝ) (bn i) u)
              (BesselPotentialSpace.inclusion zero_le_one
                (BesselPotentialSpace.inclusion (by exact_mod_cast hb1) w)), hp1] with x hx hy
            rw [hx, hy, ← toLpZeroH_zero]
            have hdu_lp : toLpZeroH (by linarith : (0 : ℝ) ≤ (a : ℝ) - 1)
                (lineDerivH (a : ℝ) (bn i) u) = toLpZeroH (Nat.cast_nonneg (a - 1)) du :=
              toLpZeroH_eq_of_toDistr_eq _ _ (by rw [toDistr_copy'])
            have hw_lp : toLpZeroH le_rfl (BesselPotentialSpace.inclusion zero_le_one
                (BesselPotentialSpace.inclusion (by exact_mod_cast hb1 : (1 : ℝ) ≤ (b : ℝ)) w)) =
                toLpZeroH (Nat.cast_nonneg b) w :=
              toLpZeroH_eq_of_toDistr_eq le_rfl (Nat.cast_nonneg b) (by simp)
            rw [hdu_lp, hw_lp]
          · rw [← toDistr_toLpZeroH le_rfl, ← toDistr_toLpZeroH (Nat.cast_nonneg m)]
            congr 1; refine Lp.ext ?_; rw [toLpZeroH_zero]
            filter_upwards [toLp_mulLinfL2H_ae
              (by linarith : Module.finrank ℝ E < 2 * (a : ℝ)) u
              (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
                (lineDerivH 1 (bn i) (BesselPotentialSpace.inclusion (by exact_mod_cast hb1) w))),
              hp2] with x hx hy
            rw [hx, hy, ← toLpZeroH_zero]
            have hdw_lp : toLpZeroH le_rfl (BesselPotentialSpace.inclusion
                (by norm_num : (0 : ℝ) ≤ 1 - 1)
                (lineDerivH 1 (bn i) (BesselPotentialSpace.inclusion
                  (by exact_mod_cast hb1 : (1 : ℝ) ≤ (b : ℝ)) w))) =
                toLpZeroH (Nat.cast_nonneg (b - 1)) dw :=
              toLpZeroH_eq_of_toDistr_eq le_rfl (Nat.cast_nonneg (b - 1)) (by
                simp only [dw, toDistr_copy', BesselPotentialSpace.toDistr_inclusion,
                  toDistr_lineDerivH])
            rw [hdw_lp]
        · have hb : Module.finrank ℝ E + 2 < 2 * (b : ℝ) := by
            exact_mod_cast (by omega : Module.finrank ℝ E + 2 < 2 * b)
          have hpm_eq : pm.toDistr =
              (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (b : ℝ)) w
                (BesselPotentialSpace.inclusion zero_le_one
                  (BesselPotentialSpace.inclusion (by exact_mod_cast ha1 : (1 : ℝ) ≤ (a : ℝ)) u))
                ).toDistr := by
            rw [← toDistr_toLpZeroH (Nat.cast_nonneg m), ← toDistr_toLpZeroH le_rfl]
            congr 1; refine Lp.ext ?_; rw [toLpZeroH_zero]
            filter_upwards [hpm, toLp_mulLinfL2H_ae
              (by linarith : Module.finrank ℝ E < 2 * (b : ℝ)) w
              (BesselPotentialSpace.inclusion zero_le_one
                (BesselPotentialSpace.inclusion (by exact_mod_cast ha1) u))] with x hx hy
            rw [hx, hy, ← toLpZeroH_zero, mul_comm]
            have hu_eq : toLpZeroH le_rfl (BesselPotentialSpace.inclusion zero_le_one
                (BesselPotentialSpace.inclusion (by exact_mod_cast ha1 : (1 : ℝ) ≤ (a : ℝ)) u)) =
                toLpZeroH (Nat.cast_nonneg a) u :=
              toLpZeroH_eq_of_toDistr_eq le_rfl (Nat.cast_nonneg a) (by simp)
            rw [hu_eq]
          rw [hpm_eq, lineDeriv_mulLinfL2H hb (bn i) w
            (BesselPotentialSpace.inclusion (by exact_mod_cast ha1) u),
            BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_add, add_comm]
          congr 1
          · rw [← toDistr_toLpZeroH le_rfl, ← toDistr_toLpZeroH (Nat.cast_nonneg m)]
            congr 1; refine Lp.ext ?_; rw [toLpZeroH_zero]
            filter_upwards [toLp_mulLinfL2H_ae
              (by linarith : Module.finrank ℝ E < 2 * (b : ℝ)) w
              (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
                (lineDerivH 1 (bn i) (BesselPotentialSpace.inclusion (by exact_mod_cast ha1) u))),
              hp1] with x hx hy
            rw [hx, hy, ← toLpZeroH_zero, mul_comm]
            have hdu_lp : toLpZeroH le_rfl (BesselPotentialSpace.inclusion
                (by norm_num : (0 : ℝ) ≤ 1 - 1)
                (lineDerivH 1 (bn i) (BesselPotentialSpace.inclusion
                  (by exact_mod_cast ha1 : (1 : ℝ) ≤ (a : ℝ)) u))) =
                toLpZeroH (Nat.cast_nonneg (a - 1)) du :=
              toLpZeroH_eq_of_toDistr_eq le_rfl (Nat.cast_nonneg (a - 1)) (by
                simp only [du, toDistr_copy', BesselPotentialSpace.toDistr_inclusion,
                  toDistr_lineDerivH])
            rw [hdu_lp]
          · rw [← toDistr_toLpZeroH le_rfl, ← toDistr_toLpZeroH (Nat.cast_nonneg m)]
            congr 1; refine Lp.ext ?_; rw [toLpZeroH_zero]
            filter_upwards [toLp_mulLinfL2H_ae
              (by linarith : Module.finrank ℝ E < 2 * ((b : ℝ) - 1))
              (lineDerivH (b : ℝ) (bn i) w)
              (BesselPotentialSpace.inclusion zero_le_one
                (BesselPotentialSpace.inclusion (by exact_mod_cast ha1) u)), hp2] with x hx hy
            rw [hx, hy, ← toLpZeroH_zero, mul_comm]
            have hdw_lp : toLpZeroH (by linarith : (0 : ℝ) ≤ (b : ℝ) - 1)
                (lineDerivH (b : ℝ) (bn i) w) = toLpZeroH (Nat.cast_nonneg (b - 1)) dw :=
              toLpZeroH_eq_of_toDistr_eq _ _ (by rw [toDistr_copy'])
            have hu_lp : toLpZeroH le_rfl (BesselPotentialSpace.inclusion zero_le_one
                (BesselPotentialSpace.inclusion (by exact_mod_cast ha1 : (1 : ℝ) ≤ (a : ℝ)) u)) =
                toLpZeroH (Nat.cast_nonneg a) u :=
              toLpZeroH_eq_of_toDistr_eq le_rfl (Nat.cast_nonneg a) (by simp)
            rw [hdw_lp, hu_lp]
      rw [hsum_eq]
      exact (p1 + p2).memSobolev_toDistr
    have hmem : MemSobolev ((m + 1 : ℕ) : ℝ) 2 pm.toDistr := by
      simpa [Nat.cast_add, Nat.cast_one] using memSobolev_add_one_of_lineDerivOp bn pm hderiv
    refine ⟨hmem.toBesselPotentialSpace, ?_⟩
    have hEq : toLpZeroH (Nat.cast_nonneg (m + 1)) hmem.toBesselPotentialSpace =
        toLpZeroH (Nat.cast_nonneg m) pm :=
      toLpZeroH_eq_of_toDistr_eq _ _ (MemSobolev.toBesselPotentialSpace_toDistr _)
    rw [hEq]
    exact hpm

/-- Top-order Leibniz decomposition for `smulSmoothH`: `D^α (g · u) = g · (D^α u) + R`
with `R ∈ H^1(E, ℂ)`. -/
theorem iterLineDeriv_smulSmoothH_decomp {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (k : ℕ) :
    ∀ {g : E → ℝ} (hg : BoundedSmooth g) (α : Fin k → Fin n) (u : H^{(k : ℝ)}(E, ℂ)),
      ∃ R : H^{1}(E, ℂ),
        ((iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
          (smulSmoothH k hg.hasTemperateGrowth_ofReal (hg.iteratedFDeriv_ofReal_bdd k) u)).copy
            0 (by simp)).toDistr =
          (smulSmoothH 0 hg.hasTemperateGrowth_ofReal (hg.iteratedFDeriv_ofReal_bdd 0)
            (((iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) u).copy 0 (by simp)).copy
              ((0 : ℕ) : ℝ) (by simp))).toDistr + R.toDistr := by
  induction k with
  | zero =>
    intro g hg α u
    refine ⟨0, ?_⟩
    simp only [toDistr_copy', toDistr_iterLineDerivH,
      LineDeriv.iteratedLineDerivOp_fin_zero, toDistr_smulSmoothH,
      BesselPotentialSpace.toDistr_zero, add_zero]
  | succ k ih =>
    intro g hg α u
    let v : E := b (α 0)
    let α' : Fin k → Fin n := fun t ↦ α t.succ
    let du : H^{(k : ℝ)}(E, ℂ) :=
      (lineDerivH ((k + 1 : ℕ) : ℝ) v u).copy (k : ℝ) (by push_cast; ring)
    obtain ⟨R₁, hR₁⟩ := ih hg α' du
    have hgv : BoundedSmooth (fun x : E ↦ fderiv ℝ g x v) := hg.fderiv_apply v
    let gu2 : H^{((k + 1 : ℕ) : ℝ)}(E, ℂ) :=
      smulSmoothH (k + 1) hgv.hasTemperateGrowth_ofReal (hgv.iteratedFDeriv_ofReal_bdd (k + 1)) u
    let R₂ : H^{1}(E, ℂ) :=
      (iterLineDerivH k ((k + 1 : ℕ) : ℝ) (fun t ↦ b (α' t)) gu2).copy 1 (by push_cast; ring)
    refine ⟨R₁ + R₂, ?_⟩
    have hfg_eq : (fun x : E ↦ fderiv ℝ (fun y : E ↦ (g y : ℂ)) x v) =
        fun x : E ↦ ((fderiv ℝ g x v : ℝ) : ℂ) := by
      ext x
      have hfd := Complex.ofRealCLM.hasFDerivAt.comp x (hg.1.differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ (Complex.ofRealCLM ∘ g) x v = _
      simpa using congrArg (fun L : E →L[ℝ] ℂ ↦ L v) hfd.fderiv
    have hstep1 : ∂_{v} (smulLeftCLM ℂ (fun y : E ↦ (g y : ℂ)) u.toDistr) =
        gu2.toDistr + (smulSmoothH k hg.hasTemperateGrowth_ofReal
          (hg.iteratedFDeriv_ofReal_bdd k) du).toDistr := by
      rw [TemperedDistribution.lineDerivOp_smulLeftCLM hg.hasTemperateGrowth_ofReal, hfg_eq]
      simp [gu2, du]
    simp only [toDistr_copy', toDistr_iterLineDerivH, toDistr_smulSmoothH,
      BesselPotentialSpace.toDistr_add] at hR₁ ⊢
    rw [LineDeriv.iteratedLineDerivOp_succ_left, lineDerivOp_iteratedLineDerivOp_comm]
    change ∂^{fun t : Fin k ↦ b (α' t)}
      (∂_{v} (smulLeftCLM ℂ (fun y : E ↦ (g y : ℂ)) u.toDistr)) = _
    rw [hstep1, iteratedLineDerivOp_add]
    have hR₂_eq : R₂.toDistr = ∂^{fun t : Fin k ↦ b (α' t)} gu2.toDistr := by
      simp [R₂]
    rw [← hR₂_eq, toDistr_smulSmoothH, hR₁]
    have hdu_comm : ∂^{fun t : Fin k ↦ b (α' t)} du.toDistr =
        ∂^{fun t : Fin (k + 1) ↦ b (α t)} u.toDistr := by
      simp only [du, toDistr_copy', toDistr_lineDerivH]
      rw [← lineDerivOp_iteratedLineDerivOp_comm, LineDeriv.iteratedLineDerivOp_succ_left]
      rfl
    rw [hdu_comm]
    abel

/-- Top-order Leibniz decomposition for `mulH`: for `k ≥ finrank E + 3` and `1 ≤ j ≤ k`,
`D^α (u · w) = u · (D^α w) + w · (D^α u) + R` with `R ∈ H^{k - j + 1}(E, ℂ)`. -/
theorem iterLineDeriv_mulH_decomp {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {k : ℕ} (hk : Module.finrank ℝ E + 3 ≤ k) (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (α : Fin j → Fin n) (u w : H^{(k : ℝ)}(E, ℂ)) :
    let hk_alg : Module.finrank ℝ E < 2 * (k : ℝ) := by
      exact_mod_cast (by omega : Module.finrank ℝ E < 2 * k)
    let r : ℕ := Module.finrank ℝ E + 2
    let hr : Module.finrank ℝ E < 2 * (r : ℝ) := by
      exact_mod_cast (by omega : Module.finrank ℝ E < 2 * r)
    let hrk : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : r ≤ k)
    let h0 : (0 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
      have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk; linarith
    ∃ R : H^{((k - j + 1 : ℕ) : ℝ)}(E, ℂ),
      (iterLineDerivH j (k : ℝ) (fun t ↦ b (α t)) (mulH hk_alg u w)).toDistr =
        (mulLinfL2H hr (BesselPotentialSpace.inclusion hrk u)
          (BesselPotentialSpace.inclusion h0
            (iterLineDerivH j (k : ℝ) (fun t ↦ b (α t)) w))).toDistr +
        (mulLinfL2H hr (BesselPotentialSpace.inclusion hrk w)
          (BesselPotentialSpace.inclusion h0
            (iterLineDerivH j (k : ℝ) (fun t ↦ b (α t)) u))).toDistr + R.toDistr := by
  intro hk_alg r hr hrk h0
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨0, ?_⟩
      have hhk2 : Module.finrank ℝ E + 2 < 2 * (k : ℝ) := by
        exact_mod_cast (by omega : Module.finrank ℝ E + 2 < 2 * k)
      have h1 : (iterLineDerivH 1 (k : ℝ) (fun t ↦ b (α t)) (mulH hk_alg u w)).toDistr =
          ∂_{b (α 0)} (mulH hk_alg u w).toDistr := by
        rw [toDistr_iterLineDerivH, LineDeriv.iteratedLineDerivOp_succ_left,
          LineDeriv.iteratedLineDerivOp_fin_zero]
      rw [h1, lineDeriv_mulH hhk2 (b (α 0)) u w, BesselPotentialSpace.toDistr_add,
        BesselPotentialSpace.toDistr_zero, add_zero, add_comm]
      have hiter1 : ∀ z : H^{(k : ℝ)}(E, ℂ),
          (iterLineDerivH 1 (k : ℝ) (fun t ↦ b (α t)) z).toDistr =
            (lineDerivH (k : ℝ) (b (α 0)) z).toDistr := fun z ↦ by
        rw [toDistr_iterLineDerivH, LineDeriv.iteratedLineDerivOp_succ_left,
          LineDeriv.iteratedLineDerivOp_fin_zero, toDistr_lineDerivH]
      congr 1
      · rw [mulH_comm]
        exact toDistr_mulH_eq_mulLinfL2H_of_toDistr_eq _ hr _ _ _ _ (by simp)
          (by simp [hiter1 w])
      · exact toDistr_mulH_eq_mulLinfL2H_of_toDistr_eq _ hr _ _ _ _ (by simp)
          (by simp [hiter1 u])
    · have hj1' : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hjk' : j ≤ k := by omega
      let α' : Fin j → Fin n := fun t ↦ α t.succ
      let v : E := b (α 0)
      have h0' : (0 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
        have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk'; linarith
      obtain ⟨R', hR'⟩ := ih hj1' hjk' α'
      have h1_le_kj : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
        linarith
      have hr2 : Module.finrank ℝ E + 2 < 2 * (r : ℝ) := by
        exact_mod_cast (by omega : Module.finrank ℝ E + 2 < 2 * r)
      have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        linarith
      let ur : H^{(r : ℝ)}(E, ℂ) := BesselPotentialSpace.inclusion hrk u
      let wr : H^{(r : ℝ)}(E, ℂ) := BesselPotentialSpace.inclusion hrk w
      let Dw : H^{((k - j : ℕ) : ℝ)}(E, ℂ) :=
        (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) w).copy ((k - j : ℕ) : ℝ)
          (by rw [Nat.cast_sub hjk'])
      let Du : H^{((k - j : ℕ) : ℝ)}(E, ℂ) :=
        (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) u).copy ((k - j : ℕ) : ℝ)
          (by rw [Nat.cast_sub hjk'])
      let du1 : H^{((k - 1 : ℕ) : ℝ)}(E, ℂ) :=
        (lineDerivH (k : ℝ) v u).copy ((k - 1 : ℕ) : ℝ)
          (by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one])
      let dw1 : H^{((k - 1 : ℕ) : ℝ)}(E, ℂ) :=
        (lineDerivH (k : ℝ) v w).copy ((k - 1 : ℕ) : ℝ)
          (by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one])
      have hm_eq : k - (j + 1) + 1 = k - j := by omega
      obtain ⟨P1, hP1⟩ := memSobolev_prod (k - j) (a := k - 1) (b := k - j)
        (by omega) le_rfl (by omega) du1 Dw
      obtain ⟨P2, hP2⟩ := memSobolev_prod (k - j) (a := k - 1) (b := k - j)
        (by omega) le_rfl (by omega) dw1 Du
      let dR' : H^{((k - j : ℕ) : ℝ)}(E, ℂ) :=
        (lineDerivH ((k - j + 1 : ℕ) : ℝ) v R').copy ((k - j : ℕ) : ℝ) (by push_cast; ring)
      refine ⟨(P1 + P2 + dR').copy ((k - (j + 1) + 1 : ℕ) : ℝ) (by rw [hm_eq]), ?_⟩
      have hleft : (iterLineDerivH (j + 1) (k : ℝ) (fun t ↦ b (α t)) (mulH hk_alg u w)).toDistr =
          ∂_{v} (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) (mulH hk_alg u w)).toDistr := by
        rw [toDistr_iterLineDerivH, toDistr_iterLineDerivH,
          LineDeriv.iteratedLineDerivOp_succ_left]
        rfl
      rw [hleft, hR', LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_add]
      have hterm_u : ∂_{v} (mulLinfL2H hr ur
          (BesselPotentialSpace.inclusion h0'
            (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) w))).toDistr =
          P1.toDistr +
            (mulLinfL2H hr ur (BesselPotentialSpace.inclusion h0
              (iterLineDerivH (j + 1) (k : ℝ) (fun t ↦ b (α t)) w))).toDistr := by
        have hinc_eq : BesselPotentialSpace.inclusion h0'
            (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) w) =
            BesselPotentialSpace.inclusion zero_le_one
              (BesselPotentialSpace.inclusion h1_le_kj
                (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) w)) :=
          BesselPotentialSpace.ext (by simp)
        rw [hinc_eq, lineDeriv_mulLinfL2H hr2 v ur _, BesselPotentialSpace.toDistr_add]
        congr 1
        · rw [← toDistr_toLpZeroH le_rfl, ← toDistr_toLpZeroH (Nat.cast_nonneg (k - j))]
          congr 1; refine Lp.ext ?_; rw [toLpZeroH_zero]
          filter_upwards [toLp_mulLinfL2H_ae
            (by linarith : Module.finrank ℝ E < 2 * ((r : ℝ) - 1)) (lineDerivH (r : ℝ) v ur)
            (BesselPotentialSpace.inclusion zero_le_one
              (BesselPotentialSpace.inclusion h1_le_kj _)), hP1] with x hx hy
          rw [hx, hy, ← toLpZeroH_zero]
          have hdu_lp : toLpZeroH hr1_nn (lineDerivH (r : ℝ) v ur) =
              toLpZeroH (Nat.cast_nonneg (k - 1)) du1 :=
            toLpZeroH_eq_of_toDistr_eq _ _ (by simp [ur, du1, toDistr_copy'])
          have hDw_lp : toLpZeroH le_rfl (BesselPotentialSpace.inclusion zero_le_one
              (BesselPotentialSpace.inclusion h1_le_kj
                (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) w))) =
              toLpZeroH (Nat.cast_nonneg (k - j)) Dw :=
            toLpZeroH_eq_of_toDistr_eq _ _ (by simp [Dw, toDistr_copy'])
          rw [hdu_lp, hDw_lp]
        · congr 2
          refine BesselPotentialSpace.ext ?_
          simp only [BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH,
            toDistr_iterLineDerivH]
          rw [LineDeriv.iteratedLineDerivOp_succ_left]
          rfl
      have hterm_w : ∂_{v} (mulLinfL2H hr wr
          (BesselPotentialSpace.inclusion h0'
            (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) u))).toDistr =
          P2.toDistr +
            (mulLinfL2H hr wr (BesselPotentialSpace.inclusion h0
              (iterLineDerivH (j + 1) (k : ℝ) (fun t ↦ b (α t)) u))).toDistr := by
        have hinc_eq : BesselPotentialSpace.inclusion h0'
            (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) u) =
            BesselPotentialSpace.inclusion zero_le_one
              (BesselPotentialSpace.inclusion h1_le_kj
                (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) u)) :=
          BesselPotentialSpace.ext (by simp)
        rw [hinc_eq, lineDeriv_mulLinfL2H hr2 v wr _, BesselPotentialSpace.toDistr_add]
        congr 1
        · rw [← toDistr_toLpZeroH le_rfl, ← toDistr_toLpZeroH (Nat.cast_nonneg (k - j))]
          congr 1; refine Lp.ext ?_; rw [toLpZeroH_zero]
          filter_upwards [toLp_mulLinfL2H_ae
            (by linarith : Module.finrank ℝ E < 2 * ((r : ℝ) - 1)) (lineDerivH (r : ℝ) v wr)
            (BesselPotentialSpace.inclusion zero_le_one
              (BesselPotentialSpace.inclusion h1_le_kj _)), hP2] with x hx hy
          rw [hx, hy, ← toLpZeroH_zero]
          have hdw_lp : toLpZeroH hr1_nn (lineDerivH (r : ℝ) v wr) =
              toLpZeroH (Nat.cast_nonneg (k - 1)) dw1 :=
            toLpZeroH_eq_of_toDistr_eq _ _ (by simp [wr, dw1, toDistr_copy'])
          have hDu_lp : toLpZeroH le_rfl (BesselPotentialSpace.inclusion zero_le_one
              (BesselPotentialSpace.inclusion h1_le_kj
                (iterLineDerivH j (k : ℝ) (fun t ↦ b (α' t)) u))) =
              toLpZeroH (Nat.cast_nonneg (k - j)) Du :=
            toLpZeroH_eq_of_toDistr_eq _ _ (by simp [Du, toDistr_copy'])
          rw [hdw_lp, hDu_lp]
        · congr 2
          refine BesselPotentialSpace.ext ?_
          simp only [BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH,
            toDistr_iterLineDerivH]
          rw [LineDeriv.iteratedLineDerivOp_succ_left]
          rfl
      have hdR'_eq : ∂_{v} R'.toDistr = dR'.toDistr := by simp [dR']
      rw [hterm_u, hterm_w, hdR'_eq]
      simp only [toDistr_copy', BesselPotentialSpace.toDistr_add]
      abel

end SobolevRegularity

section TopNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Squared top-order `L²` seminorm `∑_{α : Fin k → Fin n} ‖∂^α w‖_{H^0}^2` on `H^k(E, ℂ)`. -/
def topNormSq {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ) (w : H^{(k : ℝ)}(E, ℂ)) : ℝ :=
  ∑ α : Fin k → Fin n,
    ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) w).copy 0 (by simp)‖ ^ 2

/-- Top-order `L²` seminorm `√(∑_{α : Fin k → Fin n} ‖∂^α w‖_{H^0}^2)` on `H^k(E, ℂ)`. -/
def topNorm {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ) (w : H^{(k : ℝ)}(E, ℂ)) : ℝ :=
  Real.sqrt (topNormSq b k w)

theorem topNormSq_nonneg {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (w : H^{(k : ℝ)}(E, ℂ)) : 0 ≤ topNormSq b k w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem topNorm_nonneg {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (w : H^{(k : ℝ)}(E, ℂ)) : 0 ≤ topNorm b k w :=
  Real.sqrt_nonneg _

private theorem sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]⟩

private theorem sum_triple_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, f a b c = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  trans ∑ a : α, ∑ c : γ, ∑ b : β, f a b c
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

/-- Euclidean Minkowski inequality on a finite index type. -/
private theorem sqrt_sum_add_sq_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    Real.sqrt (∑ i : ι, (x i + y i) ^ 2) ≤
      Real.sqrt (∑ i : ι, (x i) ^ 2) + Real.sqrt (∑ i : ι, (y i) ^ 2) := by
  let vx : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let vy : EuclideanSpace ℝ ι := WithLp.toLp 2 y
  have h := norm_add_le vx vy
  simpa [vx, vy, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using h

/-- Monotonicity of the Euclidean `ℓ²` norm on nonnegative tuples. -/
private theorem sqrt_sum_sq_le {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    Real.sqrt (∑ i : ι, (x i) ^ 2) ≤ Real.sqrt (∑ i : ι, (y i) ^ 2) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hx i) (hxy i) 2)

@[simp] theorem topNorm_zero {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ) :
    topNorm b k (0 : H^{(k : ℝ)}(E, ℂ)) = 0 := by
  simp [topNorm, topNormSq]

@[simp] theorem topNorm_neg {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (w : H^{(k : ℝ)}(E, ℂ)) : topNorm b k (-w) = topNorm b k w := by
  simp [topNorm, topNormSq]

@[simp] theorem topNorm_smul {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (c : ℂ) (w : H^{(k : ℝ)}(E, ℂ)) :
    topNorm b k (c • w) = ‖c‖ * topNorm b k w := by
  simp only [topNorm, topNormSq, map_smul, copy_smul', norm_smul, mul_pow,
    ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

theorem topNorm_add_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (u w : H^{(k : ℝ)}(E, ℂ)) :
    topNorm b k (u + w) ≤ topNorm b k u + topNorm b k w := by
  refine (sqrt_sum_sq_le (fun _ ↦ norm_nonneg _) fun α ↦ ?_).trans (sqrt_sum_add_sq_le _ _)
  rw [map_add, copy_add']
  exact norm_add_le _ _

theorem topNorm_sub_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (u w : H^{(k : ℝ)}(E, ℂ)) :
    topNorm b k (u - w) ≤ topNorm b k u + topNorm b k w := by
  rw [sub_eq_add_neg, ← topNorm_neg b k w]
  exact topNorm_add_le b k u (-w)

theorem topNorm_sum_le {ι : Type*} {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (s : Finset ι) (f : ι → H^{(k : ℝ)}(E, ℂ)) :
    topNorm b k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, topNorm b k (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [topNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (topNorm_add_le b k _ _).trans (add_le_add le_rfl ih)

/-- Recursive splitting of `topNormSq` from order `k + 1` to order `k`. -/
theorem topNormSq_succ {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (w : H^{((k + 1 : ℕ) : ℝ)}(E, ℂ)) :
    topNormSq b (k + 1) w =
      ∑ i : Fin n, topNormSq b k
        ((lineDerivH ((k + 1 : ℕ) : ℝ) (b i) w).copy (k : ℝ) (by push_cast; ring)) := by
  rw [topNormSq, ← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [topNormSq]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 2
  refine BesselPotentialSpace.ext ?_
  simp only [toDistr_copy', toDistr_iterLineDerivH, toDistr_lineDerivH, Fin.consEquiv_apply]
  rw [LineDeriv.iteratedLineDerivOp_succ_left, lineDerivOp_iteratedLineDerivOp_comm]
  congr 1

/-- Difference-quotient `H^k` norm bounded by a `τ`-independent constant plus
`(2π)^{-k} * topNorm b k (diffQuotH k τ e u)`. -/
theorem exists_norm_diffQuotH_le_of_topNorm {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (k : ℕ) (e : E) (u : H^{(k : ℝ)}(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      ‖diffQuotH (k : ℝ) τ e u‖ ≤ C + ((2 * π) ^ k)⁻¹ * topNorm b k (diffQuotH (k : ℝ) τ e u) := by
  suffices hsq : ∃ A : ℝ, 0 ≤ A ∧ ∀ τ : ℝ,
      ‖diffQuotH (k : ℝ) τ e u‖ ^ 2 ≤
        A + (((2 * π) ^ 2)⁻¹) ^ k * topNormSq b k (diffQuotH (k : ℝ) τ e u) by
    obtain ⟨A, hA, hle⟩ := hsq
    refine ⟨Real.sqrt A, Real.sqrt_nonneg A, fun τ ↦ ?_⟩
    have h1 := Real.sqrt_le_sqrt (hle τ)
    rw [Real.sqrt_sq (norm_nonneg _)] at h1
    refine h1.trans ((sqrt_add_le' hA (mul_nonneg (by positivity)
      (topNormSq_nonneg b k _))).trans ?_)
    have hcoeff : Real.sqrt ((((2 * π) ^ 2)⁻¹) ^ k * topNormSq b k (diffQuotH (k : ℝ) τ e u)) =
        ((2 * π) ^ k)⁻¹ * topNorm b k (diffQuotH (k : ℝ) τ e u) := by
      rw [Real.sqrt_mul (by positivity), topNorm]
      congr 1
      have hpow : ((((2 * π) ^ 2)⁻¹ : ℝ) ^ k) = (((2 * π) ^ k)⁻¹) ^ 2 := by
        rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
      rw [hpow, Real.sqrt_sq (by positivity)]
    linarith
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun τ ↦ ?_⟩
    simp only [pow_zero, one_mul, zero_add, topNormSq]
    have hcard : (Finset.univ : Finset (Fin 0 → Fin n)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i ↦ Fin.elim0 i
    rw [hcard, Finset.sum_singleton]
    have hEq : ‖(iterLineDerivH 0 ((0 : ℕ) : ℝ) (fun t : Fin 0 ↦ b (Fin.elim0 t))
        (diffQuotH ((0 : ℕ) : ℝ) τ e u)).copy 0 (by simp)‖ =
        ‖diffQuotH ((0 : ℕ) : ℝ) τ e u‖ := by
      have hsame : (iterLineDerivH 0 ((0 : ℕ) : ℝ) (fun t : Fin 0 ↦ b (Fin.elim0 t))
          (diffQuotH ((0 : ℕ) : ℝ) τ e u)).copy 0 (by simp) =
          (diffQuotH ((0 : ℕ) : ℝ) τ e u).copy 0 (by simp) :=
        BesselPotentialSpace.ext (by
          rw [toDistr_copy', toDistr_copy', toDistr_iterLineDerivH,
            LineDeriv.iteratedLineDerivOp_fin_zero])
      rw [hsame, norm_copy']
    rw [hEq]
  | succ k ih =>
    let du : Fin n → H^{(k : ℝ)}(E, ℂ) := fun i ↦
      (lineDerivH ((k + 1 : ℕ) : ℝ) (b i) u).copy (k : ℝ) (by push_cast; ring)
    have hAi : ∀ i : Fin n, ∃ A : ℝ, 0 ≤ A ∧ ∀ τ : ℝ,
        ‖diffQuotH (k : ℝ) τ e (du i)‖ ^ 2 ≤
          A + (((2 * π) ^ 2)⁻¹) ^ k * topNormSq b k (diffQuotH (k : ℝ) τ e (du i)) :=
      fun i ↦ ih (du i)
    choose Ai hAi_nonneg hAi_le using hAi
    refine ⟨(2 * π * ‖e‖ * ‖u‖) ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ i : Fin n, Ai i,
      add_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ hAi_nonneg i)), fun τ ↦ ?_⟩
    let w : H^{(k : ℝ) + 1}(E, ℂ) :=
      (diffQuotH ((k + 1 : ℕ) : ℝ) τ e u).copy ((k : ℝ) + 1) (by push_cast; ring)
    have hw_norm : ‖diffQuotH ((k + 1 : ℕ) : ℝ) τ e u‖ = ‖w‖ := (norm_copy' _ _).symm
    rw [hw_norm, norm_sq_add_one_eq b (k : ℝ) w]
    have hlow : ‖BesselPotentialSpace.inclusion (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) w‖ ≤
        2 * π * ‖e‖ * ‖u‖ := by
      have hinc : BesselPotentialSpace.inclusion (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) w =
          diffQuotH (k : ℝ) τ e (BesselPotentialSpace.inclusion (by push_cast; linarith) u) :=
        BesselPotentialSpace.ext (by
          simp only [w, BesselPotentialSpace.toDistr_inclusion, toDistr_copy', toDistr_diffQuotH])
      rw [hinc]
      have hle := norm_diffQuotH_le (k : ℝ) τ e (u.copy ((k : ℝ) + 1) (by push_cast; ring))
      have hcopy : BesselPotentialSpace.inclusion (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
          (u.copy ((k : ℝ) + 1) (by push_cast; ring)) =
          BesselPotentialSpace.inclusion (by push_cast; linarith) u :=
        BesselPotentialSpace.ext (by simp)
      rw [hcopy, norm_copy'] at hle
      exact hle
    have hlow_sq : ‖BesselPotentialSpace.inclusion (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) w‖ ^ 2 ≤
        (2 * π * ‖e‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlow 2
    have hhi_eq : ∀ i : Fin n,
        BesselPotentialSpace.inclusion (by linarith : (k : ℝ) ≤ (k : ℝ) + 1 - 1)
          (lineDerivH ((k : ℝ) + 1) (b i) w) = diffQuotH (k : ℝ) τ e (du i) := fun i ↦ by
      refine BesselPotentialSpace.ext ?_
      have hcomm := congrArg BesselPotentialSpace.toDistr
        (diffQuotH_lineDerivH ((k + 1 : ℕ) : ℝ) τ e (b i) u)
      simp only [w, du, BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH,
        toDistr_copy', toDistr_diffQuotH] at hcomm ⊢
      exact hcomm
    have hsum_le : ∑ i : Fin n,
        ‖BesselPotentialSpace.inclusion (by linarith : (k : ℝ) ≤ (k : ℝ) + 1 - 1)
          (lineDerivH ((k : ℝ) + 1) (b i) w)‖ ^ 2 ≤
        (∑ i : Fin n, Ai i) + (((2 * π) ^ 2)⁻¹) ^ k *
          topNormSq b (k + 1) (diffQuotH ((k + 1 : ℕ) : ℝ) τ e u) := by
      have htop_eq : topNormSq b (k + 1) (diffQuotH ((k + 1 : ℕ) : ℝ) τ e u) =
          ∑ i : Fin n, topNormSq b k (diffQuotH (k : ℝ) τ e (du i)) := by
        rw [topNormSq_succ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine BesselPotentialSpace.ext ?_
        have hcomm := congrArg BesselPotentialSpace.toDistr
          (diffQuotH_lineDerivH ((k + 1 : ℕ) : ℝ) τ e (b i) u)
        simp only [du, toDistr_copy', toDistr_lineDerivH, toDistr_diffQuotH] at hcomm ⊢
        exact hcomm
      rw [htop_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hhi_eq i]
      exact hAi_le i τ
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((2 * π) ^ 2)⁻¹)
    calc ‖BesselPotentialSpace.inclusion (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) w‖ ^ 2 +
            ((2 * π) ^ 2)⁻¹ * ∑ i : Fin n,
              ‖BesselPotentialSpace.inclusion (by linarith : (k : ℝ) ≤ (k : ℝ) + 1 - 1)
                (lineDerivH ((k : ℝ) + 1) (b i) w)‖ ^ 2
        ≤ (2 * π * ‖e‖ * ‖u‖) ^ 2 + ((2 * π) ^ 2)⁻¹ *
            ((∑ i : Fin n, Ai i) + (((2 * π) ^ 2)⁻¹) ^ k *
              topNormSq b (k + 1) (diffQuotH ((k + 1 : ℕ) : ℝ) τ e u)) :=
          add_le_add hlow_sq hmul
      _ = ((2 * π * ‖e‖ * ‖u‖) ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ i : Fin n, Ai i) +
            (((2 * π) ^ 2)⁻¹) ^ (k + 1) *
              topNormSq b (k + 1) (diffQuotH ((k + 1 : ℕ) : ℝ) τ e u) := by
          rw [pow_succ']; ring

/-- `k`-independent top-order `L²` bound for `besselNegTwoH`:
`topNorm b (k + 2) (besselNegTwoH k w) ≤ (2π)^2 * topNorm b k w`. -/
theorem topNorm_besselNegTwoH_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (w : H^{(k : ℝ)}(E, ℂ)) :
    topNorm b (k + 2)
        ((besselNegTwoH (k : ℝ) w).copy ((k + 2 : ℕ) : ℝ) (by push_cast; ring)) ≤
      (2 * π) ^ 2 * topNorm b k w := by
  have hsq : topNormSq b (k + 2)
      ((besselNegTwoH (k : ℝ) w).copy ((k + 2 : ℕ) : ℝ) (by push_cast; ring)) ≤
      (2 * π) ^ 4 * topNormSq b k w := by
    rw [topNormSq_succ]
    have hstep2 : ∀ i : Fin n,
        topNormSq b (k + 1)
          ((lineDerivH ((k + 2 : ℕ) : ℝ) (b i)
            ((besselNegTwoH (k : ℝ) w).copy ((k + 2 : ℕ) : ℝ) (by push_cast; ring))).copy
              ((k + 1 : ℕ) : ℝ) (by push_cast; ring)) =
        ∑ j : Fin n, ∑ α : Fin k → Fin n,
          ‖rieszSecondH 0 (b i) (b j)
            ((iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) w).copy 0 (by simp))‖ ^ 2 := by
      intro i
      rw [topNormSq_succ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [topNormSq]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 2
      refine BesselPotentialSpace.ext ?_
      simp only [toDistr_copy', toDistr_iterLineDerivH, toDistr_lineDerivH,
        toDistr_besselNegTwoH, toDistr_rieszSecondH]
      rw [← lineDerivOp_iteratedLineDerivOp_comm, ← lineDerivOp_iteratedLineDerivOp_comm,
        iteratedLineDerivOp_besselPotential_comm, TemperedDistribution.lineDerivOp_comm]
    simp_rw [hstep2]
    rw [sum_triple_swap, topNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    exact sum_norm_sq_rieszSecondH_le b 0
      ((iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) w).copy 0 (by simp))
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (by positivity), show (2 * π : ℝ) ^ 4 = ((2 * π) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)] at h1
  exact h1

/-- `k`-independent top-order `L²` bound for `laplacianH`:
`topNorm b k (laplacianH (k + 2) u) ≤ √n * topNorm b (k + 2) u`. -/
theorem topNorm_laplacianH_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (u : H^{((k + 2 : ℕ) : ℝ)}(E, ℂ)) :
    topNorm b k ((laplacianH ((k + 2 : ℕ) : ℝ) u).copy (k : ℝ) (by push_cast; ring)) ≤
      Real.sqrt n * topNorm b (k + 2) u := by
  have hsq : topNormSq b k
      ((laplacianH ((k + 2 : ℕ) : ℝ) u).copy (k : ℝ) (by push_cast; ring)) ≤
      (n : ℝ) * topNormSq b (k + 2) u := by
    let D2 : Fin n → Fin n → (Fin k → Fin n) → H^{0}(E, ℂ) := fun i j α ↦
      (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
        ((lineDerivH ((k + 1 : ℕ) : ℝ) (b j)
          ((lineDerivH ((k + 2 : ℕ) : ℝ) (b i) u).copy ((k + 1 : ℕ) : ℝ)
            (by push_cast; ring))).copy (k : ℝ) (by push_cast; ring))).copy 0 (by simp)
    have hlap_eq : ∀ α : Fin k → Fin n,
        ((iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
          ((laplacianH ((k + 2 : ℕ) : ℝ) u).copy (k : ℝ) (by push_cast; ring))).copy 0 (by simp)) =
        ∑ i : Fin n, D2 i i α := by
      intro α
      refine BesselPotentialSpace.ext ?_
      have hsum_distr : ∀ (s : Finset (Fin n)) (f : Fin n → H^{0}(E, ℂ)),
          (∑ i ∈ s, f i).toDistr = ∑ i ∈ s, (f i).toDistr := fun s f ↦ by
        classical
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum_distr]
      simp only [D2, toDistr_copy', toDistr_iterLineDerivH, toDistr_laplacianH,
        toDistr_lineDerivH, TemperedDistribution.laplacian_eq_sum b]
      exact iteratedLineDerivOp_sum Finset.univ k (fun t ↦ b (α t)) _
    have htop2 : topNormSq b (k + 2) u =
        ∑ α : Fin k → Fin n, ∑ i : Fin n, ∑ j : Fin n, ‖D2 i j α‖ ^ 2 := by
      rw [topNormSq_succ]
      simp_rw [topNormSq_succ, topNormSq]
      rw [sum_triple_swap]
    rw [topNormSq, htop2, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [hlap_eq α]
    have hcs : ‖∑ i : Fin n, D2 i i α‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖D2 i i α‖ ^ 2 := by
      have h1 : ‖∑ i : Fin n, D2 i i α‖ ≤ ∑ i : Fin n, ‖D2 i i α‖ := norm_sum_le _ _
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖D2 i i α‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.single_le_sum (f := fun j ↦ ‖D2 i j α‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (Nat.cast_nonneg n)] at h1
  exact h1

/-- `k`-independent top-order `L²` bound for any pure second derivative `∂_p ∂_q u`:
`topNorm b k (∂_p ∂_q u) ≤ topNorm b (k + 2) u`. -/
theorem topNorm_lineDerivH_two_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (k : ℕ)
    (p q : Fin n) (u : H^{((k + 2 : ℕ) : ℝ)}(E, ℂ)) :
    topNorm b k
        ((lineDerivH (((k + 2 : ℕ) : ℝ) - 1) (b p)
          (lineDerivH ((k + 2 : ℕ) : ℝ) (b q) u)).copy (k : ℝ) (by push_cast; ring)) ≤
      topNorm b (k + 2) u := by
  refine Real.sqrt_le_sqrt ?_
  rw [topNormSq_succ]
  refine (Finset.single_le_sum (f := fun i ↦ topNormSq b (k + 1) _)
    (fun i _ ↦ topNormSq_nonneg b (k + 1) _) (Finset.mem_univ q)).trans' ?_
  rw [topNormSq_succ]
  refine (Finset.single_le_sum (f := fun j ↦ topNormSq b k _)
    (fun j _ ↦ topNormSq_nonneg b k _) (Finset.mem_univ p)).trans' ?_
  refine le_of_eq (Finset.sum_congr rfl fun α _ ↦ ?_)
  congr 2
  exact BesselPotentialSpace.ext (by simp [toDistr_copy'])

/-- `τ`-independent top-order `L²` bound on `diffQuotH k τ e (inc u)` when `u ∈ H^{k + 1}`. -/
theorem exists_topNorm_diffQuotH_le_of_succ {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (k : ℕ) (e : E) (u : H^{((k + 1 : ℕ) : ℝ)}(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      topNorm b k (diffQuotH (k : ℝ) τ e
        (BesselPotentialSpace.inclusion (by push_cast; linarith) u)) ≤ C := by
  let cα : (Fin k → Fin n) → ℝ := fun α ↦
    2 * π * ‖e‖ * ‖(iterLineDerivH k ((k + 1 : ℕ) : ℝ) (fun t ↦ b (α t)) u).copy (0 + 1)
      (by push_cast; ring)‖
  refine ⟨Real.sqrt (∑ α : Fin k → Fin n, (cα α) ^ 2), Real.sqrt_nonneg _, fun τ ↦ ?_⟩
  refine sqrt_sum_sq_le (fun _ ↦ norm_nonneg _) fun α ↦ ?_
  have hEq : (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
      (diffQuotH (k : ℝ) τ e (BesselPotentialSpace.inclusion (by push_cast; linarith) u))).copy
        0 (by simp) =
      diffQuotH 0 τ e (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1)
        ((iterLineDerivH k ((k + 1 : ℕ) : ℝ) (fun t ↦ b (α t)) u).copy (0 + 1)
          (by push_cast; ring))) := by
    refine BesselPotentialSpace.ext ?_
    have hcomm := congrArg BesselPotentialSpace.toDistr
      (diffQuotH_iterLineDerivH k (k : ℝ) τ e (fun t ↦ b (α t))
        (BesselPotentialSpace.inclusion (by push_cast; linarith) u))
    simpa [toDistr_copy', toDistr_diffQuotH] using hcomm
  rw [hEq]
  simpa [cα] using norm_diffQuotH_le 0 τ e
    ((iterLineDerivH k ((k + 1 : ℕ) : ℝ) (fun t ↦ b (α t)) u).copy (0 + 1) (by push_cast; ring))

/-- **`k`-independent top-order `L²` bound for `diffQuotH` of a smooth multiplier `g · u`**:
for `g` `BoundedSmooth` with `‖g‖_∞ ≤ M`,
`topNorm b k (Δ_τ^e (g · u)) ≤ M * topNorm b k (Δ_τ^e u) + C(k, g, u, e)`. -/
theorem exists_topNorm_diffQuotH_smulSmoothH_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (k : ℕ) {g : E → ℝ} (hg : BoundedSmooth g) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ x : E, ‖(g x : ℂ)‖ ≤ M) (e : E) (u : H^{(k : ℝ)}(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      topNorm b k (diffQuotH (k : ℝ) τ e
        (smulSmoothH k hg.hasTemperateGrowth_ofReal (hg.iteratedFDeriv_ofReal_bdd k) u)) ≤
        M * topNorm b k (diffQuotH (k : ℝ) τ e u) + C := by
  obtain ⟨M₁, hM₁, hg₁⟩ := hg.exists_norm_fderiv_le
  have hdecomp := fun α : Fin k → Fin n ↦ iterLineDeriv_smulSmoothH_decomp b k hg α u
  choose R hR using hdecomp
  let R' : (Fin k → Fin n) → H^{(0 : ℝ) + 1}(E, ℂ) := fun α ↦ (R α).copy (0 + 1) (by norm_num)
  let cα : (Fin k → Fin n) → ℝ := fun α ↦
    M₁ * ‖e‖ * ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) u).copy 0 (by simp)‖ +
      2 * π * ‖e‖ * ‖R' α‖
  refine ⟨Real.sqrt (∑ α : Fin k → Fin n, (cα α) ^ 2), Real.sqrt_nonneg _, fun τ ↦ ?_⟩
  have hpoint : ∀ α : Fin k → Fin n,
      ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
        (diffQuotH (k : ℝ) τ e
          (smulSmoothH k hg.hasTemperateGrowth_ofReal (hg.iteratedFDeriv_ofReal_bdd k) u))).copy
            0 (by simp)‖ ≤
      M * ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
        (diffQuotH (k : ℝ) τ e u)).copy 0 (by simp)‖ + cα α := by
    intro α
    let duα : H^{0}(E, ℂ) :=
      (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) u).copy 0 (by simp)
    have hsplit : (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
        (diffQuotH (k : ℝ) τ e
          (smulSmoothH k hg.hasTemperateGrowth_ofReal (hg.iteratedFDeriv_ofReal_bdd k) u))).copy
            0 (by simp) =
        diffQuotH 0 τ e ((smulSmoothH 0 hg.hasTemperateGrowth_ofReal
          (hg.iteratedFDeriv_ofReal_bdd 0) (duα.copy ((0 : ℕ) : ℝ) (by simp))).copy 0 (by simp)) +
        diffQuotH 0 τ e (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1)
          (R' α)) := by
      refine BesselPotentialSpace.ext ?_
      have h1 := congrArg BesselPotentialSpace.toDistr
        (diffQuotH_iterLineDerivH k (k : ℝ) τ e (fun t ↦ b (α t))
          (smulSmoothH k hg.hasTemperateGrowth_ofReal (hg.iteratedFDeriv_ofReal_bdd k) u))
      have h2 := congrArg (diffQuotDist τ e) (hR α)
      simp only [toDistr_copy', toDistr_diffQuotH, BesselPotentialSpace.toDistr_add,
        map_add] at h1 h2 ⊢
      rw [h1]
      simpa [duα, R', toDistr_copy', toDistr_diffQuotH] using h2
    have hdu_comm : diffQuotH 0 τ e duα =
        (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) (diffQuotH (k : ℝ) τ e u)).copy
          0 (by simp) := by
      refine BesselPotentialSpace.ext ?_
      have h1 := congrArg BesselPotentialSpace.toDistr
        (diffQuotH_iterLineDerivH k (k : ℝ) τ e (fun t ↦ b (α t)) u)
      simpa [duα, toDistr_copy', toDistr_diffQuotH] using h1.symm
    rw [hsplit]
    have hsm := norm_diffQuotH_smulSmoothH_zero_le hg.hasTemperateGrowth_ofReal hM hM₁ hgM hg₁
      (hg.iteratedFDeriv_ofReal_bdd 0) τ e duα
    have hRle := norm_diffQuotH_le 0 τ e (R' α)
    rw [hdu_comm] at hsm
    refine (norm_add_le _ _).trans ?_
    have hadd := add_le_add hsm hRle
    linarith
  refine (sqrt_sum_sq_le (fun _ ↦ norm_nonneg _) hpoint).trans ?_
  refine (sqrt_sum_add_sq_le _ _).trans ?_
  have hscale : Real.sqrt (∑ α : Fin k → Fin n,
      (M * ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
        (diffQuotH (k : ℝ) τ e u)).copy 0 (by simp)‖) ^ 2) =
      M * topNorm b k (diffQuotH (k : ℝ) τ e u) := by
    simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM,
      topNorm, topNormSq]
  rw [hscale]

/-- **`k`-independent top-order `L²` bound for `diffQuotH` of a Sobolev product `mulH u w`**:
for `k ≥ finrank E + 3`, with a.e. `L^∞` bounds `M_u, M_w` on `u, w`,
`topNorm b k (Δ_τ^e (u · w)) ≤ M_u * topNorm b k (Δ_τ^e w) + M_w * topNorm b k (Δ_τ^e u) + C`. -/
theorem exists_topNorm_diffQuotH_mulH_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {k : ℕ} (hk : Module.finrank ℝ E + 3 ≤ k)
    {M_u M_w : ℝ} (hMu : 0 ≤ M_u) (hMw : 0 ≤ M_w)
    (u w : H^{(k : ℝ)}(E, ℂ))
    (hu : ∀ᵐ x ∂(volume : Measure E), ‖toLpZeroH (Nat.cast_nonneg k) u x‖ ≤ M_u)
    (hw : ∀ᵐ x ∂(volume : Measure E), ‖toLpZeroH (Nat.cast_nonneg k) w x‖ ≤ M_w)
    (e : E) :
    let hk_alg : Module.finrank ℝ E < 2 * (k : ℝ) := by
      exact_mod_cast (by omega : Module.finrank ℝ E < 2 * k)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      topNorm b k (diffQuotH (k : ℝ) τ e (mulH hk_alg u w)) ≤
        M_u * topNorm b k (diffQuotH (k : ℝ) τ e w) +
        M_w * topNorm b k (diffQuotH (k : ℝ) τ e u) + C := by
  intro hk_alg
  let r : ℕ := Module.finrank ℝ E + 2
  have hr : Module.finrank ℝ E < 2 * (r : ℝ) := by
    exact_mod_cast (by omega : Module.finrank ℝ E < 2 * r)
  have hrk : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : r ≤ k)
  have hr1k : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ k)
  let ur : H^{(r : ℝ)}(E, ℂ) := BesselPotentialSpace.inclusion hrk u
  let wr : H^{(r : ℝ)}(E, ℂ) := BesselPotentialSpace.inclusion hrk w
  obtain ⟨C_inf, hC_inf, hlinf⟩ := exists_ae_norm_toLpZeroH_le (E := E) hr
  have hur_ae : ∀ᵐ x ∂(volume : Measure E), ‖toLpZeroH (Nat.cast_nonneg r) ur x‖ ≤ M_u := by
    have hEq : toLpZeroH (Nat.cast_nonneg r) ur = toLpZeroH (Nat.cast_nonneg k) u :=
      toLpZeroH_eq_of_toDistr_eq _ _ (by simp [ur])
    rw [hEq]; exact hu
  have hwr_ae : ∀ᵐ x ∂(volume : Measure E), ‖toLpZeroH (Nat.cast_nonneg r) wr x‖ ≤ M_w := by
    have hEq : toLpZeroH (Nat.cast_nonneg r) wr = toLpZeroH (Nat.cast_nonneg k) w :=
      toLpZeroH_eq_of_toDistr_eq _ _ (by simp [wr])
    rw [hEq]; exact hw
  have hdecomp := fun α : Fin k → Fin n ↦
    iterLineDeriv_mulH_decomp b hk k (by omega) le_rfl α u w
  choose R hR using hdecomp
  let R1 : (Fin k → Fin n) → H^{(0 : ℝ) + 1}(E, ℂ) := fun α ↦
    (R α).copy (0 + 1) (by rw [Nat.sub_self, zero_add, Nat.cast_one, zero_add])
  let cα : (Fin k → Fin n) → ℝ := fun α ↦
    C_inf * (2 * π * ‖e‖ * ‖u‖) *
      ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) w).copy 0 (by simp)‖ +
    C_inf * (2 * π * ‖e‖ * ‖w‖) *
      ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) u).copy 0 (by simp)‖ +
    2 * π * ‖e‖ * ‖R1 α‖
  refine ⟨Real.sqrt (∑ α : Fin k → Fin n, (cα α) ^ 2), Real.sqrt_nonneg _, fun τ ↦ ?_⟩
  have hdu_norm : ‖diffQuotH (r : ℝ) τ e ur‖ ≤ 2 * π * ‖e‖ * ‖u‖ := by
    have h1 := norm_diffQuotH_le (r : ℝ) τ e (BesselPotentialSpace.inclusion hr1k u)
    have h2 : BesselPotentialSpace.inclusion (by linarith : (r : ℝ) ≤ (r : ℝ) + 1)
        (BesselPotentialSpace.inclusion hr1k u) = ur :=
      BesselPotentialSpace.ext (by simp [ur])
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (BesselPotentialSpace.norm_inclusion_apply_le hr1k u) (by positivity))
  have hdw_norm : ‖diffQuotH (r : ℝ) τ e wr‖ ≤ 2 * π * ‖e‖ * ‖w‖ := by
    have h1 := norm_diffQuotH_le (r : ℝ) τ e (BesselPotentialSpace.inclusion hr1k w)
    have h2 : BesselPotentialSpace.inclusion (by linarith : (r : ℝ) ≤ (r : ℝ) + 1)
        (BesselPotentialSpace.inclusion hr1k w) = wr :=
      BesselPotentialSpace.ext (by simp [wr])
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (BesselPotentialSpace.norm_inclusion_apply_le hr1k w) (by positivity))
  have hpoint : ∀ α : Fin k → Fin n,
      ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
        (diffQuotH (k : ℝ) τ e (mulH hk_alg u w))).copy 0 (by simp)‖ ≤
      (M_u * ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
          (diffQuotH (k : ℝ) τ e w)).copy 0 (by simp)‖ +
        M_w * ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
          (diffQuotH (k : ℝ) τ e u)).copy 0 (by simp)‖) + cα α := by
    intro α
    let dwα : H^{0}(E, ℂ) := (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) w).copy 0 (by simp)
    let duα : H^{0}(E, ℂ) := (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) u).copy 0 (by simp)
    have hsplit : (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
        (diffQuotH (k : ℝ) τ e (mulH hk_alg u w))).copy 0 (by simp) =
        diffQuotH 0 τ e (mulLinfL2H hr ur dwα) +
        diffQuotH 0 τ e (mulLinfL2H hr wr duα) +
        diffQuotH 0 τ e (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1)
          (R1 α)) := by
      refine BesselPotentialSpace.ext ?_
      have h1 := congrArg BesselPotentialSpace.toDistr
        (diffQuotH_iterLineDerivH k (k : ℝ) τ e (fun t ↦ b (α t)) (mulH hk_alg u w))
      have h2 := congrArg (diffQuotDist τ e) (hR α)
      simp only [toDistr_copy', toDistr_diffQuotH, BesselPotentialSpace.toDistr_add,
        map_add] at h1 h2 ⊢
      rw [h1]
      have hdw_eq : BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ (k : ℝ) - (k : ℝ))
          (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) w) = dwα :=
        BesselPotentialSpace.ext (by simp [dwα])
      have hdu_eq : BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ (k : ℝ) - (k : ℝ))
          (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) u) = duα :=
        BesselPotentialSpace.ext (by simp [duα])
      simpa [hdw_eq, hdu_eq, R1, ur, wr, toDistr_copy', toDistr_diffQuotH] using h2
    have hdw_comm : diffQuotH 0 τ e dwα =
        (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) (diffQuotH (k : ℝ) τ e w)).copy 0 (by simp) :=
      BesselPotentialSpace.ext (by
        have h1 := congrArg BesselPotentialSpace.toDistr
          (diffQuotH_iterLineDerivH k (k : ℝ) τ e (fun t ↦ b (α t)) w)
        simpa [dwα, toDistr_copy', toDistr_diffQuotH] using h1.symm)
    have hdu_comm : diffQuotH 0 τ e duα =
        (iterLineDerivH k (k : ℝ) (fun t ↦ b (α t)) (diffQuotH (k : ℝ) τ e u)).copy 0 (by simp) :=
      BesselPotentialSpace.ext (by
        have h1 := congrArg BesselPotentialSpace.toDistr
          (diffQuotH_iterLineDerivH k (k : ℝ) τ e (fun t ↦ b (α t)) u)
        simpa [duα, toDistr_copy', toDistr_diffQuotH] using h1.symm)
    have hb1 := norm_diffQuotH_mulLinfL2H_le hr hMu hur_ae τ e dwα
    have hb2 := norm_diffQuotH_mulLinfL2H_le hr hMw hwr_ae τ e duα
    have hb1_rem : ‖mulLinfL2H hr (diffQuotH (r : ℝ) τ e ur) dwα‖ ≤
        C_inf * (2 * π * ‖e‖ * ‖u‖) * ‖dwα‖ := by
      refine (norm_mulLinfL2H_le_of_ae_le hr
        (mul_nonneg hC_inf (norm_nonneg _)) (hlinf _) dwα).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdu_norm hC_inf) (norm_nonneg _)
    have hb2_rem : ‖mulLinfL2H hr (diffQuotH (r : ℝ) τ e wr) duα‖ ≤
        C_inf * (2 * π * ‖e‖ * ‖w‖) * ‖duα‖ := by
      refine (norm_mulLinfL2H_le_of_ae_le hr
        (mul_nonneg hC_inf (norm_nonneg _)) (hlinf _) duα).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdw_norm hC_inf) (norm_nonneg _)
    have hb3 := norm_diffQuotH_le 0 τ e (R1 α)
    rw [hsplit]
    have htri : ‖diffQuotH 0 τ e (mulLinfL2H hr ur dwα) + diffQuotH 0 τ e (mulLinfL2H hr wr duα) +
        diffQuotH 0 τ e (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) (R1 α))‖ ≤
        ‖diffQuotH 0 τ e (mulLinfL2H hr ur dwα)‖ + ‖diffQuotH 0 τ e (mulLinfL2H hr wr duα)‖ +
        ‖diffQuotH 0 τ e (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) (R1 α))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [hdw_comm] at hb1
    rw [hdu_comm] at hb2
    linarith
  refine (sqrt_sum_sq_le (fun _ ↦ norm_nonneg _) hpoint).trans ?_
  refine (sqrt_sum_add_sq_le _ _).trans ?_
  refine add_le_add ((sqrt_sum_add_sq_le _ _).trans ?_) le_rfl
  have hsc_u : Real.sqrt (∑ α : Fin k → Fin n,
      (M_u * ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
        (diffQuotH (k : ℝ) τ e w)).copy 0 (by simp)‖) ^ 2) =
      M_u * topNorm b k (diffQuotH (k : ℝ) τ e w) := by
    simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg M_u), Real.sqrt_sq hMu,
      topNorm, topNormSq]
  have hsc_w : Real.sqrt (∑ α : Fin k → Fin n,
      (M_w * ‖(iterLineDerivH k (k : ℝ) (fun t ↦ b (α t))
        (diffQuotH (k : ℝ) τ e u)).copy 0 (by simp)‖) ^ 2) =
      M_w * topNorm b k (diffQuotH (k : ℝ) τ e u) := by
    simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg M_w), Real.sqrt_sq hMw,
      topNorm, topNormSq]
  rw [hsc_u, hsc_w]

end TopNorm

end TauCeti

end
