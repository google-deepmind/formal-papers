module

public import PaperLib.Analysis.FunctionalSpaces.Basic
public import PaperLib.Analysis.ParadifferentialPropagation.SpectralPairing

import Mathlib.Analysis.Normed.Lp.lpHolder
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuity of Bony's Paraproduct on Inhomogeneous Besov Spaces

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and let
`F`, `F₁`, `F₂`, `F₃` be complex Banach spaces. Building on the annular spectral localization of
Bony paraproduct blocks from `PaperLib.Analysis.ParadifferentialPropagation.SpectralPairing`,
this module constructs the canonical embedding `MeasureTheory.Lp.toBesovSpaceCLM` of `Lᵖ(E; F)`
into `B^0_{p, ∞}(E; F)`, proves annular dyadic synthesis on `TauCeti.BesovSpace`, and bundles
Bony's low-high paraproduct for arbitrary continuous `ℂ`-bilinear maps `B : F₁ →L[ℂ] F₂ →L[ℂ] F₃`
as a continuous `ℂ`-bilinear operator both under `L^∞` modulation across all smoothness orders
`s ∈ ℝ` (`TauCeti.BesovSpace.paraproductLinftyCLM`) and under negative-smoothness Besov modulation
`t < 0` (`TauCeti.BesovSpace.paraproductBilinearNegCLM`).

## Main declarations

* `MeasureTheory.Lp.toBesovSpaceCLM`, `MeasureTheory.Lp.exists_norm_toBesovSpaceCLM_le`:
  continuous linear embedding `L^p(E; F) →L[ℂ] B^0_{p, ∞}(E; F)` with `φ`-only operator norm
  bound.
* `TauCeti.BesovSpace.paraproductLinftyCLM`,
  `TauCeti.BesovSpace.tendsto_sum_paraproductBlock_linfty`,
  `TauCeti.BesovSpace.exists_norm_paraproductLinftyCLM_le`: continuity, distributional series
  convergence, and uniform norm bound for Bony's paraproduct with `L^∞` modulation across all
  `s ∈ ℝ` and `1 ≤ p, q ≤ ∞`.
* `TauCeti.BesovSpace.paraproductBilinearNegCLM`,
  `TauCeti.BesovSpace.tendsto_sum_paraproductBlock_neg`,
  `TauCeti.BesovSpace.exists_norm_paraproductBilinearNegCLM_le`: continuity, distributional
  series convergence, and uniform norm bound for Bony's Banach-bilinear paraproduct with
  `B^t_{p₁, q₁}` modulation (`t < 0`).
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric Set TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

/-! ### 3. Continuity of Bony's Paraproduct on Inhomogeneous Besov Spaces -/

namespace MeasureTheory.Lp

section ToBesovSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Universal `L¹`-kernel bound for inhomogeneous Littlewood–Paley blocks on `Lᵖ(E; F)`,
with constant depending only on `E` and `φ` (independent of `F` and `p`). -/
protected theorem exists_lp_block_norm_le (φ : ContDiffBump (0 : E)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ K * ‖f‖ := by
  let kfun : ℕ → ℝ := fun j ↦ ∫ x : E, ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖
  refine ⟨max (kfun 0) (kfun 1), le_max_of_le_left (integral_nonneg fun _ ↦ norm_nonneg _),
    fun {F} _ _ _ {p} _ j f ↦ ?_⟩
  have hkj : kfun j ≤ max (kfun 0) (kfun 1) := by
    rcases j with _ | j
    · exact le_max_left _ _
    · exact (φ.integral_norm_fourierInv_inhomogeneousLittlewoodPaley_succ j).le.trans
        (le_max_right _ _)
  let σ : 𝓢(E, ℂ) :=
    ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (φ.contDiff_inhomogeneousLittlewoodPaley j))
  have hσ_coe : (σ : E → ℂ) = fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  obtain ⟨g, hg, hgf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ f
  rw [hσ_coe] at hg hgf
  exact ⟨g, (littlewoodPaleyBlock_apply φ j _).trans hg,
    hgf.trans (mul_le_mul_of_nonneg_right hkj (norm_nonneg f))⟩

/-- Canonical continuous `ℂ`-linear embedding `L^p(E; F) →L[ℂ] B^0_{p, ∞}(E; F)` factoring through
`H^{0, p}(E, F) →L[ℂ] B^0_{p, ∞}(E; F)`. -/
def toBesovSpaceCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp F p (volume : Measure E) →L[ℂ] TauCeti.BesovSpace F φ 0 p ∞ :=
  BesselPotentialSpace.toBesovSpace φ ∘L
    (BesselPotentialSpace.toLpₗᵢ E F 0 p).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Explicit factorization of `MeasureTheory.Lp.toBesovSpaceCLM`. -/
theorem toBesovSpaceCLM_def (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    toBesovSpaceCLM F φ p = BesselPotentialSpace.toBesovSpace φ ∘L
      (BesselPotentialSpace.toLpₗᵢ E F 0 p).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- Underlying tempered distribution of `MeasureTheory.Lp.toBesovSpaceCLM`. -/
@[simp, grind =]
theorem toDistr_toBesovSpaceCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : Lp F p (volume : Measure E)) :
    (toBesovSpaceCLM F φ p a).toDistr = (a : 𝓢'(E, F)) := by
  simp [toBesovSpaceCLM_def]

/-- Compatibility of `Lp.toBesovSpaceCLM` dyadic blocks with `littlewoodPaleyBlock`. -/
@[grind =]
theorem coe_block_toBesovSpaceCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : Lp F p (volume : Measure E)) (j : ℕ) :
    ((toBesovSpaceCLM F φ p a).block j : 𝓢'(E, F)) =
      littlewoodPaleyBlock F φ j (a : 𝓢'(E, F)) := by
  rw [TauCeti.BesovSpace.coe_block, toDistr_toBesovSpaceCLM]

/-- Uniform operator bound for `Lp.toBesovSpaceCLM` depending only on `E` and `φ`. -/
theorem exists_norm_toBesovSpaceCLM_le (φ : ContDiffBump (0 : E)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : Lp F p (volume : Measure E)),
      ‖toBesovSpaceCLM F φ p a‖ ≤ K * ‖a‖ := by
  obtain ⟨K, hK0, hK⟩ := Lp.exists_lp_block_norm_le φ
  refine ⟨K, hK0, fun {F} _ _ _ {p} _ a ↦ ?_⟩
  rw [TauCeti.BesovSpace.norm_eq_ciSup]
  refine ciSup_le fun j ↦ ?_
  obtain ⟨g, hg, hga⟩ := hK j a
  have hblk : (toBesovSpaceCLM F φ p a).block j = g :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, coe_block_toBesovSpaceCLM, hg]
  simpa [hblk] using hga

/-- Uniform `Lᵖ` bound for the low-pass dyadic partial sums `∑_{m ≤ N} Δₘ a` of `a ∈ Lᵖ(E; F)`,
with constant `∫ ‖𝓕⁻ φ‖` depending only on `E` and `φ`. -/
protected theorem exists_norm_sum_block_toBesovSpaceCLM_le (φ : ContDiffBump (0 : E)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p : ℝ≥0∞} [Fact (1 ≤ p)] (N : ℕ) (a : Lp F p (volume : Measure E)),
      ‖∑ m ∈ Finset.range (N + 1), (toBesovSpaceCLM F φ p a).block m‖ ≤ K₀ * ‖a‖ := by
  refine ⟨∫ x : E, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖, integral_nonneg fun _ ↦ norm_nonneg _,
    fun {F} _ _ _ {p} _ N a ↦ ?_⟩
  obtain ⟨g, hg_dist, hgn⟩ := exists_littlewoodPaleyLowPass_succ_eq_and_norm_le φ N a
  have hsum_eq : ∑ m ∈ Finset.range (N + 1), (toBesovSpaceCLM F φ p a).block m = g :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_sum]
      simp_rw [coe_block_toBesovSpaceCLM]
      rw [← littlewoodPaleyLowPass_apply, hg_dist]
  exact hsum_eq ▸ hgn

end ToBesovSpace

end MeasureTheory.Lp

namespace TauCeti.BesovSpace

section ParaproductSynthesis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Term-mode constructor for continuous `ℂ`-bilinear operators into `BesovSpace` determined by
distributional limits of bilinear `Lᵖ` block series. -/
protected def mkBesovBilinearCLM {X Y F₃ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [CompleteSpace F₃]
    {φ : ContDiffBump (0 : E)} {σ : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : X → Y → ℕ → Lp F₃ p (volume : Measure E))
    (f : X → Y → BesovSpace F₃ φ σ p q) (M : ℝ)
    (hw_add_l : ∀ x₁ x₂ y k, w (x₁ + x₂) y k = w x₁ y k + w x₂ y k)
    (hw_smul_l : ∀ (c : ℂ) x y k, w (c • x) y k = c • w x y k)
    (hw_add_r : ∀ x y₁ y₂ k, w x (y₁ + y₂) k = w x y₁ k + w x y₂ k)
    (hw_smul_r : ∀ (c : ℂ) x y k, w x (c • y) k = c • w x y k)
    (hlim : ∀ x y, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (w x y k : 𝓢'(E, F₃)))
      atTop (𝓝 (f x y).toDistr))
    (hnorm : ∀ x y, ‖f x y‖ ≤ M * ‖x‖ * ‖y‖) :
    X →L[ℂ] Y →L[ℂ] BesovSpace F₃ φ σ p q :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ f
      (fun x₁ x₂ y ↦ ext <| tendsto_nhds_unique (hlim (x₁ + x₂) y) <|
        ((hlim x₁ y).add (hlim x₂ y)).congr fun N ↦ by
          simp_rw [← Finset.sum_add_distrib, ← Lp.toTemperedDistribution_add, hw_add_l])
      (fun c x y ↦ ext <| tendsto_nhds_unique (hlim (c • x) y) <|
        ((hlim x y).const_smul c).congr fun N ↦ by
          simp_rw [Finset.smul_sum, ← Lp.toTemperedDistribution_smul, hw_smul_l])
      (fun x y₁ y₂ ↦ ext <| tendsto_nhds_unique (hlim x (y₁ + y₂)) <|
        ((hlim x y₁).add (hlim x y₂)).congr fun N ↦ by
          simp_rw [← Finset.sum_add_distrib, ← Lp.toTemperedDistribution_add, hw_add_r])
      (fun c x y ↦ ext <| tendsto_nhds_unique (hlim x (c • y)) <|
        ((hlim x y).const_smul c).congr fun N ↦ by
          simp_rw [Finset.smul_sum, ← Lp.toTemperedDistribution_smul, hw_smul_r]))
    M hnorm

/-- Evaluation formula for `BesovSpace.mkBesovBilinearCLM`. -/
@[simp, grind =]
protected theorem mkBesovBilinearCLM_apply {X Y F₃ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [CompleteSpace F₃]
    {φ : ContDiffBump (0 : E)} {σ : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : X → Y → ℕ → Lp F₃ p (volume : Measure E))
    (f : X → Y → BesovSpace F₃ φ σ p q) (M : ℝ)
    (hw_add_l : ∀ x₁ x₂ y k, w (x₁ + x₂) y k = w x₁ y k + w x₂ y k)
    (hw_smul_l : ∀ (c : ℂ) x y k, w (c • x) y k = c • w x y k)
    (hw_add_r : ∀ x y₁ y₂ k, w x (y₁ + y₂) k = w x y₁ k + w x y₂ k)
    (hw_smul_r : ∀ (c : ℂ) x y k, w x (c • y) k = c • w x y k)
    (hlim : ∀ x y, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (w x y k : 𝓢'(E, F₃)))
      atTop (𝓝 (f x y).toDistr))
    (hnorm : ∀ x y, ‖f x y‖ ≤ M * ‖x‖ * ‖y‖) (x : X) (y : Y) :
    BesovSpace.mkBesovBilinearCLM w f M hw_add_l hw_smul_l hw_add_r hw_smul_r hlim hnorm x y =
      f x y :=
by rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Scaled sequence Hölder product in `ℓ^q(ℕ; ℝ)` for a `HolderTriple` `(q₁, q₂, q)` with
nonnegative scaling factor `C ≥ 0`. -/
protected theorem exists_lp_mul_le {q₁ q₂ q : ℝ≥0∞} [q₁.HolderTriple q₂ q]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] (C : ℝ) (hC : 0 ≤ C)
    (a : lp (fun _ : ℕ ↦ ℝ) q₁) (b : lp (fun _ : ℕ ↦ ℝ) q₂) :
    ∃ c : lp (fun _ : ℕ ↦ ℝ) q, (∀ k, c k = C * (a k * b k)) ∧ ‖c‖ ≤ C * ‖a‖ * ‖b‖ := by
  let mulR : ∀ _ : ℕ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.lsmul ℝ ℝ
  have hmulR (k : ℕ) : ‖mulR k‖ ≤ (1 : ℝ≥0) := by
    simp only [mulR, NNReal.coe_one]; exact ContinuousLinearMap.opNorm_lsmul_le
  refine ⟨C • lp.holderL q mulR hmulR a b,
    fun k ↦ by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; rfl, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hC]
  have h1 := (lp.holderL (p := q₁) (q := q₂) q mulR hmulR).le_of_opNorm₂_le_of_le
    (lp.norm_holderL_le (p := q₁) (q := q₂) q mulR hmulR) (le_refl ‖a‖) (le_refl ‖b‖)
  rw [NNReal.coe_one, one_mul] at h1
  exact (mul_le_mul_of_nonneg_left h1 hC).trans_eq (by ring)

/-- Norm bound comparing the real sequence of block norms `(‖u.weightedBlocks k‖)_k` in `ℓ^q(ℕ; ℝ)`
against `‖u‖` in `BesovSpace`. -/
protected theorem norm_abs_weightedBlocks_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ s p q) :
    ‖(⟨fun k ↦ ‖u.weightedBlocks k‖, (lp.memℓp _).norm⟩ : lp (fun _ : ℕ ↦ ℝ) q)‖ ≤ ‖u‖ := by
  rw [← norm_weightedBlocks]
  refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun k ↦ ?_
  change ‖‖u.weightedBlocks k‖‖ ≤ ‖u.weightedBlocks k‖
  exact (norm_norm _).le

/-- Forward discrete Young convolution on `ℓ^q(ℕ; ℝ)` via Banach-space summation of right shifts. -/
private theorem exists_lp_forward_shift_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {α : ℕ → ℝ}
    (hα_nonneg : ∀ d, 0 ≤ α d) (hα_sum : Summable α) (b : lp (fun _ : ℕ ↦ ℝ) q)
    (hb_nonneg : ∀ m, 0 ≤ b m) :
    ∃ W : lp (fun _ : ℕ ↦ ℝ) q, ‖W‖ ≤ (∑' d, α d) * ‖b‖ ∧
      ∀ (k M : ℕ), ∑ m ∈ Finset.range (k - M + 1), α (k - m) * b m ≤ W k := by
  have hinj (d : ℕ) : {k : ℕ | d ≤ k}.InjOn (fun k ↦ k - d) :=
    fun _ hk₁ _ hk₂ h ↦ tsub_inj_left hk₁ hk₂ h
  let S : ℕ → lp (fun _ : ℕ ↦ ℝ) q := fun d ↦
    ⟨{k : ℕ | d ≤ k}.indicator (b ∘ fun k ↦ k - d), (lp.memℓp b).indicator_comp (hinj d)⟩
  have hS_norm (d : ℕ) : ‖S d‖ ≤ ‖b‖ :=
    lp.norm_le_of_forall_eq_indicator_comp (hinj d) fun _ ↦ rfl
  have hsum_norm : Summable (fun d : ℕ ↦ ‖α d • S d‖) :=
    (hα_sum.mul_right ‖b‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hα_nonneg d)]
      exact mul_le_mul_of_nonneg_left (hS_norm d) (hα_nonneg d)
  let W : lp (fun _ : ℕ ↦ ℝ) q := ∑' d, α d • S d
  have hW_norm : ‖W‖ ≤ (∑' d, α d) * ‖b‖ :=
    calc ‖W‖ ≤ ∑' d, ‖α d • S d‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' d, α d * ‖b‖ := hsum_norm.tsum_le_tsum
          (fun d ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hα_nonneg d)]
            exact mul_le_mul_of_nonneg_left (hS_norm d) (hα_nonneg d))
          (hα_sum.mul_right ‖b‖)
      _ = (∑' d, α d) * ‖b‖ := tsum_mul_right
  refine ⟨W, hW_norm, fun k M ↦ ?_⟩
  have heval : HasSum (fun d : ℕ ↦ α d * S d k) (W k) := by
    have h1 := hsum_norm.of_norm.hasSum.map (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) q k)
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) q k).continuous
    exact h1.congr_fun fun d ↦ by simp [lp.evalCLM_apply]
  have hterm_nonneg (d : ℕ) : 0 ≤ α d * S d k := by
    refine mul_nonneg (hα_nonneg d) ?_
    change 0 ≤ {n : ℕ | d ≤ n}.indicator (b ∘ fun n ↦ n - d) k
    by_cases hd : d ≤ k <;> simp [hd, hb_nonneg]
  by_cases hMk : M ≤ k
  · classical
    let img : Finset ℕ := (Finset.range (k - M + 1)).image (fun m ↦ k - m)
    have hrew : ∑ m ∈ Finset.range (k - M + 1), α (k - m) * b m = ∑ d ∈ img, α d * S d k := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≤ k := by have := Finset.mem_range.1 hm; omega
        have hd : k - m ≤ k := Nat.sub_le k m
        have hSd : S (k - m) k = b m := by
          change {n : ℕ | k - m ≤ n}.indicator (b ∘ fun n ↦ n - (k - m)) k = b m
          rw [Set.indicator_of_mem hd, Function.comp_apply, Nat.sub_sub_self hmk]
        rw [hSd]
      · intro m₁ hm₁ m₂ hm₂ h
        dsimp only at h
        have h₁ : m₁ ≤ k := by have := Finset.mem_range.1 hm₁; omega
        have h₂ : m₂ ≤ k := by have := Finset.mem_range.1 hm₂; omega
        omega
    rw [hrew]
    exact (heval.summable.sum_le_tsum img fun d _ ↦ hterm_nonneg d).trans_eq heval.tsum_eq
  · have hkM : k - M = 0 := Nat.sub_eq_zero_of_le (not_le.1 hMk).le
    rw [hkM, zero_add, Finset.sum_range_one, Nat.sub_zero]
    have hSk : S k k = b 0 := by
      change {n : ℕ | k ≤ n}.indicator (b ∘ fun n ↦ n - k) k = b 0; simp
    rw [← hSk]
    exact (heval.summable.le_tsum k fun d _ ↦ hterm_nonneg d).trans_eq heval.tsum_eq

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Existence of an annular spectral-overlap offset `L₁ ≥ 1` depending on `c₁ > 0`, `c₂`, and `φ`
separating the dyadic shells of `φ` from `[c₁ 2^k, c₂ 2^k]` whenever `|j - k| ≥ L₁`. -/
protected theorem exists_annular_overlap_offset {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (φ : ContDiffBump (0 : E)) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧
      (∀ j k : ℕ, j + L₁ ≤ k → 2 ^ j * φ.rOut < c₁ * 2 ^ k) ∧
      (∀ j k : ℕ, 1 ≤ k → k + L₁ ≤ j → c₂ * 2 ^ k < 2 ^ (j - 1) * φ.rIn) := by
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (2 * φ.rOut / c₁) (one_lt_two (α := ℝ))
  obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt (2 * max c₂ 0 / φ.rIn) (one_lt_two (α := ℝ))
  have hn₁' : 2 * φ.rOut < c₁ * 2 ^ n₁ := by have := (div_lt_iff₀ hc₁).1 hn₁; linarith
  have hn₂' : 2 * max c₂ 0 < 2 ^ n₂ * φ.rIn := (div_lt_iff₀ φ.rIn_pos).1 hn₂
  have h2j (m : ℕ) : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
  refine ⟨max n₁ n₂ + 2, by omega, fun j k hjk ↦ ?_, fun j k hk1 hkj ↦ ?_⟩
  · have hle : j + n₁ ≤ k := by omega
    calc (2 : ℝ) ^ j * φ.rOut
        < (2 : ℝ) ^ j * (2 * φ.rOut) := by nlinarith [h2j j, φ.rOut_pos]
      _ < (2 : ℝ) ^ j * (c₁ * 2 ^ n₁) := mul_lt_mul_of_pos_left hn₁' (h2j j)
      _ = c₁ * 2 ^ (j + n₁) := by rw [pow_add]; ring
      _ ≤ c₁ * 2 ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hle) hc₁.le
  · have hle : k + n₂ ≤ j - 1 := by omega
    calc c₂ * (2 : ℝ) ^ k
        ≤ max c₂ 0 * 2 ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (h2j k).le
      _ = (1 / 2 : ℝ) * (2 * max c₂ 0) * 2 ^ k := by ring
      _ < (1 / 2 : ℝ) * (2 ^ n₂ * φ.rIn) * 2 ^ k := by nlinarith [h2j k]
      _ = 2 ^ (k + n₂) * φ.rIn / 2 := by rw [pow_add]; ring
      _ ≤ 2 ^ (k + n₂) * φ.rIn := by nlinarith [h2j (k + n₂), φ.rIn_pos]
      _ ≤ 2 ^ (j - 1) * φ.rIn :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hle) φ.rIn_pos.le

/-- Vanishing of a Fourier multiplier `TemperedDistribution.fourierMultiplierCLM F g u` when `𝓕 u`
vanishes on a set `U` containing `tsupport g`. -/
protected theorem fourierMultiplierCLM_eq_zero_of_isVanishingOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {u : 𝓢'(E, F)} {U : Set E} {g : E → ℂ}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) U) (hgs : tsupport g ⊆ U) :
    TemperedDistribution.fourierMultiplierCLM F g u = 0 :=
  TemperedDistribution.fourierMultiplierCLM_eq_zero_of_isVanishingOn hu hgs

/-- **Annular dyadic synthesis on `BesovSpace`.**
For every bump `φ` and smoothness `σ ∈ ℝ`, there exists `C ≥ 0` depending only on `E`, `φ`, and
`σ` such that any sequence `w : ℕ → Lp F p volume` vanishing at `0` with annular spectrum
`[(3/8) φ.rIn 2^k, (5/4) φ.rOut 2^k]` and weighted norms majorized by `b ∈ ℓ^q(ℕ; ℝ)` converges
in `𝓢'(E, F)` to an element of `BesovSpace F φ σ p q` of norm at most `C * ‖b‖`. -/
private theorem exists_annular_besov_synthesis (φ : ContDiffBump (0 : E)) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (w : ℕ → Lp F p (volume : Measure E)) (b : lp (fun _ : ℕ ↦ ℝ) q),
      w 0 = 0 →
      (∀ k : ℕ, IsVanishingOn (𝓕 (w k : 𝓢'(E, F)) : 𝓢'(E, F))
        (ball 0 ((3 / 8 : ℝ) * φ.rIn * 2 ^ k) ∪
          (closedBall 0 ((5 / 4 : ℝ) * φ.rOut * 2 ^ k))ᶜ)) →
      (∀ k : ℕ, (2 : ℝ) ^ (σ * k) * ‖w k‖ ≤ b k) →
      ∃ U : BesovSpace F φ σ p q,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (w k : 𝓢'(E, F))) atTop (𝓝 U.toDistr) ∧
          ‖U‖ ≤ C * ‖b‖ := by
  set c₁ : ℝ := (3 / 8 : ℝ) * φ.rIn
  set c₂ : ℝ := (5 / 4 : ℝ) * φ.rOut
  have hc₁ : 0 < c₁ := mul_pos (by norm_num) φ.rIn_pos
  obtain ⟨L₁, _, hL_lo, hL_hi⟩ := BesovSpace.exists_annular_overlap_offset (c₂ := c₂) hc₁ φ
  obtain ⟨K, hK0, hK⟩ := Lp.exists_lp_block_norm_le φ
  have hC_nonneg : 0 ≤ K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁) :=
    mul_nonneg (mul_nonneg hK0 (by positivity)) (by positivity)
  refine ⟨K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁), hC_nonneg,
    fun {F} _ _ _ {p q} _ _ w b hw0 hvan hwb ↦ ?_⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hb_nonneg (k : ℕ) : 0 ≤ b k := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hwb k)
  have horth (j k : ℕ) (hsep : j + L₁ ≤ k ∨ k + L₁ ≤ j) :
      littlewoodPaleyBlock F φ j (w k : 𝓢'(E, F)) = 0 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hw0]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
    rw [littlewoodPaleyBlock_apply]
    refine TemperedDistribution.fourierMultiplierCLM_eq_zero_of_isVanishingOn (hvan k) ?_
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    rcases hsep with hjk | hkj
    · exact (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j).trans
        ((closedBall_subset_ball (hL_lo j k hjk)).trans Set.subset_union_left)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
      refine (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j').trans fun ξ hξ ↦
        Or.inr fun hmem ↦ ?_
      have hgt := hL_hi (j' + 1) k hk1 hkj
      rw [Nat.add_sub_cancel] at hgt
      have hle := mem_closedBall_zero_iff.1 hmem
      linarith [hξ.1]
  have hw_rec (k : ℕ) : (w k : 𝓢'(E, F)) =
      ∑ j ∈ Finset.Ico (k - L₁) (k + L₁), littlewoodPaleyBlock F φ j (w k : 𝓢'(E, F)) := by
    refine tendsto_nhds_unique (tendsto_sum_littlewoodPaleyBlock φ (w k : 𝓢'(E, F)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (k + L₁)] with N hN
    refine Finset.sum_subset
      (fun j hj ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hj).2.trans_le hN)) fun j _ hj ↦ ?_
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
    exact horth j k (hj.imp (by omega) id)
  choose g hg hgn using fun j k ↦ hK j (w k)
  set M : ℝ := max 0 (-σ) + 2
  obtain ⟨C_J, hCJ0, hJ⟩ :=
    exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ (-M)
  choose z₀ hz₀ hz₀_le using fun j k ↦ hJ j (w k : 𝓢'(E, F)) (g j k) (hg j k)
  let z : ℕ → Lp F p (volume : Measure E) :=
    fun k ↦ ∑ j ∈ Finset.Ico (k - L₁) (k + L₁), z₀ j k
  have hz (k : ℕ) : besselPotential E F (-M) (w k : 𝓢'(E, F)) = (z k : 𝓢'(E, F)) := by
    conv_lhs => rw [hw_rec k]
    rw [map_sum, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hz₀ j k
  set C_M : ℝ := 2 * L₁ * (C_J * K * (2 : ℝ) ^ (|-M| * L₁))
  have hCM0 : 0 ≤ C_M := by dsimp only [C_M]; positivity
  have hz_le (k : ℕ) : ‖z k‖ ≤ C_M * (2 : ℝ) ^ (-M * k) * ‖w k‖ := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (j : ℕ) (hj : j ∈ Finset.Ico (k - L₁) (k + L₁)) :
        ‖z₀ j k‖ ≤ C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖ := by
      have hj' := Finset.mem_Ico.1 hj
      have hrpow : (2 : ℝ) ^ (-M * j) ≤ (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) := by
        refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two (-M)
          (abs_sub_le_iff.2 ⟨?_, ?_⟩)
        all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)
      calc ‖z₀ j k‖ ≤ C_J * (2 : ℝ) ^ (-M * j) * ‖g j k‖ := hz₀_le j k
        _ ≤ C_J * ((2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k)) * (K * ‖w k‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow hCJ0) (hgn j k)
              (norm_nonneg _) (by positivity)
        _ = C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖ := by ring
    have hcard : ((Finset.Ico (k - L₁) (k + L₁)).card : ℝ) ≤ 2 * L₁ := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : k + L₁ - (k - L₁) ≤ 2 * L₁)
    calc ∑ j ∈ Finset.Ico (k - L₁) (k + L₁), ‖z₀ j k‖
        ≤ ∑ _j ∈ Finset.Ico (k - L₁) (k + L₁),
            C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖ :=
          Finset.sum_le_sum hterm
      _ = (Finset.Ico (k - L₁) (k + L₁)).card *
            (C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖) := by simp
      _ ≤ 2 * L₁ * (C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_M * (2 : ℝ) ^ (-M * k) * ‖w k‖ := by dsimp only [C_M]; ring
  have hσM : 0 < σ + M := by dsimp only [M]; linarith [le_max_right 0 (-σ)]
  have hr_lt : (2 : ℝ) ^ (-(σ + M)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hσM)
  have hz_sum : Summable (fun k : ℕ ↦ ‖z k‖) := by
    refine ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left
      (C_M * ‖b‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hbk : b k ≤ ‖b‖ := (le_abs_self _).trans (by simpa using lp.norm_apply_le_norm hq0 b k)
    have hwk : ‖w k‖ ≤ (2 : ℝ) ^ (-σ * k) * ‖b‖ := by
      calc ‖w k‖ = (2 : ℝ) ^ (-σ * k) * ((2 : ℝ) ^ (σ * k) * ‖w k‖) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
        _ ≤ (2 : ℝ) ^ (-σ * k) * b k := mul_le_mul_of_nonneg_left (hwb k) (by positivity)
        _ ≤ (2 : ℝ) ^ (-σ * k) * ‖b‖ := mul_le_mul_of_nonneg_left hbk (by positivity)
    calc ‖z k‖ ≤ C_M * (2 : ℝ) ^ (-M * k) * ((2 : ℝ) ^ (-σ * k) * ‖b‖) :=
          (hz_le k).trans (mul_le_mul_of_nonneg_left hwk (mul_nonneg hCM0 (by positivity)))
      _ = C_M * ‖b‖ * ((2 : ℝ) ^ (-(σ + M))) ^ k := by
          rw [← Real.rpow_mul_natCast zero_le_two,
            show -(σ + M) * (k : ℝ) = -M * k + -σ * k by ring, Real.rpow_add two_pos]
          ring
  set Z : Lp F p (volume : Measure E) := ∑' k, z k
  set W_distr : 𝓢'(E, F) := besselPotential E F M (Z : 𝓢'(E, F))
  have hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (w k : 𝓢'(E, F))) atTop (𝓝 W_distr) := by
    have hZ_lim := (hz_sum.of_norm.hasSum.map (Lp.toTemperedDistributionCLM F volume p)
      (Lp.toTemperedDistributionCLM F volume p).continuous).tendsto_sum_nat
    refine (((besselPotential E F M).continuous.tendsto (Z : 𝓢'(E, F))).comp hZ_lim).congr
      fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Lp.toTemperedDistributionCLM_apply, ← hz k, besselPotential_besselPotential_apply,
      neg_add_cancel, besselPotential_zero, ContinuousLinearMap.id_apply]
  let f : ℕ → Lp F p (volume : Measure E) := fun j ↦ ∑ k ∈ Finset.Ico (j - L₁) (j + L₁), g j k
  have hf_coe (j : ℕ) : littlewoodPaleyBlock F φ j W_distr = (f j : 𝓢'(E, F)) := by
    have hj_lim := ((littlewoodPaleyBlock F φ j).continuous.tendsto W_distr).comp hlim
    refine tendsto_nhds_unique hj_lim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (j + L₁)] with N hN
    dsimp only [Function.comp_apply, f]
    rw [map_sum, Lp.toTemperedDistribution_sum]
    calc (∑ k ∈ Finset.Ico (j - L₁) (j + L₁), (g j k : 𝓢'(E, F)))
        = ∑ k ∈ Finset.Ico (j - L₁) (j + L₁), littlewoodPaleyBlock F φ j (w k : 𝓢'(E, F)) :=
          Finset.sum_congr rfl fun k _ ↦ (hg j k).symm
      _ = ∑ k ∈ Finset.range N, littlewoodPaleyBlock F φ j (w k : 𝓢'(E, F)) := by
          refine Finset.sum_subset
            (fun k hk ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hN))
            fun k _ hkIco ↦ ?_
          rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hkIco
          exact horth j k (hkIco.symm.imp id (by omega))
  have hf_bound (j : ℕ) :
      (2 : ℝ) ^ (σ * j) * ‖f j‖ ≤
        K * (2 : ℝ) ^ (|σ| * L₁) * ∑ k ∈ Finset.Ico (j - L₁) (j + L₁), b k := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.1 hk
    have hrpow : (2 : ℝ) ^ (σ * j) ≤ (2 : ℝ) ^ (|σ| * L₁) * (2 : ℝ) ^ (σ * k) := by
      refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two σ (abs_sub_le_iff.2 ⟨?_, ?_⟩)
      all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)
    calc (2 : ℝ) ^ (σ * j) * ‖g j k‖
        ≤ ((2 : ℝ) ^ (|σ| * L₁) * (2 : ℝ) ^ (σ * k)) * (K * ‖w k‖) :=
          mul_le_mul hrpow (hgn j k) (norm_nonneg _) (by positivity)
      _ = K * (2 : ℝ) ^ (|σ| * L₁) * ((2 : ℝ) ^ (σ * k) * ‖w k‖) := by ring
      _ ≤ K * (2 : ℝ) ^ (|σ| * L₁) * b k :=
          mul_le_mul_of_nonneg_left (hwb k) (mul_nonneg hK0 (by positivity))
  let win : lp (fun _ : ℕ ↦ ℝ) q :=
    ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - L₁) (j + L₁), b k, (lp.memℓp b).sum_Ico_sub_add L₁⟩
  have hmem : W_distr.MemBesov φ σ p q := by
    refine memBesov_iff.2 ⟨f, hf_coe,
      ((lp.memℓp win).const_mul (K * (2 : ℝ) ^ (|σ| * L₁))).mono fun j ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact hf_bound j
  let U : BesovSpace F φ σ p q := hmem.toBesovSpace
  have hU_blk (j : ℕ) : U.block j = f j :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, coe_block, MemBesov.toDistr_toBesovSpace, hf_coe]
  have hU_norm : ‖U‖ ≤ K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁) * ‖b‖ := by
    rw [← norm_weightedBlocks]
    calc ‖U.weightedBlocks‖
        ≤ ‖(K * (2 : ℝ) ^ (|σ| * L₁)) • win‖ := lp.norm_mono hq0 fun j ↦ by
            have hwin_nn : 0 ≤ win j := Finset.sum_nonneg (s := Finset.Ico (j - L₁) (j + L₁))
              fun k _ ↦ hb_nonneg k
            rw [norm_weightedBlocks_apply, hU_blk j, FunLike.coe_smul, Pi.smul_apply, norm_smul,
              Real.norm_of_nonneg (mul_nonneg hK0 (by positivity)), Real.norm_of_nonneg hwin_nn]
            exact hf_bound j
      _ = K * (2 : ℝ) ^ (|σ| * L₁) * ‖win‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hK0 (by positivity))]
      _ ≤ K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁ * ‖b‖) :=
            mul_le_mul_of_nonneg_left (lp.norm_le_of_forall_eq_sum_Ico_sub_add L₁ fun _ ↦ rfl)
              (mul_nonneg hK0 (by positivity))
      _ = K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁) * ‖b‖ := by ring
  exact ⟨U, (MemBesov.toDistr_toBesovSpace hmem).symm ▸ hlim, hU_norm⟩

end ParaproductSynthesis

section ParaproductOperators

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [CompleteSpace F₃]

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃] in
private theorem paraproductBlock_add_left {φ : ContDiffBump (0 : E)}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f₁ f₂ : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) :
    Lp.paraproductBlock φ B p₁ p₂ p (fun m ↦ f₁ m + f₂ m) g k =
      Lp.paraproductBlock φ B p₁ p₂ p f₁ g k + Lp.paraproductBlock φ B p₁ p₂ p f₂ g k := by
  by_cases hk : k < φ.bonyOffset
  · simp [hk]
  · rw [Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), Lp.paraproductBlock_of_le _ _ (not_lt.1 hk),
      Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), Finset.sum_add_distrib, map_add,
      _root_.add_apply]

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃] in
private theorem paraproductBlock_smul_left {φ : ContDiffBump (0 : E)}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (c : ℂ) (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) :
    Lp.paraproductBlock φ B p₁ p₂ p (fun m ↦ c • f m) g k =
      c • Lp.paraproductBlock φ B p₁ p₂ p f g k := by
  by_cases hk : k < φ.bonyOffset
  · simp [hk]
  · rw [Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), Lp.paraproductBlock_of_le _ _ (not_lt.1 hk),
      ← Finset.smul_sum, map_smul, _root_.smul_apply]

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃] in
private theorem paraproductBlock_add_right {φ : ContDiffBump (0 : E)}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g₁ g₂ : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) :
    Lp.paraproductBlock φ B p₁ p₂ p f (fun m ↦ g₁ m + g₂ m) k =
      Lp.paraproductBlock φ B p₁ p₂ p f g₁ k + Lp.paraproductBlock φ B p₁ p₂ p f g₂ k := by
  by_cases hk : k < φ.bonyOffset
  · simp [hk]
  · rw [Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), Lp.paraproductBlock_of_le _ _ (not_lt.1 hk),
      Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), map_add]

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃] in
private theorem paraproductBlock_smul_right {φ : ContDiffBump (0 : E)}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (c : ℂ) (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) :
    Lp.paraproductBlock φ B p₁ p₂ p f (fun m ↦ c • g m) k =
      c • Lp.paraproductBlock φ B p₁ p₂ p f g k := by
  by_cases hk : k < φ.bonyOffset
  · simp [hk]
  · rw [Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), Lp.paraproductBlock_of_le _ _ (not_lt.1 hk),
      map_smul]

private theorem exists_paraproduct_linfty_besov (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃) (a : Lp G₁ ∞ (volume : Measure E))
      (u : BesovSpace G₂ φ s p q),
      ∃ U : BesovSpace G₃ φ s p q,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
          ((Lp.paraproductBlock φ B ∞ p p (Lp.toBesovSpaceCLM G₁ φ ∞ a).block u.block k :
            Lp G₃ p (volume : Measure E)) : 𝓢'(E, G₃))) atTop (𝓝 U.toDistr) ∧
          ‖U‖ ≤ C * ‖B‖ * ‖a‖ * ‖u‖ := by
  obtain ⟨C₀, hC₀, hsyn⟩ := exists_annular_besov_synthesis (E := E) φ s
  obtain ⟨K₀, hK₀, hlow⟩ := Lp.exists_norm_sum_block_toBesovSpaceCLM_le φ
  refine ⟨C₀ * K₀, mul_nonneg hC₀ hK₀, fun {G₁ _ G₃} _ _ _ _ _ _ _ _ _ {p q} _ _ B a u ↦ ?_⟩
  let w : ℕ → Lp G₃ p (volume : Measure E) :=
    Lp.paraproductBlock φ B ∞ p p (Lp.toBesovSpaceCLM G₁ φ ∞ a).block u.block
  let b : lp (fun _ : ℕ ↦ ℝ) q :=
    (K₀ * ‖B‖ * ‖a‖) • ⟨fun k ↦ ‖u.weightedBlocks k‖, (lp.memℓp u.weightedBlocks).norm⟩
  have hwb (k : ℕ) : (2 : ℝ) ^ (s * k) * ‖w k‖ ≤ b k := by
    change (2 : ℝ) ^ (s * k) * ‖w k‖ ≤ K₀ * ‖B‖ * ‖a‖ * ‖u.weightedBlocks k‖
    rw [norm_weightedBlocks_apply]
    by_cases hk : k < φ.bonyOffset
    · rw [show w k = 0 from Lp.paraproductBlock_of_lt _ _ hk, norm_zero, mul_zero]; positivity
    · have hkle : φ.bonyOffset ≤ k := not_lt.1 hk
      have hwk : ‖w k‖ ≤ K₀ * ‖B‖ * ‖a‖ * ‖u.block k‖ := by
        dsimp only [w]
        rw [Lp.paraproductBlock_of_le _ _ hkle, ContinuousLinearMap.holderL_apply_apply]
        exact (B.norm_holder_apply_apply_le _ _).trans
          ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlow _ a) (norm_nonneg B)) (norm_nonneg _)).trans_eq
            (by ring))
      exact (mul_le_mul_of_nonneg_left hwk (by positivity)).trans_eq (by ring)
  obtain ⟨U, hlim, hUnorm⟩ := hsyn w b (Lp.paraproductBlock_zero _ _)
    (isVanishingOn_fourier_paraproductBlock φ B
      (Lp.coe_block_toBesovSpaceCLM a) (coe_block u)) hwb
  have hb_norm : ‖b‖ ≤ K₀ * ‖B‖ * ‖a‖ * ‖u‖ := by
    dsimp only [b]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (BesovSpace.norm_abs_weightedBlocks_le u) (by positivity)
  exact ⟨U, hlim, (hUnorm.trans (mul_le_mul_of_nonneg_left hb_norm hC₀)).trans_eq (by ring)⟩

/-- **Bony's low-high paraproduct with `L^∞` modulation on `B^s_{p, q}(E; F)`.**
For every smoothness order `s ∈ ℝ` and exponents `1 ≤ p, q ≤ ∞`, `(a, u) ↦ T_B(a, u)` defines a
continuous `ℂ`-bilinear operator `L^∞(E; F₁) →L[ℂ] B^s_{p, q}(E; F₂) →L[ℂ] B^s_{p, q}(E; F₃)`. -/
def paraproductLinftyCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) :
    Lp F₁ ∞ (volume : Measure E) →L[ℂ] BesovSpace F₂ φ s p q →L[ℂ] BesovSpace F₃ φ s p q :=
  let ex := exists_paraproduct_linfty_besov (E := E) φ s
  BesovSpace.mkBesovBilinearCLM
    (fun a u ↦ Lp.paraproductBlock φ B ∞ p p (Lp.toBesovSpaceCLM F₁ φ ∞ a).block u.block)
    (fun a u ↦ (ex.choose_spec.2 (p := p) (q := q) B a u).choose)
    (ex.choose * ‖B‖)
    (fun a₁ a₂ u k ↦ by
      have hblk : (Lp.toBesovSpaceCLM F₁ φ ∞ (a₁ + a₂)).block =
          fun m ↦ (Lp.toBesovSpaceCLM F₁ φ ∞ a₁).block m +
            (Lp.toBesovSpaceCLM F₁ φ ∞ a₂).block m := by
        ext m : 1; rw [map_add, block_add]
      rw [hblk]
      exact paraproductBlock_add_left (p₁ := ∞) (p₂ := p) (p := p) B _ _ u.block k)
    (fun c a u k ↦ by
      have hblk : (Lp.toBesovSpaceCLM F₁ φ ∞ (c • a)).block =
          fun m ↦ c • (Lp.toBesovSpaceCLM F₁ φ ∞ a).block m := by
        ext m : 1; rw [map_smul, block_smul]
      rw [hblk]
      exact paraproductBlock_smul_left (p₁ := ∞) (p₂ := p) (p := p) B c _ u.block k)
    (fun a u₁ u₂ k ↦ by
      have hblk : (u₁ + u₂).block = fun m ↦ u₁.block m + u₂.block m :=
        funext (block_add u₁ u₂)
      rw [hblk]
      exact paraproductBlock_add_right (p₁ := ∞) (p₂ := p) (p := p) B _ u₁.block u₂.block k)
    (fun c a u k ↦ by
      have hblk : (c • u).block = fun m ↦ c • u.block m := funext (block_smul c u)
      rw [hblk]
      exact paraproductBlock_smul_right (p₁ := ∞) (p₂ := p) (p := p) B c _ u.block k)
    (fun a u ↦ (ex.choose_spec.2 (p := p) (q := q) B a u).choose_spec.1)
    (fun a u ↦ (ex.choose_spec.2 (p := p) (q := q) B a u).choose_spec.2)

/-- **Distributional partial-sum convergence of `paraproductLinftyCLM`.** -/
theorem tendsto_sum_paraproductBlock_linfty {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (a : Lp F₁ ∞ (volume : Measure E)) (u : BesovSpace F₂ φ s p q) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      ((Lp.paraproductBlock φ B ∞ p p (Lp.toBesovSpaceCLM F₁ φ ∞ a).block u.block k :
        Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)))
      atTop (𝓝 (paraproductLinftyCLM φ s p q B a u).toDistr) :=
  ((exists_paraproduct_linfty_besov (E := E) φ s).choose_spec.2 (p := p) (q := q)
    B a u).choose_spec.1

/-- **Uniform norm bound for `paraproductLinftyCLM`.**
There exists `C ≥ 0` depending only on `E`, `φ`, and `s` such that
`‖paraproductLinftyCLM φ s p q B a u‖ ≤ C * ‖B‖ * ‖a‖ * ‖u‖` across all complex Banach spaces and
all `1 ≤ p, q ≤ ∞`. -/
theorem exists_norm_paraproductLinftyCLM_le (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃) (a : Lp G₁ ∞ (volume : Measure E))
      (u : BesovSpace G₂ φ s p q),
      ‖paraproductLinftyCLM φ s p q B a u‖ ≤ C * ‖B‖ * ‖a‖ * ‖u‖ :=
  let ex := exists_paraproduct_linfty_besov (E := E) φ s
  ⟨ex.choose, ex.choose_spec.1,
    fun {_ _ _} _ _ _ _ _ _ _ _ _ {p q} _ _ B a u ↦
      (ex.choose_spec.2 (p := p) (q := q) B a u).choose_spec.2⟩

private theorem exists_paraproduct_neg_besov (φ : ContDiffBump (0 : E)) {t : ℝ} (ht : t < 0)
    (s : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃)
      (a : BesovSpace G₁ φ t p₁ q₁) (u : BesovSpace G₂ φ s p₂ q₂),
      ∃ U : BesovSpace G₃ φ (s + t) p q,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
          ((Lp.paraproductBlock φ B p₁ p₂ p a.block u.block k :
            Lp G₃ p (volume : Measure E)) : 𝓢'(E, G₃))) atTop (𝓝 U.toDistr) ∧
          ‖U‖ ≤ C' * ‖B‖ * ‖a‖ * ‖u‖ := by
  obtain ⟨C₀, hC₀, hsyn⟩ := exists_annular_besov_synthesis (E := E) φ (s + t)
  have h2t : (2 : ℝ) ^ t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ht
  have hsum_t : Summable (fun d : ℕ ↦ ((2 : ℝ) ^ t) ^ d) :=
    summable_geometric_of_lt_one (by positivity) h2t
  have htsum_t : ∑' d : ℕ, ((2 : ℝ) ^ t) ^ d = (1 - 2 ^ t)⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) h2t
  refine ⟨C₀ * (1 - 2 ^ t)⁻¹, mul_nonneg hC₀ (inv_nonneg.2 (sub_nonneg.2 h2t.le)),
    fun {_ _ G₃} _ _ _ _ _ _ _ _ _ {p₁ p₂ p q₁ q₂ q} _ _ _ _ _ _ _ _ B a u ↦ ?_⟩
  let ba : lp (fun _ : ℕ ↦ ℝ) q₁ := ⟨fun m ↦ ‖a.weightedBlocks m‖, (lp.memℓp _).norm⟩
  let bu : lp (fun _ : ℕ ↦ ℝ) q₂ := ⟨fun k ↦ ‖u.weightedBlocks k‖, (lp.memℓp _).norm⟩
  have hba_nonneg (m : ℕ) : 0 ≤ ba m := by
    change 0 ≤ ‖a.weightedBlocks m‖; exact norm_nonneg _
  have hbu_nonneg (k : ℕ) : 0 ≤ bu k := by
    change 0 ≤ ‖u.weightedBlocks k‖; exact norm_nonneg _
  obtain ⟨Wa, hWa_norm, hWa_pt⟩ :=
    exists_lp_forward_shift_le (fun d ↦ pow_nonneg (by positivity) d) hsum_t ba hba_nonneg
  obtain ⟨prodSeq, hprod_apply, hprod_le⟩ :=
    BesovSpace.exists_lp_mul_le (q := q) ‖B‖ (norm_nonneg B) Wa bu
  let w : ℕ → Lp G₃ p (volume : Measure E) := Lp.paraproductBlock φ B p₁ p₂ p a.block u.block
  have hwb (k : ℕ) : (2 : ℝ) ^ ((s + t) * k) * ‖w k‖ ≤ prodSeq k := by
    rw [hprod_apply k]
    by_cases hk : k < φ.bonyOffset
    · rw [show w k = 0 from Lp.paraproductBlock_of_lt _ _ hk, norm_zero, mul_zero]
      have hWak : 0 ≤ Wa k :=
        (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (hba_nonneg m)).trans
          (hWa_pt k φ.bonyOffset)
      exact mul_nonneg (norm_nonneg B) (mul_nonneg hWak (hbu_nonneg k))
    · have hkle : φ.bonyOffset ≤ k := not_lt.1 hk
      have hlow_le : (2 : ℝ) ^ (t * k) *
          ‖∑ m ∈ Finset.range (k - φ.bonyOffset + 1), a.block m‖ ≤ Wa k := by
        calc (2 : ℝ) ^ (t * k) * ‖∑ m ∈ Finset.range (k - φ.bonyOffset + 1), a.block m‖
            ≤ (2 : ℝ) ^ (t * k) * ∑ m ∈ Finset.range (k - φ.bonyOffset + 1), ‖a.block m‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ = ∑ m ∈ Finset.range (k - φ.bonyOffset + 1),
                ((2 : ℝ) ^ t) ^ (k - m) * ‖a.weightedBlocks m‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hmk : m ≤ k := by have := Finset.mem_range.1 hm; omega
              rw [norm_weightedBlocks_apply, ← Real.rpow_mul_natCast zero_le_two,
                ← mul_assoc, ← Real.rpow_add two_pos]
              congr 2
              rw [Nat.cast_sub hmk]; ring
          _ ≤ Wa k := hWa_pt k φ.bonyOffset
      have hwk : ‖w k‖ ≤ ‖B‖ * ‖∑ m ∈ Finset.range (k - φ.bonyOffset + 1), a.block m‖ *
          ‖u.block k‖ := by
        dsimp only [w]
        rw [Lp.paraproductBlock_of_le _ _ hkle, ContinuousLinearMap.holderL_apply_apply]
        exact B.norm_holder_apply_apply_le _ _
      have hbu_k : bu k = (2 : ℝ) ^ (s * k) * ‖u.block k‖ := norm_weightedBlocks_apply u k
      rw [show (s + t) * k = t * k + s * k by ring, Real.rpow_add two_pos, hbu_k]
      calc ((2 : ℝ) ^ (t * k) * (2 : ℝ) ^ (s * k)) * ‖w k‖
          ≤ ((2 : ℝ) ^ (t * k) * (2 : ℝ) ^ (s * k)) *
              (‖B‖ * ‖∑ m ∈ Finset.range (k - φ.bonyOffset + 1), a.block m‖ * ‖u.block k‖) :=
            mul_le_mul_of_nonneg_left hwk (by positivity)
        _ = ‖B‖ * (((2 : ℝ) ^ (t * k) * ‖∑ m ∈ Finset.range (k - φ.bonyOffset + 1), a.block m‖) *
              ((2 : ℝ) ^ (s * k) * ‖u.block k‖)) := by ring
        _ ≤ ‖B‖ * (Wa k * ((2 : ℝ) ^ (s * k) * ‖u.block k‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlow_le (by positivity)) (norm_nonneg B)
  obtain ⟨U, hlim, hUnorm⟩ := hsyn w prodSeq (Lp.paraproductBlock_zero _ _)
    (isVanishingOn_fourier_paraproductBlock φ B (coe_block a) (coe_block u)) hwb
  have hWa_le : ‖Wa‖ ≤ (1 - 2 ^ t)⁻¹ * ‖a‖ := by
    rw [htsum_t] at hWa_norm
    exact hWa_norm.trans (mul_le_mul_of_nonneg_left (BesovSpace.norm_abs_weightedBlocks_le a)
      (inv_nonneg.2 (sub_nonneg.2 h2t.le)))
  have hprod_norm : ‖prodSeq‖ ≤ ‖B‖ * ((1 - 2 ^ t)⁻¹ * ‖a‖) * ‖u‖ :=
    hprod_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hWa_le (norm_nonneg B))
      (BesovSpace.norm_abs_weightedBlocks_le u) (norm_nonneg bu) (by positivity))
  exact ⟨U, hlim, (hUnorm.trans (mul_le_mul_of_nonneg_left hprod_norm hC₀)).trans_eq (by ring)⟩

/-- **Bony's Banach-bilinear low-high paraproduct with negative-smoothness modulation (`t < 0`).**
Whenever `t < 0`, `s ∈ ℝ`, `p₁⁻¹ + p₂⁻¹ = p⁻¹`, and `q₁⁻¹ + q₂⁻¹ = q⁻¹`, for any continuous
`ℂ`-bilinear pairing `B : F₁ →L[ℂ] F₂ →L[ℂ] F₃`, `(a, u) ↦ T_B(a, u)` defines a continuous
`ℂ`-bilinear operator
`B^t_{p₁, q₁}(E; F₁) →L[ℂ] B^s_{p₂, q₂}(E; F₂) →L[ℂ] B^{s + t}_{p, q}(E; F₃)`. -/
def paraproductBilinearNegCLM (φ : ContDiffBump (0 : E)) {t : ℝ} (ht : t < 0) (s : ℝ)
    (p₁ p₂ p q₁ q₂ q : ℝ≥0∞) [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) :
    BesovSpace F₁ φ t p₁ q₁ →L[ℂ] BesovSpace F₂ φ s p₂ q₂ →L[ℂ]
      BesovSpace F₃ φ (s + t) p q :=
  let ex := exists_paraproduct_neg_besov (E := E) φ ht s
  BesovSpace.mkBesovBilinearCLM
    (fun a u ↦ Lp.paraproductBlock φ B p₁ p₂ p a.block u.block)
    (fun a u ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
      (q₁ := q₁) (q₂ := q₂) (q := q) B a u).choose)
    (ex.choose * ‖B‖)
    (fun a₁ a₂ u k ↦ by
      rw [show (a₁ + a₂).block = fun m ↦ a₁.block m + a₂.block m from funext (block_add a₁ a₂)]
      exact paraproductBlock_add_left (p₁ := p₁) (p₂ := p₂) (p := p) B a₁.block a₂.block u.block k)
    (fun c a u k ↦ by
      rw [show (c • a).block = fun m ↦ c • a.block m from funext (block_smul c a)]
      exact paraproductBlock_smul_left (p₁ := p₁) (p₂ := p₂) (p := p) B c a.block u.block k)
    (fun a u₁ u₂ k ↦ by
      rw [show (u₁ + u₂).block = fun m ↦ u₁.block m + u₂.block m from funext (block_add u₁ u₂)]
      exact paraproductBlock_add_right (p₁ := p₁) (p₂ := p₂) (p := p) B a.block u₁.block u₂.block k)
    (fun c a u k ↦ by
      rw [show (c • u).block = fun m ↦ c • u.block m from funext (block_smul c u)]
      exact paraproductBlock_smul_right (p₁ := p₁) (p₂ := p₂) (p := p) B c a.block u.block k)
    (fun a u ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
      (q₁ := q₁) (q₂ := q₂) (q := q) B a u).choose_spec.1)
    (fun a u ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
      (q₁ := q₁) (q₂ := q₂) (q := q) B a u).choose_spec.2)

/-- **Distributional partial-sum convergence of `paraproductBilinearNegCLM`.** -/
theorem tendsto_sum_paraproductBlock_neg {φ : ContDiffBump (0 : E)} {t : ℝ} (ht : t < 0)
    {s : ℝ} {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (a : BesovSpace F₁ φ t p₁ q₁) (u : BesovSpace F₂ φ s p₂ q₂) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      ((Lp.paraproductBlock φ B p₁ p₂ p a.block u.block k :
        Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)))
      atTop (𝓝 (paraproductBilinearNegCLM φ ht s p₁ p₂ p q₁ q₂ q B a u).toDistr) :=
  ((exists_paraproduct_neg_besov (E := E) φ ht s).choose_spec.2
    (p₁ := p₁) (p₂ := p₂) (p := p) (q₁ := q₁) (q₂ := q₂) (q := q) B a u).choose_spec.1

/-- **Uniform norm bound for `paraproductBilinearNegCLM`.**
There exists `C' ≥ 0` depending only on `E`, `φ`, `s`, and `t` (`t < 0`) such that
`‖paraproductBilinearNegCLM φ ht s p₁ p₂ p q₁ q₂ q B a u‖ ≤ C' * ‖B‖ * ‖a‖ * ‖u‖`. -/
theorem exists_norm_paraproductBilinearNegCLM_le (φ : ContDiffBump (0 : E)) {t : ℝ} (ht : t < 0)
    (s : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃)
      (a : BesovSpace G₁ φ t p₁ q₁) (u : BesovSpace G₂ φ s p₂ q₂),
      ‖paraproductBilinearNegCLM φ ht s p₁ p₂ p q₁ q₂ q B a u‖ ≤ C' * ‖B‖ * ‖a‖ * ‖u‖ :=
  let ex := exists_paraproduct_neg_besov (E := E) φ ht s
  ⟨ex.choose, ex.choose_spec.1,
    fun {_ _ _} _ _ _ _ _ _ _ _ _ {p₁ p₂ p q₁ q₂ q} _ _ _ _ _ _ _ _ B a u ↦
      (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
        (q₁ := q₁) (q₂ := q₂) (q := q) B a u).choose_spec.2⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The canonical Bony separation gap `φ.bonyOffset - 1` satisfies the annular gap condition
`φ.rOut < 2 ^ (φ.bonyOffset - 1) * φ.rIn`. -/
theorem rOut_lt_two_pow_bonyOffset_sub_one_mul_rIn (φ : ContDiffBump (0 : E)) :
    φ.rOut < 2 ^ (φ.bonyOffset - 1) * φ.rIn := by
  have hM : 2 ≤ φ.bonyOffset := φ.two_le_bonyOffset
  calc φ.rOut < 2 * φ.rOut := by linarith [φ.rOut_pos]
    _ ≤ 2 ^ (φ.bonyOffset - 2) * φ.rIn := φ.two_mul_rOut_le_two_pow_bonyOffset_sub_two_mul_rIn
    _ ≤ 2 ^ (φ.bonyOffset - 1) * φ.rIn :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rIn_pos.le

end ParaproductOperators

end TauCeti.BesovSpace

end
