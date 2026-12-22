module

public import PaperLib.Analysis.Fourier.VectorTorusTransference

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.CalderonZygmund.InnerProductSpace

/-!
# Hilbert-Space-Uniform 1D Mihlin--Hörmander Multiplier and Interval-Projection Bounds

This module proves Hilbert-space-uniform 1D Mihlin--Hörmander multiplier bounds on `L²(ℝ)` and on
vector-valued finite trigonometric polynomials on `UnitAddTorus (Fin 1)` for $1 < p < \infty$,
together with a uniform $L^p$ bound for families of interval Fourier projections, under standard
Lean axioms. In contrast to `UnitAddTorus.eLpNorm_vectorTrigPoly_mihlin_le` from
`PaperLib.Analysis.Fourier.VectorTorusTransference`, the existential constant `C` is quantified
before the complex Hilbert space `H : Type u`.

## Main declarations

* `UnitAddTorus.exists_eLpNorm_fourierMultiplierCLM1D_le_uniform`: uniform $L^p$ bound on $1$D
  `L²` Fourier multipliers for symbols satisfying Mihlin's condition of order $1$ with constant $1$,
  with `C > 0` independent of `H : Type u`.
* `UnitAddTorus.exists_eLpNorm_vectorTrigPoly_mihlin1D_le_uniform`: uniform $L^p(\mathbb{T}^1; H)$
  Mihlin multiplier bound on vector-valued finite trigonometric polynomials with constant $C A$,
  where `C > 0` is independent of `H : Type u`.
* `UnitAddTorus.exists_eLpNorm_vectorTrigPoly_intervalFamily_le`: uniform $L^p(\mathbb{T}^1)$ bound
  for the $\ell^2$ square-function of arbitrary finite families of interval Fourier projections of
  vector-valued trigonometric polynomials.

## References

* Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, arXiv:2611.12558
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Set ContinuousLinearMap
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace NNReal
  RealInnerProductSpace SchwartzMap Topology

namespace UnitAddTorus

/-! ### 1. Hilbert-Space-Uniform 1D Mihlin--Hörmander Bound on $\mathbb{R}$ -/

section UniformMihlin1D

private def mihlinBump1D : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def mihlinTrunc1D {m : EuclideanSpace ℝ (Fin 1) → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ)
    (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  ∑ j ∈ Finset.Ioc (-(n : ℤ)) n, mihlinBump1D.littlewoodPaleyPiece hm j

private lemma mihlinTrunc1D_apply {m : EuclideanSpace ℝ (Fin 1) → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ)
    (n : ℕ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    mihlinTrunc1D hm n ξ = (mihlinBump1D (((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ) -
      mihlinBump1D (((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)) • m ξ := by
  rw [mihlinTrunc1D, sum_apply,
    ContDiffBump.sum_littlewoodPaleyPiece_Ioc _ hm (by omega)]

private lemma norm_mihlinTrunc1D_le {m : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {A : ℝ} (hmA : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A) (hA : 0 ≤ A) (n : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 1)) : ‖mihlinTrunc1D hm n ξ‖ ≤ A := by
  rw [mihlinTrunc1D_apply]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [hA]
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul ?_ (hmA ξ hξ) (norm_nonneg _) zero_le_one).trans (one_mul A).le
  have h₁ := mihlinBump1D.nonneg (x := ((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ)
  have h₂ := mihlinBump1D.le_one (x := ((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ)
  have h₃ := mihlinBump1D.nonneg (x := ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)
  have h₄ := mihlinBump1D.le_one (x := ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private lemma tendsto_mihlinTrunc1D {m : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ≠ 0) :
    Tendsto (fun n ↦ mihlinTrunc1D hm n ξ) atTop (𝓝 (m ξ)) := by
  have := (mihlinBump1D.hasSum_littlewoodPaleyPiece hm hξ).comp (Finset.tendsto_Ioc_neg (R := ℤ))
  simpa [mihlinTrunc1D, sum_apply, Function.comp_def] using this

private lemma norm_toLp_mihlinTrunc1D_le {m : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (hmA : ∀ ξ ≠ 0, ‖m ξ‖ ≤ 1) (n : ℕ) :
    ‖(mihlinTrunc1D hm n).toLp ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))‖ ≤ 1 :=
  SchwartzMap.norm_toLp_top_le.trans (SchwartzMap.seminorm_le_bound ℝ 0 0 _ zero_le_one fun ξ ↦ by
    simpa using norm_mihlinTrunc1D_le hm hmA zero_le_one n ξ)

private lemma star_toLp_mihlinTrunc1D {m : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ)
    (hm' : ContDiffOn ℝ ∞ (fun ξ ↦ (starRingEnd ℂ) (m ξ)) {0}ᶜ) (n : ℕ) :
    star ((mihlinTrunc1D hm n).toLp ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) =
      (mihlinTrunc1D hm' n).toLp ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((mihlinTrunc1D hm n).toLp ∞
      (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
    (mihlinTrunc1D hm n).coeFn_toLp (p := ∞) (by simp)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))),
    (mihlinTrunc1D hm' n).coeFn_toLp (p := ∞) (by simp)
      (volume : Measure (EuclideanSpace ℝ (Fin 1)))]
    with ξ h₁ h₂ h₃
  rw [h₁, Pi.star_apply, h₂, h₃, mihlinTrunc1D_apply, mihlinTrunc1D_apply]
  simp [Complex.real_smul]

private lemma exists_setIntegral_norm_fourierInv_mihlinTrunc1D_sub_sub_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {m : EuclideanSpace ℝ (Fin 1) → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ),
      (∀ k ≤ 1, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ 1 / ‖ξ‖ ^ k) →
      ∀ (n : ℕ) (h : EuclideanSpace ℝ (Fin 1)),
        ∫ x in {x | 2 * ‖h‖ < ‖x‖},
          ‖𝓕⁻ (mihlinTrunc1D hm n) (x - h) - 𝓕⁻ (mihlinTrunc1D hm n) x‖ ≤ B := by
  have hN : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) < 2 * 1 := by simp
  obtain ⟨C₀, hC₀, hpiece⟩ := mihlinBump1D.exists_norm_iteratedFDeriv_littlewoodPaley_smul_le 1
  obtain ⟨C, hC, hK⟩ := SchwartzMap.exists_setIntegral_norm_fourierInv_sum_sub_sub_le (H := ℂ)
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 1))) hN
  refine ⟨C * C₀, mul_nonneg hC hC₀, fun hm hmA n h ↦ ?_⟩
  refine hK (fun j ↦ mihlinBump1D.littlewoodPaleyPiece hm j) _ hC₀ (fun j _ ↦ ?_)
    (fun j _ k hk i ξ ↦ ?_) h
  · refine (subset_tsupport _).trans ((mihlinBump1D.tsupport_littlewoodPaleyPiece_subset hm j).trans
      ?_)
    exact fun ξ hξ ↦ mem_closedBall_zero_iff.2 (by simpa [mihlinBump1D] using hξ.2)
  · rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
      SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    refine ((iteratedFDeriv ℝ k (mihlinBump1D.littlewoodPaleyPiece hm j :
        EuclideanSpace ℝ (Fin 1) → ℂ) ξ).le_opNorm _).trans ?_
    rw [ContDiffBump.coe_littlewoodPaleyPiece]
    simpa using hpiece (hm.of_le (by simp)) zero_le_one hmA j k hk ξ

private def mihlinKernel1D {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (σ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (x y : EuclideanSpace ℝ (Fin 1)) : H →L[ℝ] H :=
  ContinuousLinearMap.lsmul ℝ ℂ (𝓕⁻ σ (x - y))

private lemma stronglyMeasurable_mihlinKernel1D {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (σ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    StronglyMeasurable (Function.uncurry (mihlinKernel1D (H := H) σ)) :=
  ((ContinuousLinearMap.lsmul ℝ ℂ).continuous.comp
    ((𝓕⁻ σ).continuous.comp continuous_sub)).stronglyMeasurable

private lemma norm_mihlinKernel1D_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (σ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (x y y' : EuclideanSpace ℝ (Fin 1)) :
    ‖mihlinKernel1D (H := H) σ x y - mihlinKernel1D σ x y'‖ ≤
      ‖𝓕⁻ σ (x - y) - 𝓕⁻ σ (x - y')‖ := by
  rw [mihlinKernel1D, mihlinKernel1D, ← map_sub]
  exact ContinuousLinearMap.opNorm_lsmul_apply_le _

private lemma ae_fourierMultiplierCLM_eq_integral_mihlinKernel1D {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (f : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    ∀ᵐ x, (Lp.fourierMultiplierCLM H (σ.toLp ∞)).restrictScalars ℝ f x =
      ∫ z, mihlinKernel1D σ x z (f z) := by
  filter_upwards [σ.coeFn_fourierMultiplierCLM_toLp f] with x hx
  simp [hx, mihlinKernel1D]

private def coord1D : (Fin 1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  MeasurableEquiv.toLp 2 (Fin 1 → ℝ)

private lemma coord1D_apply (x : Fin 1 → ℝ) : coord1D x = WithLp.toLp 2 x := rfl

private lemma dist_le_dist_coord1D (x x' : Fin 1 → ℝ) :
    dist x x' ≤ dist (coord1D x) (coord1D x') := by
  have h := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).dist_le_mul
    (WithLp.toLp 2 x) (WithLp.toLp 2 x')
  simpa only [coord1D_apply, WithLp.ofLp_toLp, NNReal.coe_one, one_mul] using h

private lemma dist_coord1D_le (x x' : Fin 1 → ℝ) :
    dist (coord1D x) (coord1D x') ≤ dist x x' := by
  have h := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 1 ↦ ℝ)).dist_le_mul x x'
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, ← NNReal.sqrt_eq_rpow] at h
  simpa only [coord1D_apply, Fintype.card_fin, Nat.cast_one, NNReal.sqrt_one, NNReal.coe_one,
    one_mul] using h

private lemma measurePreserving_coord1D : MeasurePreserving coord1D volume volume :=
  PiLp.volume_preserving_toLp (Fin 1)

private def lpCoord1D (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≃ₗᵢ[ℝ]
      Lp H 2 (volume : Measure (Fin 1 → ℝ)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_coord1D
    measurePreserving_coord1D.symm (.of_forall fun v ↦ coord1D.apply_symm_apply v)

private lemma coeFn_lpCoord1D {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (lpCoord1D H f : (Fin 1 → ℝ) → H) =ᵐ[volume] f ∘ coord1D :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ..

private def coordConj1D {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℝ]
      Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    Lp H 2 (volume : Measure (Fin 1 → ℝ)) →L[ℝ] Lp H 2 (volume : Measure (Fin 1 → ℝ)) :=
  (lpCoord1D H : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℝ] _) ∘L T ∘L
    ((lpCoord1D H).symm : Lp H 2 (volume : Measure (Fin 1 → ℝ)) →L[ℝ] _)

private lemma enorm_coordConj1D {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℝ]
      Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    ‖coordConj1D T‖ₑ = ‖T‖ₑ := by
  simp only [coordConj1D, eNorm_eq_nnNorm, opNNNorm_linearIsometryEquiv_comp]
  exact congrArg _ (opNNNorm_comp_linearIsometryEquiv T (lpCoord1D H).symm)

private lemma setLIntegral_compl_closedBall_enorm_coordConj1D_le {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (T : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℝ]
      Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    {k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → H →L[ℝ] H}
    (hkm : StronglyMeasurable (Function.uncurry k)) {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖k x y - k x y'‖ₑ ≤ B)
    (hrep : ∀ (g : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
      ∀ᵐ v, T g v = ∫ z, k v z (g z))
    (f : Lp H 2 (volume : Measure (Fin 1 → ℝ))) (y : Fin 1 → ℝ) (r : ℝ)
    (hf : ∀ᵐ x, x ∉ closedBall y r → f x = 0) (hmean : ∫ x, f x = 0) :
    ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖coordConj1D T f x‖ₑ ≤ B * ∫⁻ x, ‖f x‖ₑ := by
  have he := measurePreserving_coord1D
  let g := (lpCoord1D H).symm f
  have hg_coe : (g : EuclideanSpace ℝ (Fin 1) → H) =ᵐ[volume] f ∘ coord1D.symm :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ..
  have hge : g ∘ coord1D =ᵐ[volume] f := by
    filter_upwards [he.quasiMeasurePreserving.ae_eq_comp hg_coe] with x hx
    simpa using hx
  have hgs : ∀ᵐ v, v ∉ closedBall (coord1D y) r → g v = 0 := by
    filter_upwards [hg_coe, he.symm.quasiMeasurePreserving.ae hf] with v hv hv' hvs
    rw [hv]
    refine hv' fun hmem ↦ hvs ?_
    rw [mem_closedBall] at hmem ⊢
    calc dist v (coord1D y) = dist (coord1D (coord1D.symm v)) (coord1D y) := by
          rw [coord1D.apply_symm_apply]
      _ ≤ dist (coord1D.symm v) y := dist_coord1D_le _ _
      _ ≤ r := hmem
  have : IsFiniteMeasure (volume.restrict (closedBall (coord1D y) r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hg : Integrable g := IntegrableOn.integrable_of_ae_notMem_eq_zero
    (((Lp.memLp g).restrict _).integrable one_le_two) hgs
  have hgmean : ∫ v, g v = 0 := by
    rw [← he.integral_comp' (fun v ↦ g v), ← hmean]
    exact integral_congr_ae hge
  have hcanc := TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander hkm hB hg hgs hgmean
    ((hrep g).mono fun _ hx _ ↦ hx)
  have hsub : (closedBall y (2 * r))ᶜ ⊆ coord1D ⁻¹' (closedBall (coord1D y) (2 * r))ᶜ :=
    fun x hx hx' ↦ hx ((dist_le_dist_coord1D x y).trans hx')
  have hTg_coe : (coordConj1D T f : (Fin 1 → ℝ) → H) =ᵐ[volume] (T g) ∘ coord1D :=
    coeFn_lpCoord1D (T g)
  calc ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖coordConj1D T f x‖ₑ
      ≤ ∫⁻ x in coord1D ⁻¹' (closedBall (coord1D y) (2 * r))ᶜ, ‖coordConj1D T f x‖ₑ :=
        lintegral_mono_set hsub
    _ = ∫⁻ x in coord1D ⁻¹' (closedBall (coord1D y) (2 * r))ᶜ, ‖T g (coord1D x)‖ₑ := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hTg_coe] with x hx
        rw [hx, Function.comp_apply]
    _ = ∫⁻ v in (closedBall (coord1D y) (2 * r))ᶜ, ‖T g v‖ₑ :=
        he.setLIntegral_comp_preimage_emb coord1D.measurableEmbedding (fun v ↦ ‖T g v‖ₑ) _
    _ ≤ B * ∫⁻ v, ‖g v‖ₑ := hcanc
    _ = B * ∫⁻ x, ‖f x‖ₑ := by
        rw [← he.lintegral_comp_emb coord1D.measurableEmbedding]
        exact congrArg _ (lintegral_congr_ae (hge.mono fun x hx ↦ congrArg eNorm hx))

/-- **Hilbert-space-uniform 1D Mihlin--Hörmander multiplier theorem on $L^2(\mathbb{R})$**: for
every $1 < p < \infty$, there exists a constant $C = C(p) > 0$ independent of the complex Hilbert
space `H : Type u` such that every symbol `m` satisfying Mihlin's condition of order $1$ with
constant $1$ satisfies `eLpNorm (Lp.fourierMultiplierCLM H m' f) p volume ≤ C * eLpNorm f p volume`
for every `f : Lp H 2 volume`. -/
theorem exists_eLpNorm_fourierMultiplierCLM1D_le_uniform.{u}
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {m : EuclideanSpace ℝ (Fin 1) → ℂ},
      ContDiffOn ℝ ∞ m {0}ᶜ →
      (∀ k ≤ 1, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ 1 / ‖ξ‖ ^ k) →
      ∀ m' : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1))), m' =ᵐ[volume] m →
      ∀ f : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        eLpNorm (Lp.fourierMultiplierCLM H m' f) p volume ≤ (C : ℝ≥0∞) * eLpNorm f p volume := by
  obtain ⟨B, -, hB⟩ := exists_setIntegral_norm_fourierInv_mihlinTrunc1D_sub_sub_le
  let C_enn : ℝ≥0∞ :=
    if p < 2 then
      (ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
          (2 * (2 ^ 1 * (4 * 1 ^ 2) + ENNReal.ofReal 2 ^ 1 + 4 * ENNReal.ofReal B)) +
        ENNReal.ofReal (p.toReal / (2 - p.toReal)) * (4 * 1 ^ 2)) ^ (1 / p.toReal)
    else if p = 2 then 1
    else
      (ENNReal.ofReal p.toReal *
          (2 * (2 ^ 1 * (4 * 1 ^ 2) + ENNReal.ofReal 2 ^ 1 + 4 * ENNReal.ofReal B)) +
        ENNReal.ofReal (p.toReal / (p.toReal - 2)) * (4 * 1 ^ 2)) ^ (1 - 1 / p.toReal)
  have hC_enn_ne : C_enn ≠ (∞ : ℝ≥0∞) := by
    dsimp only [C_enn]
    split_ifs with hp2 hpeq
    · exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one ENNReal.toReal_nonneg)
        (by finiteness)
    · exact ENNReal.one_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (ENNReal.one_sub_one_div_toReal_nonneg hp.le)
        (by finiteness)
  let C : ℝ≥0 := max 1 C_enn.toNNReal
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC_enn_le : C_enn ≤ (C : ℝ≥0∞) := by
    calc C_enn = ((C_enn.toNNReal : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_toNNReal hC_enn_ne).symm
      _ ≤ (C : ℝ≥0∞) := ENNReal.coe_le_coe.2 (le_max_right _ _)
  refine ⟨C, hC_pos, fun {H} _ _ _ {m} hm hmA m' hm' f ↦ ?_⟩
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ 1 := fun ξ hξ ↦ by simpa using hmA 0 (Nat.zero_le _) ξ hξ
  have hmStar : ContDiffOn ℝ ∞ (fun ξ ↦ (starRingEnd ℂ) (m ξ)) {0}ᶜ :=
    Complex.conjCLE.contDiff.comp_contDiffOn hm
  have hmStarA : ∀ k ≤ 1, ∀ ξ ≠ 0,
      ‖iteratedFDeriv ℝ k (fun ξ ↦ (starRingEnd ℂ) (m ξ)) ξ‖ ≤ 1 / ‖ξ‖ ^ k :=
    fun k hk ξ hξ ↦ by
      simpa [Function.comp_def, Complex.conjLIE_apply] using
        (Complex.conjLIE.norm_iteratedFDeriv_comp_left m ξ k).trans_le (hmA k hk ξ hξ)
  have htrunc (n : ℕ) :
      eLpNorm (Lp.fourierMultiplierCLM H ((mihlinTrunc1D hm n).toLp ∞ volume) f) p volume ≤
        (C : ℝ≥0∞) * eLpNorm f p volume := by
    set σ := mihlinTrunc1D hm n
    set σ' := mihlinTrunc1D hmStar n
    set T := (Lp.fourierMultiplierCLM H
      (σ.toLp ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1))))).restrictScalars ℝ
    have hT_adj : adjoint T =
        (Lp.fourierMultiplierCLM H
          (σ'.toLp ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1))))).restrictScalars ℝ := by
      refine ((eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
      rw [L2.real_inner_eq_re_inner, L2.real_inner_eq_re_inner, coe_restrictScalars',
        coe_restrictScalars', ← star_toLp_mihlinTrunc1D hm hmStar,
          ← Lp.adjoint_fourierMultiplierCLM,
        adjoint_inner_left]
    have hTn : ‖T‖ₑ ≤ 1 := by
      rw [← ofReal_norm, norm_restrictScalars, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        ((Lp.norm_fourierMultiplierCLM_le _).trans (norm_toLp_mihlinTrunc1D_le hm hm0 n))
    have hT_conj_norm : ‖coordConj1D T‖ₑ ≤ 1 := (enorm_coordConj1D T).trans_le hTn
    have hcanc : ∀ (b : Lp H 2 (volume : Measure (Fin 1 → ℝ))) (y : Fin 1 → ℝ) (r : ℝ),
        (∀ᵐ x, x ∉ closedBall y r → b x = 0) → ∫ x, b x = 0 →
          ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖coordConj1D T b x‖ₑ ≤
            ENNReal.ofReal B * ∫⁻ x, ‖b x‖ₑ :=
      setLIntegral_compl_closedBall_enorm_coordConj1D_le T
        (stronglyMeasurable_mihlinKernel1D (H := H) σ)
        (TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le (𝓕⁻ σ).integrable
          (norm_mihlinKernel1D_sub_le σ) (hB hm hmA n))
        (ae_fourierMultiplierCLM_eq_integral_mihlinKernel1D σ)
    have hcanc_adj : ∀ (b : Lp H 2 (volume : Measure (Fin 1 → ℝ))) (y : Fin 1 → ℝ) (r : ℝ),
        (∀ᵐ x, x ∉ closedBall y r → b x = 0) → ∫ x, b x = 0 →
          ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖adjoint (coordConj1D T) b x‖ₑ ≤
            ENNReal.ofReal B * ∫⁻ x, ‖b x‖ₑ := by
      have hadj_conj : adjoint (coordConj1D T) = coordConj1D (adjoint T) := by
        simp only [coordConj1D, adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
          LinearIsometryEquiv.symm_symm, comp_assoc]
      rw [hadj_conj]
      exact setLIntegral_compl_closedBall_enorm_coordConj1D_le (adjoint T)
        (stronglyMeasurable_mihlinKernel1D (H := H) σ')
        (TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le (𝓕⁻ σ').integrable
          (norm_mihlinKernel1D_sub_le σ') (hB hmStar hmStarA n))
        (fun g ↦ hT_adj ▸ ae_fourierMultiplierCLM_eq_integral_mihlinKernel1D σ' g)
    have hcoord_bd : eLpNorm (coordConj1D T (lpCoord1D H f)) p volume ≤
        C_enn * eLpNorm (lpCoord1D H f) p volume := by
      rcases lt_trichotomy p 2 with hp2 | rfl | hp2
      · have hC_eq : C_enn =
            (ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
                (2 * (2 ^ 1 * (4 * 1 ^ 2) + ENNReal.ofReal 2 ^ 1 + 4 * ENNReal.ofReal B)) +
              ENNReal.ofReal (p.toReal / (2 - p.toReal)) * (4 * 1 ^ 2)) ^ (1 / p.toReal) := by
          simp [C_enn, hp2]
        rw [hC_eq]
        refine ((coordConj1D T).eLpNorm_le_of_setLIntegral_compl_closedBall_le
          hcanc hp hp2 (lpCoord1D H f)).trans ?_
        have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
        rw [hcard]
        gcongr
      · have hC_eq : C_enn = 1 := by simp [C_enn]
        rw [hC_eq, one_mul, ← Lp.eNorm_def, ← Lp.eNorm_def]
        calc ‖coordConj1D T (lpCoord1D H f)‖ₑ
            ≤ ‖coordConj1D T‖ₑ * ‖lpCoord1D H f‖ₑ := (coordConj1D T).le_opENorm _
          _ ≤ 1 * ‖lpCoord1D H f‖ₑ := by gcongr
          _ = ‖lpCoord1D H f‖ₑ := one_mul _
      · have hC_eq : C_enn =
            (ENNReal.ofReal p.toReal *
                (2 * (2 ^ 1 * (4 * 1 ^ 2) + ENNReal.ofReal 2 ^ 1 + 4 * ENNReal.ofReal B)) +
              ENNReal.ofReal (p.toReal / (p.toReal - 2)) * (4 * 1 ^ 2)) ^
              (1 - 1 / p.toReal) := by
          simp [C_enn, not_lt.2 hp2.le, hp2.ne']
        rw [hC_eq]
        refine ((coordConj1D T).eLpNorm_le_of_setLIntegral_compl_closedBall_adjoint_le
          hcanc_adj hp2 hp_top (lpCoord1D H f)).trans ?_
        have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
        rw [hcard]
        have h1p : 0 ≤ 1 - 1 / p.toReal := ENNReal.one_sub_one_div_toReal_nonneg hp.le
        gcongr
    have hLHS : eLpNorm (coordConj1D T (lpCoord1D H f)) p volume =
        eLpNorm (T f) p volume := by
      have hcomp : coordConj1D T (lpCoord1D H f) = lpCoord1D H (T f) := by
        simp [coordConj1D]
      rw [hcomp]
      exact (eLpNorm_congr_ae (coeFn_lpCoord1D (T f))).trans
        (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) measurePreserving_coord1D)
    have hRHS : eLpNorm (lpCoord1D H f) p volume = eLpNorm f p volume :=
      (eLpNorm_congr_ae (coeFn_lpCoord1D f)).trans
        (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) measurePreserving_coord1D)
    rw [hLHS, hRHS] at hcoord_bd
    exact hcoord_bd.trans (by gcongr)
  have hlim : Tendsto (fun n ↦ Lp.fourierMultiplierCLM H ((mihlinTrunc1D hm n).toLp ∞ volume) f)
      atTop (𝓝 (Lp.fourierMultiplierCLM H m' f)) := by
    refine Lp.tendsto_fourierMultiplierCLM_apply (C := 1)
      (.of_forall (norm_toLp_mihlinTrunc1D_le hm hm0)) ?_ f
    filter_upwards [ae_all_iff.2 fun n ↦
        (mihlinTrunc1D hm n).coeFn_toLp (p := ∞) (by simp)
          (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      hm', Measure.ae_ne volume 0]
      with ξ h₁ h₂ h₃
    simp only [h₁, h₂]
    exact tendsto_mihlinTrunc1D hm h₃
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
    (Lp.aestronglyMeasurable _) hae).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall fun n ↦ htrunc (ns n))

end UniformMihlin1D

/-! ### 2. Hilbert-Space-Uniform 1D Torus Mihlin Multiplier Bound -/

section UniformTorusMihlin1D

private def mihlinBumpCut1D : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

private def mihlinCutoff1D (m : EuclideanSpace ℝ (Fin 1) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  ((1 - mihlinBumpCut1D ξ : ℝ) : ℂ) * (if ξ = 0 then 0 else m ξ)

private lemma mihlinCutoff1D_eq_zero_of_norm_lt (m : EuclideanSpace ℝ (Fin 1) → ℂ)
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ‖ξ‖ < 1 / 4) : mihlinCutoff1D m ξ = 0 := by
  have h1 : mihlinBumpCut1D ξ = 1 :=
    mihlinBumpCut1D.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      simpa [mihlinBumpCut1D] using hξ.le))
  simp [mihlinCutoff1D, h1]

private lemma mihlinCutoff1D_eq_self_of_norm_gt (m : EuclideanSpace ℝ (Fin 1) → ℂ)
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : 3 / 4 < ‖ξ‖) : mihlinCutoff1D m ξ = m ξ := by
  have h0 : mihlinBumpCut1D ξ = 0 :=
    mihlinBumpCut1D.zero_of_le_dist (by simpa [mihlinBumpCut1D, dist_zero_right] using hξ.le)
  have hne : ξ ≠ 0 := fun h ↦ by simp [h] at hξ; linarith
  simp [mihlinCutoff1D, h0, hne]

private lemma mihlinCutoff1D_lattice (m : EuclideanSpace ℝ (Fin 1) → ℂ) (k : Fin 1 → ℤ) :
    mihlinCutoff1D m (WithLp.toLp 2 fun i ↦ (k i : ℝ)) =
      if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ)) := by
  by_cases hk : k = 0
  · subst hk
    simp only [Pi.zero_apply, ↓reduceIte]
    rw [show (WithLp.toLp 2 fun _ : Fin 1 ↦ ((0 : ℤ) : ℝ)) = 0 by ext; simp]
    simp [mihlinCutoff1D]
  · simp only [hk, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
    have hge1 : (1 : ℝ) ≤ ‖WithLp.toLp 2 fun j ↦ (k j : ℝ)‖ :=
      (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(k i : ℝ)|).trans
        (by simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (WithLp.toLp 2 fun j ↦ (k j : ℝ)) i)
    exact mihlinCutoff1D_eq_self_of_norm_gt m (by linarith)

private lemma contDiff_mihlinCutoff1D {m : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) : ContDiff ℝ ∞ (mihlinCutoff1D m) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)) fun η hη ↦
        mihlinCutoff1D_eq_zero_of_norm_lt m (by simpa [Metric.mem_ball, dist_zero_right] using hη))
  · have hev : mihlinCutoff1D m =ᶠ[𝓝 ξ] fun η ↦ ((1 - mihlinBumpCut1D η : ℝ) : ℂ) * m η :=
      eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ) fun η (hη : η ≠ 0) ↦ by
        simp [mihlinCutoff1D, hη]
    have hsmooth_bump : ContDiffAt ℝ ∞ (fun η ↦ ((1 - mihlinBumpCut1D η : ℝ) : ℂ)) ξ :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub mihlinBumpCut1D.contDiff)).contDiffAt
    exact (hsmooth_bump.mul (hm.contDiffAt
      (isOpen_compl_singleton.mem_nhds hξ))).congr_of_eventuallyEq hev

private lemma norm_mihlinCutoff1D_le {m : EuclideanSpace ℝ (Fin 1) → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A) (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖mihlinCutoff1D m ξ‖ ≤ A := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa [mihlinCutoff1D] using hA
  · simp only [mihlinCutoff1D, hξ, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 := mihlinBumpCut1D.nonneg (x := ξ)
    have h1 := mihlinBumpCut1D.le_one (x := ξ)
    exact (mul_le_mul (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) (hm0 ξ hξ) (norm_nonneg _)
      zero_le_one).trans (one_mul A).le

private lemma exists_mihlinCutoff1D_const :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ {m : EuclideanSpace ℝ (Fin 1) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ 1, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
        ∀ k ≤ 1, ∀ ξ ≠ 0,
          ‖iteratedFDeriv ℝ k (mihlinCutoff1D m) ξ‖ ≤ ((K * A : ℝ≥0) : ℝ) / ‖ξ‖ ^ k := by
  let ψ : EuclideanSpace ℝ (Fin 1) → ℂ := fun η ↦ ((1 - mihlinBumpCut1D η : ℝ) : ℂ)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub mihlinBumpCut1D.contDiff)
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (3 / 4)
  have hM (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ η ∈ B, ‖iteratedFDeriv ℝ i ψ η‖ ≤ M := by
    have hcont : Continuous fun η ↦ ‖iteratedFDeriv ℝ i ψ η‖ :=
      (hψ_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨η₀, -, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1))
      (3 / 4)).exists_isMaxOn ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hcont.continuousOn
    exact ⟨‖iteratedFDeriv ℝ i ψ η₀‖, norm_nonneg _, fun η hη ↦ hmax hη⟩
  choose M hM_nn hM_bd using hM
  let K₀ : ℝ := 1 + ∑ j ∈ Finset.range 2, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M i
  have hK₀_ge : 1 ≤ K₀ := by
    have hs : 0 ≤ ∑ j ∈ Finset.range 2, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M i :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hM_nn i)
    linarith
  let K : ℝ≥0 := ⟨K₀, zero_le_one.trans hK₀_ge⟩
  refine ⟨K, hK₀_ge, fun {m} hm {A} hmA k hk ξ hξ ↦ ?_⟩
  rcases lt_or_ge ‖ξ‖ (1 / 4) with hlt | hge
  · have hev : mihlinCutoff1D m =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℂ) :=
      eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun η hη ↦
        mihlinCutoff1D_eq_zero_of_norm_lt m hη
    have hzero : iteratedFDeriv ℝ k (mihlinCutoff1D m) ξ = 0 := by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      rcases k with rfl | k
      · simp
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℂ)]; rfl
    rw [hzero, norm_zero]; positivity
  · rcases lt_or_ge (3 / 4) ‖ξ‖ with hgt | hle
    · have hev : mihlinCutoff1D m =ᶠ[𝓝 ξ] m :=
        eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun η hη ↦
          mihlinCutoff1D_eq_self_of_norm_gt m hη
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      refine (hmA k hk ξ hξ).trans ?_
      rw [NNReal.coe_mul, mul_div_assoc]
      exact le_mul_of_one_le_left (div_nonneg A.coe_nonneg (pow_nonneg (norm_nonneg _) _)) hK₀_ge
    · have hmem : ξ ∈ B := mem_closedBall_zero_iff.2 hle
      have hev : mihlinCutoff1D m =ᶠ[𝓝 ξ] fun η ↦ ψ η * m η :=
        eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ) fun η (hη : η ≠ 0) ↦ by
          simp [mihlinCutoff1D, ψ, hη]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      have hleib : ‖iteratedFDeriv ℝ k (fun y ↦ ψ y * m y) ξ‖ ≤
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖ := by
        have hξ_in : ξ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) :=
          Set.mem_compl_singleton_iff.2 hξ
        have hw := norm_iteratedFDerivWithin_mul_le hψ_smooth.contDiffOn hm
          isOpen_compl_singleton.uniqueDiffOn hξ_in (n := k) (mod_cast le_top)
        rw [iteratedFDerivWithin_of_isOpen k isOpen_compl_singleton hξ_in] at hw
        refine hw.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [iteratedFDerivWithin_of_isOpen i isOpen_compl_singleton hξ_in,
          iteratedFDerivWithin_of_isOpen (k - i) isOpen_compl_singleton hξ_in]
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hξ_le1 : ‖ξ‖ ≤ 1 := hle.trans (by norm_num)
      have hterm (i : ℕ) (_ : i ∈ Finset.range (k + 1)) :
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖ ≤
            ((k.choose i : ℝ) * M i) * ((A : ℝ) / ‖ξ‖ ^ k) := by
        have hpow_le : (A : ℝ) / ‖ξ‖ ^ (k - i) ≤ (A : ℝ) / ‖ξ‖ ^ k :=
          div_le_div_of_nonneg_left A.coe_nonneg (pow_pos hξ_pos k)
            (pow_le_pow_of_le_one hξ_pos.le hξ_le1 (Nat.sub_le k i))
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖
            ≤ (k.choose i : ℝ) * M i * ((A : ℝ) / ‖ξ‖ ^ (k - i)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hM_bd i ξ hmem) (Nat.cast_nonneg _))
                (hmA (k - i) ((Nat.sub_le k i).trans hk) ξ hξ) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (hM_nn i))
          _ ≤ (k.choose i : ℝ) * M i * ((A : ℝ) / ‖ξ‖ ^ k) :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg _) (hM_nn i))
      calc ‖iteratedFDeriv ℝ k (fun y ↦ ψ y * m y) ξ‖
          ≤ (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i) * ((A : ℝ) / ‖ξ‖ ^ k) := by
              rw [Finset.sum_mul]; exact hleib.trans (Finset.sum_le_sum hterm)
        _ ≤ K₀ * ((A : ℝ) / ‖ξ‖ ^ k) := by
              gcongr
              have hsub := Finset.single_le_sum (f := fun j ↦ ∑ i ∈ Finset.range (j + 1),
                  (j.choose i : ℝ) * M i)
                (fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM_nn i))
                (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
              linarith
        _ = ((K * A : ℝ≥0) : ℝ) / ‖ξ‖ ^ k := by rw [NNReal.coe_mul, mul_div_assoc']; rfl

/-- **Hilbert-space-uniform 1D torus Mihlin multiplier bound on finite trigonometric polynomials**:
for $1 < p < \infty$, there exists $C = C(p) > 0$ independent of `H : Type u` such that any symbol
`m` satisfying Mihlin's condition of order $1$ with constant $A$ yields an $L^p(\mathbb{T}^1; H)$
multiplier bound with constant $C A$ (setting mode $0$ to $0$). -/
theorem exists_eLpNorm_vectorTrigPoly_mihlin1D_le_uniform.{u}
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {m : EuclideanSpace ℝ (Fin 1) → ℂ},
      ContDiffOn ℝ ∞ m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ 1, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → H),
        eLpNorm (vectorTrigPoly s (fun k ↦
            (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) • c k)) p volume ≤
          (C : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm (vectorTrigPoly s c) p volume := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eLpNorm_fourierMultiplierCLM1D_le_uniform.{u} hp hp_top
  obtain ⟨K, hK_ge, hK⟩ := exists_mihlinCutoff1D_const
  refine ⟨C₀ * K, mul_pos hC₀_pos (lt_of_lt_of_le one_pos hK_ge),
    fun {H} _ _ _ {m} hm {A} hmA s c ↦ ?_⟩
  rcases eq_or_ne A 0 with rfl | hA
  · have hm_zero : ∀ ξ ≠ 0, m ξ = 0 := fun ξ hξ ↦ by
      simpa [norm_le_zero_iff] using hmA 0 (Nat.zero_le 1) ξ hξ
    have hpoly_zero : vectorTrigPoly s (fun k ↦
        (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) • c k) = 0 := by
      ext x; simp only [Pi.zero_apply, vectorTrigPoly_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = 0
      · simp [hk]
      · have hk_ne : (WithLp.toLp 2 fun i ↦ (k i : ℝ)) ≠ 0 := by
          intro h0; apply hk; ext i; have hi := congrArg (fun v ↦ v i) h0
          simpa using hi
        simp [hk, hm_zero _ hk_ne]
    rw [hpoly_zero, eLpNorm_zero]; exact zero_le
  · let mCut := mihlinCutoff1D m
    have hmCut_cont : Continuous mCut := (contDiff_mihlinCutoff1D hm).continuous
    have hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A := fun ξ hξ ↦ by simpa using hmA 0 (Nat.zero_le 1) ξ hξ
    have hmCut_mem : MemLp mCut (∞ : ℝ≥0∞) volume :=
      memLp_top_of_bound hmCut_cont.aestronglyMeasurable A
        (Eventually.of_forall (norm_mihlinCutoff1D_le A.coe_nonneg hm0))
    let mCut_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
      hmCut_mem.toLp mCut
    have hmCut_ae : mCut_lp =ᵐ[volume] mCut := hmCut_mem.coeFn_toLp
    let d : ℝ≥0 := K * A
    have hd_pos : 0 < d := mul_pos (lt_of_lt_of_le one_pos hK_ge) (pos_iff_ne_zero.2 hA)
    let c_inv : ℂ := (((d : ℝ)⁻¹ : ℝ) : ℂ)
    have hcd : (d : ℂ) * c_inv = 1 := by
      simp only [c_inv, Complex.ofReal_inv]
      exact mul_inv_cancel₀ (by exact_mod_cast hd_pos.ne')
    have hmScaled : ContDiffOn ℝ ∞ (fun ξ ↦ c_inv • mCut ξ) {0}ᶜ :=
      (contDiff_mihlinCutoff1D hm).contDiffOn.const_smul c_inv
    have hmScaledA : ∀ k ≤ 1, ∀ ξ ≠ 0,
        ‖iteratedFDeriv ℝ k (fun ξ ↦ c_inv • mCut ξ) ξ‖ ≤ 1 / ‖ξ‖ ^ k :=
      fun k hk ξ hξ ↦ by
        rw [iteratedFDeriv_const_smul_apply'
          (((contDiff_mihlinCutoff1D hm).contDiffOn.contDiffAt
            (isOpen_compl_singleton.mem_nhds hξ)).of_le (mod_cast le_top)), norm_smul]
        calc ‖c_inv‖ * ‖iteratedFDeriv ℝ k mCut ξ‖
            ≤ (d : ℝ)⁻¹ * ((d : ℝ) / ‖ξ‖ ^ k) := by
              rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 d.coe_nonneg)]
              gcongr
              exact hK hm hmA k hk ξ hξ
          _ = 1 / ‖ξ‖ ^ k := by field_simp [hd_pos.ne']
    have hcm_ae : c_inv • mCut_lp =ᵐ[volume] fun ξ ↦ c_inv • mCut ξ := by
      filter_upwards [Lp.coeFn_smul c_inv mCut_lp, hmCut_ae] with ξ h₁ h₂
      rw [h₁, Pi.smul_apply, h₂]
    have hT : ∀ f : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        eLpNorm (Lp.fourierMultiplierCLM H mCut_lp f) p volume ≤
          ENNReal.ofReal ((C₀ * K * A : ℝ≥0) : ℝ) * eLpNorm f p volume := fun f ↦ by
      have hmul : Lp.fourierMultiplierCLM H mCut_lp f =
          (d : ℂ) • Lp.fourierMultiplierCLM H (c_inv • mCut_lp) f := by
        rw [← smul_apply, ← Lp.fourierMultiplierCLM_smul, smul_smul, hcd, one_smul]
      rw [hmul, eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul]
      calc ‖(d : ℂ)‖ₑ * eLpNorm (Lp.fourierMultiplierCLM H (c_inv • mCut_lp) f) p volume
          ≤ (d : ℝ≥0∞) * ((C₀ : ℝ≥0∞) * eLpNorm f p volume) := by
            gcongr
            · simp [← ofReal_norm, ENNReal.ofReal_coe_nnreal]
            · exact hC₀ hmScaled hmScaledA (c_inv • mCut_lp) hcm_ae f
        _ = ENNReal.ofReal ((C₀ * K * A : ℝ≥0) : ℝ) * eLpNorm f p volume := by
            rw [ENNReal.ofReal_coe_nnreal]; dsimp only [d]; push_cast; ring
    have htrans := eLpNorm_vectorTrigPoly_multiplier_le hp hp_top hmCut_cont mCut_lp hmCut_ae
      (C₀ * K * A).coe_nonneg hT s c
    have hcoeff : (fun k : Fin 1 → ℤ ↦ mCut (WithLp.toLp 2 fun i ↦ (k i : ℝ)) • c k) =
        fun k ↦ (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) • c k := by
      ext k; dsimp only [mCut]; rw [mihlinCutoff1D_lattice]
    rw [hcoeff] at htrans
    simpa [ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, mul_assoc] using htrans

end UniformTorusMihlin1D

/-! ### 3. Square-Function Bound for Families of 1D Interval Projections -/

section IntervalFamily

private def heavisideSymbol1D (ξ : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  if 0 < ξ 0 then 1 else 0

private lemma heavisideSymbol1D_eventually_const {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ≠ 0) :
    heavisideSymbol1D =ᶠ[𝓝 ξ] fun _ ↦ heavisideSymbol1D ξ := by
  have hξ0 : ξ 0 ≠ 0 := by intro h0; apply hξ; ext i; fin_cases i; exact h0
  rcases lt_or_gt_of_ne hξ0 with hneg | hpos
  · refine eventually_of_mem ((isOpen_lt (PiLp.continuous_apply 2
        (fun _ : Fin 1 ↦ ℝ) 0) continuous_const).mem_nhds hneg) fun η (hη : η 0 < 0) ↦ ?_
    simp [heavisideSymbol1D, not_lt.2 hneg.le, not_lt.2 hη.le]
  · refine eventually_of_mem ((isOpen_lt continuous_const (PiLp.continuous_apply 2
        (fun _ : Fin 1 ↦ ℝ) 0)).mem_nhds hpos) fun η (hη : 0 < η 0) ↦ ?_
    simp [heavisideSymbol1D, hpos, hη]

private lemma contDiffOn_heavisideSymbol1D : ContDiffOn ℝ ∞ heavisideSymbol1D {0}ᶜ := fun _ hξ ↦
  (contDiffAt_const.congr_of_eventuallyEq (heavisideSymbol1D_eventually_const hξ)).contDiffWithinAt

private lemma mihlin_heavisideSymbol1D : ∀ k ≤ 1, ∀ ξ ≠ 0,
    ‖iteratedFDeriv ℝ k heavisideSymbol1D ξ‖ ≤ ((1 : ℝ≥0) : ℝ) / ‖ξ‖ ^ k := by
  intro k _ ξ hξ
  rcases k with rfl | k
  · rw [norm_iteratedFDeriv_zero, pow_zero, div_one, NNReal.coe_one]
    dsimp only [heavisideSymbol1D]; split_ifs <;> norm_num
  · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (heavisideSymbol1D_eventually_const hξ)
        (k + 1)).eq_of_nhds, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp only [Pi.zero_apply, norm_zero]; positivity

private lemma norm_mFourier_smul_eq {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    (k : Fin 1 → ℤ) (x : UnitAddTorus (Fin 1)) (v : H₀) :
    ‖mFourier k x • v‖ = ‖v‖ := by
  rw [norm_smul, show ‖mFourier k x‖ =
    1 by simp [mFourier, Circle.norm_coe], one_mul]

private lemma piLp_sum_apply {H₀ : Type*} [NormedAddCommGroup H₀]
    {n : ℕ} {ι : Type*} (t : Finset ι)
    (g : ι → PiLp 2 (fun _ : Fin n ↦ H₀)) (i : Fin n) :
    (∑ k ∈ t, g k) i = ∑ k ∈ t, g k i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma vectorTrigPoly_lowerRay_family_le {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] {n : ℕ} {p : ℝ≥0∞} {C₀ : ℝ≥0}
    (hC₀ : ∀ {m : EuclideanSpace ℝ (Fin 1) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ 1, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → PiLp 2 (fun _ : Fin n ↦ H₀)),
        eLpNorm (vectorTrigPoly s (fun k ↦
            (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) • c k)) p volume ≤
          (C₀ : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm (vectorTrigPoly s c) p volume)
    {α : Type*} (S : Finset α) (e : S ≃ Fin n) (m₀ : α → ℤ)
    (s : α → Finset (Fin 1 → ℤ)) (c : α → (Fin 1 → ℤ) → H₀) :
    eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ WithLp.toLp 2 fun i : Fin n ↦
        vectorTrigPoly ((s (e.symm i).val).filter fun k ↦ m₀ (e.symm i).val ≤ k 0)
          (c (e.symm i).val) x) p volume ≤
      (C₀ : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin 1) ↦
        √(∑ j ∈ S, ‖vectorTrigPoly (s j) (c j) x‖ ^ 2)) p volume := by
  classical
  let shift (i : Fin n) : Fin 1 → ℤ := fun _ ↦ 1 - m₀ (e.symm i).val
  let sTot : Finset (Fin 1 → ℤ) :=
    Finset.univ.biUnion fun i : Fin n ↦ (s (e.symm i).val).image (· + shift i)
  let cTot : (Fin 1 → ℤ) → PiLp 2 (fun _ : Fin n ↦ H₀) := fun k' ↦ WithLp.toLp 2 fun i : Fin n ↦
    if k' - shift i ∈ s (e.symm i).val then c (e.symm i).val (k' - shift i) else 0
  have hcoord_in (x : UnitAddTorus (Fin 1)) (i : Fin n) :
      (vectorTrigPoly sTot cTot x) i =
        mFourier (shift i) x • vectorTrigPoly (s (e.symm i).val) (c (e.symm i).val) x := by
    simp only [vectorTrigPoly_apply]
    rw [Finset.smul_sum, piLp_sum_apply]
    simp only [PiLp.smul_apply]
    have hsub : (s (e.symm i).val).image (· + shift i) ⊆ sTot :=
      Finset.subset_biUnion_of_mem (fun j : Fin n ↦ (s (e.symm j).val).image (· + shift j))
        (Finset.mem_univ i)
    rw [← Finset.sum_subset hsub (fun k' _ hk' ↦ by
      have hnot : k' - shift i ∉ s (e.symm i).val := fun hmem ↦
        hk' (Finset.mem_image.2 ⟨k' - shift i, hmem, sub_add_cancel _ _⟩)
      simp [cTot, hnot])]
    rw [Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [cTot, add_sub_cancel_right, hk, ↓reduceIte, mFourier_add, mul_comm (mFourier k x),
      smul_smul]
  have hcoord_out (x : UnitAddTorus (Fin 1)) (i : Fin n) :
      (vectorTrigPoly sTot (fun k' ↦
          (if k' = 0 then (0 : ℂ) else heavisideSymbol1D (WithLp.toLp 2 fun j ↦ (k' j : ℝ))) •
            cTot k') x) i =
        mFourier (shift i) x • vectorTrigPoly
          ((s (e.symm i).val).filter fun k ↦ m₀ (e.symm i).val ≤ k 0) (c (e.symm i).val) x := by
    simp only [vectorTrigPoly_apply]
    rw [Finset.smul_sum, piLp_sum_apply]
    simp only [PiLp.smul_apply]
    have hsym (k' : Fin 1 → ℤ) :
        (if k' = 0 then (0 : ℂ) else heavisideSymbol1D (WithLp.toLp 2 fun j ↦ (k' j : ℝ))) =
          if 0 < k' 0 then 1 else 0 := by
      by_cases hk' : k' = 0 <;> simp [hk', heavisideSymbol1D]
    simp_rw [hsym]
    have hsub : (s (e.symm i).val).image (· + shift i) ⊆ sTot :=
      Finset.subset_biUnion_of_mem (fun j : Fin n ↦ (s (e.symm j).val).image (· + shift j))
        (Finset.mem_univ i)
    rw [← Finset.sum_subset hsub (fun k' _ hk' ↦ by
      have hnot : k' - shift i ∉ s (e.symm i).val := fun hmem ↦
        hk' (Finset.mem_image.2 ⟨k' - shift i, hmem, sub_add_cancel _ _⟩)
      simp [cTot, hnot])]
    rw [Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hcond : 0 < k 0 + shift i 0 ↔ m₀ (e.symm i).val ≤ k 0 := by
      dsimp only [shift]; omega
    by_cases hm0 : m₀ (e.symm i).val ≤ k 0
    · have hpos : 0 < k 0 + shift i 0 := hcond.2 hm0
      simp only [Pi.add_apply, hpos, ↓reduceIte, one_smul, cTot, add_sub_cancel_right, hk,
        mFourier_add, mul_comm (mFourier k x), smul_smul, hm0]
    · have hnpos : ¬ 0 < k 0 + shift i 0 := fun h ↦ hm0 (hcond.1 h)
      simp only [Pi.add_apply, hnpos, ↓reduceIte, zero_smul, smul_zero, hm0]
  have hnorm_in (x : UnitAddTorus (Fin 1)) :
      ‖vectorTrigPoly sTot cTot x‖ = √(∑ j ∈ S, ‖vectorTrigPoly (s j) (c j) x‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    simp_rw [hcoord_in, norm_mFourier_smul_eq]
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e.symm (fun a : S ↦ ‖vectorTrigPoly (s a.val) (c a.val) x‖ ^ 2)
  have hnorm_out (x : UnitAddTorus (Fin 1)) :
      ‖vectorTrigPoly sTot (fun k' ↦
          (if k' = 0 then 0 else heavisideSymbol1D (WithLp.toLp 2 fun j ↦ (k' j : ℝ))) •
            cTot k') x‖ =
        ‖WithLp.toLp 2 fun i : Fin n ↦ vectorTrigPoly
          ((s (e.symm i).val).filter fun k ↦ m₀ (e.symm i).val ≤ k 0) (c (e.symm i).val) x‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord_out, norm_mFourier_smul_eq]
  have hmih := hC₀ contDiffOn_heavisideSymbol1D mihlin_heavisideSymbol1D sTot cTot
  rw [ENNReal.coe_one, mul_one,
    ← eLpNorm_norm _ (continuous_vectorTrigPoly _ _).aestronglyMeasurable,
    ← eLpNorm_norm (vectorTrigPoly sTot cTot)
      (continuous_vectorTrigPoly _ _).aestronglyMeasurable] at hmih
  simp_rw [hnorm_out, hnorm_in] at hmih
  have hmeas_lhs : AEStronglyMeasurable
      (fun x : UnitAddTorus (Fin 1) ↦ WithLp.toLp 2 fun i : Fin n ↦
        vectorTrigPoly ((s (e.symm i).val).filter fun k ↦ m₀ (e.symm i).val ≤ k 0)
          (c (e.symm i).val) x) volume :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ H₀)).comp
      (continuous_pi fun _ ↦ continuous_vectorTrigPoly _ _)).aestronglyMeasurable
  rwa [← eLpNorm_norm _ hmeas_lhs]

/-- **Uniform $L^p(\mathbb{T}^1)$ square-function bound for finite families of interval Fourier
projections**: for every $1 < p < \infty$, there exists $C = C(p) > 0$ independent of the Hilbert
space `H₀ : Type u`, index type `α`, finite family `S`, interval endpoints `a, b`, and vector
trigonometric polynomials `vectorTrigPoly (s j) (c j)` such that the $\ell^2$-normed family of
interval-restricted polynomials is bounded in $L^p(\mathbb{T}^1)$ by `C` times the $\ell^2$-normed
family of full polynomials. -/
theorem exists_eLpNorm_vectorTrigPoly_intervalFamily_le.{u, v}
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
      [CompleteSpace H₀] {α : Type v} (S : Finset α) (a b : α → ℤ)
      (s : α → Finset (Fin 1 → ℤ)) (c : α → (Fin 1 → ℤ) → H₀),
      eLpNorm (fun x : UnitAddTorus (Fin 1) ↦
        √(∑ j ∈ S, ‖vectorTrigPoly ((s j).filter fun k ↦ a j ≤ k 0 ∧ k 0 ≤ b j) (c j) x‖ ^ 2))
        p volume ≤
      (C : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin 1) ↦
        √(∑ j ∈ S, ‖vectorTrigPoly (s j) (c j) x‖ ^ 2)) p volume := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eLpNorm_vectorTrigPoly_mihlin1D_le_uniform.{u} hp hp_top
  refine ⟨C₀ + C₀, add_pos hC₀_pos hC₀_pos, fun {H₀} _ _ _ {α} S a b s c ↦ ?_⟩
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let H := PiLp 2 (fun _ : Fin S.card ↦ H₀)
  let b' : α → ℤ := fun j ↦ max (a j - 1) (b j)
  let Fa : UnitAddTorus (Fin 1) → H := fun x ↦ WithLp.toLp 2 fun i : Fin S.card ↦
    vectorTrigPoly ((s (e.symm i).val).filter fun k ↦ a (e.symm i).val ≤ k 0) (c (e.symm i).val) x
  let Fb : UnitAddTorus (Fin 1) → H := fun x ↦ WithLp.toLp 2 fun i : Fin S.card ↦
    vectorTrigPoly ((s (e.symm i).val).filter fun k ↦ b' (e.symm i).val + 1 ≤ k 0)
      (c (e.symm i).val) x
  let Fab : UnitAddTorus (Fin 1) → H := fun x ↦ WithLp.toLp 2 fun i : Fin S.card ↦
    vectorTrigPoly ((s (e.symm i).val).filter fun k ↦ a (e.symm i).val ≤ k 0 ∧
      k 0 ≤ b (e.symm i).val) (c (e.symm i).val) x
  have hFab_eq : Fab = Fa - Fb := by
    ext x i
    simp only [Fab, Fa, Fb, Pi.sub_apply, PiLp.sub_apply, vectorTrigPoly_apply, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : a (e.symm i).val ≤ k 0 ∧ k 0 ≤ b (e.symm i).val
    · have ha : a (e.symm i).val ≤ k 0 := h1.1
      have hle : k 0 ≤ b (e.symm i).val := h1.2
      have hnb : ¬ b' (e.symm i).val + 1 ≤ k 0 := by dsimp [b']; omega
      simp [ha, hle, hnb]
    · by_cases ha : a (e.symm i).val ≤ k 0
      · have hle : ¬ k 0 ≤ b (e.symm i).val := fun h ↦ h1 ⟨ha, h⟩
        have hb : b' (e.symm i).val + 1 ≤ k 0 := by dsimp [b']; omega
        simp [ha, hle, hb]
      · have hnb : ¬ b' (e.symm i).val + 1 ≤ k 0 := by dsimp [b']; omega
        simp [ha, hnb]
  have hnorm_ab (x : UnitAddTorus (Fin 1)) :
      ‖Fab x‖ = √(∑ j ∈ S, ‖vectorTrigPoly
        ((s j).filter fun k ↦ a j ≤ k 0 ∧ k 0 ≤ b j) (c j) x‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    dsimp only [Fab]
    congr 1
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e.symm (fun q : S ↦
      ‖vectorTrigPoly ((s q.val).filter fun k ↦ a q.val ≤ k 0 ∧ k 0 ≤ b q.val)
        (c q.val) x‖ ^ 2)
  have hFa_bd := vectorTrigPoly_lowerRay_family_le (H₀ := H₀) (n := S.card)
    (fun {m} hm {A} hmA s₀ c₀ ↦ hC₀ hm hmA s₀ c₀) S e a s c
  have hFb_bd := vectorTrigPoly_lowerRay_family_le (H₀ := H₀) (n := S.card)
    (fun {m} hm {A} hmA s₀ c₀ ↦ hC₀ hm hmA s₀ c₀) S e (fun j ↦ b' j + 1) s c
  have hmeas_ab : AEStronglyMeasurable Fab volume :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin S.card ↦ H₀)).comp
      (continuous_pi fun _ ↦ continuous_vectorTrigPoly _ _)).aestronglyMeasurable
  calc eLpNorm (fun x : UnitAddTorus (Fin 1) ↦
          √(∑ j ∈ S, ‖vectorTrigPoly
            ((s j).filter fun k ↦ a j ≤ k 0 ∧ k 0 ≤ b j) (c j) x‖ ^ 2)) p volume
      = eLpNorm Fab p volume := by
        rw [← eLpNorm_norm Fab hmeas_ab]
        exact eLpNorm_congr_ae (Eventually.of_forall fun x ↦ (hnorm_ab x).symm)
    _ ≤ eLpNorm Fa p volume + eLpNorm Fb p volume := by
        rw [hFab_eq]; exact eLpNorm_sub_le hp.le
    _ ≤ (C₀ : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin 1) ↦
          √(∑ j ∈ S, ‖vectorTrigPoly (s j) (c j) x‖ ^ 2)) p volume +
        (C₀ : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin 1) ↦
          √(∑ j ∈ S, ‖vectorTrigPoly (s j) (c j) x‖ ^ 2)) p volume := add_le_add hFa_bd hFb_bd
    _ = ((C₀ + C₀ : ℝ≥0) : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin 1) ↦
          √(∑ j ∈ S, ‖vectorTrigPoly (s j) (c j) x‖ ^ 2)) p volume := by
        push_cast; ring

end IntervalFamily

end UnitAddTorus
