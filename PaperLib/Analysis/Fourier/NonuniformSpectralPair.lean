module

public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Scaled 1D Fourier Orthonormal Bases and Gabardo–Nashed Nonuniform Spectral Pairs

Develops 1D scaled/shifted Fourier orthonormal bases on intervals and the Gabardo–Nashed family of
nonuniform spectral pairs on $\mathbb{R}$ (`EuclideanSpace ℝ (Fin 1)`):

1. **Scaled and shifted 1D Fourier bases**: `expScaledFun b c₀ l x = √b * exp (2πi b l (x + c₀))`,
   its `L^2` classes `expScaledLp` on `[0, 1 / b)` and `expScaledLpIoo` on `(0, 1 / b)`, full
   `HilbertBasis` completeness (`expScaledHilbertBasis`, `expScaledIooHilbertBasis`),
   Parseval/Plancherel `HasSum` and `tsum` identities for square-integrable functions, and a
   completeness-failure witness when one mode is omitted.
2. **Real-frequency characters on `ℝ`**: `expFreqFun` and `expFreqLp` on finite-measure subsets
   `Ω ⊆ ℝ`, with inner-product and norm identities.
3. **Gabardo–Nashed nonuniform spectral pairs**: for `N : ℕ` and `r : ℤ`, the two-interval domain
   `nonuniformDomainSet N = [0, 1/2) ∪ [N/2, (N+1)/2)` (`nonuniformDomain N` in
   `EuclideanSpace ℝ (Fin 1)`) and nonuniform spectrum `nonuniformSpectrum N r = {0, r/N} + 2ℤ`
   (`nonuniformFreq`, `nonuniformFreqVec`). Proves the exact spectral-pair characterization
   `isSpectralPair_nonuniformDomain_iff : IsSpectralPair ... ↔ 0 < N ∧ Odd r`, positive-sign
   `HilbertBasis` representations (`nonuniformDomainHilbertBasis`,
   `nonuniformSpectrumHilbertBasis`, `nonuniformDomainSetHilbertBasis`), `(1, 1)`-Riesz basis
   property, and orthonormality of the dilated frequency family `{e^{4πi N λ x}}_{λ ∈ Λ}` in
   `L^2(Ω)`.

## Main declarations

* **Scaled 1D Fourier bases**: `MeasureTheory.expScaledFun`, `MeasureTheory.expScaledLp`,
  `MeasureTheory.expScaledLpIoo` (with `_def`, `coeFn_*`, `norm_*`, `star_*` API),
  `MeasureTheory.norm_Lp_sq_eq_integral`, `MeasureTheory.inner_expScaledLp_eq_integral`,
  `MeasureTheory.orthonormal_expScaledLp`, `MeasureTheory.dense_expScaledLp`,
  `MeasureTheory.expScaledHilbertBasis`, `MeasureTheory.expScaledHilbertBasis_apply`,
  `MeasureTheory.hasSum_repr_expScaledLp`, `MeasureTheory.hasSum_norm_sq_inner_expScaledLp`,
  `MeasureTheory.hasSum_norm_sq_integral_expScaled`,
  `MeasureTheory.tsum_norm_sq_integral_expScaled`,
  `MeasureTheory.orthonormal_expScaledLpIoo`, `MeasureTheory.dense_expScaledLpIoo`,
  `MeasureTheory.expScaledIooHilbertBasis`, `MeasureTheory.expScaledIooHilbertBasis_apply`,
  `MeasureTheory.hasSum_norm_sq_integral_expScaled_Ioo`,
  `MeasureTheory.tsum_norm_sq_integral_expScaled_Ioo`,
  `MeasureTheory.exists_expScaledHilbertBasis_half`,
  `MeasureTheory.not_dense_expScaledLp_drop_zero`
* **Real-frequency characters**: `MeasureTheory.expFreqFun`, `MeasureTheory.expFreqLp` (with `_def`,
  `coeFn_*`, `norm_*`, `star_*`, `inner_expFreqLp_eq_integral`)
* **Gabardo–Nashed spectral pairs**: `MeasureTheory.nonuniformDomainSet`,
  `MeasureTheory.nonuniformDomain`, `MeasureTheory.nonuniformFreq`,
  `MeasureTheory.nonuniformFreqVec`, `MeasureTheory.nonuniformSpectrum`,
  `MeasureTheory.nonuniformSpectrumSet`, `MeasureTheory.nonuniformFreq_injective`,
  `MeasureTheory.nonuniformFreqVec_injective`,
  `MeasureTheory.fourierMeasure_restrict_nonuniformDomain`,
  `MeasureTheory.spectralSum_nonuniformDomain_eq_one`,
  `MeasureTheory.isSpectralPair_nonuniformDomain`,
  `MeasureTheory.isSpectralPair_nonuniformDomain_iff`,
  `MeasureTheory.isSpectralSet_nonuniformDomain`,
  `MeasureTheory.not_isSpectralPair_nonuniformDomain_zero`,
  `MeasureTheory.not_isSpectralPair_nonuniformDomain_of_even`,
  `MeasureTheory.orthonormal_expBasisLp_nonuniformDomain`,
  `MeasureTheory.dense_expBasisLp_nonuniformDomain`, `MeasureTheory.nonuniformDomainHilbertBasis`,
  `MeasureTheory.isRieszBasis_expBasisLp_nonuniformDomain`,
  `MeasureTheory.nonuniformSpectrumHilbertBasis`, `MeasureTheory.nonuniformDomainSetHilbertBasis`,
  `MeasureTheory.orthonormal_expBasisLp_dilated_nonuniformDomain`,
  `MeasureTheory.orthonormal_expFreqLp_dilated_nonuniformDomainSet`

## References

* Hari Krishan Malhotra, Manisha Chhillar, Lalit Kumar Vashisht, *Discrete frames of non-uniform
  shifts in frequency domain*, arXiv:2508.00389 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### Private Measure-Preserving & $L^2$ Transfer Infrastructure -/

section PrivateHelpers

private def lpCompMeasurePreservingEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → α}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ)
    (hfg : f ∘ g = id) (hgf : g ∘ f = id) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap := (Lp.compMeasurePreservingₗᵢ ℂ f hf).toLinearMap
  invFun := Lp.compMeasurePreserving g hg
  left_inv h := Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving f hf h) hg,
      hg.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving h hf)] with x hx1 hx2
    change (Lp.compMeasurePreserving g hg (Lp.compMeasurePreserving f hf h) : β → ℂ) x = h x
    rw [hx1]; simp only [Function.comp_apply] at hx2 ⊢
    exact hx2.trans (congrArg _ (congrFun hfg x))
  right_inv h := Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving g hg h) hf,
      hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving h hg)] with x hx1 hx2
    change (Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving g hg h) : α → ℂ) x = h x
    rw [hx1]; simp only [Function.comp_apply] at hx2 ⊢
    exact hx2.trans (congrArg _ (congrFun hgf x))
  norm_map' h := Lp.norm_compMeasurePreserving h hf

private lemma lpCompMeasurePreservingEquiv_apply {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → α}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ)
    (hfg : f ∘ g = id) (hgf : g ∘ f = id) (h : Lp ℂ 2 ν) :
    lpCompMeasurePreservingEquiv hf hg hfg hgf h = Lp.compMeasurePreserving f hf h := rfl

private def lpCongrMeasure {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : μ = ν) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν :=
  lpCompMeasurePreservingEquiv ⟨measurable_id, by rw [Measure.map_id, h]⟩
    ⟨measurable_id, by rw [Measure.map_id, ← h]⟩ rfl rfl

private lemma coeFn_lpCongrMeasure {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ = ν) (f : Lp ℂ 2 μ) : (lpCongrMeasure h f : α → ℂ) =ᵐ[ν] f := by
  rw [lpCongrMeasure, lpCompMeasurePreservingEquiv_apply]
  exact Lp.coeFn_compMeasurePreserving f _

private def realMeasEquivE1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma volume_preserving_realMeasEquivE1 :
    MeasurePreserving realMeasEquivE1 (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma measurePreserving_realMeasEquivE1_restrict (S : Set ℝ)
    (T : Set (EuclideanSpace ℝ (Fin 1))) (hT : T = {x | x 0 ∈ S}) :
    MeasurePreserving realMeasEquivE1 (volume.restrict S) (volume.restrict T) := by
  have himg : realMeasEquivE1 '' S = T := by
    rw [hT]; ext x
    refine ⟨?_, fun hx ↦ ⟨x 0, hx, by ext i; rw [Fin.eq_zero i]; rfl⟩⟩
    rintro ⟨t, ht, rfl⟩; exact ht
  simpa only [himg] using
    volume_preserving_realMeasEquivE1.restrict_image_emb realMeasEquivE1.measurableEmbedding S

private def lpRealSetEquivE1 (S : Set ℝ) (T : Set (EuclideanSpace ℝ (Fin 1)))
    (hT : T = {x | x 0 ∈ S}) :
    Lp ℂ 2 (volume.restrict T) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict S) :=
  have hf := measurePreserving_realMeasEquivE1_restrict S T hT
  have himg_symm : realMeasEquivE1.symm '' T = S := by
    rw [hT]; ext t; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun ht ↦ ⟨realMeasEquivE1 t, ht, rfl⟩⟩
  have hg : MeasurePreserving realMeasEquivE1.symm (volume.restrict T) (volume.restrict S) := by
    simpa only [himg_symm] using
      volume_preserving_realMeasEquivE1.symm.restrict_image_emb
        realMeasEquivE1.symm.measurableEmbedding T
  lpCompMeasurePreservingEquiv hf hg (funext fun x ↦ realMeasEquivE1.apply_symm_apply x)
    (funext fun t ↦ realMeasEquivE1.symm_apply_apply t)

private lemma coeFn_lpRealSetEquivE1 (S : Set ℝ) (T : Set (EuclideanSpace ℝ (Fin 1)))
    (hT : T = {x | x 0 ∈ S}) (f : Lp ℂ 2 (volume.restrict T)) :
    (lpRealSetEquivE1 S T hT f : ℝ → ℂ) =ᵐ[volume.restrict S] f ∘ realMeasEquivE1 := by
  rw [lpRealSetEquivE1, lpCompMeasurePreservingEquiv_apply]
  exact Lp.coeFn_compMeasurePreserving f _

private lemma hilbertBasis_map_dense {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) (b : HilbertBasis ι ℂ H₁) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fun i ↦ e (b i)))).topologicalClosure := by
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  have hzero : ∀ i, ⟪b i, e.symm y⟫_ℂ = 0 := fun i ↦ by
    have h1 := (Submodule.mem_orthogonal _ _).mp hy (e (b i)) (Submodule.subset_span ⟨i, rfl⟩)
    rwa [← e.apply_symm_apply y, e.inner_map_map] at h1
  have hmem : e.symm y ∈ (Submodule.span ℂ (Set.range b))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hzero i
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul a _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hbot : (Submodule.span ℂ (Set.range b))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure, b.dense_span, Submodule.top_orthogonal_eq_bot]
  have heq0 : e.symm y = 0 := (Submodule.eq_bot_iff _).mp hbot _ hmem
  simpa using congrArg e heq0

end PrivateHelpers

/-! ### 1. Scaled and Shifted 1D Fourier Orthonormal Bases -/

section ScaledFourierBasis

/-- Scaled and shifted 1D Fourier character `x ↦ √b * exp (2πi b l (x + c₀))`. -/
def expScaledFun (b c₀ : ℝ) (l : ℤ) (x : ℝ) : ℂ :=
  (Real.sqrt b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (b * (l : ℝ) * (x + c₀)))

lemma expScaledFun_def (b c₀ : ℝ) (l : ℤ) (x : ℝ) :
    expScaledFun b c₀ l x =
      (Real.sqrt b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (b * (l : ℝ) * (x + c₀))) :=
  rfl

@[simp] lemma norm_expScaledFun (b c₀ : ℝ) (l : ℤ) (x : ℝ) :
    ‖expScaledFun b c₀ l x‖ = Real.sqrt b := by
  rw [expScaledFun_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg b),
    show 2 * (Real.pi : ℂ) * Complex.I * ((b : ℂ) * ((l : ℝ) : ℂ) * ((x : ℂ) + (c₀ : ℂ))) =
      ((2 * Real.pi * (b * (l : ℝ) * (x + c₀)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

@[simp] lemma expScaledFun_zero (b c₀ : ℝ) (x : ℝ) :
    expScaledFun b c₀ 0 x = (Real.sqrt b : ℂ) := by
  simp [expScaledFun_def]

@[simp] lemma star_expScaledFun (b c₀ : ℝ) (l : ℤ) (x : ℝ) :
    star (expScaledFun b c₀ l x) = expScaledFun b c₀ (-l) x := by
  rw [expScaledFun_def, expScaledFun_def, star_mul, Complex.star_def, ← Complex.exp_conj]
  simp only [Complex.conj_ofReal, map_mul, map_ofNat, Complex.conj_I, map_add, Int.cast_neg,
    Complex.ofReal_neg]
  rw [mul_comm (Complex.exp _)]
  congr 1; congr 1; push_cast; ring

lemma expScaledFun_eq_mul_zero_shift (b c₀ : ℝ) (l : ℤ) (x : ℝ) :
    expScaledFun b c₀ l x =
      Complex.exp (2 * Real.pi * Complex.I * (b * (l : ℝ) * c₀)) * expScaledFun b 0 l x := by
  rw [expScaledFun_def, expScaledFun_def, Complex.ofReal_zero, add_zero,
    mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 1; congr 1; ring

@[fun_prop] lemma continuous_expScaledFun (b c₀ : ℝ) (l : ℤ) :
    Continuous (expScaledFun b c₀ l) := by
  change Continuous fun x : ℝ ↦ expScaledFun b c₀ l x
  simp only [expScaledFun_def]; fun_prop

@[fun_prop] lemma measurable_expScaledFun (b c₀ : ℝ) (l : ℤ) :
    Measurable (expScaledFun b c₀ l) :=
  (continuous_expScaledFun b c₀ l).measurable

private lemma isFiniteMeasure_restrict_Ico (a c : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ico a c)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_restrict_Ioo (a c : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioo a c)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- Every `expScaledFun b c₀ l` belongs to `L^2([0, 1 / b))`. -/
lemma memLp_expScaledFun (b c₀ : ℝ) (l : ℤ) :
    MemLp (expScaledFun b c₀ l) 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b))) :=
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) (1 / b))) :=
    isFiniteMeasure_restrict_Ico 0 (1 / b)
  MemLp.of_bound (measurable_expScaledFun b c₀ l).aestronglyMeasurable (Real.sqrt b)
    (ae_of_all _ fun _ ↦ by simp)

/-- Every `expScaledFun b c₀ l` belongs to `L^2((0, 1 / b))`. -/
lemma memLp_expScaledFun_Ioo (b c₀ : ℝ) (l : ℤ) :
    MemLp (expScaledFun b c₀ l) 2 (volume.restrict (Set.Ioo (0 : ℝ) (1 / b))) :=
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (1 / b))) :=
    isFiniteMeasure_restrict_Ioo 0 (1 / b)
  MemLp.of_bound (measurable_expScaledFun b c₀ l).aestronglyMeasurable (Real.sqrt b)
    (ae_of_all _ fun _ ↦ by simp)

/-- The `L^2([0, 1 / b))` equivalence class of `expScaledFun b c₀ l`. -/
def expScaledLp (b c₀ : ℝ) (l : ℤ) : Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b))) :=
  (memLp_expScaledFun b c₀ l).toLp (expScaledFun b c₀ l)

lemma expScaledLp_def (b c₀ : ℝ) (l : ℤ) :
    expScaledLp b c₀ l = (memLp_expScaledFun b c₀ l).toLp (expScaledFun b c₀ l) := rfl

lemma coeFn_expScaledLp (b c₀ : ℝ) (l : ℤ) :
    (expScaledLp b c₀ l : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) (1 / b))]
      expScaledFun b c₀ l :=
  MemLp.coeFn_toLp (memLp_expScaledFun b c₀ l)

/-- Squared `L^2` norm of an arbitrary `Lp ℂ 2 μ` function expressed as a Lebesgue integral. -/
theorem norm_Lp_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def f f)
  rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← integral_re (L2.integrable_inner f f)]
    at h
  simp_rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
    Complex.ofReal_re] at h
  exact h

/-- The `L^2([0, 1 / b))` inner product of `expScaledLp b c₀ l` with any `f` written as an
integral. -/
theorem inner_expScaledLp_eq_integral (b c₀ : ℝ) (l : ℤ)
    (f : Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b)))) :
    ⟪expScaledLp b c₀ l, f⟫_ℂ =
      (Real.sqrt b : ℂ) * ∫ x in Set.Ico (0 : ℝ) (1 / b),
        f x * Complex.exp (-(2 * Real.pi * Complex.I * (b * (l : ℝ) * (x + c₀)))) := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expScaledLp b c₀ l] with x hx
  rw [hx, RCLike.inner_apply, ← Complex.star_def, star_expScaledFun, expScaledFun_def,
    mul_left_comm (f x)]
  congr 2; congr 2; push_cast; ring

/-- The `L^2([0, 1 / b))` inner product of `expScaledLp b c₀ l` with `hf.toLp f`. -/
theorem inner_expScaledLp_toLp_eq_integral (b c₀ : ℝ) (l : ℤ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b)))) :
    ⟪expScaledLp b c₀ l, hf.toLp f⟫_ℂ =
      (Real.sqrt b : ℂ) * ∫ x in Set.Ico (0 : ℝ) (1 / b),
        f x * Complex.exp (-(2 * Real.pi * Complex.I * (b * (l : ℝ) * (x + c₀)))) := by
  rw [inner_expScaledLp_eq_integral]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]

lemma norm_expScaledLp_sq {b : ℝ} (hb : 0 < b) (c₀ : ℝ) (l : ℤ) :
    ‖expScaledLp b c₀ l‖ ^ 2 = 1 := by
  rw [norm_Lp_sq_eq_integral]
  have hint : ∫ x in Set.Ico (0 : ℝ) (1 / b), ‖(expScaledLp b c₀ l : ℝ → ℂ) x‖ ^ 2 =
      ∫ x in Set.Ico (0 : ℝ) (1 / b), b := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expScaledLp b c₀ l] with x hx
    rw [hx, norm_expScaledFun, Real.sq_sqrt hb.le]
  rw [hint, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr hb.le), one_div_mul_cancel hb.ne']

@[simp] theorem norm_expScaledLp {b : ℝ} (hb : 0 < b) (c₀ : ℝ) (l : ℤ) :
    ‖expScaledLp b c₀ l‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_expScaledLp_sq hb, Real.sqrt_one]

private lemma setOf_mem_Ico_eq_unitCubeIco :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico (0 : ℝ) 1} = unitCubeIco 1 := by
  ext x; rw [mem_unitCubeIco_iff]; exact ⟨fun h i ↦ Fin.eq_zero i ▸ h, fun h ↦ h 0⟩

private noncomputable def hilbertBasisExpScaledUnit :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :=
  let T : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ico (0 : ℝ) 1}
  let e := (lpCongrMeasure (congrArg volume.restrict setOf_mem_Ico_eq_unitCubeIco.symm)).trans
    (lpRealSetEquivE1 (Set.Ico (0 : ℝ) 1) T rfl)
  let b := unitCubeIcoExpHilbertBasis 1
  let eIdx := (Equiv.funUnique (Fin 1) ℤ).symm
  HilbertBasis.mk ((b.orthonormal.comp_linearIsometry e.toLinearIsometry).comp eIdx eIdx.injective)
    (by
      change ⊤ ≤ (Submodule.span ℂ (Set.range ((fun n ↦ e (b n)) ∘ eIdx))).topologicalClosure
      rw [eIdx.surjective.range_comp]
      exact hilbertBasis_map_dense e b)

private lemma coeFn_hilbertBasisExpScaledUnit (l : ℤ) :
    (hilbertBasisExpScaledUnit l : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * ((l : ℝ) * x)) := by
  let T : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ico (0 : ℝ) 1}
  let u := unitCubeIcoExpHilbertBasis 1 ((Equiv.funUnique (Fin 1) ℤ).symm l)
  have hval : hilbertBasisExpScaledUnit l =
      lpRealSetEquivE1 (Set.Ico (0 : ℝ) 1) T rfl
        (lpCongrMeasure (congrArg volume.restrict setOf_mem_Ico_eq_unitCubeIco.symm) u) := by
    rw [hilbertBasisExpScaledUnit, HilbertBasis.coe_mk]
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.trans_apply]
    rfl
  rw [hval]
  have hf := measurePreserving_realMeasEquivE1_restrict (Set.Ico (0 : ℝ) 1) T rfl
  have hc := coeFn_lpRealSetEquivE1 (Set.Ico (0 : ℝ) 1) T rfl
    (lpCongrMeasure (congrArg volume.restrict setOf_mem_Ico_eq_unitCubeIco.symm) u)
  have hae0 : (lpCongrMeasure (congrArg volume.restrict setOf_mem_Ico_eq_unitCubeIco.symm) u :
        EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict T]
      expBasisFun (zLatticeVec ((Equiv.funUnique (Fin 1) ℤ).symm l)) := by
    refine (coeFn_lpCongrMeasure _ u).trans ?_
    dsimp only [T, u]; rw [setOf_mem_Ico_eq_unitCubeIco, unitCubeIcoExpHilbertBasis_apply]
    exact coeFn_expBasisLp _ _ _
  filter_upwards [hc, hf.quasiMeasurePreserving.ae_eq_comp hae0] with x hx1 hx2
  rw [hx1]; simp only [Function.comp_apply] at hx2 ⊢
  rw [hx2, expBasisFun_eq_exp, PiLp.inner_apply, Fin.sum_univ_one, zLatticeVec_apply,
    show ((Equiv.funUnique (Fin 1) ℤ).symm l) 0 = l from rfl,
    show (realMeasEquivE1 x : EuclideanSpace ℝ (Fin 1)) 0 = x from rfl]
  simp only [RCLike.inner_apply, conj_trivial]; congr 1; push_cast; ring

private lemma measurePreserving_inv_mul_left_Ico {b : ℝ} (hb : 0 < b) :
    MeasurePreserving (b⁻¹ * ·) (volume.restrict (Set.Ico (0 : ℝ) 1))
      (ENNReal.ofReal b • volume.restrict (Set.Ico (0 : ℝ) (1 / b))) := by
  have himg : (b⁻¹ * ·) '' Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / b) := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨b * x, ?_, by
      change b⁻¹ * (b * x) = x; rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]⟩⟩
    · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
      exact ⟨mul_nonneg (inv_nonneg.mpr hb.le) hy0, by
        rw [one_div]; simpa only [mul_one] using (mul_lt_mul_iff_right₀ (inv_pos.mpr hb)).mpr hy1⟩
    · rw [Set.mem_Ico] at hx ⊢
      exact ⟨mul_nonneg hb.le hx.1, (lt_div_iff₀' hb).mp hx.2⟩
  have hmp : MeasurePreserving (b⁻¹ * ·) (volume : Measure ℝ)
      (ENNReal.ofReal b • (volume : Measure ℝ)) := by
    refine ⟨measurable_const_mul b⁻¹, ?_⟩
    rw [Real.map_volume_mul_left (inv_ne_zero hb.ne'), inv_inv, abs_of_pos hb]
  have hres := hmp.restrict_image_emb
    (Homeomorph.mulLeft₀ b⁻¹ (inv_ne_zero hb.ne')).measurableEmbedding (Set.Ico (0 : ℝ) 1)
  rwa [Measure.restrict_smul, himg] at hres

private lemma inner_expScaledLp_eq_zero_of_ne {b : ℝ} (hb : 0 < b) (c₀ : ℝ) {l₁ l₂ : ℤ}
    (hne : l₁ ≠ l₂) : ⟪expScaledLp b c₀ l₁, expScaledLp b c₀ l₂⟫_ℂ = 0 := by
  rw [inner_expScaledLp_eq_integral]
  have hint : ∫ x in Set.Ico (0 : ℝ) (1 / b),
      (expScaledLp b c₀ l₂ : ℝ → ℂ) x *
        Complex.exp (-(2 * Real.pi * Complex.I * (b * (l₁ : ℝ) * (x + c₀)))) =
      (Real.sqrt b : ℂ) * ∫ x in Set.Ico (0 : ℝ) (1 / b),
        Complex.exp (2 * Real.pi * Complex.I * (b * ((l₂ - l₁ : ℤ) : ℝ) * (x + c₀))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expScaledLp b c₀ l₂] with x hx
    rw [hx, expScaledFun_def, mul_assoc (Real.sqrt b : ℂ), ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hint, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (one_div_nonneg.mpr hb.le)]
  let m : ℤ := l₂ - l₁
  have hm : m ≠ 0 := sub_ne_zero.mpr hne.symm
  let c : ℂ := 2 * Real.pi * Complex.I * ((b : ℂ) * (m : ℂ))
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') (Int.cast_ne_zero.mpr hm))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / b),
      HasDerivAt (fun s : ℝ ↦ Complex.exp (c * ((s : ℂ) + (c₀ : ℂ))) / c)
        (Complex.exp (2 * Real.pi * Complex.I * (b * (m : ℝ) * (t + c₀)))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (Complex.ofRealCLM s + (c₀ : ℂ)))
        (c * Complex.ofRealCLM 1) t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).add_const (c₀ : ℂ)).const_mul c
    have hmul : Complex.exp (c * (Complex.ofRealCLM t + (c₀ : ℂ))) * (c * Complex.ofRealCLM 1) /
          c =
        Complex.exp (2 * Real.pi * Complex.I * (b * (m : ℝ) * (t + c₀))) := by
      rw [show Complex.ofRealCLM 1 = (1 : ℂ) from rfl,
        show Complex.ofRealCLM t = (t : ℂ) from rfl, mul_one, mul_div_cancel_right₀ _ hc]
      congr 1; dsimp only [c]; push_cast; ring
    exact hmul ▸ hlin.cexp.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 (1 / b))]
  have hper : Complex.exp (c * (((1 / b : ℝ) : ℂ) + (c₀ : ℂ))) =
      Complex.exp (c * ((0 : ℂ) + (c₀ : ℂ))) := by
    have hbb : (b : ℂ) * ((1 / b : ℝ) : ℂ) = 1 := by norm_cast; exact mul_one_div_cancel hb.ne'
    rw [show c * (((1 / b : ℝ) : ℂ) + (c₀ : ℂ)) =
        c * ((0 : ℂ) + (c₀ : ℂ)) + (m : ℂ) * (2 * Real.pi * Complex.I) by
          dsimp only [c]; rw [zero_add, mul_add, mul_assoc (2 * Real.pi * Complex.I),
            mul_comm (b : ℂ) (m : ℂ), mul_assoc (m : ℂ) (b : ℂ), hbb]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [Complex.ofReal_zero, hper, sub_self, mul_zero, mul_zero]

/-- Heil's scaled and shifted exponential system `{√b e^{2πi b l (x + c₀)}}_{l ∈ ℤ}` is
orthonormal in `L^2([0, 1 / b))` for every `b > 0` and `c₀ ∈ ℝ`. -/
theorem orthonormal_expScaledLp {b : ℝ} (hb : 0 < b) (c₀ : ℝ) :
    Orthonormal ℂ (fun l : ℤ ↦ expScaledLp b c₀ l) := by
  rw [orthonormal_iff_ite]
  intro l₁ l₂
  split_ifs with h
  · subst h; rw [inner_self_eq_norm_sq_to_K, norm_expScaledLp hb]; simp
  · exact inner_expScaledLp_eq_zero_of_ne hb c₀ h

/-- Completeness of `{√b e^{2πi b l (x + c₀)}}_{l ∈ ℤ}` in `L^2([0, 1 / b))`. -/
theorem dense_expScaledLp {b : ℝ} (hb : 0 < b) (c₀ : ℝ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun l : ℤ ↦ expScaledLp b c₀ l)).topologicalClosure := by
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ l : ℤ, ⟪expScaledLp b c₀ l, f⟫_ℂ = 0 := fun l ↦
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨l, rfl⟩)
  let gFun : ℝ → ℂ := fun y ↦ (f : ℝ → ℂ) (b⁻¹ * y)
  have hg_mem : MemLp gFun 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      (measurePreserving_inv_mul_left_Ico hb)
  let g : Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := hg_mem.toLp gFun
  have hemb : MeasurableEmbedding (b⁻¹ * · : ℝ → ℝ) :=
    (Homeomorph.mulLeft₀ b⁻¹ (inv_ne_zero hb.ne')).measurableEmbedding
  have hg_orth : ∀ l : ℤ, ⟪hilbertBasisExpScaledUnit l, g⟫_ℂ = 0 := fun l ↦ by
    have hcoeff := horth l
    rw [inner_expScaledLp_eq_integral] at hcoeff
    have hint0 := (mul_eq_zero.mp hcoeff).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne')
    have hint1 : ∫ x in Set.Ico (0 : ℝ) (1 / b),
        (f : ℝ → ℂ) x * Complex.exp (-(2 * Real.pi * Complex.I * (b * (l : ℝ) * x))) = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left (Complex.exp_ne_zero
        (-(2 * Real.pi * Complex.I * (b * (l : ℝ) * c₀))))
      rw [← integral_const_mul]
      refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hint0
      rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]; congr 2; ring
    rw [L2.inner_def]
    have hintegrand : ∫ y in Set.Ico (0 : ℝ) 1,
        ⟪(hilbertBasisExpScaledUnit l : ℝ → ℂ) y, (g : ℝ → ℂ) y⟫_ℂ =
        ∫ y in Set.Ico (0 : ℝ) 1, (f : ℝ → ℂ) (b⁻¹ * y) *
          Complex.exp (-(2 * Real.pi * Complex.I * (b * (l : ℝ) * ((b⁻¹ * y : ℝ) : ℂ)))) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_hilbertBasisExpScaledUnit l, hg_mem.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, ← Complex.exp_conj]
      simp only [gFun, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      congr 1; congr 1
      have hbb : (b : ℂ) * (b⁻¹ : ℂ) = 1 := by norm_cast; exact mul_inv_cancel₀ hb.ne'
      push_cast
      linear_combination 2 * Real.pi * Complex.I * (l : ℂ) * y * hbb
    rw [hintegrand]
    have hcomp := (measurePreserving_inv_mul_left_Ico hb).integral_comp hemb
      (fun x ↦ (f : ℝ → ℂ) x * Complex.exp (-(2 * Real.pi * Complex.I * (b * (l : ℝ) * x))))
    rw [hcomp, integral_smul_measure, ENNReal.toReal_ofReal hb.le, hint1, smul_zero]
  have hg_zero : g = 0 := by
    have hmem : g ∈ (Submodule.span ℂ (Set.range hilbertBasisExpScaledUnit))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro z hz
      induction hz using Submodule.span_induction with
      | mem _ h => obtain ⟨l, rfl⟩ := h; exact hg_orth l
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
      | smul a _ _ h1 => rw [inner_smul_left, h1, mul_zero]
    rwa [← Submodule.orthogonal_closure, hilbertBasisExpScaledUnit.dense_span,
      Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  have hnorm_g : ∫ y in Set.Ico (0 : ℝ) 1, ‖gFun y‖ ^ 2 = 0 := by
    have h1 : ∫ y in Set.Ico (0 : ℝ) 1, ‖(g : ℝ → ℂ) y‖ ^ 2 =
        ∫ y in Set.Ico (0 : ℝ) 1, ‖gFun y‖ ^ 2 := by
      refine integral_congr_ae ?_; filter_upwards [hg_mem.coeFn_toLp] with y hy; rw [hy]
    have h0 := norm_Lp_sq_eq_integral g
    rw [h1] at h0; rw [hg_zero, norm_zero, zero_pow two_ne_zero] at h0; exact h0.symm
  have hcomp := (measurePreserving_inv_mul_left_Ico hb).integral_comp hemb
    (fun x ↦ ‖(f : ℝ → ℂ) x‖ ^ 2)
  change ∫ y in Set.Ico (0 : ℝ) 1, ‖gFun y‖ ^ 2 = _ at hcomp
  rw [hnorm_g, integral_smul_measure, ENNReal.toReal_ofReal hb.le, smul_eq_mul,
    ← norm_Lp_sq_eq_integral f] at hcomp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hcomp.symm).resolve_left hb.ne'))

/-- Canonical `HilbertBasis` of `L^2([0, 1 / b))` given by
`l ↦ √b * exp (2πi b l (x + c₀))` for any `b > 0` and `c₀ ∈ ℝ`. -/
def expScaledHilbertBasis {b : ℝ} (hb : 0 < b) (c₀ : ℝ) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b)))) :=
  HilbertBasis.mk (orthonormal_expScaledLp hb c₀) (dense_expScaledLp hb c₀)

@[simp] theorem expScaledHilbertBasis_apply {b : ℝ} (hb : 0 < b) (c₀ : ℝ) (l : ℤ) :
    expScaledHilbertBasis hb c₀ l = expScaledLp b c₀ l := by
  rw [expScaledHilbertBasis]
  exact congrFun (HilbertBasis.coe_mk _ _) l

/-- `L^2([0, 1 / b))` series expansion in the scaled/shifted Fourier basis. -/
theorem hasSum_repr_expScaledLp {b : ℝ} (hb : 0 < b) (c₀ : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b)))) :
    HasSum (fun l : ℤ ↦ ⟪expScaledLp b c₀ l, f⟫_ℂ • expScaledLp b c₀ l) f := by
  have h := (expScaledHilbertBasis hb c₀).hasSum_repr f
  simpa only [HilbertBasis.repr_apply_apply, expScaledHilbertBasis_apply] using h

/-- Parseval's `HasSum` identity in `Lp ℂ 2 (volume.restrict (Set.Ico 0 (1 / b)))`. -/
theorem hasSum_norm_sq_inner_expScaledLp {b : ℝ} (hb : 0 < b) (c₀ : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b)))) :
    HasSum (fun l : ℤ ↦ ‖⟪expScaledLp b c₀ l, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
  have h := Complex.reCLM.hasSum ((expScaledHilbertBasis hb c₀).hasSum_inner_mul_inner f f)
  have hnorm : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by
    simpa using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
  rw [Complex.reCLM_apply, hnorm] at h
  refine h.congr_fun fun l ↦ ?_
  rw [expScaledHilbertBasis_apply, ← inner_conj_symm f (expScaledLp b c₀ l), mul_comm,
    Complex.mul_conj, Complex.reCLM_apply, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Parseval's `HasSum` identity for any square-integrable function `f : ℝ → ℂ` on `[0, 1 / b)`. -/
theorem hasSum_norm_sq_integral_expScaled {b : ℝ} (hb : 0 < b) (c₀ : ℝ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b)))) :
    HasSum
      (fun l : ℤ ↦ b * ‖∫ x in Set.Ico (0 : ℝ) (1 / b),
        f x * Complex.exp (-(2 * Real.pi * Complex.I * (b * (l : ℝ) * (x + c₀))))‖ ^ 2)
      (∫ x in Set.Ico (0 : ℝ) (1 / b), ‖f x‖ ^ 2) := by
  have h := hasSum_norm_sq_inner_expScaledLp hb c₀ (hf.toLp f)
  have hnorm : ‖hf.toLp f‖ ^ 2 = ∫ x in Set.Ico (0 : ℝ) (1 / b), ‖f x‖ ^ 2 := by
    rw [norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_; filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]
  rw [hnorm] at h
  refine h.congr_fun fun l ↦ ?_
  rw [inner_expScaledLp_toLp_eq_integral b c₀ l hf, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg b), Real.sq_sqrt hb.le]

/-- Parseval's `tsum` formula for any square-integrable function `f : ℝ → ℂ` on `[0, 1 / b)`. -/
theorem tsum_norm_sq_integral_expScaled {b : ℝ} (hb : 0 < b) (c₀ : ℝ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b)))) :
    ∑' l : ℤ, ‖∫ x in Set.Ico (0 : ℝ) (1 / b),
        f x * Complex.exp (-(2 * Real.pi * Complex.I * (b * (l : ℝ) * (x + c₀))))‖ ^ 2 =
      (1 / b) * ∫ x in Set.Ico (0 : ℝ) (1 / b), ‖f x‖ ^ 2 := by
  have h := (hasSum_norm_sq_integral_expScaled hb c₀ hf).mul_left (1 / b)
  refine (h.congr_fun fun l ↦ ?_).tsum_eq
  rw [← mul_assoc, one_div_mul_cancel hb.ne', one_mul]

/-- The `L^2((0, 1 / b))` equivalence class of `expScaledFun b c₀ l`. -/
def expScaledLpIoo (b c₀ : ℝ) (l : ℤ) : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) (1 / b))) :=
  (memLp_expScaledFun_Ioo b c₀ l).toLp (expScaledFun b c₀ l)

lemma expScaledLpIoo_def (b c₀ : ℝ) (l : ℤ) :
    expScaledLpIoo b c₀ l = (memLp_expScaledFun_Ioo b c₀ l).toLp (expScaledFun b c₀ l) := rfl

lemma coeFn_expScaledLpIoo (b c₀ : ℝ) (l : ℤ) :
    (expScaledLpIoo b c₀ l : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (1 / b))]
      expScaledFun b c₀ l :=
  MemLp.coeFn_toLp (memLp_expScaledFun_Ioo b c₀ l)

private def lpIcoEquivIoo (b : ℝ) :
    Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) (1 / b))) :=
  lpCongrMeasure (Measure.restrict_congr_set Ioo_ae_eq_Ico.symm)

private lemma lpIcoEquivIoo_expScaledLp (b c₀ : ℝ) (l : ℤ) :
    lpIcoEquivIoo b (expScaledLp b c₀ l) = expScaledLpIoo b c₀ l := by
  rw [lpIcoEquivIoo]
  refine Lp.ext ((coeFn_lpCongrMeasure _ _).trans ?_)
  refine (?_ : (expScaledLp b c₀ l : ℝ → ℂ) =ᵐ[_] expScaledFun b c₀ l).trans
    (coeFn_expScaledLpIoo b c₀ l).symm
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]
  exact coeFn_expScaledLp b c₀ l

@[simp] theorem norm_expScaledLpIoo {b : ℝ} (hb : 0 < b) (c₀ : ℝ) (l : ℤ) :
    ‖expScaledLpIoo b c₀ l‖ = 1 := by
  rw [← lpIcoEquivIoo_expScaledLp, (lpIcoEquivIoo b).norm_map, norm_expScaledLp hb]

/-- Orthonormality of `{√b e^{2πi b l (x + c₀)}}_{l ∈ ℤ}` in `L^2((0, 1 / b))`. -/
theorem orthonormal_expScaledLpIoo {b : ℝ} (hb : 0 < b) (c₀ : ℝ) :
    Orthonormal ℂ (fun l : ℤ ↦ expScaledLpIoo b c₀ l) := by
  have h : (fun l : ℤ ↦ expScaledLpIoo b c₀ l) = fun l ↦ lpIcoEquivIoo b (expScaledLp b c₀ l) :=
    funext fun l ↦ (lpIcoEquivIoo_expScaledLp b c₀ l).symm
  rw [h]
  exact (orthonormal_expScaledLp hb c₀).comp_linearIsometry (lpIcoEquivIoo b).toLinearIsometry

/-- Completeness of `{√b e^{2πi b l (x + c₀)}}_{l ∈ ℤ}` in `L^2((0, 1 / b))`. -/
theorem dense_expScaledLpIoo {b : ℝ} (hb : 0 < b) (c₀ : ℝ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun l : ℤ ↦ expScaledLpIoo b c₀ l)).topologicalClosure := by
  have h : (fun l : ℤ ↦ expScaledLpIoo b c₀ l) =
      fun l ↦ lpIcoEquivIoo b (expScaledHilbertBasis hb c₀ l) :=
    funext fun l ↦ by rw [expScaledHilbertBasis_apply, lpIcoEquivIoo_expScaledLp]
  rw [h]; exact hilbertBasis_map_dense (lpIcoEquivIoo b) (expScaledHilbertBasis hb c₀)

/-- Canonical `HilbertBasis` of `L^2((0, 1 / b))` given by
`l ↦ √b * exp (2πi b l (x + c₀))`. -/
def expScaledIooHilbertBasis {b : ℝ} (hb : 0 < b) (c₀ : ℝ) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) (1 / b)))) :=
  HilbertBasis.mk (orthonormal_expScaledLpIoo hb c₀) (dense_expScaledLpIoo hb c₀)

@[simp] theorem expScaledIooHilbertBasis_apply {b : ℝ} (hb : 0 < b) (c₀ : ℝ) (l : ℤ) :
    expScaledIooHilbertBasis hb c₀ l = expScaledLpIoo b c₀ l := by
  rw [expScaledIooHilbertBasis]; exact congrFun (HilbertBasis.coe_mk _ _) l

/-- Parseval's `HasSum` identity for `f : ℝ → ℂ` in `L^2((0, 1 / b))`. -/
theorem hasSum_norm_sq_integral_expScaled_Ioo {b : ℝ} (hb : 0 < b) (c₀ : ℝ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) (1 / b)))) :
    HasSum
      (fun l : ℤ ↦ b * ‖∫ x in Set.Ioo (0 : ℝ) (1 / b),
        f x * Complex.exp (-(2 * Real.pi * Complex.I * (b * (l : ℝ) * (x + c₀))))‖ ^ 2)
      (∫ x in Set.Ioo (0 : ℝ) (1 / b), ‖f x‖ ^ 2) := by
  have hco : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b))) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
  simpa only [setIntegral_congr_set Ioo_ae_eq_Ico] using hasSum_norm_sq_integral_expScaled hb c₀ hco

/-- Parseval's `tsum` formula for `f : ℝ → ℂ` in `L^2((0, 1 / b))`. -/
theorem tsum_norm_sq_integral_expScaled_Ioo {b : ℝ} (hb : 0 < b) (c₀ : ℝ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) (1 / b)))) :
    ∑' l : ℤ, ‖∫ x in Set.Ioo (0 : ℝ) (1 / b),
        f x * Complex.exp (-(2 * Real.pi * Complex.I * (b * (l : ℝ) * (x + c₀))))‖ ^ 2 =
      (1 / b) * ∫ x in Set.Ioo (0 : ℝ) (1 / b), ‖f x‖ ^ 2 := by
  have hco : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / b))) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
  simpa only [setIntegral_congr_set Ioo_ae_eq_Ico] using tsum_norm_sq_integral_expScaled hb c₀ hco

/-- Non-vacuity positive witness: `expScaledLp 2 (1 / 3)` gives an orthonormal `HilbertBasis` of
`L^2([0, 1 / 2))`. -/
theorem exists_expScaledHilbertBasis_half :
    ∃ B : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / 2)))),
      ∀ l : ℤ, B l = expScaledLp 2 (1 / 3) l :=
  ⟨expScaledHilbertBasis (by norm_num) (1 / 3),
    fun l ↦ expScaledHilbertBasis_apply (by norm_num) (1 / 3) l⟩

/-- Sharpness witness: dropping the `l = 0` mode from `expScaledLp b c₀` destroys completeness in
`L^2([0, 1 / b))`. -/
theorem not_dense_expScaledLp_drop_zero {b : ℝ} (hb : 0 < b) (c₀ : ℝ) :
    (Submodule.span ℂ
      (Set.range fun l : {k : ℤ // k ≠ 0} ↦ expScaledLp b c₀ l.val)).topologicalClosure ≠ ⊤ := by
  intro htop
  have hmem : expScaledLp b c₀ 0 ∈ (Submodule.span ℂ
      (Set.range fun l : {k : ℤ // k ≠ 0} ↦ expScaledLp b c₀ l.val)).topologicalClosure := by
    rw [htop]; trivial
  have horth : expScaledLp b c₀ 0 ∈
      (Submodule.span ℂ (Set.range fun l : {k : ℤ // k ≠ 0} ↦ expScaledLp b c₀ l.val))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨l, rfl⟩ := h
      exact (orthonormal_iff_ite.mp (orthonormal_expScaledLp hb c₀) l.val 0).trans
          (by simp [l.property])
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul a _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  rw [← Submodule.orthogonal_closure] at horth
  have h0 : ⟪expScaledLp b c₀ 0, expScaledLp b c₀ 0⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth _ hmem
  have hnorm : ‖expScaledLp b c₀ 0‖ = 0 := norm_eq_zero.mpr (inner_self_eq_zero.mp h0)
  rw [norm_expScaledLp hb] at hnorm
  norm_num at hnorm

end ScaledFourierBasis

/-! ### 2. Real-Frequency Exponential Characters on `ℝ` -/

section RealFreqCharacters

/-- Positive-sign exponential character `x ↦ exp (2πi u x)` on `ℝ`. -/
def expFreqFun (u x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (u * x))

lemma expFreqFun_def (u x : ℝ) :
    expFreqFun u x = Complex.exp (2 * Real.pi * Complex.I * (u * x)) := rfl

@[simp] lemma norm_expFreqFun (u x : ℝ) : ‖expFreqFun u x‖ = 1 := by
  rw [expFreqFun_def, show 2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) * (x : ℂ)) =
      ((2 * Real.pi * (u * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

@[simp] lemma star_expFreqFun (u x : ℝ) : star (expFreqFun u x) = expFreqFun (-u) x := by
  rw [expFreqFun_def, expFreqFun_def, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma expFreqFun_sub (u₁ u₂ x : ℝ) :
    star (expFreqFun u₁ x) * expFreqFun u₂ x = expFreqFun (u₂ - u₁) x := by
  rw [star_expFreqFun, expFreqFun_def, expFreqFun_def, expFreqFun_def, ← Complex.exp_add]
  congr 1; push_cast; ring

@[fun_prop] lemma continuous_expFreqFun (u : ℝ) : Continuous (expFreqFun u) := by
  change Continuous fun x : ℝ ↦ expFreqFun u x; simp only [expFreqFun_def]; fun_prop

@[fun_prop] lemma measurable_expFreqFun (u : ℝ) : Measurable (expFreqFun u) :=
  (continuous_expFreqFun u).measurable

lemma memLp_expFreqFun {Ω : Set ℝ} (hΩ : volume Ω ≠ ⊤) (u : ℝ) :
    MemLp (expFreqFun u) 2 (volume.restrict Ω) :=
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  MemLp.of_bound (measurable_expFreqFun u).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by simp)

/-- The `L^2(Ω)` class of `x ↦ exp (2πi u x)` on a finite-measure subset `Ω ⊆ ℝ`. -/
def expFreqLp (Ω : Set ℝ) (hΩ : volume Ω ≠ ⊤) (u : ℝ) : Lp ℂ 2 (volume.restrict Ω) :=
  (memLp_expFreqFun hΩ u).toLp (expFreqFun u)

lemma expFreqLp_def (Ω : Set ℝ) (hΩ : volume Ω ≠ ⊤) (u : ℝ) :
    expFreqLp Ω hΩ u = (memLp_expFreqFun hΩ u).toLp (expFreqFun u) := rfl

lemma coeFn_expFreqLp (Ω : Set ℝ) (hΩ : volume Ω ≠ ⊤) (u : ℝ) :
    (expFreqLp Ω hΩ u : ℝ → ℂ) =ᵐ[volume.restrict Ω] expFreqFun u :=
  MemLp.coeFn_toLp (memLp_expFreqFun hΩ u)

lemma norm_expFreqLp_sq (Ω : Set ℝ) (hΩ : volume Ω ≠ ⊤) (u : ℝ) :
    ‖expFreqLp Ω hΩ u‖ ^ 2 = (volume Ω).toReal := by
  rw [norm_Lp_sq_eq_integral]
  have hint : ∫ x in Ω, ‖(expFreqLp Ω hΩ u : ℝ → ℂ) x‖ ^ 2 = ∫ x in Ω, (1 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expFreqLp Ω hΩ u] with x hx; rw [hx, norm_expFreqFun, one_pow]
  rw [hint, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]

lemma inner_expFreqLp_eq_integral (Ω : Set ℝ) (hΩ : volume Ω ≠ ⊤) (u₁ u₂ : ℝ) :
    ⟪expFreqLp Ω hΩ u₁, expFreqLp Ω hΩ u₂⟫_ℂ = ∫ x in Ω, expFreqFun (u₂ - u₁) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expFreqLp Ω hΩ u₁, coeFn_expFreqLp Ω hΩ u₂] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm, ← Complex.star_def, expFreqFun_sub]

end RealFreqCharacters

/-! ### 3. Gabardo–Nashed Nonuniform Spectral Pairs -/

section GabardoNashed

/-- The Gabardo–Nashed two-interval domain `[0, 1/2) ∪ [N/2, (N+1)/2) ⊆ ℝ`. -/
def nonuniformDomainSet (N : ℕ) : Set ℝ :=
  Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2)

lemma nonuniformDomainSet_def (N : ℕ) : nonuniformDomainSet N =
    Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2) := rfl

@[simp, grind =] lemma mem_nonuniformDomainSet_iff {N : ℕ} {x : ℝ} : x ∈ nonuniformDomainSet N ↔
    x ∈ Set.Ico (0 : ℝ) (1 / 2) ∨ x ∈ Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2) := Iff.rfl

theorem measurableSet_nonuniformDomainSet (N : ℕ) : MeasurableSet (nonuniformDomainSet N) :=
  measurableSet_Ico.union measurableSet_Ico

theorem disjoint_nonuniformDomainSet_pieces {N : ℕ} (hN : 0 < N) :
    Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2)) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [h1.2, h2.1]

@[simp] theorem volume_nonuniformDomainSet {N : ℕ} (hN : 0 < N) :
    volume (nonuniformDomainSet N) = 1 := by
  rw [nonuniformDomainSet_def, measure_union (disjoint_nonuniformDomainSet_pieces hN)
    measurableSet_Ico, Real.volume_Ico, Real.volume_Ico, sub_zero,
    show ((N : ℝ) + 1) / 2 - (N : ℝ) / 2 = 1 / 2 by ring,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem volume_nonuniformDomainSet_ne_top (N : ℕ) : volume (nonuniformDomainSet N) ≠ ⊤ := by
  refine ne_of_lt ((measure_union_le _ _).trans_lt ?_)
  rw [Real.volume_Ico, Real.volume_Ico]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- The Gabardo–Nashed domain `[0, 1/2) ∪ [N/2, (N+1)/2)` in `EuclideanSpace ℝ (Fin 1)`. -/
def nonuniformDomain (N : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ nonuniformDomainSet N}

lemma nonuniformDomain_def (N : ℕ) :
    nonuniformDomain N = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ nonuniformDomainSet N} := rfl

@[simp, grind =] lemma mem_nonuniformDomain_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ nonuniformDomain N ↔ x 0 ∈ nonuniformDomainSet N := Iff.rfl

private lemma nonuniformDomain_eq_preimage (N : ℕ) :
    nonuniformDomain N = realMeasEquivE1.symm ⁻¹' nonuniformDomainSet N := rfl

theorem measurableSet_nonuniformDomain (N : ℕ) : MeasurableSet (nonuniformDomain N) :=
  (measurableSet_nonuniformDomainSet N).preimage realMeasEquivE1.symm.measurable

@[simp] theorem volume_nonuniformDomain {N : ℕ} (hN : 0 < N) :
    volume (nonuniformDomain N) = 1 := by
  rw [nonuniformDomain_eq_preimage, volume_preserving_realMeasEquivE1.symm.measure_preimage
      (measurableSet_nonuniformDomainSet N).nullMeasurableSet, volume_nonuniformDomainSet hN]

theorem volume_nonuniformDomain_ne_top (N : ℕ) : volume (nonuniformDomain N) ≠ ⊤ := by
  rw [nonuniformDomain_eq_preimage, volume_preserving_realMeasEquivE1.symm.measure_preimage
      (measurableSet_nonuniformDomainSet N).nullMeasurableSet]
  exact volume_nonuniformDomainSet_ne_top N

theorem isProbabilityMeasure_restrict_nonuniformDomain {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (volume.restrict (nonuniformDomain N)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_nonuniformDomain hN]⟩

/-- Scalar frequency parametrization `k = (l, i) ↦ 2l` (if `i = 0`) or `r/N + 2l` (if `i = 1`). -/
def nonuniformFreq (N : ℕ) (r : ℤ) (k : ℤ × Fin 2) : ℝ :=
  if k.2 = 0 then 2 * (k.1 : ℝ) else (r : ℝ) / N + 2 * (k.1 : ℝ)

lemma nonuniformFreq_def (N : ℕ) (r : ℤ) (k : ℤ × Fin 2) : nonuniformFreq N r k =
    if k.2 = 0 then 2 * (k.1 : ℝ) else (r : ℝ) / N + 2 * (k.1 : ℝ) := rfl

@[simp] lemma nonuniformFreq_zero (N : ℕ) (r l : ℤ) : nonuniformFreq N r (l, 0) = 2 * (l : ℝ) := rfl

@[simp] lemma nonuniformFreq_one (N : ℕ) (r l : ℤ) :
    nonuniformFreq N r (l, 1) = (r : ℝ) / N + 2 * (l : ℝ) := rfl

/-- Vector frequency parametrization in `EuclideanSpace ℝ (Fin 1)`. -/
def nonuniformFreqVec (N : ℕ) (r : ℤ) (k : ℤ × Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ nonuniformFreq N r k)

lemma nonuniformFreqVec_def (N : ℕ) (r : ℤ) (k : ℤ × Fin 2) :
    nonuniformFreqVec N r k = WithLp.toLp 2 (fun _ : Fin 1 ↦ nonuniformFreq N r k) := rfl

@[simp, grind =] lemma nonuniformFreqVec_apply (N : ℕ) (r : ℤ) (k : ℤ × Fin 2) (i : Fin 1) :
    nonuniformFreqVec N r k i = nonuniformFreq N r k := rfl

private lemma fin2_eq_one_of_ne_zero {b : Fin 2} (hb : b ≠ 0) : b = 1 := by
  fin_cases b <;> simp_all

private lemma two_mul_int_ne_div_add_two_mul_int {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    (l₁ l₂ : ℤ) : (2 * (l₁ : ℝ) : ℝ) ≠ (r : ℝ) / N + 2 * (l₂ : ℝ) := by
  intro h
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hZ : (2 * (N : ℤ) * (l₁ - l₂) : ℤ) = r := by
    exact_mod_cast (by field_simp [hN0] at h; push_cast; linarith :
      ((2 * (N : ℤ) * (l₁ - l₂) : ℤ) : ℝ) = (r : ℝ))
  exact (Int.not_even_iff_odd.mpr hr) ⟨(N : ℤ) * (l₁ - l₂), by linarith⟩

theorem nonuniformFreq_injective {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    Function.Injective (nonuniformFreq N r) := by
  rintro ⟨l₁, b₁⟩ ⟨l₂, b₂⟩ h
  rw [nonuniformFreq_def, nonuniformFreq_def] at h; dsimp only at h
  by_cases hb₁ : b₁ = 0 <;> by_cases hb₂ : b₂ = 0
  · simp only [hb₁, hb₂, ↓reduceIte] at h
    exact Prod.ext (Int.cast_injective (mul_left_cancel₀ two_ne_zero h)) (hb₁.trans hb₂.symm)
  · simp only [hb₁, hb₂, ↓reduceIte] at h
    exact absurd h (two_mul_int_ne_div_add_two_mul_int hN hr l₁ l₂)
  · simp only [hb₁, hb₂, ↓reduceIte] at h
    exact absurd h.symm (two_mul_int_ne_div_add_two_mul_int hN hr l₂ l₁)
  · simp only [hb₁, hb₂, ↓reduceIte] at h
    exact Prod.ext (Int.cast_injective (mul_left_cancel₀ two_ne_zero (add_left_cancel h)))
      ((fin2_eq_one_of_ne_zero hb₁).trans (fin2_eq_one_of_ne_zero hb₂).symm)

theorem nonuniformFreqVec_injective {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    Function.Injective (nonuniformFreqVec N r) := fun _ _ h ↦
  nonuniformFreq_injective hN hr (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)

/-- The Gabardo–Nashed nonuniform spectrum `{0, r / N} + 2ℤ` in `EuclideanSpace ℝ (Fin 1)`. -/
def nonuniformSpectrum (N : ℕ) (r : ℤ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  Set.range (nonuniformFreqVec N r)

lemma nonuniformSpectrum_def (N : ℕ) (r : ℤ) :
    nonuniformSpectrum N r = Set.range (nonuniformFreqVec N r) := rfl

@[simp, grind =] theorem mem_nonuniformSpectrum_iff {N : ℕ} {r : ℤ}
    {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ nonuniformSpectrum N r ↔
      ∃ l : ℤ, x 0 = 2 * (l : ℝ) ∨ x 0 = (r : ℝ) / N + 2 * (l : ℝ) := by
  rw [nonuniformSpectrum_def]
  constructor
  · rintro ⟨⟨l, b⟩, rfl⟩; fin_cases b <;> [exact ⟨l, Or.inl rfl⟩; exact ⟨l, Or.inr rfl⟩]
  · rintro ⟨l, hx | hx⟩
    · refine ⟨(l, 0), ?_⟩
      ext i; rw [Fin.eq_zero i, nonuniformFreqVec_apply, nonuniformFreq_zero, hx]
    · refine ⟨(l, 1), ?_⟩
      ext i; rw [Fin.eq_zero i, nonuniformFreqVec_apply, nonuniformFreq_one, hx]

/-- The Gabardo–Nashed nonuniform spectrum `{0, r / N} + 2ℤ` as a subset of `ℝ`. -/
def nonuniformSpectrumSet (N : ℕ) (r : ℤ) : Set ℝ := Set.range (nonuniformFreq N r)

lemma nonuniformSpectrumSet_def (N : ℕ) (r : ℤ) :
    nonuniformSpectrumSet N r = Set.range (nonuniformFreq N r) := rfl

@[simp, grind =] theorem mem_nonuniformSpectrumSet_iff {N : ℕ} {r : ℤ} {u : ℝ} :
    u ∈ nonuniformSpectrumSet N r ↔
      ∃ l : ℤ, u = 2 * (l : ℝ) ∨ u = (r : ℝ) / N + 2 * (l : ℝ) := by
  rw [nonuniformSpectrumSet_def]
  constructor
  · rintro ⟨⟨l, b⟩, rfl⟩; fin_cases b <;> [exact ⟨l, Or.inl rfl⟩; exact ⟨l, Or.inr rfl⟩]
  · rintro ⟨l, rfl | rfl⟩; exacts [⟨(l, 0), rfl⟩, ⟨(l, 1), rfl⟩]

private def halfIntervalCharIntegral (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(1 / 2), Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I)

private lemma e1_Ico_eq_preimage (a c : ℝ) :
    {x : EuclideanSpace ℝ (Fin 1) | ∀ _ : Fin 1, x 0 ∈ Set.Ico a c} =
      realMeasEquivE1.symm ⁻¹' Set.Ico a c := by
  ext x; exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

private lemma isFiniteMeasure_restrict_E1_Ico (a c : ℝ) :
    IsFiniteMeasure
      (volume.restrict {x : EuclideanSpace ℝ (Fin 1) | ∀ _ : Fin 1, x 0 ∈ Set.Ico a c}) :=
  ⟨by rw [Measure.restrict_apply_univ, e1_Ico_eq_preimage,
    volume_preserving_realMeasEquivE1.symm.measure_preimage measurableSet_Ico.nullMeasurableSet,
    Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma measurableSet_E1_Ico (a c : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | ∀ _ : Fin 1, x 0 ∈ Set.Ico a c} := by
  rw [e1_Ico_eq_preimage]; exact measurableSet_Ico.preimage realMeasEquivE1.symm.measurable

/-- Fourier transform of Lebesgue measure restricted to `nonuniformDomain N` (`N ≥ 1`). -/
theorem fourierMeasure_restrict_nonuniformDomain {N : ℕ} (hN : 0 < N)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    fourierMeasure (volume.restrict (nonuniformDomain N)) ξ =
      (1 + Complex.exp (-(Real.pi * (N : ℝ) * ξ 0 : ℝ) * Complex.I)) *
        ∫ t in (0 : ℝ)..(1 / 2), Complex.exp (-(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I) := by
  let D₀ : Set (EuclideanSpace ℝ (Fin 1)) := {x | ∀ _ : Fin 1, x 0 ∈ Set.Ico (0 : ℝ) (1 / 2)}
  let D₁ : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | ∀ _ : Fin 1, x 0 ∈ Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2)}
  have hD₀ : D₀ = {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Ico (0 : ℝ) (1 / 2)} := by
    ext x; exact ⟨fun h i ↦ by rw [Fin.eq_zero i]; exact h 0, fun h _ ↦ h 0⟩
  have hD₁ : D₁ = {x : EuclideanSpace ℝ (Fin 1) |
      ∀ i, x i ∈ Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2)} := by
    ext x; exact ⟨fun h i ↦ by rw [Fin.eq_zero i]; exact h 0, fun h _ ↦ h 0⟩
  have hUnion : nonuniformDomain N = D₀ ∪ D₁ := by
    ext x; simp [mem_nonuniformDomain_iff, mem_nonuniformDomainSet_iff, D₀, D₁]
  have hDisj : Disjoint D₀ D₁ := Set.disjoint_left.mpr fun x h1 h2 ↦
    Set.disjoint_left.mp (disjoint_nonuniformDomainSet_pieces hN) (h1 0) (h2 0)
  have hfin₀ : IsFiniteMeasure (volume.restrict D₀) := isFiniteMeasure_restrict_E1_Ico _ _
  have hfin₁ : IsFiniteMeasure (volume.restrict D₁) := isFiniteMeasure_restrict_E1_Ico _ _
  rw [hUnion, Measure.restrict_union hDisj (measurableSet_E1_Ico _ _), fourierMeasure_add,
    hD₀, hD₁,
    fourierMeasure_restrict_pi_Ico (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) ξ,
    fourierMeasure_restrict_pi_Ico (fun _ ↦ (N : ℝ) / 2) (fun _ ↦ ((N : ℝ) + 1) / 2)
      (fun _ ↦ by linarith) ξ,
    Fin.prod_univ_one, Fin.prod_univ_one]
  have hshift : (∫ t in ((N : ℝ) / 2)..(((N : ℝ) + 1) / 2),
        Complex.exp (-(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I)) =
      Complex.exp (-(Real.pi * (N : ℝ) * ξ 0 : ℝ) * Complex.I) *
        ∫ t in (0 : ℝ)..(1 / 2), Complex.exp (-(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I))
      ((N : ℝ) / 2) (a := (0 : ℝ)) (b := 1 / 2)
    rw [zero_add, show (1 / 2 : ℝ) + (N : ℝ) / 2 = ((N : ℝ) + 1) / 2 by ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hshift]; ring

private lemma hasSum_norm_sq_halfIntervalCharIntegral (v : ℝ) :
    HasSum (fun l : ℤ ↦ ‖halfIntervalCharIntegral (v + 2 * (l : ℝ))‖ ^ 2) (1 / 4 : ℝ) := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(2 * Real.pi * v * t : ℝ) * Complex.I)
  have hf_norm : ∀ t : ℝ, ‖f t‖ = 1 := fun t ↦ by
    dsimp only [f]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hf_memLp : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) (1 / 2))) :=
    have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) (1 / 2))) :=
      isFiniteMeasure_restrict_Ico 0 (1 / 2)
    MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun t ↦ (hf_norm t).le)
  have hparseval := (hasSum_norm_sq_integral_expScaled (b := 2) (by norm_num) 0 hf_memLp).mul_left
    (1 / 2 : ℝ)
  have hterm : ∀ l : ℤ,
      (1 / 2 : ℝ) * (2 * ‖∫ x in Set.Ico (0 : ℝ) (1 / 2),
          f x * Complex.exp (-(2 * Real.pi * Complex.I *
            (2 * (l : ℝ) * (x + (0 : ℝ)))))‖ ^ 2) =
        ‖halfIntervalCharIntegral (v + 2 * (l : ℝ))‖ ^ 2 := fun l ↦ by
    rw [← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
    congr 2
    rw [halfIntervalCharIntegral, intervalIntegral.integral_of_le (by norm_num),
      ← setIntegral_congr_set Ico_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
    dsimp only [f]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hright : (1 / 2 : ℝ) * ∫ x in Set.Ico (0 : ℝ) (1 / 2), ‖f x‖ ^ 2 = 1 / 4 := by
    have hint : ∫ x in Set.Ico (0 : ℝ) (1 / 2), ‖f x‖ ^ 2 = 1 / 2 := by
      simp_rw [hf_norm, one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [hint]; norm_num
  rw [← hright]
  refine hparseval.congr_fun fun l ↦ ?_
  simpa only [Complex.ofReal_ofNat, Complex.ofReal_zero] using (hterm l).symm

private lemma exp_neg_pi_mul_odd_mul_I {r : ℤ} (hr : Odd r) :
    Complex.exp (-(Real.pi * (r : ℝ) : ℝ) * Complex.I) = -1 := by
  obtain ⟨m, rfl⟩ := hr
  rw [show (-(Real.pi * ((2 * m + 1 : ℤ) : ℝ) : ℝ) * Complex.I) =
      -(Real.pi * Complex.I) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

private lemma exp_neg_pi_mul_N_add_two_int (N : ℕ) (u : ℝ) (l : ℤ) :
    Complex.exp (-(Real.pi * (N : ℝ) * (u + 2 * (l : ℝ)) : ℝ) * Complex.I) =
      Complex.exp (-(Real.pi * (N : ℝ) * u : ℝ) * Complex.I) := by
  rw [show -(Real.pi * (N : ℝ) * (u + 2 * (l : ℝ)) : ℝ) * Complex.I =
      -(Real.pi * (N : ℝ) * u : ℝ) * Complex.I +
        ((-(N : ℤ) * l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_neg_pi_mul_N_add_div {N : ℕ} (hN : 0 < N) (r : ℤ) (u : ℝ) (l : ℤ) :
    Complex.exp (-(Real.pi * (N : ℝ) * (u + ((r : ℝ) / N + 2 * (l : ℝ))) : ℝ) * Complex.I) =
      Complex.exp (-(Real.pi * (r : ℝ) : ℝ) * Complex.I) *
        Complex.exp (-(Real.pi * (N : ℝ) * u : ℝ) * Complex.I) := by
  have hNr : (N : ℝ) * ((r : ℝ) / N) = (r : ℝ) :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  have harg : (N : ℝ) * (u + ((r : ℝ) / N + 2 * (l : ℝ))) =
      (N : ℝ) * u + (r : ℝ) + 2 * (N : ℝ) * (l : ℝ) := by
    rw [mul_add, mul_add, hNr]; ring
  rw [mul_assoc (Real.pi : ℝ) (N : ℝ), harg]
  rw [show -(Real.pi * ((N : ℝ) * u + (r : ℝ) + 2 * (N : ℝ) * (l : ℝ)) : ℝ) * Complex.I =
      -(Real.pi * (r : ℝ) : ℝ) * Complex.I + (-(Real.pi * (N : ℝ) * u : ℝ) * Complex.I) +
        ((-(N : ℤ) * l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def sumIntEquivIntFinTwo : ℤ ⊕ ℤ ≃ ℤ × Fin 2 where
  toFun := Sum.elim (fun l ↦ (l, 0)) (fun l ↦ (l, 1))
  invFun k := if k.2 = 0 then Sum.inl k.1 else Sum.inr k.1
  left_inv x := by rcases x with l | l <;> rfl
  right_inv k := by rcases k with ⟨l, b⟩; fin_cases b <;> rfl

/-- At every frequency `ξ`, the Jorgensen–Pedersen Parseval sum of `(nonuniformDomain N,
nonuniformSpectrum N r)` equals `1` when `0 < N` and `Odd r`. -/
theorem spectralSum_nonuniformDomain_eq_one {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    spectralSum (volume.restrict (nonuniformDomain N)) (nonuniformSpectrum N r) ξ = 1 := by
  let μ := volume.restrict (nonuniformDomain N)
  let u : ℝ := ξ 0
  let z : ℂ := Complex.exp (-(Real.pi * (N : ℝ) * u : ℝ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have h0 : ∀ l : ℤ,
      ‖fourierMeasure μ (ξ + nonuniformFreqVec N r (l, 0))‖ ^ 2 =
        ‖1 + z‖ ^ 2 * ‖halfIntervalCharIntegral (u + 2 * (l : ℝ))‖ ^ 2 := fun l ↦ by
    rw [fourierMeasure_restrict_nonuniformDomain hN, PiLp.add_apply, nonuniformFreqVec_apply,
      nonuniformFreq_zero, exp_neg_pi_mul_N_add_two_int, norm_mul, mul_pow]
    rfl
  have h1 : ∀ l : ℤ,
      ‖fourierMeasure μ (ξ + nonuniformFreqVec N r (l, 1))‖ ^ 2 =
        ‖1 - z‖ ^ 2 * ‖halfIntervalCharIntegral (u + (r : ℝ) / N + 2 * (l : ℝ))‖ ^ 2 := fun l ↦ by
    rw [fourierMeasure_restrict_nonuniformDomain hN, PiLp.add_apply, nonuniformFreqVec_apply,
      nonuniformFreq_one, exp_neg_pi_mul_N_add_div hN, exp_neg_pi_mul_odd_mul_I hr, neg_one_mul,
      ← sub_eq_add_neg, norm_mul, mul_pow, add_assoc]
    rfl
  have hs0 := ((hasSum_norm_sq_halfIntervalCharIntegral u).mul_left (‖1 + z‖ ^ 2)).congr_fun h0
  have hs1 := ((hasSum_norm_sq_halfIntervalCharIntegral (u + (r : ℝ) / N)).mul_left
    (‖1 - z‖ ^ 2)).congr_fun h1
  have hsum_prod : HasSum (fun k : ℤ × Fin 2 ↦
        ‖fourierMeasure μ (ξ + nonuniformFreqVec N r k)‖ ^ 2)
      (‖1 + z‖ ^ 2 * (1 / 4 : ℝ) + ‖1 - z‖ ^ 2 * (1 / 4 : ℝ)) :=
    sumIntEquivIntFinTwo.hasSum_iff.mp (HasSum.sum hs0 hs1)
  let e : (ℤ × Fin 2) ≃ nonuniformSpectrum N r :=
    Equiv.ofInjective (nonuniformFreqVec N r) (nonuniformFreqVec_injective hN hr)
  have hsum_spec : HasSum (fun y : nonuniformSpectrum N r ↦ ‖fourierMeasure μ (ξ + y.val)‖ ^ 2)
      (‖1 + z‖ ^ 2 * (1 / 4 : ℝ) + ‖1 - z‖ ^ 2 * (1 / 4 : ℝ)) :=
    (e.hasSum_iff (f := fun y : nonuniformSpectrum N r ↦
      ‖fourierMeasure μ (ξ + y.val)‖ ^ 2)).mp hsum_prod
  have hp := parallelogram_law_with_norm (𝕜 := ℝ) (1 : ℂ) z
  rw [norm_one, hz_norm] at hp
  have hval : ‖1 + z‖ ^ 2 * (1 / 4 : ℝ) + ‖1 - z‖ ^ 2 * (1 / 4 : ℝ) = 1 := by linarith
  rw [spectralSum_def]
  exact hval ▸ hsum_spec.tsum_eq

/-- **Gabardo–Nashed theorem**: for any integer `N ≥ 1` and odd integer `r`, `(nonuniformDomain N,
nonuniformSpectrum N r)` is a spectral pair in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isSpectralPair_nonuniformDomain {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    IsSpectralPair (volume.restrict (nonuniformDomain N)) (nonuniformSpectrum N r) := by
  have : IsProbabilityMeasure (volume.restrict (nonuniformDomain N)) :=
    isProbabilityMeasure_restrict_nonuniformDomain hN
  rw [isSpectralPair_iff_spectralSum_eq_one]
  exact spectralSum_nonuniformDomain_eq_one hN hr

/-- Negative sharpness witness: `N = 0` fails `IsSpectralPair` because `nonuniformDomain 0` has
Lebesgue measure `1 / 2 ≠ 1`. -/
theorem not_isSpectralPair_nonuniformDomain_zero (r : ℤ) :
    ¬ IsSpectralPair (volume.restrict (nonuniformDomain 0)) (nonuniformSpectrum 0 r) := by
  intro h
  have h1 : (volume.restrict (nonuniformDomain 0)) Set.univ = 1 :=
    h.isProbabilityMeasure.measure_univ
  have hdom : nonuniformDomainSet 0 = Set.Ico (0 : ℝ) (1 / 2) := by
    rw [nonuniformDomainSet_def, Nat.cast_zero, zero_div, zero_add, Set.union_self]
  have hvol : (volume.restrict (nonuniformDomain 0)) Set.univ = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply_univ, nonuniformDomain_eq_preimage,
      volume_preserving_realMeasEquivE1.symm.measure_preimage
        (measurableSet_nonuniformDomainSet 0).nullMeasurableSet, hdom, Real.volume_Ico, sub_zero]
  rw [hvol] at h1
  have hhalf := congrArg ENNReal.toReal h1
  norm_num at hhalf

/-- Negative sharpness witness: for every `N ≥ 1` and every even `r : ℤ`, `nonuniformSpectrum N r`
is not a spectrum of `nonuniformDomain N`. -/
theorem not_isSpectralPair_nonuniformDomain_of_even {N : ℕ} (hN : 0 < N) {r : ℤ}
    (hr : Even r) :
    ¬ IsSpectralPair (volume.restrict (nonuniformDomain N)) (nonuniformSpectrum N r) := by
  have : IsProbabilityMeasure (volume.restrict (nonuniformDomain N)) :=
    isProbabilityMeasure_restrict_nonuniformDomain hN
  intro h
  have hQ := (isSpectralPair_iff_spectralSum_eq_one _ _).mp h
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ) / N))
  obtain ⟨m, rfl⟩ := hr
  have hNN : (N : ℝ) * (1 / (N : ℝ)) = 1 := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  have hpi : Complex.exp (-(Real.pi * (N : ℝ) * ((1 : ℝ) / N) : ℝ) * Complex.I) = -1 := by
    rw [mul_assoc (Real.pi : ℝ) (N : ℝ), hNN, mul_one, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have hzero : ∀ l : nonuniformSpectrum N (m + m),
      fourierMeasure (volume.restrict (nonuniformDomain N))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ) / N) + l.val) = 0 := fun l ↦ by
    rw [fourierMeasure_restrict_nonuniformDomain hN, PiLp.add_apply]
    obtain ⟨k, hk | hk⟩ := mem_nonuniformSpectrum_iff.mp l.property
    · rw [hk, show (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ) / N) :
          EuclideanSpace ℝ (Fin 1)) 0 = (1 : ℝ) / N from rfl,
        exp_neg_pi_mul_N_add_two_int, hpi, add_neg_cancel, zero_mul]
    · have heven : Complex.exp (-(Real.pi * ((m + m : ℤ) : ℝ) : ℝ) * Complex.I) = 1 := by
        rw [show -(Real.pi * ((m + m : ℤ) : ℝ) : ℝ) * Complex.I =
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hk, show (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ) / N) :
          EuclideanSpace ℝ (Fin 1)) 0 = (1 : ℝ) / N from rfl,
        exp_neg_pi_mul_N_add_div hN, heven, one_mul, hpi, add_neg_cancel, zero_mul]
  rw [spectralSum_def] at hQ
  simp_rw [hzero, norm_zero, sq, mul_zero, tsum_zero] at hQ
  norm_num at hQ

/-- Sharp necessary and sufficient characterization of the Gabardo–Nashed spectral pairs:
`(nonuniformDomain N, nonuniformSpectrum N r)` is a spectral pair iff `0 < N` and `Odd r`. -/
theorem isSpectralPair_nonuniformDomain_iff (N : ℕ) (r : ℤ) :
    IsSpectralPair (volume.restrict (nonuniformDomain N)) (nonuniformSpectrum N r) ↔
      0 < N ∧ Odd r := by
  refine ⟨fun h ↦ ?_, fun ⟨hN, hr⟩ ↦ isSpectralPair_nonuniformDomain hN hr⟩
  have hN : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    exact not_isSpectralPair_nonuniformDomain_zero r h
  refine ⟨hN, ?_⟩
  by_contra hodd
  exact not_isSpectralPair_nonuniformDomain_of_even hN (Int.not_odd_iff_even.mp hodd) h

/-- Every Gabardo–Nashed domain `nonuniformDomain N` (`N ≥ 1`) is a spectral set. -/
theorem isSpectralSet_nonuniformDomain {N : ℕ} (hN : 0 < N) :
    IsSpectralSet (nonuniformDomain N) := by
  rw [isSpectralSet_iff, volume_nonuniformDomain hN, inv_one, one_smul]
  exact ⟨measurableSet_nonuniformDomain N, zero_lt_one, ENNReal.one_lt_top,
    ⟨nonuniformSpectrum N 1, isSpectralPair_nonuniformDomain hN odd_one⟩⟩

private def negNonuniformSpectrumEquiv {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    (ℤ × Fin 2) ≃ nonuniformSpectrum N (-r) :=
  (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl (Fin 2))).trans
    (Equiv.ofInjective (nonuniformFreqVec N (-r)) (nonuniformFreqVec_injective hN hr.neg))

private lemma negNonuniformSpectrumEquiv_apply {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    (k : ℤ × Fin 2) :
    (negNonuniformSpectrumEquiv hN hr k : EuclideanSpace ℝ (Fin 1)) =
      -nonuniformFreqVec N r k := by
  change nonuniformFreqVec N (-r) (-k.1, k.2) = -nonuniformFreqVec N r k
  ext i
  rw [Fin.eq_zero i, PiLp.neg_apply, nonuniformFreqVec_apply, nonuniformFreqVec_apply]
  rcases k with ⟨l, b⟩
  rw [nonuniformFreq_def, nonuniformFreq_def]
  fin_cases b <;> simp [Int.cast_neg]; ring

private lemma orthonormal_and_dense_nonuniformDomain {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    Orthonormal ℂ
      (fun k : ℤ × Fin 2 ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          (nonuniformFreqVec N r k)) ∧
    ⊤ ≤ (Submodule.span ℂ
      (Set.range fun k : ℤ × Fin 2 ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          (nonuniformFreqVec N r k))).topologicalClosure := by
  have : IsProbabilityMeasure (volume.restrict (nonuniformDomain N)) :=
    isProbabilityMeasure_restrict_nonuniformDomain hN
  have hspec := isSpectralPair_nonuniformDomain hN hr.neg
  have hfun :
      (fun k : ℤ × Fin 2 ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          (nonuniformFreqVec N r k)) =
      (fun l : nonuniformSpectrum N (-r) ↦
        expCharLp (volume.restrict (nonuniformDomain N)) l.val) ∘
          negNonuniformSpectrumEquiv hN hr := by
    ext k; rw [Function.comp_apply, expBasisLp_eq_expCharLp, negNonuniformSpectrumEquiv_apply]
  rw [hfun]
  refine ⟨hspec.orthonormal.comp (negNonuniformSpectrumEquiv hN hr)
    (negNonuniformSpectrumEquiv hN hr).injective, ?_⟩
  rw [(negNonuniformSpectrumEquiv hN hr).surjective.range_comp]
  exact hspec.dense_span.ge

/-- Positive-sign exponential system `{exp (2πi λ x)}_{λ ∈ Λ}` is orthonormal in
`L^2(nonuniformDomain N)` for `N ≥ 1` and odd `r`. -/
theorem orthonormal_expBasisLp_nonuniformDomain {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    Orthonormal ℂ
      (fun k : ℤ × Fin 2 ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          (nonuniformFreqVec N r k)) :=
  (orthonormal_and_dense_nonuniformDomain hN hr).1

/-- Completeness of `{exp (2πi λ x)}_{λ ∈ Λ}` in `L^2(nonuniformDomain N)`. -/
theorem dense_expBasisLp_nonuniformDomain {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    ⊤ ≤ (Submodule.span ℂ
      (Set.range fun k : ℤ × Fin 2 ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          (nonuniformFreqVec N r k))).topologicalClosure :=
  (orthonormal_and_dense_nonuniformDomain hN hr).2

/-- Canonical positive-sign `HilbertBasis` of `L^2(nonuniformDomain N)` indexed by `ℤ × Fin 2`. -/
def nonuniformDomainHilbertBasis {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    HilbertBasis (ℤ × Fin 2) ℂ (Lp ℂ 2 (volume.restrict (nonuniformDomain N))) :=
  HilbertBasis.mk (orthonormal_expBasisLp_nonuniformDomain hN hr)
    (dense_expBasisLp_nonuniformDomain hN hr)

@[simp] theorem nonuniformDomainHilbertBasis_apply {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    (k : ℤ × Fin 2) :
    nonuniformDomainHilbertBasis hN hr k =
      expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
        (nonuniformFreqVec N r k) := by
  rw [nonuniformDomainHilbertBasis]; exact congrFun (HilbertBasis.coe_mk _ _) k

/-- The positive-sign exponentials at `nonuniformSpectrum N r` form a `(1, 1)`-Riesz basis of
`L^2(nonuniformDomain N)`. -/
theorem isRieszBasis_expBasisLp_nonuniformDomain {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    InnerProductSpace.IsRieszBasis ℂ
      (fun k : ℤ × Fin 2 ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          (nonuniformFreqVec N r k)) 1 1 := by
  have hfun : (nonuniformDomainHilbertBasis hN hr :
      (ℤ × Fin 2) → Lp ℂ 2 (volume.restrict (nonuniformDomain N))) =
      fun k ↦ expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
        (nonuniformFreqVec N r k) :=
    funext (nonuniformDomainHilbertBasis_apply hN hr)
  exact hfun ▸ (nonuniformDomainHilbertBasis hN hr).isRieszBasis

private lemma expBasisLp_nonuniformSpectrum_comp {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    let e : nonuniformSpectrum N r ≃ ℤ × Fin 2 :=
      (Equiv.ofInjective (nonuniformFreqVec N r) (nonuniformFreqVec_injective hN hr)).symm
    (fun l : nonuniformSpectrum N r ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N) l.val) =
      (fun k : ℤ × Fin 2 ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          (nonuniformFreqVec N r k)) ∘ e := by
  intro e
  ext1 l
  have hl : (Equiv.ofInjective (nonuniformFreqVec N r)
      (nonuniformFreqVec_injective hN hr) (e l)).val = l.val :=
    congrArg Subtype.val
      ((Equiv.ofInjective (nonuniformFreqVec N r)
        (nonuniformFreqVec_injective hN hr)).apply_symm_apply ⟨l.val, l.property⟩)
  change _ = expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
    (Equiv.ofInjective (nonuniformFreqVec N r) (nonuniformFreqVec_injective hN hr) (e l)).val
  rw [hl]

/-- Orthonormality of `{exp (2πi λ x)}_{λ ∈ nonuniformSpectrum N r}` indexed as a subtype. -/
theorem orthonormal_expBasisLp_nonuniformSpectrum {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    Orthonormal ℂ
      (fun l : nonuniformSpectrum N r ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N) l.val) := by
  rw [expBasisLp_nonuniformSpectrum_comp hN hr]
  let e : nonuniformSpectrum N r ≃ ℤ × Fin 2 :=
    (Equiv.ofInjective (nonuniformFreqVec N r) (nonuniformFreqVec_injective hN hr)).symm
  exact (orthonormal_expBasisLp_nonuniformDomain hN hr).comp e e.injective

/-- Completeness of `{exp (2πi λ x)}_{λ ∈ nonuniformSpectrum N r}` indexed as a subtype. -/
theorem dense_expBasisLp_nonuniformSpectrum {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    ⊤ ≤ (Submodule.span ℂ
      (Set.range fun l : nonuniformSpectrum N r ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          l.val)).topologicalClosure := by
  rw [expBasisLp_nonuniformSpectrum_comp hN hr]
  let e : nonuniformSpectrum N r ≃ ℤ × Fin 2 :=
    (Equiv.ofInjective (nonuniformFreqVec N r) (nonuniformFreqVec_injective hN hr)).symm
  rw [e.surjective.range_comp]
  exact dense_expBasisLp_nonuniformDomain hN hr

/-- Canonical positive-sign `HilbertBasis` of `L^2(nonuniformDomain N)` indexed directly by the
subtype `nonuniformSpectrum N r`. -/
def nonuniformSpectrumHilbertBasis {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    HilbertBasis (nonuniformSpectrum N r) ℂ
      (Lp ℂ 2 (volume.restrict (nonuniformDomain N))) :=
  HilbertBasis.mk (orthonormal_expBasisLp_nonuniformSpectrum hN hr)
    (dense_expBasisLp_nonuniformSpectrum hN hr)

@[simp] theorem nonuniformSpectrumHilbertBasis_apply {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    (l : nonuniformSpectrum N r) :
    nonuniformSpectrumHilbertBasis hN hr l =
      expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N) l.val := by
  rw [nonuniformSpectrumHilbertBasis]; exact congrFun (HilbertBasis.coe_mk _ _) l

private lemma lpRealSetEquivE1_expBasisLp (N : ℕ) (u : ℝ) :
    lpRealSetEquivE1 (nonuniformDomainSet N) (nonuniformDomain N) (nonuniformDomain_def N)
        (expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ u))) =
      expFreqLp (nonuniformDomainSet N) (volume_nonuniformDomainSet_ne_top N) u := by
  refine Lp.ext ?_
  have hf := measurePreserving_realMeasEquivE1_restrict (nonuniformDomainSet N)
    (nonuniformDomain N) (nonuniformDomain_def N)
  have hc := Lp.coeFn_compMeasurePreserving
    (expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ u))) hf
  have hcomp_ae := hf.quasiMeasurePreserving.ae_eq_comp
    (coeFn_expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ u)))
  filter_upwards [hc, hcomp_ae,
    coeFn_expFreqLp (nonuniformDomainSet N) (volume_nonuniformDomainSet_ne_top N) u]
    with x hx1 hx2 hx3
  change ((Lp.compMeasurePreserving realMeasEquivE1 hf _ : ℝ → ℂ) x) = _
  rw [hx1]; simp only [Function.comp_apply] at hx2 ⊢
  rw [hx2, hx3, expBasisFun_eq_exp, expFreqFun_def, PiLp.inner_apply, Fin.sum_univ_one,
    show (realMeasEquivE1 x : EuclideanSpace ℝ (Fin 1)) 0 = x from rfl]
  simp only [RCLike.inner_apply, conj_trivial]; congr 1; push_cast; ring

private lemma expFreqLp_nonuniformDomainSet_eq {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    let e := lpRealSetEquivE1 (nonuniformDomainSet N) (nonuniformDomain N) (nonuniformDomain_def N)
    (fun k : ℤ × Fin 2 ↦ expFreqLp (nonuniformDomainSet N) (volume_nonuniformDomainSet_ne_top N)
      (nonuniformFreq N r k)) = fun k ↦ e (nonuniformDomainHilbertBasis hN hr k) :=
  funext fun k ↦ by
    rw [nonuniformDomainHilbertBasis_apply, nonuniformFreqVec_def, lpRealSetEquivE1_expBasisLp]

/-- Orthonormality of `{exp (2πi * nonuniformFreq N r k * x)}` in `L^2(nonuniformDomainSet N)`. -/
theorem orthonormal_expFreqLp_nonuniformDomainSet {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    Orthonormal ℂ (fun k : ℤ × Fin 2 ↦ expFreqLp (nonuniformDomainSet N)
      (volume_nonuniformDomainSet_ne_top N) (nonuniformFreq N r k)) := by
  let e := lpRealSetEquivE1 (nonuniformDomainSet N) (nonuniformDomain N) (nonuniformDomain_def N)
  rw [expFreqLp_nonuniformDomainSet_eq hN hr]
  exact (nonuniformDomainHilbertBasis hN hr).orthonormal.comp_linearIsometry e.toLinearIsometry

/-- Completeness of `{exp (2πi * nonuniformFreq N r k * x)}` in `L^2(nonuniformDomainSet N)`. -/
theorem dense_expFreqLp_nonuniformDomainSet {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun k : ℤ × Fin 2 ↦ expFreqLp (nonuniformDomainSet N)
      (volume_nonuniformDomainSet_ne_top N) (nonuniformFreq N r k))).topologicalClosure := by
  let e := lpRealSetEquivE1 (nonuniformDomainSet N) (nonuniformDomain N) (nonuniformDomain_def N)
  rw [expFreqLp_nonuniformDomainSet_eq hN hr]
  exact hilbertBasis_map_dense e (nonuniformDomainHilbertBasis hN hr)

/-- Canonical positive-sign `HilbertBasis` of `L^2(nonuniformDomainSet N)` directly on `ℝ`,
sending `k ↦ (x ↦ exp (2πi * nonuniformFreq N r k * x))`. -/
def nonuniformDomainSetHilbertBasis {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    HilbertBasis (ℤ × Fin 2) ℂ (Lp ℂ 2 (volume.restrict (nonuniformDomainSet N))) :=
  HilbertBasis.mk (orthonormal_expFreqLp_nonuniformDomainSet hN hr)
    (dense_expFreqLp_nonuniformDomainSet hN hr)

@[simp] theorem nonuniformDomainSetHilbertBasis_apply {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    (k : ℤ × Fin 2) : nonuniformDomainSetHilbertBasis hN hr k = expFreqLp (nonuniformDomainSet N)
      (volume_nonuniformDomainSet_ne_top N) (nonuniformFreq N r k) := by
  rw [nonuniformDomainSetHilbertBasis]; exact congrFun (HilbertBasis.coe_mk _ _) k

private lemma intervalIntegral_exp_four_pi_mul_int (a : ℝ) {m : ℤ} (hm : m ≠ 0) :
    ∫ t in a..(a + 1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * ((2 * (m : ℝ)) * t)) = 0 := by
  let c : ℂ := 2 * Real.pi * Complex.I * (2 * (m : ℂ))
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm))
  have hd : ∀ t ∈ Set.uIcc a (a + 1 / 2),
      HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (2 * Real.pi * Complex.I * ((2 * (m : ℝ)) * t))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * Complex.ofRealCLM s) (c * Complex.ofRealCLM 1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have hmul : Complex.exp (c * Complex.ofRealCLM t) * (c * Complex.ofRealCLM 1) / c =
        Complex.exp (2 * Real.pi * Complex.I * ((2 * (m : ℝ)) * t)) := by
      rw [show Complex.ofRealCLM 1 = (1 : ℂ) from rfl,
        show Complex.ofRealCLM t = (t : ℂ) from rfl, mul_one, mul_div_cancel_right₀ _ hc]
      congr 1; dsimp only [c]; push_cast; ring
    exact hmul ▸ hlin.cexp.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a (a + 1 / 2))]
  have hper : Complex.exp (c * ((a + 1 / 2 : ℝ) : ℂ)) = Complex.exp (c * (a : ℂ)) := by
    rw [show c * ((a + 1 / 2 : ℝ) : ℂ) =
        c * (a : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by dsimp only [c]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper, sub_self]

private lemma two_mul_N_sub_nonuniformFreq_eq_two_mul_int {N : ℕ} (hN : 0 < N) {r : ℤ}
    (hr : Odd r) {k₁ k₂ : ℤ × Fin 2} (hne : k₁ ≠ k₂) :
    ∃ m : ℤ, m ≠ 0 ∧
      2 * (N : ℝ) * (nonuniformFreq N r k₂ - nonuniformFreq N r k₁) = 2 * (m : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNr : (N : ℝ) * ((r : ℝ) / N) = (r : ℝ) := mul_div_cancel₀ _ hN0
  rcases k₁ with ⟨l₁, b₁⟩; rcases k₂ with ⟨l₂, b₂⟩
  rw [nonuniformFreq_def, nonuniformFreq_def]; dsimp only
  by_cases hb₂ : b₂ = 0 <;> by_cases hb₁ : b₁ = 0
  · simp only [hb₂, hb₁, ↓reduceIte]
    have hl : l₁ ≠ l₂ := fun h ↦ hne (Prod.ext h (hb₁.trans hb₂.symm))
    refine ⟨2 * (N : ℤ) * (l₂ - l₁), mul_ne_zero (mul_ne_zero two_ne_zero
      (Int.natCast_ne_zero.mpr hN.ne')) (sub_ne_zero.mpr hl.symm), ?_⟩
    push_cast; ring
  · simp only [hb₂, hb₁, ↓reduceIte]
    refine ⟨-r + 2 * (N : ℤ) * (l₂ - l₁), fun h0 ↦
      (Int.not_even_iff_odd.mpr hr) ⟨(N : ℤ) * (l₂ - l₁), by linarith⟩, ?_⟩
    push_cast; rw [mul_sub, mul_add, mul_assoc (2 : ℝ) (N : ℝ) ((r : ℝ) / N), hNr]; ring
  · simp only [hb₂, hb₁, ↓reduceIte]
    refine ⟨r + 2 * (N : ℤ) * (l₂ - l₁), fun h0 ↦
      (Int.not_even_iff_odd.mpr hr) ⟨-(N : ℤ) * (l₂ - l₁), by linarith⟩, ?_⟩
    push_cast; rw [mul_sub, mul_add, mul_assoc (2 : ℝ) (N : ℝ) ((r : ℝ) / N), hNr]; ring
  · simp only [hb₂, hb₁, ↓reduceIte]
    have hl : l₁ ≠ l₂ := fun h ↦ hne (Prod.ext h
      ((fin2_eq_one_of_ne_zero hb₁).trans (fin2_eq_one_of_ne_zero hb₂).symm))
    refine ⟨2 * (N : ℤ) * (l₂ - l₁), mul_ne_zero (mul_ne_zero two_ne_zero
      (Int.natCast_ne_zero.mpr hN.ne')) (sub_ne_zero.mpr hl.symm), ?_⟩
    push_cast; ring

/-- Orthonormality of the dilated nonuniform exponential family `{e^{4πi N λ x}}_{λ ∈ Λ}` in
`L^2(nonuniformDomainSet N)` (`ℝ` carrier). -/
theorem orthonormal_expFreqLp_dilated_nonuniformDomainSet {N : ℕ} (hN : 0 < N) {r : ℤ}
    (hr : Odd r) :
    Orthonormal ℂ
      (fun k : ℤ × Fin 2 ↦
        expFreqLp (nonuniformDomainSet N) (volume_nonuniformDomainSet_ne_top N)
          (2 * (N : ℝ) * nonuniformFreq N r k)) := by
  rw [orthonormal_iff_ite]; intro k₁ k₂
  split_ifs with h
  · subst h; rw [inner_expFreqLp_eq_integral, sub_self]
    have hfun : (fun x : ℝ ↦ expFreqFun 0 x) = fun _ ↦ (1 : ℂ) := by
      ext x; simp [expFreqFun_def]
    rw [hfun, setIntegral_const, Measure.real_def, volume_nonuniformDomainSet hN,
      ENNReal.toReal_one, Complex.real_smul, Complex.ofReal_one, mul_one]
  · rw [inner_expFreqLp_eq_integral]
    obtain ⟨m, hm, hm_eq⟩ := two_mul_N_sub_nonuniformFreq_eq_two_mul_int hN hr h
    have hint1 : IntegrableOn (expFreqFun (2 * (m : ℝ))) (Set.Ico (0 : ℝ) (1 / 2)) volume :=
      (continuous_expFreqFun _).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hint2 : IntegrableOn (expFreqFun (2 * (m : ℝ)))
        (Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2)) volume :=
      (continuous_expFreqFun _).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    rw [← mul_sub, hm_eq, nonuniformDomainSet_def,
      setIntegral_union (disjoint_nonuniformDomainSet_pieces hN) measurableSet_Ico hint1 hint2,
      setIntegral_congr_set Ico_ae_eq_Ioc, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← intervalIntegral.integral_of_le (by linarith : (N : ℝ) / 2 ≤ ((N : ℝ) + 1) / 2)]
    have hrew : (fun x : ℝ ↦ expFreqFun (2 * (m : ℝ)) x) =
        fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((2 * (m : ℝ)) * (x : ℂ))) :=
      funext fun x ↦ by rw [expFreqFun_def]; push_cast; rfl
    rw [hrew]
    have h0 := intervalIntegral_exp_four_pi_mul_int 0 hm; rw [zero_add] at h0
    have h1 := intervalIntegral_exp_four_pi_mul_int ((N : ℝ) / 2) hm
    rw [show (N : ℝ) / 2 + 1 / 2 = ((N : ℝ) + 1) / 2 by ring] at h1
    rw [h0, h1, add_zero]

/-- Orthonormality of the dilated nonuniform exponential family `{e^{4πi N λ x}}_{λ ∈ Λ}` in
`L^2(nonuniformDomain N)` (`EuclideanSpace ℝ (Fin 1)` carrier). -/
theorem orthonormal_expBasisLp_dilated_nonuniformDomain {N : ℕ} (hN : 0 < N) {r : ℤ}
    (hr : Odd r) :
    Orthonormal ℂ
      (fun k : ℤ × Fin 2 ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          ((2 * (N : ℝ)) • nonuniformFreqVec N r k)) := by
  have heq : (fun k : ℤ × Fin 2 ↦
        expBasisLp (nonuniformDomain N) (volume_nonuniformDomain_ne_top N)
          ((2 * (N : ℝ)) • nonuniformFreqVec N r k)) =
      fun k : ℤ × Fin 2 ↦
        (lpRealSetEquivE1 (nonuniformDomainSet N) (nonuniformDomain N)
          (nonuniformDomain_def N)).symm
          (expFreqLp (nonuniformDomainSet N) (volume_nonuniformDomainSet_ne_top N)
            (2 * (N : ℝ) * nonuniformFreq N r k)) := by
    ext k
    have hvec : (2 * (N : ℝ)) • nonuniformFreqVec N r k =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (N : ℝ) * nonuniformFreq N r k) := by
      ext i; rw [PiLp.smul_apply, nonuniformFreqVec_apply, smul_eq_mul]
    rw [hvec, ← lpRealSetEquivE1_expBasisLp N (2 * (N : ℝ) * nonuniformFreq N r k),
      LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact (orthonormal_expFreqLp_dilated_nonuniformDomainSet hN hr).comp_linearIsometry
    (lpRealSetEquivE1 (nonuniformDomainSet N) (nonuniformDomain N)
      (nonuniformDomain_def N)).symm.toLinearIsometry

end GabardoNashed

end MeasureTheory
