module

public import PaperLib.Analysis.Gabor.FractionalFourier
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Gabor Analysis: Shift-Invariant Riesz Bases and Canonical Dual Generators

Periodization characterization of Riesz sequences and Riesz bases of integer lattice translates
`{T_{β n} h}_{n ∈ ℤ}` in `L²(ℝ, ℂ)`, construction of the canonical biorthogonal dual generator
`h̃` via its Fourier multiplier `𝓕 h̃ = β 𝓕 h / Ψ_β`, biorthogonality, and unconditional
shift-invariant `L²` expansions, together with a concrete Gaussian shift-space witness.

## Main declarations

- Periodization functional (`Gabor`): `periodizationPsi`, `periodizationPsi_def`,
  `periodizationPsi_apply`, `periodizationPsi_nonneg`, `periodizationPsi_add_inv`,
  `lpPeriodizationPsi`, `lpPeriodizationPsi_def`, `lpPeriodizationPsi_apply`,
  `lpPeriodizationPsi_nonneg`, `lpPeriodizationPsi_add_inv`,
  `lpPeriodizationPsi_ae_eq_periodizationPsi`.
- Subspace shift basis & Riesz characterization (`Gabor`): `shiftBasisLp`, `shiftBasisLp_def`,
  `shiftBasisLp_apply`, `isRieszSequence_translateLp_iff_periodization_bounds`,
  `isRieszBasis_shiftBasisLp_of_periodization_bounds`,
  `isRieszBasis_shiftBasisLp_iff_periodization_bounds`.
- Canonical dual generator (`Gabor`): `dualMultiplier`, `dualMultiplier_def`,
  `dualMultiplier_apply`, `lpDualMultiplier`, `lpDualMultiplier_def`, `lpDualMultiplier_apply`,
  `memLp_two_lpDualMultiplier`, `dualGeneratorLp`, `fourierTransform_dualGeneratorLp`,
  `fourierTransform_dualGeneratorLp_ae_eq_dualMultiplier`,
  `dualGeneratorLp_mem_shiftInvariantSubspaceLp`,
  `translateLp_dualGeneratorLp_mem_shiftInvariantSubspaceLp`,
  `inner_translateLp_dualGeneratorLp_eq_ite`, `hasSum_translateLp_dualGeneratorLp`,
  `hasSum_dualGeneratorLp_translateLp`.
- Witness (`Gabor`): `exists_isRieszBasis_shiftBasisLp_gaussianWindowLp`.

## References

* Cheng Cheng, Baixiang Wu, Jun Xian, *Stable phase retrieval from short-time linear canonical
  transforms of signals in Gaussian shift-invariant spaces*, arXiv:2605.07842 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Periodization functionals -/

/-- Spectral periodization `Ψ_β(t) = ∑' n : ℤ, ‖𝓕 h (t + n / β)‖²` for `h : ℝ → ℂ`. -/
def periodizationPsi (h : ℝ → ℂ) (β t : ℝ) : ℝ :=
  ∑' n : ℤ, ‖𝓕 h (t + n / β)‖ ^ 2

/-- Definitional unfolding of `Gabor.periodizationPsi`. -/
theorem periodizationPsi_def (h : ℝ → ℂ) (β t : ℝ) :
    periodizationPsi h β t = ∑' n : ℤ, ‖𝓕 h (t + n / β)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `Gabor.periodizationPsi`. -/
@[simp, grind =]
theorem periodizationPsi_apply (h : ℝ → ℂ) (β t : ℝ) :
    periodizationPsi h β t = ∑' n : ℤ, ‖𝓕 h (t + n / β)‖ ^ 2 := by rfl

/-- Nonnegativity of `Gabor.periodizationPsi`. -/
theorem periodizationPsi_nonneg (h : ℝ → ℂ) (β t : ℝ) :
    0 ≤ periodizationPsi h β t :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- Periodicity `periodizationPsi h β (t + 1 / β) = periodizationPsi h β t` for `β ≠ 0`. -/
theorem periodizationPsi_add_inv (h : ℝ → ℂ) {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    periodizationPsi h β (t + 1 / β) = periodizationPsi h β t := by
  rw [periodizationPsi_apply, periodizationPsi_apply, ← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Equiv.coe_addRight, show t + 1 / β + ((n + (-1 : ℤ) : ℤ) : ℝ) / β = t + (n : ℝ) / β by
    push_cast; field_simp [hβ]; ring]

/-- `L²`-based spectral periodization
`lpPeriodizationPsi h β t = ∑' n : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (t + n / β)‖²`. -/
def lpPeriodizationPsi (h : Lp ℂ 2 (volume : Measure ℝ)) (β t : ℝ) : ℝ :=
  ∑' n : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (t + n / β)‖ ^ 2

/-- Definitional unfolding of `Gabor.lpPeriodizationPsi`. -/
theorem lpPeriodizationPsi_def (h : Lp ℂ 2 (volume : Measure ℝ)) (β t : ℝ) :
    lpPeriodizationPsi h β t =
      ∑' n : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (t + n / β)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `Gabor.lpPeriodizationPsi`. -/
@[simp, grind =]
theorem lpPeriodizationPsi_apply (h : Lp ℂ 2 (volume : Measure ℝ)) (β t : ℝ) :
    lpPeriodizationPsi h β t =
      ∑' n : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (t + n / β)‖ ^ 2 := by rfl

/-- Nonnegativity of `Gabor.lpPeriodizationPsi`. -/
theorem lpPeriodizationPsi_nonneg (h : Lp ℂ 2 (volume : Measure ℝ)) (β t : ℝ) :
    0 ≤ lpPeriodizationPsi h β t :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- Periodicity `lpPeriodizationPsi h β (t + 1 / β) = lpPeriodizationPsi h β t` for `β ≠ 0`. -/
theorem lpPeriodizationPsi_add_inv (h : Lp ℂ 2 (volume : Measure ℝ)) {β : ℝ} (hβ : β ≠ 0)
    (t : ℝ) : lpPeriodizationPsi h β (t + 1 / β) = lpPeriodizationPsi h β t := by
  rw [lpPeriodizationPsi_apply, lpPeriodizationPsi_apply, ← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Equiv.coe_addRight, show t + 1 / β + ((n + (-1 : ℤ) : ℤ) : ℝ) / β = t + (n : ℝ) / β by
    push_cast; field_simp [hβ]; ring]

private lemma lpPeriodizationPsi_add_zsmul_inv (h : Lp ℂ 2 (volume : Measure ℝ)) {β : ℝ}
    (hβ : β ≠ 0) (k : ℤ) (t : ℝ) :
    lpPeriodizationPsi h β (t + (k : ℝ) / β) = lpPeriodizationPsi h β t := by
  rw [lpPeriodizationPsi_apply, lpPeriodizationPsi_apply, ← (Equiv.addLeft (-k)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Equiv.coe_addLeft, show t + (k : ℝ) / β + ((-k + n : ℤ) : ℝ) / β = t + (n : ℝ) / β by
    push_cast; field_simp [hβ]; ring]

/-- Almost-everywhere agreement of `Gabor.lpPeriodizationPsi` and `Gabor.periodizationPsi` for
functions in `L¹(ℝ) ∩ L²(ℝ)`. -/
theorem lpPeriodizationPsi_ae_eq_periodizationPsi {hFun : ℝ → ℂ} (hh1 : Integrable hFun volume)
    (hh2 : MemLp hFun 2 volume) (β : ℝ) :
    lpPeriodizationPsi (hh2.toLp hFun) β =ᵐ[volume] periodizationPsi hFun β := by
  have hae : ((Lp.fourierTransformₗᵢ ℝ ℂ (hh2.toLp hFun) : Lp ℂ 2 (volume : Measure ℝ)) :
      ℝ → ℂ) =ᵐ[volume] 𝓕 hFun := hh1.coeFn_fourier_toLp hh2
  have hshift : ∀ n : ℤ, ∀ᵐ γ ∂volume,
      ((Lp.fourierTransformₗᵢ ℝ ℂ (hh2.toLp hFun) : Lp ℂ 2 (volume : Measure ℝ)) :
        ℝ → ℂ) (γ + n / β) = 𝓕 hFun (γ + n / β) :=
    fun n ↦ (measurePreserving_add_right volume (n / β)).quasiMeasurePreserving.ae hae
  filter_upwards [ae_all_iff.mpr hshift] with γ hγ
  rw [lpPeriodizationPsi_apply, periodizationPsi_apply]
  exact tsum_congr fun n ↦ by rw [hγ n]

/-! ### Subspace shift basis and Plancherel periodization bridge -/

/-- Canonical shift sequence `n ↦ translateLp (s * n) u` viewed inside the closed shift-invariant
subspace `Gabor.shiftInvariantSubspaceLp s u`. -/
def shiftBasisLp (s : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    shiftInvariantSubspaceLp s u :=
  ⟨translateLp (s * n) u, translateLp_mem_shiftInvariantSubspaceLp s u n⟩

/-- Definitional unfolding of `Gabor.shiftBasisLp`. -/
theorem shiftBasisLp_def (s : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    shiftBasisLp s u =
      fun n : ℤ ↦ ⟨translateLp (s * n) u, translateLp_mem_shiftInvariantSubspaceLp s u n⟩ := by
  rfl

/-- Coercion formula `(shiftBasisLp s u n : Lp ℂ 2 volume) = translateLp (s * n) u`. -/
@[simp, grind =]
theorem shiftBasisLp_apply (s : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    (shiftBasisLp s u n : Lp ℂ 2 (volume : Measure ℝ)) = translateLp (s * n) u := by rfl

private lemma iUnion_Ico_int_mul {p : ℝ} (hp : 0 < p) :
    (⋃ k : ℤ, Set.Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p)) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
  refine ⟨⌊x / p⌋, (le_div_iff₀ hp).mp (Int.floor_le (x / p)), ?_⟩
  rw [Int.cast_add, Int.cast_one]
  exact (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))

private lemma pairwise_disjoint_Ico_int_mul {p : ℝ} (hp : 0 < p) :
    Pairwise fun k l : ℤ ↦
      Disjoint (Set.Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p))
        (Set.Ico ((l : ℝ) * p) (((l + 1 : ℤ) : ℝ) * p)) := by
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    have : ((k + 1 : ℤ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ l)
    linarith [hx1.2, hx2.1, mul_le_mul_of_nonneg_right this hp.le]
  · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    have : ((l + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : l + 1 ≤ k)
    linarith [hx1.1, hx2.2, mul_le_mul_of_nonneg_right this hp.le]

private lemma addCircle_coe_add_zsmul {p : ℝ} (γ : ℝ) (k : ℤ) :
    ((γ + (k : ℝ) * p : ℝ) : AddCircle p) = (γ : AddCircle p) := by
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

private lemma mem_Ico_add_mul_iff {p : ℝ} (n : ℤ) (γ : ℝ) :
    γ + (n : ℝ) * p ∈ Set.Ico ((n : ℝ) * p) (((n + 1 : ℤ) : ℝ) * p) ↔ γ ∈ Set.Ico (0 : ℝ) p := by
  simp only [mem_Ico, Int.cast_add, Int.cast_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith⟩⟩

private lemma integral_Ico_shift_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (f : ℝ → E) (n : ℤ) :
    (∫ γ in Set.Ico (0 : ℝ) p, f (γ + (n : ℝ) * p) ∂volume) =
      ∫ γ in Set.Ico ((n : ℝ) * p) (((n + 1 : ℤ) : ℝ) * p), f γ ∂volume := by
  rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico]
  conv_rhs => rw [← integral_add_right_eq_self _ ((n : ℝ) * p)]
  refine integral_congr_ae (.of_forall fun γ ↦ ?_)
  dsimp only
  by_cases hγ : γ ∈ Set.Ico (0 : ℝ) p
  · rw [Set.indicator_of_mem hγ, Set.indicator_of_mem ((mem_Ico_add_mul_iff n γ).mpr hγ)]
  · rw [Set.indicator_of_notMem hγ, Set.indicator_of_notMem (mt (mem_Ico_add_mul_iff n γ).mp hγ)]

private lemma quasiMeasurePreserving_sub_Ico (k : ℤ) (p : ℝ) :
    QuasiMeasurePreserving (fun t : ℝ ↦ t - (k : ℝ) * p)
      (volume.restrict (Set.Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p)))
      (volume.restrict (Set.Ico 0 p)) := by
  have hpre_I : (fun t : ℝ ↦ t - (k : ℝ) * p) ⁻¹' Set.Ico 0 p =
      Set.Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ico, Int.cast_add, Int.cast_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith⟩⟩
  have hmp_r :=
    (measurePreserving_sub_right (volume : Measure ℝ) ((k : ℝ) * p)).restrict_preimage_emb
      (measurableEmbedding_subRight _) (Set.Ico 0 p)
  rw [hpre_I] at hmp_r
  exact hmp_r.quasiMeasurePreserving

private lemma fourierTransform_translateLp_sum (s : Finset ℤ) (c : ℤ → ℂ) {β : ℝ}
    (hβ : 0 < β) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (∑ n ∈ s, c n • translateLp (β * n) h)) : ℝ → ℂ) =ᵐ[volume]
      fun γ ↦ (∑ n ∈ s, c n * AddCircle.fourier (T := 1 / β) (-n) (γ : AddCircle (1 / β))) *
        (Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) γ := by
  let Φ := Lp.fourierTransformₗᵢ ℝ ℂ
  have hsum : Φ (∑ n ∈ s, c n • translateLp (β * n) h) =
      ∑ n ∈ s, c n • Φ (translateLp (β * n) h) := by simp [map_sum, map_smul]
  rw [hsum]
  have hterm : ∀ᵐ γ ∂volume, ∀ n ∈ s,
      (c n • Φ (translateLp (β * n) h)) γ =
        c n * AddCircle.fourier (T := 1 / β) (-n) (γ : AddCircle (1 / β)) * (Φ h : ℝ → ℂ) γ := by
    refine (ae_ball_iff s.countable_toSet).mpr fun n _ ↦ ?_
    have htr : Φ (translateLp (β * n) h) = modulateLp (-(β * n)) (Φ h) := by
      simpa [Φ, timeFreqShiftLp_apply, modulateLp_zero] using
        fourierTransform_timeFreqShiftLp (β * n) 0 h
    filter_upwards [Lp.coeFn_smul (c n) (Φ (translateLp (β * n) h)),
      coeFn_modulateLp (-(β * n)) (Φ h)] with γ h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, htr, h2, modulateFun_apply, AddCircle.fourier_coe_apply]
    have hexp : 2 * Real.pi * Complex.I * ((-(β * n) : ℝ) : ℂ) * (γ : ℂ) =
        2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (γ : ℂ) / ((1 / β : ℝ) : ℂ) := by
      push_cast; have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'; field_simp [hβ']
    rw [hexp]; ring
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun n ↦ c n • Φ (translateLp (β * n) h)),
    hterm] with γ h1 h2
  rw [h1, Finset.sum_mul]; exact Finset.sum_congr rfl fun n hn ↦ h2 n hn

private lemma periodize_ennreal_lintegral {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ≥0∞}
    (hg_per : ∀ γ (k : ℤ), g (γ + k * p) = g γ)
    {hhat : ℝ → ℂ} (hh_meas : AEStronglyMeasurable hhat volume)
    (hg_meas : AEMeasurable g (volume.restrict (Set.Ico 0 p))) :
    (∫⁻ γ : ℝ, g γ * ‖hhat γ‖ₑ ^ 2 ∂volume) =
      ∫⁻ γ in Set.Ico 0 p, g γ * (∑' k : ℤ, ‖hhat (γ + k * p)‖ₑ ^ 2) ∂volume := by
  rw [← setLIntegral_univ, ← iUnion_Ico_int_mul hp,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) (pairwise_disjoint_Ico_int_mul hp)]
  have hshift (k : ℤ) :
      ∫⁻ γ in Set.Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p), g γ * ‖hhat γ‖ₑ ^ 2 ∂volume =
        ∫⁻ γ in Set.Ico 0 p, g γ * ‖hhat (γ + k * p)‖ₑ ^ 2 ∂volume := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
    conv_lhs => rw [← lintegral_add_right_eq_self _ ((k : ℝ) * p)]
    refine lintegral_congr_ae (.of_forall fun γ ↦ ?_); dsimp only
    by_cases hγ : γ ∈ Set.Ico 0 p
    · rw [Set.indicator_of_mem hγ, Set.indicator_of_mem ((mem_Ico_add_mul_iff k γ).mpr hγ),
        hg_per γ k]
    · rw [Set.indicator_of_notMem hγ, Set.indicator_of_notMem (mt (mem_Ico_add_mul_iff k γ).mp hγ)]
  have hmeas (k : ℤ) : AEMeasurable (fun γ : ℝ ↦ g γ * ‖hhat (γ + k * p)‖ₑ ^ 2)
      (volume.restrict (Set.Ico 0 p)) :=
    hg_meas.mul ((((hh_meas.comp_measurePreserving
      (measurePreserving_add_right volume ((k : ℝ) * p))).restrict.eNorm).pow_const 2))
  simp_rw [hshift]; rw [← lintegral_tsum hmeas]
  exact lintegral_congr fun _ ↦ ENNReal.tsum_mul_left

private lemma lintegral_Ico_coe_eq_haarAddCircle {p : ℝ} [Fact (0 < p)] (φ : AddCircle p → ℝ≥0∞) :
    (∫⁻ γ in Set.Ico 0 p, φ (γ : AddCircle p) ∂volume) =
      ENNReal.ofReal p * ∫⁻ θ : AddCircle p, φ θ ∂AddCircle.haarAddCircle := by
  have hemb : MeasurableEmbedding (fun θ : AddCircle p ↦ (AddCircle.equivIco p 0 θ : ℝ)) :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ico).comp
      (AddCircle.measurableEquivIco p 0).measurableEmbedding
  have hm_map : (volume : Measure (AddCircle p)).map (fun θ ↦ (AddCircle.equivIco p 0 θ : ℝ)) =
      volume.restrict (Set.Ico 0 p) := by
    simpa only [zero_add] using AddCircle.map_coe_equivIco_volume (T := p) 0
  have hmap_int := hemb.lintegral_map (μ := (volume : Measure (AddCircle p)))
    (fun x : ℝ ↦ φ (x : AddCircle p))
  rw [hm_map] at hmap_int
  have hcomp : (fun θ : AddCircle p ↦ φ ((AddCircle.equivIco p 0 θ : ℝ) : AddCircle p)) = φ :=
    funext fun θ ↦ congrArg φ AddCircle.coe_equivIco
  change ∫⁻ x in Set.Ico 0 p, φ (x : AddCircle p) ∂volume = _
  rw [hmap_int, hcomp, AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_enorm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf, eLpNorm']
  simp only [ENNReal.toReal_ofNat, one_div]
  have hpow : (∫⁻ x : α, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂μ :=
    lintegral_congr fun x ↦ ENNReal.rpow_two ‖f x‖ₑ
  rw [hpow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]

private lemma ofReal_norm_sq_eq_lintegral_enorm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (u : Lp ℂ 2 μ) {f : α → ℂ} (hf_meas : AEStronglyMeasurable f μ)
    (hae : (u : α → ℂ) =ᵐ[μ] f) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [ENNReal.ofReal_pow (norm_nonneg u), ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hae,
    lintegral_enorm_sq_eq_eLpNorm_sq hf_meas]

private lemma lintegral_lpPeriodizationPsi_Ico_lt_top (h : Lp ℂ 2 (volume : Measure ℝ))
    {β : ℝ} (hβ : 0 < β) :
    (∫⁻ γ in Set.Ico 0 (1 / β),
      ∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2 ∂volume) =
      ENNReal.ofReal (‖h‖ ^ 2) := by
  let Φ := Lp.fourierTransformₗᵢ ℝ ℂ
  have hlhs : ENNReal.ofReal (‖h‖ ^ 2) = ∫⁻ γ : ℝ, ‖(Φ h : ℝ → ℂ) γ‖ₑ ^ 2 ∂volume := by
    rw [← Φ.norm_map h]
    exact ofReal_norm_sq_eq_lintegral_enorm_sq (Φ h) (Lp.aestronglyMeasurable (Φ h)) .rfl
  have hper := periodize_ennreal_lintegral (one_div_pos.mpr hβ) (g := fun _ ↦ (1 : ℝ≥0∞))
    (fun _ _ ↦ rfl) (Lp.aestronglyMeasurable (Φ h)) aemeasurable_const
  simp only [one_mul, show ∀ k : ℤ, (k : ℝ) * (1 / β) = (k : ℝ) / β from fun _ ↦ by ring] at hper
  exact hper.symm.trans hlhs.symm

private lemma ae_summable_lpPeriodizationPsi (h : Lp ℂ 2 (volume : Measure ℝ))
    {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ γ ∂(volume.restrict (Set.Ico 0 (1 / β))),
      (Summable fun k : ℤ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (γ + k / β)‖ ^ 2) ∧
      (∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) =
        ENNReal.ofReal (lpPeriodizationPsi h β γ) := by
  let hhat := Lp.fourierTransformₗᵢ ℝ ℂ h
  have hmeas : AEMeasurable (fun γ ↦ ∑' k : ℤ, ‖(hhat : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2)
      (volume.restrict (Set.Ico 0 (1 / β))) :=
    AEMeasurable.tsum fun k ↦ (((Lp.aestronglyMeasurable hhat).comp_measurePreserving
      (measurePreserving_add_right volume ((k : ℝ) / β))).restrict.eNorm).pow_const 2
  have hfin := ae_lt_top' hmeas
    ((lintegral_lpPeriodizationPsi_Ico_lt_top h hβ).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hfin] with γ hγ
  have hnn : Summable fun k : ℤ ↦ ‖(hhat : ℝ → ℂ) (γ + k / β)‖₊ ^ 2 :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp
      (by simpa [eNorm_eq_nnNorm, ENNReal.coe_pow] using hγ.ne)
  have hsum : Summable fun k : ℤ ↦ ‖(hhat : ℝ → ℂ) (γ + k / β)‖ ^ 2 := by
    simpa using (NNReal.summable_coe.mpr hnn)
  refine ⟨hsum, ?_⟩
  rw [lpPeriodizationPsi_apply, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
  exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma norm_finset_sum_translateLp_sq_eq (h : Lp ℂ 2 (volume : Measure ℝ))
    {β : ℝ} (hβ : 0 < β) (s : Finset ℤ) (c : ℤ → ℂ) :
    let P : C(AddCircle (1 / β), ℂ) := ∑ n ∈ s, c n • AddCircle.fourier (T := 1 / β) (-n)
    ENNReal.ofReal (‖∑ n ∈ s, c n • translateLp (β * n) h‖ ^ 2) =
      ∫⁻ γ in Set.Ico 0 (1 / β), ‖P (γ : AddCircle (1 / β))‖ₑ ^ 2 *
        (∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) ∂volume := by
  intro P; let Φ := Lp.fourierTransformₗᵢ ℝ ℂ; let hhat := Φ h
  let F := ∑ n ∈ s, c n • translateLp (β * n) h
  have hF_hat : (⇑(Φ F) : ℝ → ℂ) =ᵐ[volume] fun γ ↦ P (γ : AddCircle (1 / β)) * hhat γ := by
    filter_upwards [fourierTransform_translateLp_sum s c hβ h] with γ hγ
    simpa [F, Φ, hhat, P, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using hγ
  have hP_cont : Continuous (fun γ : ℝ ↦ P (γ : AddCircle (1 / β))) :=
    P.continuous.comp (AddCircle.continuous_mk' (1 / β))
  have hnorm_F : ENNReal.ofReal (‖F‖ ^ 2) =
      ∫⁻ γ : ℝ, ‖P (γ : AddCircle (1 / β))‖ₑ ^ 2 * ‖hhat γ‖ₑ ^ 2 ∂volume := by
    rw [← Φ.norm_map F, ofReal_norm_sq_eq_lintegral_enorm_sq (Φ F)
      (hP_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable hhat)) hF_hat]
    exact lintegral_congr fun γ ↦ by simp only [Pi.mul_apply, eNorm_mul, mul_pow]
  have hper_int := periodize_ennreal_lintegral (one_div_pos.mpr hβ)
    (g := fun γ : ℝ ↦ ‖P (γ : AddCircle (1 / β))‖ₑ ^ 2)
    (fun γ k ↦ by rw [addCircle_coe_add_zsmul]) (Lp.aestronglyMeasurable hhat)
    ((hP_cont.eNorm.measurable.pow_const 2).aemeasurable).restrict
  simpa only [F, show ∀ k : ℤ, (k : ℝ) * (1 / β) = (k : ℝ) / β from fun _ ↦ by ring] using
    hnorm_F.trans hper_int

private lemma trigPoly_norm_sq_Ico_eq {p : ℝ} [Fact (0 < p)] (s : Finset ℤ) (c : ℤ → ℂ) :
    let P : C(AddCircle p, ℂ) := ∑ n ∈ s, c n • AddCircle.fourier (T := p) (-n)
    ∫⁻ γ in Set.Ico 0 p, ‖P (γ : AddCircle p)‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (p * ∑ n ∈ s, ‖c n‖ ^ 2) := by
  intro P; have hp : 0 < p := Fact.out
  have hLp : ContinuousMap.toLp 2 (@AddCircle.haarAddCircle p _) ℂ P =
      ∑ n ∈ s, c n • @AddCircle.fourierLp p _ 2 _ (-n) := by
    simp [P, map_sum, map_smul, AddCircle.fourierLp]
  have hnorm_P : ‖ContinuousMap.toLp 2 (@AddCircle.haarAddCircle p _) ℂ P‖ ^ 2 =
      ∑ n ∈ s, ‖c n‖ ^ 2 := by
    rw [hLp]
    have horth : Orthonormal ℂ (fun n : ℤ ↦ @AddCircle.fourierLp p _ 2 _ (-n)) :=
      (AddCircle.orthonormal_fourier (T := p)).comp _ (Equiv.neg ℤ).injective
    simpa [LinearIsometry.toSpanSingleton_apply] using horth.orthogonalFamily.norm_sum c s
  have hhaar : ∫⁻ θ : AddCircle p, ‖P θ‖ₑ ^ 2 ∂AddCircle.haarAddCircle =
      ENNReal.ofReal (∑ n ∈ s, ‖c n‖ ^ 2) := by
    rw [← hnorm_P]
    exact (ofReal_norm_sq_eq_lintegral_enorm_sq
      (ContinuousMap.toLp 2 (@AddCircle.haarAddCircle p _) ℂ P)
      P.continuous.aestronglyMeasurable (ContinuousMap.coeFn_toLp _ P)).symm
  rw [lintegral_Ico_coe_eq_haarAddCircle (fun θ : AddCircle p ↦ ‖P θ‖ₑ ^ 2), hhaar,
    ← ENNReal.ofReal_mul hp.le]

private lemma integrableOn_lpPeriodizationPsi_Ico (h : Lp ℂ 2 (volume : Measure ℝ))
    {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (lpPeriodizationPsi h β) (Set.Ico 0 (1 / β)) volume := by
  let hhat := Lp.fourierTransformₗᵢ ℝ ℂ h
  have hmeas : AEStronglyMeasurable (lpPeriodizationPsi h β)
      (volume.restrict (Set.Ico 0 (1 / β))) := by
    have henn : AEMeasurable (fun γ ↦ ∑' k : ℤ, ‖(hhat : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2)
        (volume.restrict (Set.Ico 0 (1 / β))) :=
      AEMeasurable.tsum fun k ↦ (((Lp.aestronglyMeasurable hhat).comp_measurePreserving
        (measurePreserving_add_right volume ((k : ℝ) / β))).restrict.eNorm).pow_const 2
    refine (henn.ennreal_toReal.aestronglyMeasurable).congr ?_
    filter_upwards [ae_summable_lpPeriodizationPsi h hβ] with γ hγ
    rw [hγ.2, ENNReal.toReal_ofReal (lpPeriodizationPsi_nonneg h β γ)]
  refine ⟨hmeas, ?_⟩; rw [HasFiniteIntegral]
  have hlin : ∫⁻ γ in Set.Ico 0 (1 / β), ‖lpPeriodizationPsi h β γ‖ₑ ∂volume =
      ∫⁻ γ in Set.Ico 0 (1 / β), ∑' k : ℤ, ‖(hhat : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2 ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_summable_lpPeriodizationPsi h hβ] with γ hγ
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (lpPeriodizationPsi_nonneg h β γ), hγ.2]
  rw [hlin, lintegral_lpPeriodizationPsi_Ico_lt_top h hβ]; exact ENNReal.ofReal_lt_top

private lemma tendsto_periodization_pair_integrals
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β : ℝ} (hβ : 0 < β) (C : ℝ)
    (g : ℕ → C(AddCircle (1 / β), ℂ)) (hg_bound : ∀ k θ, ‖g k θ‖ ≤ C) {lim : ℝ → ℝ}
    (hg_pt : ∀ᵐ γ : ℝ ∂(volume.restrict (Set.Ico 0 (1 / β))),
      Tendsto (fun k : ℕ ↦ ‖g k (γ : AddCircle (1 / β))‖ ^ 2) atTop (𝓝 (lim γ))) :
    Tendsto (fun k : ℕ ↦ ∫ γ in Set.Ico 0 (1 / β), ‖g k (γ : AddCircle (1 / β))‖ ^ 2 ∂volume)
        atTop (𝓝 (∫ γ in Set.Ico 0 (1 / β), lim γ ∂volume)) ∧
      Tendsto (fun k : ℕ ↦ ∫ γ in Set.Ico 0 (1 / β),
          ‖g k (γ : AddCircle (1 / β))‖ ^ 2 * lpPeriodizationPsi h β γ ∂volume)
        atTop (𝓝 (∫ γ in Set.Ico 0 (1 / β), lim γ * lpPeriodizationPsi h β γ ∂volume)) := by
  have hm (k : ℕ) : AEStronglyMeasurable (fun γ : ℝ ↦ ‖g k (γ : AddCircle (1 / β))‖ ^ 2)
      (volume.restrict (Set.Ico 0 (1 / β))) :=
    ((g k).continuous.comp (AddCircle.continuous_mk' (1 / β))).norm.pow 2 |>.aestronglyMeasurable
  have hsq_le k (γ : ℝ) : ‖g k (γ : AddCircle (1 / β))‖ ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hg_bound k _) 2
  refine ⟨tendsto_integral_of_dominated_convergence (fun _ ↦ C ^ 2) hm
      (integrableOn_const (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_lt_top.ne))
      (fun k ↦ ae_of_all _ fun γ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le k γ)
      hg_pt,
    tendsto_integral_of_dominated_convergence (fun γ ↦ C ^ 2 * lpPeriodizationPsi h β γ)
      (fun k ↦ (hm k).mul (integrableOn_lpPeriodizationPsi_Ico h hβ).aestronglyMeasurable)
      ((integrableOn_lpPeriodizationPsi_Ico h hβ).const_mul (C ^ 2))
      (fun k ↦ ae_of_all _ fun γ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (lpPeriodizationPsi_nonneg h β γ))]
        exact mul_le_mul_of_nonneg_right (hsq_le k γ) (lpPeriodizationPsi_nonneg h β γ))
      (hg_pt.mono fun _ hγ ↦ hγ.mul tendsto_const_nhds)⟩

private lemma integral_continuousMap_periodization_bounds
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    (hr : InnerProductSpace.IsRieszSequence ℂ (fun n : ℤ ↦ translateLp (β * n) h) A B)
    [Fact (0 < 1 / β)] (f : C(AddCircle (1 / β), ℂ)) :
    (β * A) * (∫ γ in Set.Ico 0 (1 / β), ‖f (γ : AddCircle (1 / β))‖ ^ 2 ∂volume) ≤
        (∫ γ in Set.Ico 0 (1 / β),
          ‖f (γ : AddCircle (1 / β))‖ ^ 2 * lpPeriodizationPsi h β γ ∂volume) ∧
      (∫ γ in Set.Ico 0 (1 / β),
          ‖f (γ : AddCircle (1 / β))‖ ^ 2 * lpPeriodizationPsi h β γ ∂volume) ≤
        (β * B) * (∫ γ in Set.Ico 0 (1 / β), ‖f (γ : AddCircle (1 / β))‖ ^ 2 ∂volume) := by
  have hspan_bound : ∀ g ∈ Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1 / β))),
      (β * A) * (∫ γ in Set.Ico 0 (1 / β), ‖g (γ : AddCircle (1 / β))‖ ^ 2 ∂volume) ≤
          (∫ γ in Set.Ico 0 (1 / β),
            ‖g (γ : AddCircle (1 / β))‖ ^ 2 * lpPeriodizationPsi h β γ ∂volume) ∧
        (∫ γ in Set.Ico 0 (1 / β),
            ‖g (γ : AddCircle (1 / β))‖ ^ 2 * lpPeriodizationPsi h β γ ∂volume) ≤
          (β * B) * (∫ γ in Set.Ico 0 (1 / β), ‖g (γ : AddCircle (1 / β))‖ ^ 2 ∂volume) := by
    intro g hg
    have hrng : Set.range (AddCircle.fourier (T := 1 / β)) =
        Set.range (fun n : ℤ ↦ AddCircle.fourier (T := 1 / β) (-n)) :=
      Set.ext fun u ↦ ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by simpa using hn⟩, fun ⟨n, hn⟩ ↦ ⟨-n, hn⟩⟩
    rw [hrng, Finsupp.mem_span_range_iff_exists_finsupp] at hg
    obtain ⟨c, rfl⟩ := hg
    let s := c.support
    let P : C(AddCircle (1 / β), ℂ) := ∑ n ∈ s, c n • AddCircle.fourier (T := 1 / β) (-n)
    change (β * A) * (∫ γ in Set.Ico 0 (1 / β), ‖P (γ : AddCircle (1 / β))‖ ^ 2 ∂volume) ≤ _ ∧ _
    have hF_bounds := (InnerProductSpace.isRieszSequence_iff_finset.mp hr).2.2 s c
    have hB : 0 < B := hA.trans_le hAB
    have hRHS_enn :
        ENNReal.ofReal (β * A) *
            (∫⁻ γ in Set.Ico 0 (1 / β), ‖P (γ : AddCircle (1 / β))‖ₑ ^ 2 ∂volume) ≤
          (∫⁻ γ in Set.Ico 0 (1 / β), ‖P (γ : AddCircle (1 / β))‖ₑ ^ 2 *
            (∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) ∂volume) ∧
        (∫⁻ γ in Set.Ico 0 (1 / β), ‖P (γ : AddCircle (1 / β))‖ₑ ^ 2 *
            (∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) ∂volume) ≤
          ENNReal.ofReal (β * B) *
            (∫⁻ γ in Set.Ico 0 (1 / β), ‖P (γ : AddCircle (1 / β))‖ₑ ^ 2 ∂volume) := by
      rw [← norm_finset_sum_translateLp_sq_eq h hβ s c, trigPoly_norm_sq_Ico_eq (p := 1 / β) s c,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        show (β * A) * (1 / β * ∑ n ∈ s, ‖c n‖ ^ 2) = A * ∑ n ∈ s, ‖c n‖ ^ 2 by
          field_simp [hβ.ne'],
        show (β * B) * (1 / β * ∑ n ∈ s, ‖c n‖ ^ 2) = B * ∑ n ∈ s, ‖c n‖ ^ 2 by
          field_simp [hβ.ne']]
      exact ⟨ENNReal.ofReal_le_ofReal hF_bounds.1, ENNReal.ofReal_le_ofReal hF_bounds.2⟩
    have hP_cont : Continuous fun γ : ℝ ↦ ‖P (γ : AddCircle (1 / β))‖ ^ 2 :=
      (P.continuous.comp (AddCircle.continuous_mk' (1 / β))).norm.pow 2
    have hint1 : IntegrableOn (fun γ : ℝ ↦ ‖P (γ : AddCircle (1 / β))‖ ^ 2)
        (Set.Ico 0 (1 / β)) volume := hP_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hint2 : IntegrableOn
        (fun γ : ℝ ↦ ‖P (γ : AddCircle (1 / β))‖ ^ 2 * lpPeriodizationPsi h β γ)
        (Set.Ico 0 (1 / β)) volume :=
      (integrableOn_lpPeriodizationPsi_Ico h hβ).bdd_mul hP_cont.aestronglyMeasurable
        (ae_of_all _ fun γ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm P _) 2)
    have hl1 : ENNReal.ofReal (∫ γ in Set.Ico 0 (1 / β), ‖P (γ : AddCircle (1 / β))‖ ^ 2 ∂volume) =
        ∫⁻ γ in Set.Ico 0 (1 / β), ‖P (γ : AddCircle (1 / β))‖ₑ ^ 2 ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hl2 : ENNReal.ofReal (∫ γ in Set.Ico 0 (1 / β),
          ‖P (γ : AddCircle (1 / β))‖ ^ 2 * lpPeriodizationPsi h β γ ∂volume) =
        ∫⁻ γ in Set.Ico 0 (1 / β), ‖P (γ : AddCircle (1 / β))‖ₑ ^ 2 *
          (∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun γ ↦
        mul_nonneg (sq_nonneg _) (lpPeriodizationPsi_nonneg h β γ))]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_summable_lpPeriodizationPsi h hβ] with γ hγ
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hγ.2]
    rw [← hl1, ← hl2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      at hRHS_enn
    exact ⟨(ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (lpPeriodizationPsi_nonneg h β _))).mp hRHS_enn.1,
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hRHS_enn.2⟩
  have hf_mem :
      f ∈ (Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1 / β)))).topologicalClosure :=
    AddCircle.span_fourier_closure_eq_top (T := 1 / β) |>.symm ▸ Submodule.mem_top
  have hseq : ∀ k : ℕ, ∃ g : C(AddCircle (1 / β), ℂ),
      g ∈ Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1 / β))) ∧
        dist g f < min 1 (1 / ((k : ℝ) + 1)) := fun k ↦ by
    obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp hf_mem
      (min 1 (1 / ((k : ℝ) + 1))) (lt_min one_pos (by positivity))
    exact ⟨g, hg_mem, dist_comm f g ▸ hg_dist⟩
  choose g hg_mem hg_dist using hseq
  have hgk_bound (k : ℕ) (θ : AddCircle (1 / β)) : ‖g k θ‖ ≤ ‖f‖ + 1 := by
    have := norm_sub_norm_le (g k) f; rw [← dist_eq_norm] at this
    linarith [ContinuousMap.norm_coe_le_norm (g k) θ, (hg_dist k).trans_le (min_le_left _ _)]
  have hgk_tend : Tendsto g atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hg_dist k).trans_le ((min_le_right _ _).trans ?_)⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (show (N : ℝ) + 1 ≤ (k : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le
  obtain ⟨htend1, htend2⟩ := tendsto_periodization_pair_integrals hβ (‖f‖ + 1) g hgk_bound
    (lim := fun γ : ℝ ↦ ‖f (γ : AddCircle (1 / β))‖ ^ 2) (ae_of_all _ fun γ ↦
      (((continuous_eval_const (γ : AddCircle (1 / β))).continuousAt.tendsto.comp
        hgk_tend).norm).pow 2)
  exact ⟨le_of_tendsto_of_tendsto (htend1.const_mul _) htend2
      (Eventually.of_forall fun k ↦ (hspan_bound (g k) (hg_mem k)).1),
    le_of_tendsto_of_tendsto htend2 (htend1.const_mul _)
      (Eventually.of_forall fun k ↦ (hspan_bound (g k) (hg_mem k)).2)⟩

private lemma setIntegral_Ico_periodization_bounds
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    (hr : InnerProductSpace.IsRieszSequence ℂ (fun n : ℤ ↦ translateLp (β * n) h) A B)
    [Fact (0 < 1 / β)] {S : Set ℝ} (hS : MeasurableSet S) (hSI : S ⊆ Set.Ico 0 (1 / β)) :
    (β * A) * volume.real S ≤ ∫ γ in S, lpPeriodizationPsi h β γ ∂volume ∧
      ∫ γ in S, lpPeriodizationPsi h β γ ∂volume ≤ (β * B) * volume.real S := by
  let e := AddCircle.equivIco (1 / β) 0
  let E : Set (AddCircle (1 / β)) := e ⁻¹' {y : Set.Ico (0 : ℝ) (0 + 1 / β) | (y : ℝ) ∈ S}
  have hE : MeasurableSet E := (AddCircle.measurableEquivIco (1 / β) 0).measurable
    (measurable_subtypeVal hS)
  have hES : ∀ γ ∈ Set.Ico 0 (1 / β), ((γ : AddCircle (1 / β)) ∈ E ↔ γ ∈ S) := fun γ hγ ↦ by
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, e]
    rw [AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using hγ)]
  let indLp : Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _) :=
    indicatorConstLp 2 hE (measure_ne_top _ E) (1 : ℂ)
  have hdense : DenseRange (ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (1 / β) _) ℂ) :=
    ContinuousMap.toLp_denseRange ℂ (@AddCircle.haarAddCircle (1 / β) _) ℂ (by norm_num)
  have hseq : ∀ k : ℕ, ∃ u : C(AddCircle (1 / β), ℂ),
      dist (ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (1 / β) _) ℂ u) indLp <
        1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨u, hu⟩ :=
      hdense.exists_dist_lt indLp (one_div_pos.mpr (by positivity : (0 : ℝ) < k + 1))
    exact ⟨u, dist_comm indLp _ ▸ hu⟩
  choose u hu_dist using hseq
  have hu_tend : Tendsto (fun k : ℕ ↦
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (1 / β) _) ℂ (u k)) atTop (𝓝 indLp) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hu_dist k).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (show (N : ℝ) + 1 ≤ (k : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu_tend).exists_seq_tendsto_ae
  have hsub_ae : ∀ᵐ θ ∂(@AddCircle.haarAddCircle (1 / β) _),
      Tendsto (fun k : ℕ ↦ (u (ns k) θ : ℂ)) atTop (𝓝 (E.indicator (fun _ ↦ (1 : ℂ)) θ)) := by
    have hcoe_u k : ⇑(ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (1 / β) _) ℂ (u (ns k))) =ᵐ[
        @AddCircle.haarAddCircle (1 / β) _] u (ns k) := ContinuousMap.coeFn_toLp _ (u (ns k))
    have hind_coe : (indLp : AddCircle (1 / β) → ℂ) =ᵐ[@AddCircle.haarAddCircle (1 / β) _]
        E.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [hns_ae, hind_coe, ae_all_iff.mpr hcoe_u] with θ h1 h2 h3
    rw [← h2]; exact h1.congr fun k ↦ h3 k
  have hsub_ae_vol : ∀ᵐ θ ∂(volume : Measure (AddCircle (1 / β))),
      Tendsto (fun k : ℕ ↦ (u (ns k) θ : ℂ)) atTop (𝓝 (E.indicator (fun _ ↦ (1 : ℂ)) θ)) := by
    rw [ae_iff] at hsub_ae ⊢
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, hsub_ae, mul_zero]
  have hsub_ae_real : ∀ᵐ γ : ℝ ∂volume,
      Tendsto (fun k : ℕ ↦ u (ns k) (γ : AddCircle (1 / β))) atTop
        (𝓝 (E.indicator (fun _ ↦ (1 : ℂ)) (γ : AddCircle (1 / β)))) := by
    rw [ae_iff] at hsub_ae_vol ⊢
    exact (AddCircle.volume_preimage_coe_eq_zero_iff (T := 1 / β)).mpr hsub_ae_vol
  let g : ℕ → C(AddCircle (1 / β), ℂ) := fun k ↦
    ⟨fun θ ↦ ((min 1 ‖u (ns k) θ‖ : ℝ) : ℂ), by fun_prop⟩
  have hg_bound (k : ℕ) (θ : AddCircle (1 / β)) : ‖g k θ‖ ≤ 1 := by
    simp only [g, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
    exact min_le_left _ _
  have hg_pt : ∀ᵐ γ : ℝ ∂(volume.restrict (Set.Ico 0 (1 / β))),
      Tendsto (fun k : ℕ ↦ ‖g k (γ : AddCircle (1 / β))‖ ^ 2) atTop
        (𝓝 (S.indicator (fun _ ↦ (1 : ℝ)) γ)) := by
    filter_upwards [ae_restrict_of_ae hsub_ae_real, ae_restrict_mem measurableSet_Ico] with γ hγ hI
    have hind : E.indicator (fun _ ↦ (1 : ℂ)) (γ : AddCircle (1 / β)) =
        ((S.indicator (fun _ ↦ (1 : ℝ)) γ : ℝ) : ℂ) := by
      by_cases hγS : γ ∈ S
      · rw [Set.indicator_of_mem ((hES γ hI).mpr hγS), Set.indicator_of_mem hγS, Complex.ofReal_one]
      · rw [Set.indicator_of_notMem (mt (hES γ hI).mp hγS), Set.indicator_of_notMem hγS,
          Complex.ofReal_zero]
    have hnorm_tend : Tendsto (fun k : ℕ ↦ min 1 ‖u (ns k) (γ : AddCircle (1 / β))‖) atTop
        (𝓝 (S.indicator (fun _ ↦ (1 : ℝ)) γ)) := by
      have ht :=
        ((continuous_const (y := (1 : ℝ))).min continuous_norm).continuousAt.tendsto.comp
          (hind ▸ hγ)
      have hlim : min 1 ‖((S.indicator (fun _ ↦ (1 : ℝ)) γ : ℝ) : ℂ)‖ =
          S.indicator (fun _ ↦ (1 : ℝ)) γ := by by_cases hγS : γ ∈ S <;> simp [hγS]
      rwa [hlim] at ht
    have hsq_ind : S.indicator (fun _ ↦ (1 : ℝ)) γ ^ 2 = S.indicator (fun _ ↦ (1 : ℝ)) γ := by
      by_cases hγS : γ ∈ S <;> simp [hγS]
    refine (hsq_ind ▸ hnorm_tend.pow 2).congr' (Eventually.of_forall fun k ↦ ?_)
    simp only [g, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
  obtain ⟨htend1, htend2⟩ := tendsto_periodization_pair_integrals hβ 1 g hg_bound hg_pt
  have hind1 : (∫ γ in Set.Ico 0 (1 / β), S.indicator (fun _ ↦ (1 : ℝ)) γ ∂volume) =
      volume.real S := by
    rw [setIntegral_indicator hS, Set.inter_eq_right.mpr hSI, setIntegral_const, smul_eq_mul,
      mul_one]
  have hind2 : (∫ γ in Set.Ico 0 (1 / β),
        S.indicator (fun _ ↦ (1 : ℝ)) γ * lpPeriodizationPsi h β γ ∂volume) =
      ∫ γ in S, lpPeriodizationPsi h β γ ∂volume := by
    rw [show (fun γ ↦ S.indicator (fun _ ↦ (1 : ℝ)) γ * lpPeriodizationPsi h β γ) =
        S.indicator (lpPeriodizationPsi h β) from funext fun γ ↦ by by_cases hγS : γ ∈ S <;>
          simp [hγS],
      setIntegral_indicator hS, Set.inter_eq_right.mpr hSI]
  rw [hind1] at htend1; rw [hind2] at htend2
  exact ⟨le_of_tendsto_of_tendsto (htend1.const_mul _) htend2 (Eventually.of_forall fun k ↦
      (integral_continuousMap_periodization_bounds hβ hA hAB hr (g k)).1),
    le_of_tendsto_of_tendsto htend2 (htend1.const_mul _) (Eventually.of_forall fun k ↦
      (integral_continuousMap_periodization_bounds hβ hA hAB hr (g k)).2)⟩

private lemma ae_le_Ico_of_setIntegral_le {p : ℝ} {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) (hψ_int : IntegrableOn ψ (Set.Ico 0 p) volume) {M : ℝ}
    (hbound : ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Set.Ico 0 p →
      M * volume.real S ≤ ∫ γ in S, ψ γ ∂volume) :
    ∀ᵐ γ ∂(volume.restrict (Set.Ico 0 p)), M ≤ ψ γ := by
  rw [ae_iff]
  have hbad : {γ : ℝ | ¬(M ≤ ψ γ)} = {γ : ℝ | ψ γ < M} := by ext γ; simp [not_le]
  have hbad_meas : MeasurableSet {γ : ℝ | ψ γ < M} := hψ_meas measurableSet_Iio
  rw [hbad, Measure.restrict_apply hbad_meas]
  have hunion : {γ : ℝ | ψ γ < M} ∩ Set.Ico 0 p ⊆
      ⋃ n : ℕ, {γ ∈ Set.Ico 0 p | ψ γ ≤ M - 1 / ((n : ℝ) + 1)} := by
    intro γ ⟨hγlt, hγI⟩; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hγlt)
    exact mem_iUnion.mpr ⟨n, hγI, by linarith⟩
  refine measure_mono_null hunion (measure_iUnion_null fun n ↦ ?_)
  let S : Set ℝ := {γ ∈ Set.Ico 0 p | ψ γ ≤ M - 1 / ((n : ℝ) + 1)}
  have hS_meas : MeasurableSet S := measurableSet_Ico.inter (hψ_meas measurableSet_Iic)
  have hSI : S ⊆ Set.Ico 0 p := Set.sep_subset _ _; by_contra hnz
  have hS_lt : volume S < ⊤ :=
    (measure_mono hSI).trans_lt (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_lt_top)
  have hS_pos : 0 < volume.real S := ENNReal.toReal_pos hnz hS_lt.ne
  have hlo := hbound hS_meas hSI
  have hψ_le : ∫ γ in S, ψ γ ∂volume ≤ (M - 1 / ((n : ℝ) + 1)) * volume.real S :=
    calc ∫ γ in S, ψ γ ∂volume
        ≤ ∫ γ in S, (M - 1 / ((n : ℝ) + 1)) ∂volume :=
          setIntegral_mono_ae_restrict (hψ_int.mono_set hSI) (integrableOn_const hS_lt.ne)
            ((ae_restrict_mem hS_meas).mono fun _ hγS ↦ hγS.2)
      _ = (M - 1 / ((n : ℝ) + 1)) * volume.real S := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hpos1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  nlinarith

private lemma ae_Ico_le_of_setIntegral_le {p : ℝ} {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) (hψ_int : IntegrableOn ψ (Set.Ico 0 p) volume) {M : ℝ}
    (hbound : ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Set.Ico 0 p →
      ∫ γ in S, ψ γ ∂volume ≤ M * volume.real S) :
    ∀ᵐ γ ∂(volume.restrict (Set.Ico 0 p)), ψ γ ≤ M := by
  have hlo := ae_le_Ico_of_setIntegral_le hψ_meas.neg hψ_int.neg (M := -M) fun {S} hS hSI ↦ by
    have h1 := hbound hS hSI; simp only [Pi.neg_apply, integral_neg] at *; linarith
  filter_upwards [hlo] with γ hγ; simp only [Pi.neg_apply] at hγ; linarith

/-- Periodization characterization of shift Riesz sequences: for `h ∈ L²(ℝ, ℂ)` and
`0 < β`, `0 < A ≤ B`, the discrete lattice shifts `{T_{β n} h}_{n ∈ ℤ}` form an `(A, B)`-Riesz
sequence if and only if `β * A ≤ lpPeriodizationPsi h β t ≤ β * B` for almost every `t : ℝ`. -/
theorem isRieszSequence_translateLp_iff_periodization_bounds
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B) :
    InnerProductSpace.IsRieszSequence ℂ (fun n : ℤ ↦ translateLp (β * n) h) A B ↔
      ∀ᵐ t ∂volume, β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B := by
  let Φ := Lp.fourierTransformₗᵢ ℝ ℂ; let hhat := Φ h
  have hp : 0 < 1 / β := one_div_pos.mpr hβ; have : Fact (0 < 1 / β) := ⟨hp⟩
  have hB : 0 < B := hA.trans_le hAB
  constructor
  · intro hr
    have hψ_meas := (integrableOn_lpPeriodizationPsi_Ico h hβ).aestronglyMeasurable
    let ψ : ℝ → ℝ := hψ_meas.mk (lpPeriodizationPsi h β)
    have hψ_ae : lpPeriodizationPsi h β =ᵐ[volume.restrict (Set.Ico 0 (1 / β))] ψ :=
      hψ_meas.ae_eq_mk
    have hψ_measurable : Measurable ψ := hψ_meas.stronglyMeasurable_mk.measurable
    have hψ_intOn : IntegrableOn ψ (Set.Ico 0 (1 / β)) volume :=
      (integrableOn_lpPeriodizationPsi_Ico h hβ).congr_fun_ae hψ_ae
    have hψ_int {S : Set ℝ} (hS : MeasurableSet S) (hSI : S ⊆ Set.Ico 0 (1 / β)) :
        ∫ γ in S, lpPeriodizationPsi h β γ ∂volume = ∫ γ in S, ψ γ ∂volume :=
      setIntegral_congr_ae hS
        ((ae_restrict_iff' hS).mp (ae_restrict_of_ae_restrict_of_subset hSI hψ_ae))
    have hIco_lo := ae_le_Ico_of_setIntegral_le hψ_measurable hψ_intOn (M := β * A)
      fun hS hSI ↦ hψ_int hS hSI ▸ (setIntegral_Ico_periodization_bounds hβ hA hAB hr hS hSI).1
    have hIco_hi := ae_Ico_le_of_setIntegral_le hψ_measurable hψ_intOn (M := β * B)
      fun hS hSI ↦ hψ_int hS hSI ▸ (setIntegral_Ico_periodization_bounds hβ hA hAB hr hS hSI).2
    have hIco_ae : ∀ᵐ γ ∂(volume.restrict (Set.Ico 0 (1 / β))),
        β * A ≤ lpPeriodizationPsi h β γ ∧ lpPeriodizationPsi h β γ ≤ β * B := by
      filter_upwards [hψ_ae, hIco_lo, hIco_hi] with γ h1 h2 h3; exact h1 ▸ ⟨h2, h3⟩
    have hIk_ae (k : ℤ) :
        ∀ᵐ t ∂(volume.restrict (Set.Ico ((k : ℝ) * (1 / β)) (((k + 1 : ℤ) : ℝ) * (1 / β)))),
          β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B := by
      filter_upwards [(quasiMeasurePreserving_sub_Ico k (1 / β)).ae hIco_ae] with t ht
      have hper : lpPeriodizationPsi h β t = lpPeriodizationPsi h β (t - (k : ℝ) * (1 / β)) := by
        have heq := lpPeriodizationPsi_add_zsmul_inv h hβ.ne' k (t - (k : ℝ) * (1 / β))
        rwa [show (k : ℝ) / β = (k : ℝ) * (1 / β) from by ring, sub_add_cancel] at heq
      rwa [hper]
    have huni : ∀ᵐ t ∂volume.restrict (⋃ k : ℤ,
          Set.Ico ((k : ℝ) * (1 / β)) (((k + 1 : ℤ) : ℝ) * (1 / β))),
        β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B :=
      (ae_restrict_iUnion_iff _ _).mpr hIk_ae
    rwa [iUnion_Ico_int_mul hp, Measure.restrict_univ] at huni
  · intro hbound
    refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA, hAB, fun s c ↦ ?_⟩
    have hnorm_F := norm_finset_sum_translateLp_sq_eq h hβ s c
    have hP_lint := trigPoly_norm_sq_Ico_eq (p := 1 / β) s c
    let P : C(AddCircle (1 / β), ℂ) := ∑ n ∈ s, c n • AddCircle.fourier (T := 1 / β) (-n)
    have hae_ico : ∀ᵐ γ ∂(volume.restrict (Set.Ico 0 (1 / β))),
        ENNReal.ofReal (β * A) ≤ (∑' k : ℤ, ‖(hhat : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) ∧
        (∑' k : ℤ, ‖(hhat : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) ≤ ENNReal.ofReal (β * B) := by
      filter_upwards [ae_restrict_of_ae hbound, ae_summable_lpPeriodizationPsi h hβ]
        with γ ⟨hlo, hup⟩ hsum
      rw [hsum.2]; exact ⟨ENNReal.ofReal_le_ofReal hlo, ENNReal.ofReal_le_ofReal hup⟩
    have hconst_int (r : ℝ) (hr0 : 0 ≤ r) :
        ∫⁻ γ in Set.Ico 0 (1 / β),
            ‖P (γ : AddCircle (1 / β))‖ₑ ^ 2 * ENNReal.ofReal (β * r) ∂volume =
          ENNReal.ofReal (r * ∑ n ∈ s, ‖c n‖ ^ 2) := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm, hP_lint,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hβ.ne']
    refine ⟨(ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ?_,
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB.le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).mp ?_⟩
    · rw [hnorm_F, ← hconst_int A hA.le]
      exact lintegral_mono_ae (hae_ico.mono fun γ hγ ↦ by gcongr; exact hγ.1)
    · rw [hnorm_F, ← hconst_int B hB.le]
      exact lintegral_mono_ae (hae_ico.mono fun γ hγ ↦ by gcongr; exact hγ.2)

private lemma dense_span_shiftBasisLp (β : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    Dense (Submodule.span ℂ (Set.range (shiftBasisLp β h)) :
      Set (shiftInvariantSubspaceLp β h)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hx_mem : (x : Lp ℂ 2 (volume : Measure ℝ)) ∈
      closure (Submodule.span ℂ (Set.range fun n : ℤ ↦ translateLp (β * n) h) :
        Set (Lp ℂ 2 (volume : Measure ℝ))) := by
    simpa only [shiftInvariantSubspaceLp_def, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] using x.property
  have hy_sub : ∀ y ∈ Submodule.span ℂ (Set.range fun n : ℤ ↦ translateLp (β * n) h),
      ∃ z ∈ Submodule.span ℂ (Set.range (shiftBasisLp β h)),
        (z : Lp ℂ 2 (volume : Measure ℝ)) = y := by
    intro y hy_mem
    induction hy_mem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n, rfl⟩ := hz; exact ⟨shiftBasisLp β h n, Submodule.subset_span ⟨n, rfl⟩, rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, hza, rfl⟩ := ha; obtain ⟨zb, hzb, rfl⟩ := hb
      exact ⟨za + zb, Submodule.add_mem _ hza hzb, rfl⟩
    | smul c a _ ha =>
      obtain ⟨za, hza, rfl⟩ := ha; exact ⟨c • za, Submodule.smul_mem _ c hza, rfl⟩
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx_mem ε hε
  obtain ⟨z, hz_mem, hz_val⟩ := hy_sub y hy_mem
  refine ⟨z, Metric.mem_ball.mpr ?_, hz_mem⟩
  change dist (z : Lp ℂ 2 (volume : Measure ℝ)) (x : Lp ℂ 2 (volume : Measure ℝ)) < ε
  rw [hz_val, dist_comm]; exact hy_dist

private lemma isRieszSequence_shiftBasisLp_iff (β A B : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    InnerProductSpace.IsRieszSequence ℂ (shiftBasisLp β h) A B ↔
      InnerProductSpace.IsRieszSequence ℂ (fun n : ℤ ↦ translateLp (β * n) h) A B := by
  simp only [InnerProductSpace.isRieszSequence_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  have hcoe : ((∑ i ∈ c.support, c i • shiftBasisLp β h i : shiftInvariantSubspaceLp β h) :
      Lp ℂ 2 (volume : Measure ℝ)) = ∑ i ∈ c.support, c i • translateLp (β * i) h := by
    simp [shiftBasisLp_apply]
  rw [← show ‖((∑ i ∈ c.support, c i • shiftBasisLp β h i : shiftInvariantSubspaceLp β h) :
      Lp ℂ 2 (volume : Measure ℝ))‖ = ‖∑ i ∈ c.support, c i • shiftBasisLp β h i‖ from rfl, hcoe]

/-- Subspace Riesz basis theorem: if `0 < β`, `0 < A ≤ B`, and
`β * A ≤ lpPeriodizationPsi h β t ≤ β * B` a.e., then `shiftBasisLp β h` forms an `(A, B)`-Riesz
basis of `Gabor.shiftInvariantSubspaceLp β h`. -/
theorem isRieszBasis_shiftBasisLp_of_periodization_bounds
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    (hbound : ∀ᵐ t ∂volume,
      β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B) :
    InnerProductSpace.IsRieszBasis ℂ (shiftBasisLp β h) A B :=
  InnerProductSpace.isRieszBasis_iff.mpr
    ⟨(isRieszSequence_shiftBasisLp_iff β A B h).mpr
      ((isRieszSequence_translateLp_iff_periodization_bounds hβ hA hAB).mpr hbound),
      dense_span_shiftBasisLp β h⟩

/-- Characterization of shift-invariant Riesz bases by periodization bounds: for `h ∈ L²(ℝ, ℂ)`
and `0 < β`, `0 < A ≤ B`, `shiftBasisLp β h` is an `(A, B)`-Riesz basis of
`Gabor.shiftInvariantSubspaceLp β h` if and only if
`β * A ≤ lpPeriodizationPsi h β t ≤ β * B` almost everywhere. -/
theorem isRieszBasis_shiftBasisLp_iff_periodization_bounds
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B) :
    InnerProductSpace.IsRieszBasis ℂ (shiftBasisLp β h) A B ↔
      ∀ᵐ t ∂volume, β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B :=
  ⟨fun hb ↦ (isRieszSequence_translateLp_iff_periodization_bounds hβ hA hAB).mp
      ((isRieszSequence_shiftBasisLp_iff β A B h).mp (InnerProductSpace.isRieszBasis_iff.mp hb).1),
    isRieszBasis_shiftBasisLp_of_periodization_bounds hβ hA hAB⟩

/-! ### Canonical dual generator and biorthogonal expansions -/

/-- Spectral dual multiplier `β * 𝓕 hFun γ / Ψ_β(γ)` (set to `0` where `Ψ_β(γ) = 0`). -/
def dualMultiplier (hFun : ℝ → ℂ) (β γ : ℝ) : ℂ :=
  if periodizationPsi hFun β γ = 0 then 0 else
    (β : ℂ) * 𝓕 hFun γ / (periodizationPsi hFun β γ : ℂ)

/-- Definitional unfolding of `Gabor.dualMultiplier`. -/
theorem dualMultiplier_def (hFun : ℝ → ℂ) (β γ : ℝ) :
    dualMultiplier hFun β γ = if periodizationPsi hFun β γ = 0 then 0 else
      (β : ℂ) * 𝓕 hFun γ / (periodizationPsi hFun β γ : ℂ) := by rfl

/-- Pointwise evaluation of `Gabor.dualMultiplier`. -/
@[simp, grind =]
theorem dualMultiplier_apply (hFun : ℝ → ℂ) (β γ : ℝ) :
    dualMultiplier hFun β γ = if periodizationPsi hFun β γ = 0 then 0 else
      (β : ℂ) * 𝓕 hFun γ / (periodizationPsi hFun β γ : ℂ) := by rfl

/-- `L²`-based spectral dual multiplier `β * (𝓕_Lp h) γ / lpPeriodizationPsi h β γ` (set to `0`
where `lpPeriodizationPsi h β γ = 0`). -/
def lpDualMultiplier (β : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) (γ : ℝ) : ℂ :=
  if lpPeriodizationPsi h β γ = 0 then 0 else
    (β : ℂ) * (Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) γ / (lpPeriodizationPsi h β γ : ℂ)

/-- Definitional unfolding of `Gabor.lpDualMultiplier`. -/
theorem lpDualMultiplier_def (β : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) (γ : ℝ) :
    lpDualMultiplier β h γ = if lpPeriodizationPsi h β γ = 0 then 0 else
      (β : ℂ) * (Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) γ / (lpPeriodizationPsi h β γ : ℂ) := by rfl

/-- Pointwise evaluation of `Gabor.lpDualMultiplier`. -/
@[simp, grind =]
theorem lpDualMultiplier_apply (β : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) (γ : ℝ) :
    lpDualMultiplier β h γ = if lpPeriodizationPsi h β γ = 0 then 0 else
      (β : ℂ) * (Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) γ / (lpPeriodizationPsi h β γ : ℂ) := by rfl

private lemma aestronglyMeasurable_lpPeriodizationPsi (h : Lp ℂ 2 (volume : Measure ℝ))
    {β : ℝ} (hβ : 0 < β) : AEStronglyMeasurable (lpPeriodizationPsi h β) volume := by
  let hhat := Lp.fourierTransformₗᵢ ℝ ℂ h; have hp : 0 < 1 / β := one_div_pos.mpr hβ
  have htsum_ae : (fun γ ↦ ∑' k : ℤ, ‖(hhat : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) =ᵐ[volume]
      fun γ ↦ ENNReal.ofReal (lpPeriodizationPsi h β γ) := by
    have huni : ∀ᵐ γ ∂volume.restrict (⋃ k : ℤ,
          Set.Ico ((k : ℝ) * (1 / β)) (((k + 1 : ℤ) : ℝ) * (1 / β))),
        (∑' m : ℤ, ‖(hhat : ℝ → ℂ) (γ + m / β)‖ₑ ^ 2) = ENNReal.ofReal (lpPeriodizationPsi h β γ) :=
      (ae_restrict_iUnion_iff _ _).mpr fun k ↦ by
        filter_upwards [(quasiMeasurePreserving_sub_Ico k (1 / β)).ae
          (ae_summable_lpPeriodizationPsi h hβ)] with t ht
        have heq_enn : (∑' m : ℤ, ‖(hhat : ℝ → ℂ) (t + m / β)‖ₑ ^ 2) =
            ∑' m : ℤ, ‖(hhat : ℝ → ℂ) (t - (k : ℝ) * (1 / β) + m / β)‖ₑ ^ 2 := by
          conv_rhs => rw [← (Equiv.addLeft k).tsum_eq]
          exact tsum_congr fun m ↦ by
            rw [Equiv.coe_addLeft, show t - (k : ℝ) * (1 / β) + ((k + m : ℤ) : ℝ) / β =
              t + (m : ℝ) / β by push_cast; field_simp [hβ.ne']; ring]
        have heq_psi := lpPeriodizationPsi_add_zsmul_inv h hβ.ne' k (t - (k : ℝ) * (1 / β))
        rw [show (k : ℝ) / β = (k : ℝ) * (1 / β) from by ring, sub_add_cancel] at heq_psi
        rw [heq_enn, ht.2, ← heq_psi]
    rwa [iUnion_Ico_int_mul hp, Measure.restrict_univ] at huni
  have henn_meas : AEMeasurable (fun γ ↦ ∑' k : ℤ, ‖(hhat : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) volume :=
    AEMeasurable.tsum fun k ↦ ((Lp.aestronglyMeasurable hhat).comp_measurePreserving
      (measurePreserving_add_right volume ((k : ℝ) / β))).eNorm.pow_const 2
  refine (henn_meas.ennreal_toReal.aestronglyMeasurable).congr ?_
  filter_upwards [htsum_ae] with γ hγ
  rw [hγ, ENNReal.toReal_ofReal (lpPeriodizationPsi_nonneg h β γ)]

/-- Under a uniform periodization lower bound `β * A ≤ lpPeriodizationPsi h β` a.e., the spectral
dual multiplier `Gabor.lpDualMultiplier β h` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_lpDualMultiplier {h : Lp ℂ 2 (volume : Measure ℝ)} {β A : ℝ}
    (hβ : 0 < β) (hA : 0 < A) (hbound : ∀ᵐ t ∂volume, β * A ≤ lpPeriodizationPsi h β t) :
    MemLp (lpDualMultiplier β h) 2 volume := by
  let hhat := Lp.fourierTransformₗᵢ ℝ ℂ h
  have hmeas_psi := aestronglyMeasurable_lpPeriodizationPsi h hβ
  have hmeas_mult : AEStronglyMeasurable (lpDualMultiplier β h) volume := by
    have hreal : AEStronglyMeasurable (fun γ : ℝ ↦ β / lpPeriodizationPsi h β γ) volume :=
      (aemeasurable_const.div hmeas_psi.aemeasurable).aestronglyMeasurable
    refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable hreal).mul
      (Lp.aestronglyMeasurable hhat)).congr ?_
    filter_upwards [hbound] with γ hγ
    have hpos : 0 < lpPeriodizationPsi h β γ := lt_of_lt_of_le (mul_pos hβ hA) hγ
    rw [lpDualMultiplier_apply, ite_eq_right (fun h0 ↦ absurd h0 hpos.ne'), Pi.mul_apply,
      Complex.ofReal_div]
    ring
  refine (Lp.memLp hhat).norm.const_mul A⁻¹ |>.mono' hmeas_mult ?_
  filter_upwards [hbound] with γ hγ
  have hpos : 0 < lpPeriodizationPsi h β γ := lt_of_lt_of_le (mul_pos hβ hA) hγ
  rw [lpDualMultiplier_apply, ite_eq_right (fun h0 ↦ absurd h0 hpos.ne'), norm_div, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg hpos.le]
  have hquot : β / lpPeriodizationPsi h β γ ≤ A⁻¹ := by
    rw [div_le_iff₀ hpos]; calc β = A⁻¹ * (β * A) := by field_simp [hA.ne']
      _ ≤ A⁻¹ * lpPeriodizationPsi h β γ := mul_le_mul_of_nonneg_left hγ (inv_nonneg.mpr hA.le)
  calc β * ‖(hhat : ℝ → ℂ) γ‖ / lpPeriodizationPsi h β γ
      = (β / lpPeriodizationPsi h β γ) * ‖(hhat : ℝ → ℂ) γ‖ := by ring
    _ ≤ A⁻¹ * ‖(hhat : ℝ → ℂ) γ‖ := mul_le_mul_of_nonneg_right hquot (norm_nonneg _)

/-- Canonical dual generator `h̃ ∈ L²(ℝ, ℂ)` defined in frequency as
`𝓕⁻¹ (lpDualMultiplier β h)` when `lpDualMultiplier β h ∈ L²(ℝ, ℂ)` (and `0` otherwise). -/
def dualGeneratorLp (β : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) := by
  classical
  exact if hMem : MemLp (lpDualMultiplier β h) 2 volume then
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hMem.toLp (lpDualMultiplier β h)) else 0

/-- Frequency characterization of `Gabor.dualGeneratorLp`: under `β * A ≤ lpPeriodizationPsi h β`
a.e., the `L²` Fourier transform of `dualGeneratorLp β h` equals `lpDualMultiplier β h` almost
everywhere. -/
theorem fourierTransform_dualGeneratorLp {h : Lp ℂ 2 (volume : Measure ℝ)} {β A : ℝ}
    (hβ : 0 < β) (hA : 0 < A) (hbound : ∀ᵐ t ∂volume, β * A ≤ lpPeriodizationPsi h β t) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (dualGeneratorLp β h)) : ℝ → ℂ) =ᵐ[volume]
      lpDualMultiplier β h := by
  have hMem := memLp_two_lpDualMultiplier hβ hA hbound; classical
  have hdef : dualGeneratorLp β h =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hMem.toLp (lpDualMultiplier β h)) := by
    simp [dualGeneratorLp, hMem]
  rw [hdef, LinearIsometryEquiv.apply_symm_apply]; exact hMem.coeFn_toLp

/-- Frequency characterization for generators in `L¹(ℝ) ∩ L²(ℝ)`:
`⇑(Lp.fourierTransformₗᵢ ℝ ℂ (dualGeneratorLp β (hh2.toLp hFun))) =ᵐ[volume] dualMultiplier hFun β`.
-/
theorem fourierTransform_dualGeneratorLp_ae_eq_dualMultiplier {hFun : ℝ → ℂ}
    (hh1 : Integrable hFun volume) (hh2 : MemLp hFun 2 volume) {β A : ℝ}
    (hβ : 0 < β) (hA : 0 < A) (hbound : ∀ᵐ t ∂volume, β * A ≤ periodizationPsi hFun β t) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (dualGeneratorLp β (hh2.toLp hFun))) : ℝ → ℂ) =ᵐ[volume]
      dualMultiplier hFun β := by
  have hae_psi := lpPeriodizationPsi_ae_eq_periodizationPsi hh1 hh2 β
  have hbound_lp : ∀ᵐ t ∂volume, β * A ≤ lpPeriodizationPsi (hh2.toLp hFun) β t :=
    hae_psi.mp (hbound.mono fun _ h2 h1 ↦ h1 ▸ h2)
  have hfour : ((Lp.fourierTransformₗᵢ ℝ ℂ (hh2.toLp hFun) : Lp ℂ 2 (volume : Measure ℝ)) :
      ℝ → ℂ) =ᵐ[volume] 𝓕 hFun := hh1.coeFn_fourier_toLp hh2
  filter_upwards [fourierTransform_dualGeneratorLp hβ hA hbound_lp, hae_psi, hfour]
    with γ hft hpsi hfn
  rw [hft, lpDualMultiplier_apply, dualMultiplier_apply, hpsi, hfn]

private lemma periodize_coe_eq_self (h : Lp ℂ 2 (volume : Measure ℝ)) {β : ℝ} (hβ : 0 < β)
    [Fact (0 < 1 / β)] (γ : ℝ) :
    lpPeriodizationPsi h β (AddCircle.equivIco (1 / β) 0 (γ : AddCircle (1 / β)) : ℝ) =
      lpPeriodizationPsi h β γ := by
  let x : ℝ := AddCircle.equivIco (1 / β) 0 (γ : AddCircle (1 / β))
  have hsub : γ - x ∈ AddSubgroup.zmultiples (1 / β) := by
    rw [sub_eq_add_neg, add_comm, ← QuotientAddGroup.eq]; exact AddCircle.coe_equivIco
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
  have hγ : γ = x + (k : ℝ) / β := by
    have hk' : (k : ℝ) * (1 / β) = γ - x := by simpa [zsmul_eq_mul] using hk
    linarith [show (k : ℝ) * (1 / β) = (k : ℝ) / β from by ring]
  conv_rhs => rw [hγ]
  rw [lpPeriodizationPsi_add_zsmul_inv h hβ.ne' k x]

private def dualWeightCirc (h : Lp ℂ 2 (volume : Measure ℝ)) (β : ℝ) [Fact (0 < 1 / β)]
    (θ : AddCircle (1 / β)) : ℂ :=
  let v := lpPeriodizationPsi h β (AddCircle.equivIco (1 / β) 0 θ : ℝ)
  if v = 0 then 0 else ((β / v : ℝ) : ℂ)

private lemma dualWeightCirc_meas {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ}
    (hβ : 0 < β) (hA : 0 < A) [Fact (0 < 1 / β)]
    (hbound : ∀ᵐ t ∂volume, β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B) :
    AEStronglyMeasurable (dualWeightCirc h β) AddCircle.haarAddCircle ∧
      ∀ᵐ θ ∂AddCircle.haarAddCircle,
        β * A ≤ lpPeriodizationPsi h β (AddCircle.equivIco (1 / β) 0 θ : ℝ) := by
  have hp : 0 < 1 / β := Fact.out; let e := AddCircle.equivIco (1 / β) 0
  have hm_map : (volume : Measure (AddCircle (1 / β))).map (fun θ ↦ (e θ : ℝ)) =
      volume.restrict (Set.Ico 0 (1 / β)) := by
    simpa only [zero_add] using AddCircle.map_coe_equivIco_volume (T := 1 / β) 0
  have hvol_ac : (AddCircle.haarAddCircle : Measure (AddCircle (1 / β))) ≪
      (volume : Measure (AddCircle (1 / β))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hp).ne'
  have hemb_meas : Measurable fun θ : AddCircle (1 / β) ↦ (e θ : ℝ) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 / β) 0).measurable
  have hqmp_e : QuasiMeasurePreserving (fun θ : AddCircle (1 / β) ↦ (e θ : ℝ))
      AddCircle.haarAddCircle (volume.restrict (Set.Ico 0 (1 / β))) :=
    ⟨hemb_meas.aemeasurable, hm_map ▸ hvol_ac.map hemb_meas⟩
  have hpsi_e_meas : AEStronglyMeasurable
      (fun θ : AddCircle (1 / β) ↦ lpPeriodizationPsi h β (e θ : ℝ)) AddCircle.haarAddCircle :=
    (integrableOn_lpPeriodizationPsi_Ico h hβ).aestronglyMeasurable.comp_quasiMeasurePreserving
      hqmp_e
  have hpsi_e_ae : ∀ᵐ θ ∂AddCircle.haarAddCircle, β * A ≤ lpPeriodizationPsi h β (e θ : ℝ) :=
    (hqmp_e.ae (ae_restrict_of_ae hbound)).mono fun _ hγ ↦ hγ.1
  have hdiv : AEStronglyMeasurable
      (fun θ : AddCircle (1 / β) ↦ ((β / lpPeriodizationPsi h β (e θ : ℝ) : ℝ) : ℂ))
      AddCircle.haarAddCircle :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aemeasurable_const.div hpsi_e_meas.aemeasurable).aestronglyMeasurable
  refine ⟨hdiv.congr ?_, hpsi_e_ae⟩
  filter_upwards [hpsi_e_ae] with θ hlo
  have hpos : 0 < lpPeriodizationPsi h β (e θ : ℝ) := lt_of_lt_of_le (mul_pos hβ hA) hlo
  dsimp only [dualWeightCirc, e]; rw [ite_eq_right (fun h0 ↦ absurd h0 hpos.ne')]

private lemma memLp_two_dualWeightCirc {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ}
    (hβ : 0 < β) (hA : 0 < A) [Fact (0 < 1 / β)]
    (hbound : ∀ᵐ t ∂volume, β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B) :
    MemLp (dualWeightCirc h β) 2 AddCircle.haarAddCircle := by
  obtain ⟨hw_meas, hw_ae⟩ := dualWeightCirc_meas hβ hA hbound
  refine memLp_top_of_bound hw_meas A⁻¹ ?_ |>.mono_exponent (by norm_num)
  filter_upwards [hw_ae] with θ hlo
  have hpos : 0 < lpPeriodizationPsi h β (AddCircle.equivIco (1 / β) 0 θ : ℝ) :=
    lt_of_lt_of_le (mul_pos hβ hA) hlo
  dsimp only [dualWeightCirc]
  rw [ite_eq_right (fun h0 ↦ absurd h0 hpos.ne'), Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_le_iff₀ hpos]
  calc β = A⁻¹ * (β * A) := by field_simp [hA.ne']
    _ ≤ A⁻¹ * lpPeriodizationPsi h β (AddCircle.equivIco (1 / β) 0 θ : ℝ) :=
        mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hA.le)

private lemma norm_fourier_translate_sub_dualGeneratorLp_le
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    [Fact (0 < 1 / β)]
    (hbound : ∀ᵐ t ∂volume, β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B)
    (hw_meas : AEStronglyMeasurable (dualWeightCirc h β) AddCircle.haarAddCircle)
    (hw_memLp : MemLp (dualWeightCirc h β) 2 AddCircle.haarAddCircle) (c : ℤ →₀ ℂ) :
    let P : C(AddCircle (1 / β), ℂ) := ∑ n ∈ c.support, c n • AddCircle.fourier (T := 1 / β) (-n)
    let pLp : Lp ℂ 2 AddCircle.haarAddCircle := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P
    let u : Lp ℂ 2 (volume : Measure ℝ) := ∑ n ∈ c.support, c n • translateLp (β * n) h
    ‖Lp.fourierTransformₗᵢ ℝ ℂ u - Lp.fourierTransformₗᵢ ℝ ℂ (dualGeneratorLp β h)‖ ≤
      Real.sqrt B * dist pLp (hw_memLp.toLp (dualWeightCirc h β)) := by
  intro P pLp u; let Φ := Lp.fourierTransformₗᵢ ℝ ℂ; let hhat := Φ h
  let wLp := hw_memLp.toLp (dualWeightCirc h β); have hp : 0 < 1 / β := Fact.out
  have hB : 0 < B := hA.trans_le hAB
  have hdiff_ae : (⇑(Φ u - Φ (dualGeneratorLp β h)) : ℝ → ℂ) =ᵐ[volume]
      fun γ ↦ (P (γ : AddCircle (1 / β)) - dualWeightCirc h β (γ : AddCircle (1 / β))) *
        hhat γ := by
    filter_upwards [Lp.coeFn_sub (Φ u) (Φ (dualGeneratorLp β h)),
      fourierTransform_translateLp_sum c.support c hβ h,
      fourierTransform_dualGeneratorLp hβ hA (hbound.mono fun _ hγ ↦ hγ.1)]
      with γ hsub h1 h2
    have hP_val : P (γ : AddCircle (1 / β)) =
        ∑ n ∈ c.support, c n * AddCircle.fourier (T := 1 / β) (-n) (γ : AddCircle (1 / β)) := by
      simp [P, smul_eq_mul]
    have hw_val : dualWeightCirc h β (γ : AddCircle (1 / β)) * hhat γ = lpDualMultiplier β h γ := by
      dsimp only [dualWeightCirc, lpDualMultiplier]; rw [periodize_coe_eq_self h hβ γ]
      split_ifs with h0
      · simp
      · rw [Complex.ofReal_div]; ring
    rw [hsub, Pi.sub_apply, h1, h2, ← hP_val, ← hw_val, sub_mul]
  have hqmp_mk : QuasiMeasurePreserving (fun γ : ℝ ↦ (γ : AddCircle (1 / β)))
      (volume.restrict (Set.Ico 0 (1 / β))) AddCircle.haarAddCircle := by
    have heq_m : (volume.restrict (Set.Ico 0 (1 / β))).map
        (fun γ : ℝ ↦ (γ : AddCircle (1 / β))) = volume := by
      rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
      simpa only [zero_add] using (AddCircle.measurePreserving_mk (1 / β) 0).map_eq
    refine ⟨(AddCircle.continuous_mk' (1 / β)).aemeasurable, ?_⟩
    rw [heq_m, AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.absolutelyContinuous_of_le_smul le_rfl
  have hw_ico : AEStronglyMeasurable (fun γ : ℝ ↦ dualWeightCirc h β (γ : AddCircle (1 / β)))
      (volume.restrict (Set.Ico 0 (1 / β))) := hw_meas.comp_quasiMeasurePreserving hqmp_mk
  have hg_meas : AEStronglyMeasurable
      (fun γ : ℝ ↦ P (γ : AddCircle (1 / β)) - dualWeightCirc h β (γ : AddCircle (1 / β)))
      volume := by
    have hP_m : AEStronglyMeasurable (fun γ : ℝ ↦ P (γ : AddCircle (1 / β))) volume :=
      (P.continuous.comp (AddCircle.continuous_mk' (1 / β))).aestronglyMeasurable
    have hw_v : AEStronglyMeasurable (fun γ : ℝ ↦ dualWeightCirc h β (γ : AddCircle (1 / β)))
        volume := by
      have hm_mk : Measurable (QuotientAddGroup.mk : ℝ → AddCircle (1 / β)) :=
        (AddCircle.continuous_mk' (1 / β)).measurable
      refine hw_meas.comp_quasiMeasurePreserving ⟨hm_mk.aemeasurable, fun s h0 ↦ ?_⟩
      have htm : MeasurableSet (toMeasurable AddCircle.haarAddCircle s) :=
        measurableSet_toMeasurable _ _
      have hvol0 : (volume : Measure (AddCircle (1 / β)))
          (toMeasurable AddCircle.haarAddCircle s) = 0 := by
        rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
          measure_toMeasurable, h0, mul_zero]
      have hpre0 := (AddCircle.volume_preimage_coe_eq_zero_iff (T := 1 / β)).mpr hvol0
      change (volume : Measure ℝ)
        (QuotientAddGroup.mk ⁻¹' toMeasurable AddCircle.haarAddCircle s) = 0 at hpre0
      rw [← Measure.map_apply hm_mk htm] at hpre0
      exact measure_mono_null (subset_toMeasurable _ _) hpre0
    exact hP_m.sub hw_v
  have hnorm_diff : ENNReal.ofReal (‖Φ u - Φ (dualGeneratorLp β h)‖ ^ 2) =
      ∫⁻ γ in Set.Ico 0 (1 / β),
        ‖P (γ : AddCircle (1 / β)) - dualWeightCirc h β (γ : AddCircle (1 / β))‖ₑ ^ 2 *
          (∑' k : ℤ, ‖(hhat : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) ∂volume := by
    rw [ofReal_norm_sq_eq_lintegral_enorm_sq (Φ u - Φ (dualGeneratorLp β h))
      (hg_meas.mul (Lp.aestronglyMeasurable hhat)) hdiff_ae]
    have hlin : ∫⁻ γ : ℝ, ‖((fun γ : ℝ ↦ P (γ : AddCircle (1 / β)) -
          dualWeightCirc h β (γ : AddCircle (1 / β))) * hhat) γ‖ₑ ^ 2 ∂volume =
        ∫⁻ γ : ℝ, ‖P (γ : AddCircle (1 / β)) - dualWeightCirc h β (γ : AddCircle (1 / β))‖ₑ ^ 2 *
          ‖(hhat : ℝ → ℂ) γ‖ₑ ^ 2 ∂volume :=
      lintegral_congr fun _ ↦ by simp only [Pi.mul_apply, eNorm_mul, mul_pow]
    have hper (γ : ℝ) (k : ℤ) :
        ‖P ((γ + (k : ℝ) * (1 / β) : ℝ) : AddCircle (1 / β)) -
          dualWeightCirc h β ((γ + (k : ℝ) * (1 / β) : ℝ) : AddCircle (1 / β))‖ₑ ^ 2 =
        ‖P (γ : AddCircle (1 / β)) - dualWeightCirc h β (γ : AddCircle (1 / β))‖ₑ ^ 2 := by
      rw [addCircle_coe_add_zsmul]
    have hg_ico_meas : AEMeasurable
        (fun γ : ℝ ↦ ‖P (γ : AddCircle (1 / β)) - dualWeightCirc h β (γ : AddCircle (1 / β))‖ₑ ^ 2)
        (volume.restrict (Set.Ico 0 (1 / β))) :=
      (((P.continuous.comp (AddCircle.continuous_mk' (1 / β))).aestronglyMeasurable.restrict.sub
        hw_ico).eNorm).pow_const 2
    rw [hlin, periodize_ennreal_lintegral hp hper (Lp.aestronglyMeasurable hhat) hg_ico_meas]
    refine lintegral_congr fun γ ↦ ?_; congr 2; funext k
    rw [show (k : ℝ) * (1 / β) = (k : ℝ) / β from by ring]
  have hae_ico : ∀ᵐ γ ∂(volume.restrict (Set.Ico 0 (1 / β))),
      (∑' k : ℤ, ‖(hhat : ℝ → ℂ) (γ + k / β)‖ₑ ^ 2) ≤ ENNReal.ofReal (β * B) := by
    filter_upwards [ae_restrict_of_ae hbound, ae_summable_lpPeriodizationPsi h hβ]
      with γ ⟨_, hup⟩ hsum
    rw [hsum.2]; exact ENNReal.ofReal_le_ofReal hup
  have hstep1 : ENNReal.ofReal (‖Φ u - Φ (dualGeneratorLp β h)‖ ^ 2) ≤
      ENNReal.ofReal (β * B) * ∫⁻ γ in Set.Ico 0 (1 / β),
        ‖P (γ : AddCircle (1 / β)) - dualWeightCirc h β (γ : AddCircle (1 / β))‖ₑ ^ 2 ∂volume := by
    rw [hnorm_diff, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (hae_ico.mono fun γ hγ ↦ by rw [mul_comm]; gcongr)
  have hcirc : ∫⁻ γ in Set.Ico 0 (1 / β),
        ‖P (γ : AddCircle (1 / β)) - dualWeightCirc h β (γ : AddCircle (1 / β))‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (1 / β) * ENNReal.ofReal (dist pLp wLp ^ 2) := by
    rw [lintegral_Ico_coe_eq_haarAddCircle
      (fun θ : AddCircle (1 / β) ↦ ‖P θ - dualWeightCirc h β θ‖ₑ ^ 2)]
    congr 1
    have hpw : (⇑(pLp - wLp) : AddCircle (1 / β) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun θ : AddCircle (1 / β) ↦ P θ - dualWeightCirc h β θ := by
      have hp_coe : (pLp : AddCircle (1 / β) → ℂ) =ᵐ[AddCircle.haarAddCircle] P :=
        ContinuousMap.coeFn_toLp _ P
      filter_upwards [hp_coe, hw_memLp.coeFn_toLp, Lp.coeFn_sub pLp wLp] with θ hP hw hsub
      rw [hsub, Pi.sub_apply, hP, hw]
    rw [dist_eq_norm pLp wLp]
    exact (ofReal_norm_sq_eq_lintegral_enorm_sq (pLp - wLp)
      ((P.continuous.aestronglyMeasurable).sub hw_meas) hpw).symm
  rw [hcirc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show β * B * (1 / β) = B by field_simp [hβ.ne'], ← ENNReal.ofReal_mul hB.le] at hstep1
  have hsq := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB.le (sq_nonneg _))).mp hstep1
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg B) dist_nonneg),
    mul_pow, Real.sq_sqrt hB.le]
  exact Real.sqrt_le_sqrt hsq

/-- Subspace membership of `Gabor.dualGeneratorLp`: under two-sided periodization bounds
`β * A ≤ lpPeriodizationPsi h β ≤ β * B` a.e., `dualGeneratorLp β h` lies in
`Gabor.shiftInvariantSubspaceLp β h`. -/
theorem dualGeneratorLp_mem_shiftInvariantSubspaceLp
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    (hbound : ∀ᵐ t ∂volume,
      β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B) :
    dualGeneratorLp β h ∈ shiftInvariantSubspaceLp β h := by
  let Φ := Lp.fourierTransformₗᵢ ℝ ℂ; have : Fact (0 < 1 / β) := ⟨one_div_pos.mpr hβ⟩
  have hB : 0 < B := hA.trans_le hAB
  obtain ⟨hw_meas, _⟩ := dualWeightCirc_meas hβ hA hbound
  have hw_memLp := memLp_two_dualWeightCirc hβ hA hbound
  let wLp := hw_memLp.toLp (dualWeightCirc h β)
  rw [shiftInvariantSubspaceLp_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff]
  intro ε hε; let δ : ℝ := ε / (2 * Real.sqrt B); have hδ : 0 < δ := by positivity
  have hw_dense : wLp ∈
      (Submodule.span ℂ (Set.range (@AddCircle.fourierLp (1 / β) _ 2 _))).topologicalClosure :=
    AddCircle.span_fourierLp_closure_eq_top (T := 1 / β) (p := (2 : ℝ≥0∞)) (by norm_num) |>.symm ▸
      Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw_dense
  obtain ⟨pLp, hpLp_mem, hpLp_dist⟩ := Metric.mem_closure_iff.mp hw_dense δ hδ
  have hrng : Set.range (@AddCircle.fourierLp (1 / β) _ 2 _) =
      Set.range (fun n : ℤ ↦ @AddCircle.fourierLp (1 / β) _ 2 _ (-n)) :=
    Set.ext fun u ↦ ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by simpa using hn⟩, fun ⟨n, hn⟩ ↦ ⟨-n, hn⟩⟩
  rw [SetLike.mem_coe, hrng, Finsupp.mem_span_range_iff_exists_finsupp] at hpLp_mem
  obtain ⟨c, hc⟩ := hpLp_mem
  let P : C(AddCircle (1 / β), ℂ) := ∑ n ∈ c.support, c n • AddCircle.fourier (T := 1 / β) (-n)
  have hpLp_eq : pLp = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P := by
    rw [← hc]; simp [P, map_sum, map_smul, AddCircle.fourierLp, Finsupp.sum]
  let u : Lp ℂ 2 (volume : Measure ℝ) := ∑ n ∈ c.support, c n • translateLp (β * n) h
  refine ⟨u,
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
  rw [dist_comm, dist_eq_norm, ← Φ.norm_map (u - dualGeneratorLp β h), map_sub]
  have hle := norm_fourier_translate_sub_dualGeneratorLp_le hβ hA hAB hbound hw_meas hw_memLp c
  dsimp only at hle; rw [← hpLp_eq] at hle
  calc ‖Φ u - Φ (dualGeneratorLp β h)‖
      ≤ Real.sqrt B * dist pLp wLp := hle
    _ < Real.sqrt B * δ :=
      mul_lt_mul_of_pos_left (dist_comm wLp pLp ▸ hpLp_dist) (Real.sqrt_pos.mpr hB)
    _ = ε / 2 := by dsimp only [δ]; field_simp [(Real.sqrt_pos.mpr hB).ne']
    _ < ε := half_lt_self hε

/-- Every lattice translate `translateLp (β * k) (dualGeneratorLp β h)` belongs to
`Gabor.shiftInvariantSubspaceLp β h`. -/
theorem translateLp_dualGeneratorLp_mem_shiftInvariantSubspaceLp
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    (hbound : ∀ᵐ t ∂volume,
      β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B) (k : ℤ) :
    translateLp (β * k) (dualGeneratorLp β h) ∈ shiftInvariantSubspaceLp β h := by
  have hmem := dualGeneratorLp_mem_shiftInvariantSubspaceLp hβ hA hAB hbound
  let T := (translateLp (β * k)).toLinearIsometry.toContinuousLinearMap
  have hinv : Submodule.span ℂ (Set.range fun n : ℤ ↦ translateLp (β * n) h) ≤
      (shiftInvariantSubspaceLp β h).comap T.toLinearMap := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨n, rfl⟩
    change translateLp (β * k) (translateLp (β * n) h) ∈ shiftInvariantSubspaceLp β h
    rw [← translateLp_add,
      show β * (k : ℝ) + β * (n : ℝ) = β * ((k + n : ℤ) : ℝ) by push_cast; ring]
    exact translateLp_mem_shiftInvariantSubspaceLp β h (k + n)
  have hclosed_V : IsClosed (SetLike.coe (shiftInvariantSubspaceLp β h)) :=
    shiftInvariantSubspaceLp_def β h ▸ Submodule.isClosed_topologicalClosure _
  have hclosed : IsClosed (SetLike.coe ((shiftInvariantSubspaceLp β h).comap T.toLinearMap)) :=
    hclosed_V.preimage T.continuous
  have htop :
      shiftInvariantSubspaceLp β h ≤ (shiftInvariantSubspaceLp β h).comap T.toLinearMap := by
    rw [shiftInvariantSubspaceLp_def] at hinv hclosed ⊢
    exact Submodule.topologicalClosure_minimal _ hinv hclosed
  exact htop hmem

private lemma inner_translateLp_dualGeneratorLp_integrand
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A : ℝ} (hβ : 0 < β) (hA : 0 < A)
    (hbound : ∀ᵐ t ∂volume, β * A ≤ lpPeriodizationPsi h β t) (j k : ℤ) :
    let Φ := Lp.fourierTransformₗᵢ ℝ ℂ
    (fun γ : ℝ ↦ ⟪(Φ (translateLp (β * j) h) : ℝ → ℂ) γ,
        (Φ (translateLp (β * k) (dualGeneratorLp β h)) : ℝ → ℂ) γ⟫_ℂ) =ᵐ[volume] fun γ : ℝ ↦
      (β : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((β * ((j - k : ℤ) : ℝ) : ℝ) : ℂ) * (γ : ℂ)) *
        ((‖(Φ h : ℝ → ℂ) γ‖ ^ 2 / lpPeriodizationPsi h β γ : ℝ) : ℂ) := by
  let Φ := Lp.fourierTransformₗᵢ ℝ ℂ; let hhat := Φ h
  have hu_ft : (⇑(Φ (translateLp (β * j) h)) : ℝ → ℂ) =ᵐ[volume]
      fun γ ↦ Complex.exp (2 * Real.pi * Complex.I * (-(β * j : ℝ) : ℂ) * (γ : ℂ)) * hhat γ := by
    have htr : Φ (translateLp (β * j) h) = modulateLp (-(β * j)) hhat := by
      simpa [Φ, hhat, timeFreqShiftLp_apply, modulateLp_zero] using
        fourierTransform_timeFreqShiftLp (β * j) 0 h
    rw [htr]; filter_upwards [coeFn_modulateLp (-(β * j)) hhat] with γ hγ
    rw [hγ, modulateFun_apply]; push_cast; rfl
  have hv_ft : (⇑(Φ (translateLp (β * k) (dualGeneratorLp β h))) : ℝ → ℂ) =ᵐ[volume]
      fun γ ↦ Complex.exp (2 * Real.pi * Complex.I * (-(β * k : ℝ) : ℂ) * (γ : ℂ)) *
        lpDualMultiplier β h γ := by
    have htr : Φ (translateLp (β * k) (dualGeneratorLp β h)) =
        modulateLp (-(β * k)) (Φ (dualGeneratorLp β h)) := by
      simpa [Φ, timeFreqShiftLp_apply, modulateLp_zero] using
        fourierTransform_timeFreqShiftLp (β * k) 0 (dualGeneratorLp β h)
    rw [htr]; filter_upwards [coeFn_modulateLp (-(β * k)) (Φ (dualGeneratorLp β h)),
      fourierTransform_dualGeneratorLp hβ hA hbound] with γ h1 h2
    rw [h1, modulateFun_apply, h2]; push_cast; rfl
  filter_upwards [hu_ft, hv_ft, hbound] with γ h1 h2 hlo
  have hpos : 0 < lpPeriodizationPsi h β γ := lt_of_lt_of_le (mul_pos hβ hA) hlo
  rw [h1, h2, lpDualMultiplier_apply, ite_eq_right (fun h0 ↦ absurd h0 hpos.ne'),
    RCLike.inner_apply, map_mul, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I]
  have hconj_h : (starRingEnd ℂ) ((hhat : ℝ → ℂ) γ) * (hhat : ℝ → ℂ) γ =
      ((‖(hhat : ℝ → ℂ) γ‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', Complex.ofReal_pow]
  have hexp_eq :
      Complex.exp (2 * (Real.pi : ℂ) * (-Complex.I) * (-((β * (j : ℝ) : ℝ) : ℂ)) * (γ : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((β * (k : ℝ) : ℝ) : ℂ)) * (γ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((β * ((j - k : ℤ) : ℝ) : ℝ) : ℂ) * (γ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = (β : ℂ) *
        (Complex.exp (2 * (Real.pi : ℂ) * (-Complex.I) * (-((β * (j : ℝ) : ℝ) : ℂ)) * (γ : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((β * (k : ℝ) : ℝ) : ℂ)) * (γ : ℂ))) *
        (((starRingEnd ℂ) ((hhat : ℝ → ℂ) γ) * (hhat : ℝ → ℂ) γ) /
          (lpPeriodizationPsi h β γ : ℂ)) := by ring
    _ = _ := by rw [hexp_eq, hconj_h, Complex.ofReal_div]

private lemma integral_Ico_exp_dirac {β : ℝ} (hβ : 0 < β) (j k : ℤ) :
    (∫ γ in Set.Ico 0 (1 / β),
      (β : ℂ) * Complex.exp
        (2 * Real.pi * Complex.I * ((β * ((j - k : ℤ) : ℝ) : ℝ) : ℂ) * (γ : ℂ))) =
      if j = k then 1 else 0 := by
  have hp : 0 < 1 / β := one_div_pos.mpr hβ
  rw [restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_const_mul]
  by_cases hjk : j = k
  · subst hjk; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hβ.ne')]
  · rw [ite_eq_right (fun h0 ↦ absurd h0 hjk)]
    have hc : 2 * (Real.pi : ℂ) * Complex.I * ((β * ((j - k : ℤ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr
          (mul_ne_zero hβ.ne' (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hjk))))
    rw [integral_exp_mul_complex hc]
    have hexp : (2 * (Real.pi : ℂ) * Complex.I * ((β * ((j - k : ℤ) : ℝ) : ℝ) : ℂ)) *
        ((1 / β : ℝ) : ℂ) = ((j - k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'; field_simp [hβ']
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]; simp

/-- Exact biorthogonality between `{translateLp (β * j) h}` and
`{translateLp (β * k) (dualGeneratorLp β h)}` in `L²(ℝ, ℂ)`. -/
theorem inner_translateLp_dualGeneratorLp_eq_ite
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (_hAB : A ≤ B)
    (hbound : ∀ᵐ t ∂volume,
      β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B) (j k : ℤ) :
    ⟪translateLp (β * j) h, translateLp (β * k) (dualGeneratorLp β h)⟫_ℂ =
      if j = k then 1 else 0 := by
  let Φ := Lp.fourierTransformₗᵢ ℝ ℂ; let hhat := Φ h
  let u := translateLp (β * j) h; let v := translateLp (β * k) (dualGeneratorLp β h)
  let c : ℂ := 2 * Real.pi * Complex.I * ((β * ((j - k : ℤ) : ℝ) : ℝ) : ℂ)
  let g_int : ℝ → ℂ := fun γ ↦ (β : ℂ) * Complex.exp (c * (γ : ℂ)) *
    ((‖(hhat : ℝ → ℂ) γ‖ ^ 2 / lpPeriodizationPsi h β γ : ℝ) : ℂ)
  have hint_ae :=
    inner_translateLp_dualGeneratorLp_integrand hβ hA (hbound.mono fun _ hγ ↦ hγ.1) j k
  rw [← Φ.inner_map_map u v, L2.inner_def, integral_congr_ae hint_ae]
  have hint_g : Integrable g_int volume := (L2.integrable_inner (Φ u) (Φ v)).congr hint_ae
  have hp : 0 < 1 / β := one_div_pos.mpr hβ
  have hIco_int (n : ℤ) :
      IntegrableOn (fun γ : ℝ ↦ g_int (γ + (n : ℝ) * (1 / β))) (Set.Ico 0 (1 / β)) volume := by
    have hpre : (fun γ : ℝ ↦ γ + (n : ℝ) * (1 / β)) ⁻¹'
        Set.Ico ((n : ℝ) * (1 / β)) (((n + 1 : ℤ) : ℝ) * (1 / β)) = Set.Ico 0 (1 / β) := by
      ext γ; simp only [Set.mem_preimage, Set.mem_Ico, Int.cast_add, Int.cast_one]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith⟩⟩
    exact ((measurePreserving_add_right (volume : Measure ℝ) ((n : ℝ) * (1 / β)))
      |>.integrableOn_comp_preimage (measurableEmbedding_addRight _)
        (s := Set.Ico ((n : ℝ) * (1 / β)) (((n + 1 : ℤ) : ℝ) * (1 / β)))).mpr
      hint_g.integrableOn |>.congr_set_ae (by rw [hpre])
  have hnorm_sum :
      Summable fun n : ℤ ↦ ∫ γ in Set.Ico 0 (1 / β), ‖g_int (γ + (n : ℝ) * (1 / β))‖ := by
    simp_rw [integral_Ico_shift_eq (fun γ ↦ ‖g_int γ‖)]
    exact (hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) (pairwise_disjoint_Ico_int_mul hp)
      (by rw [iUnion_Ico_int_mul hp, integrableOn_univ]; exact hint_g.norm)).summable
  have hfin_int :
      ∑' n : ℤ, ∫⁻ γ in Set.Ico 0 (1 / β), ‖g_int (γ + (n : ℝ) * (1 / β))‖ₑ ∂volume < ⊤ := by
    have heq_sum :
        (∑' n : ℤ, ∫⁻ γ in Set.Ico 0 (1 / β), ‖g_int (γ + (n : ℝ) * (1 / β))‖ₑ ∂volume) =
          ENNReal.ofReal
            (∑' n : ℤ, ∫ γ in Set.Ico 0 (1 / β), ‖g_int (γ + (n : ℝ) * (1 / β))‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_sum]
      refine tsum_congr fun n ↦ ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hIco_int n).norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun _ ↦ (ofReal_norm _).symm
    rw [heq_sum]; exact ENNReal.ofReal_lt_top
  have hsplit : (∫ γ : ℝ, g_int γ) =
      ∑' n : ℤ, ∫ γ in Set.Ico 0 (1 / β), g_int (γ + (n : ℝ) * (1 / β)) := by
    rw [← setIntegral_univ, ← iUnion_Ico_int_mul hp, integral_iUnion (fun _ ↦ measurableSet_Ico)
      (pairwise_disjoint_Ico_int_mul hp) hint_g.integrableOn]
    exact tsum_congr fun n ↦ (integral_Ico_shift_eq g_int n).symm
  have hswap : (∑' n : ℤ, ∫ γ in Set.Ico 0 (1 / β), g_int (γ + (n : ℝ) * (1 / β))) =
      ∫ γ in Set.Ico 0 (1 / β), ∑' n : ℤ, g_int (γ + (n : ℝ) * (1 / β)) :=
    (integral_tsum (fun n ↦ (hIco_int n).aestronglyMeasurable) hfin_int.ne).symm
  have hper_piece (γ : ℝ) (n : ℤ) :
      g_int (γ + (n : ℝ) * (1 / β)) = (β : ℂ) * Complex.exp (c * (γ : ℂ)) *
        ((‖(hhat : ℝ → ℂ) (γ + n / β)‖ ^ 2 / lpPeriodizationPsi h β γ : ℝ) : ℂ) := by
    dsimp only [g_int, c]
    have harg1 :
        2 * Real.pi * Complex.I * ((β * ((j - k : ℤ) : ℝ) : ℝ) : ℂ) *
          ((γ + (n : ℝ) * (1 / β) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((β * ((j - k : ℤ) : ℝ) : ℝ) : ℂ) * (γ : ℂ) +
          (((j - k) * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'; field_simp [hβ']
    rw [harg1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      show γ + (n : ℝ) * (1 / β) = γ + (n : ℝ) / β by ring,
      lpPeriodizationPsi_add_zsmul_inv h hβ.ne' n γ]
  have hcollapse :
      (∫ γ in Set.Ico 0 (1 / β), ∑' n : ℤ, g_int (γ + (n : ℝ) * (1 / β))) =
      ∫ γ in Set.Ico 0 (1 / β), (β : ℂ) * Complex.exp (c * (γ : ℂ)) := by
    refine setIntegral_congr_ae measurableSet_Ico ((ae_restrict_iff' measurableSet_Ico).mp ?_)
    filter_upwards [ae_restrict_of_ae hbound, ae_summable_lpPeriodizationPsi h hβ]
      with γ ⟨hlo, _⟩ hsum_psi
    have hpos : 0 < lpPeriodizationPsi h β γ := lt_of_lt_of_le (mul_pos hβ hA) hlo
    simp_rw [hper_piece γ _, tsum_mul_left]
    have hs_real :
        Summable fun n : ℤ ↦ ‖(hhat : ℝ → ℂ) (γ + n / β)‖ ^ 2 / lpPeriodizationPsi h β γ :=
      hsum_psi.1.div_const _
    have hsum1 : (∑' n : ℤ,
        ((‖(hhat : ℝ → ℂ) (γ + n / β)‖ ^ 2 / lpPeriodizationPsi h β γ : ℝ) : ℂ)) = 1 := by
      have hmap := (hs_real.hasSum.map Complex.ofRealHom Complex.continuous_ofReal).tsum_eq
      simp only [Function.comp_apply, Complex.ofRealHom_eq_coe] at hmap
      rw [hmap, tsum_div_const, ← lpPeriodizationPsi_apply, div_self hpos.ne', Complex.ofReal_one]
    rw [hsum1, mul_one]
  exact hsplit.trans (hswap.trans (hcollapse.trans (integral_Ico_exp_dirac hβ j k)))

private lemma completeSpace_shiftInvariantSubspaceLp (β : ℝ) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    CompleteSpace (shiftInvariantSubspaceLp β h) :=
  shiftInvariantSubspaceLp_def β h ▸ (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private lemma shiftBasisLp_dualFamily_eq
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    (hbound : ∀ᵐ t ∂volume,
      β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B) :
    (fun k : ℤ ↦
      (⟨translateLp (β * k) (dualGeneratorLp β h),
        translateLp_dualGeneratorLp_mem_shiftInvariantSubspaceLp hβ hA hAB hbound k⟩ :
        shiftInvariantSubspaceLp β h)) =
      (have : CompleteSpace (shiftInvariantSubspaceLp β h) :=
          completeSpace_shiftInvariantSubspaceLp β h;
        (isRieszBasis_shiftBasisLp_of_periodization_bounds
          hβ hA hAB hbound).isHilbertFrame.dualFamily) := by
  have hb := isRieszBasis_shiftBasisLp_of_periodization_bounds hβ hA hAB hbound
  have : CompleteSpace (shiftInvariantSubspaceLp β h) := completeSpace_shiftInvariantSubspaceLp β h
  refine hb.eq_dualFamily_of_biorthogonal fun k j ↦ ?_
  change ⟪translateLp (β * k) (dualGeneratorLp β h), translateLp (β * j) h⟫_ℂ =
    if k = j then 1 else 0
  rw [← inner_conj_symm, inner_translateLp_dualGeneratorLp_eq_ite hβ hA hAB hbound j k]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hjk : j ≠ k := Ne.symm hkj; simp [hkj, hjk]

/-- Unconditional biorthogonal expansion in `L²(ℝ, ℂ)` using `{translateLp (β * n) h}` as primal
basis and `{translateLp (β * n) (dualGeneratorLp β h)}` as dual family:
`f = ∑' n : ℤ, ⟪translateLp (β * n) (dualGeneratorLp β h), f⟫_ℂ • translateLp (β * n) h`. -/
theorem hasSum_translateLp_dualGeneratorLp
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    (hbound : ∀ᵐ t ∂volume,
      β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ shiftInvariantSubspaceLp β h) :
    HasSum (fun n : ℤ ↦
      ⟪translateLp (β * n) (dualGeneratorLp β h), f⟫_ℂ • translateLp (β * n) h) f := by
  have hb := isRieszBasis_shiftBasisLp_of_periodization_bounds hβ hA hAB hbound
  have : CompleteSpace (shiftInvariantSubspaceLp β h) := completeSpace_shiftInvariantSubspaceLp β h
  have hmap := (shiftInvariantSubspaceLp β h).subtypeL.hasSum
    (hb.isHilbertFrame.hasSum_dualFamily_inner ⟨f, hf⟩)
  rw [← shiftBasisLp_dualFamily_eq hβ hA hAB hbound] at hmap; simpa using hmap

/-- Unconditional biorthogonal expansion in `L²(ℝ, ℂ)` using `{translateLp (β * n) h}` as analysis
family and `{translateLp (β * n) (dualGeneratorLp β h)}` as dual synthesis basis:
`f = ∑' n : ℤ, ⟪translateLp (β * n) h, f⟫_ℂ • translateLp (β * n) (dualGeneratorLp β h)`. -/
theorem hasSum_dualGeneratorLp_translateLp
    {h : Lp ℂ 2 (volume : Measure ℝ)} {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    (hbound : ∀ᵐ t ∂volume,
      β * A ≤ lpPeriodizationPsi h β t ∧ lpPeriodizationPsi h β t ≤ β * B)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ shiftInvariantSubspaceLp β h) :
    HasSum (fun n : ℤ ↦
      ⟪translateLp (β * n) h, f⟫_ℂ • translateLp (β * n) (dualGeneratorLp β h)) f := by
  have hb := isRieszBasis_shiftBasisLp_of_periodization_bounds hβ hA hAB hbound
  have : CompleteSpace (shiftInvariantSubspaceLp β h) := completeSpace_shiftInvariantSubspaceLp β h
  have hmap := (shiftInvariantSubspaceLp β h).subtypeL.hasSum
    (hb.isHilbertFrame.hasSum_inner_dualFamily ⟨f, hf⟩)
  rw [← shiftBasisLp_dualFamily_eq hβ hA hAB hbound] at hmap; simpa using hmap

/-! ### Non-vacuity witness on `gaussianWindowLp` -/

/-- Non-vacuity witness: unit integer shifts of `Gabor.gaussianWindowLp` form a Riesz basis of
`Gabor.shiftInvariantSubspaceLp 1 Gabor.gaussianWindowLp`, with nonzero biorthogonal dual generator
`Gabor.dualGeneratorLp 1 Gabor.gaussianWindowLp`. -/
theorem exists_isRieszBasis_shiftBasisLp_gaussianWindowLp :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
      InnerProductSpace.IsRieszBasis ℂ (shiftBasisLp 1 gaussianWindowLp) A B ∧
      dualGeneratorLp 1 gaussianWindowLp ≠ 0 := by
  have hpsi_eq (t : ℝ) : periodizationPsi gaussianWindow 1 t =
      Real.sqrt 2 * ∑' n : ℤ, Real.exp (-2 * Real.pi * (t + n) ^ 2) := by
    rw [periodizationPsi_apply, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [div_one, fourier_gaussianWindow, gaussianWindow_apply, norm_mul, Complex.norm_real,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _), Real.norm_of_nonneg (Real.exp_nonneg _),
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.exp_natCast_mul]
    congr 2; push_cast; ring
  let A : ℝ := Real.sqrt 2 * Real.exp (-2 * Real.pi)
  let B : ℝ := Real.sqrt 2 * ∑' n : ℤ, Real.exp (-Real.pi * |(n : ℝ)|) * Real.exp (2 * Real.pi)
  have hA : 0 < A := by positivity
  have hsum_dom : Summable fun n : ℤ ↦ Real.exp (-Real.pi * |(n : ℝ)|) * Real.exp (2 * Real.pi) :=
    (summable_int_iff_summable_nat_and_neg.mpr <| by
      have hnat : Summable fun n : ℕ ↦ (Real.exp (-Real.pi)) ^ n :=
        summable_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))
      exact ⟨hnat.congr fun n ↦ by simp [← Real.exp_natCast_mul, mul_comm],
        hnat.congr fun n ↦ by simp [← Real.exp_natCast_mul, mul_comm]⟩).mul_right
      (Real.exp (2 * Real.pi))
  have hdom_point (t : ℝ) (n : ℤ) : Real.exp (-2 * Real.pi * (t + n) ^ 2) ≤
      Real.exp (-Real.pi * |((⌊t⌋ + n : ℤ) : ℝ)|) * Real.exp (2 * Real.pi) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have htri : |((⌊t⌋ + n : ℤ) : ℝ)| - 1 ≤ |t + n| := by
      have hk1 : |t - ⌊t⌋| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]; linarith [Int.lt_floor_add_one t]
      have htr := abs_add_le (t + n) (-(t - ⌊t⌋))
      rw [abs_neg, show t + n + -(t - ⌊t⌋) = ((⌊t⌋ + n : ℤ) : ℝ) by push_cast; ring] at htr
      linarith
    have hsq : |t + n| ≤ 2 * (t + n) ^ 2 + 1 := by
      rcases le_total |t + n| 1 with h1 | h1 <;>
        [linarith [sq_nonneg (t + n)]; nlinarith [sq_abs (t + n)]]
    nlinarith [Real.pi_pos]
  have hbounds (t : ℝ) : 1 * A ≤ periodizationPsi gaussianWindow 1 t ∧
      periodizationPsi gaussianWindow 1 t ≤ 1 * B := by
    have hsum_t : Summable fun n : ℤ ↦ Real.exp (-2 * Real.pi * (t + n) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (hdom_point t)
        ((Equiv.addLeft ⌊t⌋).summable_iff.mpr hsum_dom)
    rw [hpsi_eq t, one_mul, one_mul]
    refine ⟨mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2),
      mul_le_mul_of_nonneg_left ((hsum_t.tsum_le_tsum (hdom_point t)
        ((Equiv.addLeft ⌊t⌋).summable_iff.mpr hsum_dom)).trans_eq ((Equiv.addLeft ⌊t⌋).tsum_eq
          (fun n : ℤ ↦ Real.exp (-Real.pi * |(n : ℝ)|) * Real.exp (2 * Real.pi))))
        (Real.sqrt_nonneg 2)⟩
    let n₀ : ℤ := -⌊t⌋
    have h01 : 0 ≤ t + (n₀ : ℝ) ∧ t + (n₀ : ℝ) < 1 := by
      dsimp only [n₀]; push_cast
      exact ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
    have hsq1 : (t + (n₀ : ℝ)) ^ 2 ≤ 1 := by nlinarith
    exact (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])).trans
      (hsum_t.le_tsum n₀ fun _ _ ↦ (Real.exp_pos _).le)
  have hAB : A ≤ B := by linarith [(hbounds 0).1, (hbounds 0).2]
  have hae_bound : ∀ᵐ t ∂volume, 1 * A ≤ lpPeriodizationPsi gaussianWindowLp 1 t ∧
      lpPeriodizationPsi gaussianWindowLp 1 t ≤ 1 * B := by
    have hae := lpPeriodizationPsi_ae_eq_periodizationPsi integrable_gaussianWindow
      memLp_two_gaussianWindow 1
    rw [← gaussianWindowLp_def] at hae; filter_upwards [hae] with t ht; rw [ht]; exact hbounds t
  have hb := isRieszBasis_shiftBasisLp_of_periodization_bounds one_pos hA hAB hae_bound
  have hne : dualGeneratorLp 1 gaussianWindowLp ≠ 0 := fun h0 ↦ by
    have hin := inner_translateLp_dualGeneratorLp_eq_ite one_pos hA hAB hae_bound 0 0
    simp only [Int.cast_zero, mul_zero, translateLp_zero, h0, inner_zero_right, ↓reduceIte] at hin
    exact zero_ne_one hin
  exact ⟨A, B, hA, hAB, hb, hne⟩

end Gabor
