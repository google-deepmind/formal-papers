module

public import PaperLib.Analysis.Gabor.DualWindow
public import PaperLib.Analysis.Gabor.GaussianWindow

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Gabor Analysis: Phase-Space Density Theorem for Biorthogonal and Riesz Gabor Systems

Sharp necessary density condition `1 ≤ |α * β|` (Ramanathan–Steger / Balian–Low / Heil Riesz
density barrier) for regular orthonormal Gabor systems, Gabor Riesz sequences, and biorthogonal
Gabor Bessel pairs on `L²(ℝ, ℂ)`, proved via periodized Parseval integration and continuous
functional calculus of the coerced Gram matrix `(T_g^* T_g)^{-1/2}` on `ℓ²(ℤ × ℤ, ℂ)`.

## Main declarations

- Biorthogonality predicates (`Gabor`): `IsBiorthogonalGaborLp`, `isBiorthogonalGaborLp_def`,
  `isBiorthogonalGaborLp_iff`, `IsBiorthogonalGaborLp.symm`, `isBiorthogonalGaborLp_comm`,
  `IsBiorthogonalGaborLp.ne_zero_left`, `IsBiorthogonalGaborLp.ne_zero_right`,
  `isBiorthogonalGaborLp_self_iff_orthonormal`, `IsBiorthogonalGabor`, `isBiorthogonalGabor_def`,
  `isBiorthogonalGabor_iff`, `IsBiorthogonalGabor.memLp_left`,
  `IsBiorthogonalGabor.memLp_right`, `IsBiorthogonalGabor.symm`, `isBiorthogonalGabor_comm`,
  `isBiorthogonalGabor_congr_ae`.
- Riesz bridge (`Gabor`): `isBiorthogonalGaborLp_isRieszSequence`,
  `IsRieszSequence.one_le_mul_of_isGaborBessel`.
- Orthonormal, Riesz, and biorthogonal density (`Gabor`):
  `orthonormal_gaborSystemLp_one_le_abs_mul`, `orthonormal_gaborSystemLp_one_le_mul`,
  `not_orthonormal_gaborSystemLp_of_abs_mul_lt_one`,
  `not_orthonormal_gaborSystemLp_of_mul_lt_one`, `isRieszSequence_gaborSystemLp_one_le_abs_mul`,
  `isRieszSequence_gaborSystemLp_one_le_mul`, `not_isRieszSequence_gaborSystemLp_of_abs_mul_lt_one`,
  `not_isRieszSequence_gaborSystemLp_of_mul_lt_one`,
  `IsBiorthogonalGaborLp.one_le_abs_mul_of_isGaborBesselLp`,
  `IsBiorthogonalGaborLp.one_le_mul_of_isGaborBesselLp`,
  `IsBiorthogonalGabor.one_le_abs_mul_of_isGaborBessel`,
  `IsBiorthogonalGabor.one_le_mul_of_isGaborBessel`,
  `not_isBiorthogonalGaborLp_of_abs_mul_lt_one`, `not_isBiorthogonalGaborLp_of_mul_lt_one`,
  `not_isBiorthogonalGabor_of_abs_mul_lt_one`, `not_isBiorthogonalGabor_of_mul_lt_one`.
- Non-vacuity and sharpness witnesses (`Gabor`): `orthonormal_indicator_Ico_one_one`,
  `not_orthonormal_gaborSystemLp_half_one`,
  `not_isRieszSequence_gaborSystemLp_half_one`,
  `not_isBiorthogonalGabor_gaussian_half_one`.

## References

* Hai Lin, Jinhong Yuan, *On Delay-Doppler Plane Orthogonal Pulse*, arXiv:2301.06721 (2023)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate lp

namespace Gabor

/-! ### Biorthogonal Gabor systems on `L²(ℝ, ℂ)` and `ℝ → ℂ` -/

/-- Predicate that two windows `g, γ ∈ L²(ℝ, ℂ)` generate biorthogonal Gabor systems at `(α, β)`.
The inner product `⟪γ_{k₂, m₂}, g_{k₁, m₁}⟫_ℂ` follows Mathlib's conjugate-left convention. -/
def IsBiorthogonalGaborLp (g γ : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) : Prop :=
  ∀ k₁ m₁ k₂ m₂ : ℤ,
    ⟪gaborSystemLp γ α β (k₂, m₂), gaborSystemLp g α β (k₁, m₁)⟫_ℂ =
      if k₁ = k₂ ∧ m₁ = m₂ then 1 else 0

/-- Definitional unfolding of `Gabor.IsBiorthogonalGaborLp`. -/
theorem isBiorthogonalGaborLp_def (g γ : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    IsBiorthogonalGaborLp g γ α β =
      ∀ k₁ m₁ k₂ m₂ : ℤ,
        ⟪gaborSystemLp γ α β (k₂, m₂), gaborSystemLp g α β (k₁, m₁)⟫_ℂ =
          if k₁ = k₂ ∧ m₁ = m₂ then 1 else 0 := by rfl

/-- Equivalence characterization of `Gabor.IsBiorthogonalGaborLp`. -/
@[simp, grind =]
theorem isBiorthogonalGaborLp_iff {g γ : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} :
    IsBiorthogonalGaborLp g γ α β ↔
      ∀ k₁ m₁ k₂ m₂ : ℤ,
        ⟪gaborSystemLp γ α β (k₂, m₂), gaborSystemLp g α β (k₁, m₁)⟫_ℂ =
          if k₁ = k₂ ∧ m₁ = m₂ then 1 else 0 := by rfl

/-- Symmetry of `IsBiorthogonalGaborLp`. -/
theorem IsBiorthogonalGaborLp.symm {g γ : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (h : IsBiorthogonalGaborLp g γ α β) : IsBiorthogonalGaborLp γ g α β := by
  intro k₁ m₁ k₂ m₂
  have h1 := congrArg (starRingEnd ℂ) (h k₂ m₂ k₁ m₁)
  rw [inner_conj_symm] at h1
  refine h1.trans ?_
  by_cases heq : k₁ = k₂ ∧ m₁ = m₂
  · rcases heq with ⟨rfl, rfl⟩; simp
  · have hne : ¬ (k₂ = k₁ ∧ m₂ = m₁) := fun ⟨h1, h2⟩ ↦ heq ⟨h1.symm, h2.symm⟩
    simp [heq, hne]

/-- Symmetry equivalence for `IsBiorthogonalGaborLp`. -/
theorem isBiorthogonalGaborLp_comm {g γ : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} :
    IsBiorthogonalGaborLp g γ α β ↔ IsBiorthogonalGaborLp γ g α β :=
  ⟨IsBiorthogonalGaborLp.symm, IsBiorthogonalGaborLp.symm⟩

/-- Neither window of a biorthogonal `L²` Gabor pair can be zero. -/
theorem IsBiorthogonalGaborLp.ne_zero_left {g γ : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (h : IsBiorthogonalGaborLp g γ α β) : g ≠ 0 := by
  rintro rfl
  have h00 := h 0 0 0 0
  simp [gaborSystemLp_apply] at h00

/-- Right window of a biorthogonal `L²` Gabor pair is nonzero. -/
theorem IsBiorthogonalGaborLp.ne_zero_right {g γ : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (h : IsBiorthogonalGaborLp g γ α β) : γ ≠ 0 := h.symm.ne_zero_left

/-- Self-biorthogonality `IsBiorthogonalGaborLp g g α β` coincides with `Orthonormal`. -/
theorem isBiorthogonalGaborLp_self_iff_orthonormal {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} : IsBiorthogonalGaborLp g g α β ↔ Orthonormal ℂ (gaborSystemLp g α β) := by
  rw [isBiorthogonalGaborLp_iff, orthonormal_iff_ite]
  refine ⟨fun h ⟨k₂, m₂⟩ ⟨k₁, m₁⟩ ↦ ?_, fun h k₁ m₁ k₂ m₂ ↦ ?_⟩
  · simpa [Prod.ext_iff, eq_comm] using h k₁ m₁ k₂ m₂
  · simpa [Prod.ext_iff, eq_comm] using h (k₂, m₂) (k₁, m₁)

/-- Pointwise biorthogonality predicate for two `L²(ℝ, ℂ)` functions `g, γ : ℝ → ℂ`. -/
def IsBiorthogonalGabor (g γ : ℝ → ℂ) (α β : ℝ) : Prop :=
  ∃ (hg : MemLp g 2 volume) (hγ : MemLp γ 2 volume),
    IsBiorthogonalGaborLp (hg.toLp g) (hγ.toLp γ) α β

/-- Definitional unfolding of `Gabor.IsBiorthogonalGabor`. -/
theorem isBiorthogonalGabor_def (g γ : ℝ → ℂ) (α β : ℝ) :
    IsBiorthogonalGabor g γ α β =
      ∃ (hg : MemLp g 2 volume) (hγ : MemLp γ 2 volume),
        IsBiorthogonalGaborLp (hg.toLp g) (hγ.toLp γ) α β := by rfl

/-- Equivalence characterization of `Gabor.IsBiorthogonalGabor`. -/
@[simp, grind =]
theorem isBiorthogonalGabor_iff {g γ : ℝ → ℂ} {α β : ℝ} :
    IsBiorthogonalGabor g γ α β ↔
      ∃ (hg : MemLp g 2 volume) (hγ : MemLp γ 2 volume),
        IsBiorthogonalGaborLp (hg.toLp g) (hγ.toLp γ) α β := by rfl

/-- Left window of a biorthogonal pair belongs to `L²(ℝ, ℂ)`. -/
theorem IsBiorthogonalGabor.memLp_left {g γ : ℝ → ℂ} {α β : ℝ}
    (h : IsBiorthogonalGabor g γ α β) : MemLp g 2 volume := h.1

/-- Right window of a biorthogonal pair belongs to `L²(ℝ, ℂ)`. -/
theorem IsBiorthogonalGabor.memLp_right {g γ : ℝ → ℂ} {α β : ℝ}
    (h : IsBiorthogonalGabor g γ α β) : MemLp γ 2 volume := h.2.1

/-- Symmetry of `IsBiorthogonalGabor`. -/
theorem IsBiorthogonalGabor.symm {g γ : ℝ → ℂ} {α β : ℝ}
    (h : IsBiorthogonalGabor g γ α β) : IsBiorthogonalGabor γ g α β :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Symmetry equivalence for `IsBiorthogonalGabor`. -/
theorem isBiorthogonalGabor_comm {g γ : ℝ → ℂ} {α β : ℝ} :
    IsBiorthogonalGabor g γ α β ↔ IsBiorthogonalGabor γ g α β :=
  ⟨IsBiorthogonalGabor.symm, IsBiorthogonalGabor.symm⟩

/-- Almost-everywhere invariance of `IsBiorthogonalGabor`. -/
theorem isBiorthogonalGabor_congr_ae {g₁ g₂ γ₁ γ₂ : ℝ → ℂ} (hg : g₁ =ᵐ[volume] g₂)
    (hγ : γ₁ =ᵐ[volume] γ₂) (α β : ℝ) :
    IsBiorthogonalGabor g₁ γ₁ α β ↔ IsBiorthogonalGabor g₂ γ₂ α β :=
  ⟨fun ⟨hg₁, hγ₁, h⟩ ↦ ⟨hg₁.ae_eq hg, hγ₁.ae_eq hγ, by
    rwa [← MemLp.toLp_congr hg₁ (hg₁.ae_eq hg) hg,
      ← MemLp.toLp_congr hγ₁ (hγ₁.ae_eq hγ) hγ]⟩,
   fun ⟨hg₂, hγ₂, h⟩ ↦ ⟨hg₂.ae_eq hg.symm, hγ₂.ae_eq hγ.symm, by
    rwa [MemLp.toLp_congr (hg₂.ae_eq hg.symm) hg₂ hg,
      MemLp.toLp_congr (hγ₂.ae_eq hγ.symm) hγ₂ hγ]⟩⟩

/-! ### Biorthogonal Gabor Bessel pairs form Riesz sequences -/

private lemma isRieszSequence_of_biorthogonal_bessel {H ι : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {v w : ι → H} {Bv Bw : ℝ}
    (hne : Nonempty ι) (hb : ∀ i₁ i₂, ⟪w i₂, v i₁⟫_ℂ = if i₁ = i₂ then 1 else 0)
    (hv : InnerProductSpace.IsBesselFamily ℂ v Bv)
    (hw : InnerProductSpace.IsBesselFamily ℂ w Bw) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ v A B := by
  have hBw_pos : 0 < Bw := by
    obtain ⟨i₀⟩ := hne
    have h1 := hw.tsum_le (v i₀)
    have hle : ‖⟪w i₀, v i₀⟫_ℂ‖ ^ 2 ≤ ∑' j, ‖⟪w j, v i₀⟫_ℂ‖ ^ 2 :=
      (hw.summable (v i₀)).le_tsum i₀ fun _ _ ↦ sq_nonneg _
    rw [hb i₀ i₀] at hle
    simp only [↓reduceIte, norm_one, one_pow] at hle
    by_contra! hnonpos
    have : Bw * ‖v i₀‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnonpos (sq_nonneg _)
    linarith
  refine ⟨Bw⁻¹, max Bv Bw⁻¹,
    InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨inv_pos.mpr hBw_pos, le_max_right _ _, ?_⟩⟩
  intro s c
  set x : H := ∑ i ∈ s, c i • v i
  refine ⟨?_, ?_⟩
  · have hcoord : ∀ j ∈ s, ⟪w j, x⟫_ℂ = c j := fun j hj ↦ by
      simp only [x, inner_sum, inner_smul_right]
      have hterm : ∀ i ∈ s, c i * ⟪w j, v i⟫_ℂ = if i = j then c j else 0 := fun i _ ↦ by
        rw [hb i j]
        split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hj, ↓reduceIte]
    have hsum_s : ∑ j ∈ s, ‖c j‖ ^ 2 = ∑ j ∈ s, ‖⟪w j, x⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hcoord j hj]
    have hle_tsum : ∑ j ∈ s, ‖⟪w j, x⟫_ℂ‖ ^ 2 ≤ ∑' j, ‖⟪w j, x⟫_ℂ‖ ^ 2 :=
      (hw.summable x).sum_le_tsum s fun _ _ ↦ sq_nonneg _
    rw [hsum_s]
    exact (inv_mul_le_iff₀ hBw_pos).mpr (hle_tsum.trans (hw.tsum_le x))
  · let c₀ : lp (fun _ : ι ↦ ℂ) 2 := ∑ i ∈ s, lp.single 2 i (c i)
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hc₀_norm : ‖c₀‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      have hn := lp.norm_sum_single (E := fun _ : ι ↦ ℂ) (p := 2) (by rw [h2]; positivity) c s
      rw [h2] at hn
      simpa [c₀, Real.rpow_two] using hn
    have hsyn : hv.synthesisCLM c₀ = x := hv.synthesisCLM_sum_single s c
    calc ‖x‖ ^ 2 = ‖hv.synthesisCLM c₀‖ ^ 2 := by rw [hsyn]
      _ ≤ (‖hv.synthesisCLM‖ * ‖c₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hv.synthesisCLM.le_opNorm c₀) 2
      _ ≤ (√Bv * ‖c₀‖) ^ 2 := by gcongr; exact hv.norm_synthesisCLM_le
      _ = Bv * ‖c₀‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hv.nonneg]
      _ = Bv * ∑ i ∈ s, ‖c i‖ ^ 2 := by rw [hc₀_norm]
      _ ≤ max Bv Bw⁻¹ * ∑ i ∈ s, ‖c i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every biorthogonal pair of Gabor Bessel systems forms a Gabor Riesz sequence. -/
theorem isBiorthogonalGaborLp_isRieszSequence {g γ : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hbi : IsBiorthogonalGaborLp g γ α β) (hg : IsGaborBesselLp g α β)
    (hγ : IsGaborBesselLp γ α β) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (gaborSystemLp g α β) A B := by
  obtain ⟨Bg, hbg⟩ := isGaborBesselLp_iff.mp hg
  obtain ⟨Bγ, hbγ⟩ := isGaborBesselLp_iff.mp hγ
  refine isRieszSequence_of_biorthogonal_bessel ⟨(0, 0)⟩ (fun ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ ↦ ?_) hbg hbγ
  simpa [Prod.ext_iff] using hbi k₁ m₁ k₂ m₂

/-! ### Direct orthonormal Gabor density theorem (`1 ≤ |α * β|`) -/

private def unitIcoLp (n : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Ico n (n + 1)) measurableSet_Ico
    (by rw [Real.volume_Ico, add_sub_cancel_left]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

private lemma norm_unitIcoLp (n : ℝ) : ‖unitIcoLp n‖ = 1 := by
  rw [unitIcoLp, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp [Measure.real, Real.volume_Ico]

private lemma tsum_setIntegral_Ico_le_of_orthonormal_one {w : Lp ℂ 2 (volume : Measure ℝ)}
    {a : ℝ} (hw : Orthonormal ℂ (gaborSystemLp w a 1)) (n : ℕ) :
    Summable (fun k : ℤ ↦
      ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume) ∧
    (∑' k : ℤ,
      ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume) ≤ 1 := by
  have hn_lt : (n : ℝ) < (n : ℝ) + 1 := by linarith
  have hrow : ∀ k : ℤ,
      HasSum (fun m : ℤ ↦ ‖⟪gaborSystemLp w a 1 (k, m), unitIcoLp n⟫_ℂ‖ ^ 2)
        (∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume) := by
    intro k
    let w_tr : ℝ → ℂ := fun x ↦ star ((translateLp (a * k) w : ℝ → ℂ) x)
    have hinner : ∀ m : ℤ,
        ⟪gaborSystemLp w a 1 (k, m), unitIcoLp n⟫_ℂ = AddCircle.fourierCoeffOn hn_lt w_tr m := by
      intro m
      rw [gaborSystemLp_apply, one_mul, L2.inner_def, AddCircle.fourierCoeffOn_eq_integral]
      simp only [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, one_div_one, one_smul]
      rw [intervalIntegral.integral_of_le hn_lt.le,
        ← Measure.restrict_congr_set Ico_ae_eq_Ioc, ← integral_indicator measurableSet_Ico]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_modulateLp (m : ℝ) (translateLp (a * k) w),
        indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ico (a := (n : ℝ)) (b := n + 1))
          (hμs := by rw [Real.volume_Ico, add_sub_cancel_left]; exact ENNReal.ofReal_ne_top)
          (c := (1 : ℂ))] with x hm hf
      simp only [RCLike.inner_apply, show (unitIcoLp n : ℝ → ℂ) x =
        (Set.Ico (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ (1 : ℂ)) x from hf,
        Set.indicator_apply, Set.mem_Ico]
      split_ifs with hxn
      · rw [one_mul, timeFreqShiftLp_apply, hm, modulateFun_apply, smul_eq_mul, map_mul,
          show w_tr x = starRingEnd ℂ ((translateLp (a * k) w : ℝ → ℂ) x) from rfl]
        congr 1
        rw [← Complex.exp_conj, AddCircle.fourier_coe_apply]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_neg]
        push_cast; simp
      · rw [zero_mul]
    have hw_mem : MemLp w_tr 2 (volume.restrict (Set.Ioc (n : ℝ) ((n : ℝ) + 1))) :=
      ((Lp.memLp (translateLp (a * k) w)).restrict _).norm.mono'
        (continuous_star.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable _).restrict))
        (.of_forall fun x ↦ by simp [w_tr])
    have hP := AddCircle.hasSum_sq_fourierCoeffOn hn_lt hw_mem
    simp only [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, inv_one, one_smul] at hP
    rw [intervalIntegral.integral_of_le hn_lt.le,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP
    have heq_int : (∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖w_tr x‖ ^ 2 ∂volume) =
        ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [(coeFn_translateLp (a * k) w).filter_mono ae_restrict_le] with x hx
      dsimp only [w_tr]
      rw [norm_star, hx, translateFun_apply]
    rw [heq_int] at hP
    simpa only [hinner] using hP
  have hbessel := hw.isBesselFamily
  have hsum_prod : Summable (fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp w a 1 km, unitIcoLp n⟫_ℂ‖ ^ 2) :=
    hbessel.summable (unitIcoLp n)
  have htsum_le : ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp w a 1 km, unitIcoLp n⟫_ℂ‖ ^ 2 ≤ 1 := by
    simpa [norm_unitIcoLp] using hbessel.tsum_le (unitIcoLp n)
  have houter := ((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hsum_prod).2
  simp_rw [(hrow _).tsum_eq] at houter
  refine ⟨houter, ?_⟩
  calc ∑' k : ℤ, ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume
      = ∑' k : ℤ, ∑' m : ℤ, ‖⟪gaborSystemLp w a 1 (k, m), unitIcoLp n⟫_ℂ‖ ^ 2 :=
        tsum_congr fun k ↦ (hrow k).tsum_eq.symm
    _ = ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp w a 1 km, unitIcoLp n⟫_ℂ‖ ^ 2 :=
        hsum_prod.tsum_prod.symm
    _ ≤ 1 := htsum_le

private lemma iUnion_range_Ico_nat (M : ℕ) :
    (⋃ n ∈ Finset.range M, Set.Ico (n : ℝ) ((n : ℝ) + 1)) = Set.Ico (0 : ℝ) (M : ℝ) := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ico]
  constructor
  · rintro ⟨n, hn, hx1, hx2⟩
    refine ⟨(Nat.cast_nonneg n).trans hx1, hx2.trans_le ?_⟩
    exact_mod_cast hn
  · rintro ⟨hx0, hxM⟩
    refine ⟨⌊x⌋₊, Nat.floor_lt hx0 |>.mpr hxM, Nat.floor_le hx0, Nat.lt_floor_add_one x⟩

private lemma pairwiseDisjoint_Ico_nat' :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
  have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
  omega

private lemma one_le_of_orthonormal_one {w : Lp ℂ 2 (volume : Measure ℝ)} {a : ℝ}
    (ha : 0 < a) (hw : Orthonormal ℂ (gaborSystemLp w a 1)) : 1 ≤ a := by
  by_contra! ha_lt
  have hw_norm : ‖w‖ = 1 := by
    simpa [gaborSystemLp_apply] using hw.1 (0, 0)
  have hw_sq_int : Integrable (fun y : ℝ ↦ ‖(w : ℝ → ℂ) y‖ ^ 2) volume :=
    (Lp.memLp w).norm.integrable_sq
  have hw_norm_eq : ∫ y : ℝ, ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume = 1 := by
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := w) (g := w))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner w w)] at h
    have heq : ∫ x : ℝ, ‖(w : ℝ → ℂ) x‖ ^ 2 ∂volume = ‖w‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq] using h.symm
    rw [heq, hw_norm, one_pow]
  have htend : Tendsto (fun N : ℕ ↦
      ∫ y in Set.Ico (-(N : ℝ)) (N : ℝ), ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume) atTop (𝓝 1) := by
    let F : ℕ → ℝ → ℝ := fun N y ↦
      (Set.Ico (-(N : ℝ)) (N : ℝ)).indicator (fun y ↦ ‖(w : ℝ → ℂ) y‖ ^ 2) y
    have hlim : Tendsto (fun N : ℕ ↦ ∫ y : ℝ, F N y ∂volume) atTop
        (𝓝 (∫ y : ℝ, ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖(w : ℝ → ℂ) y‖ ^ 2)
        (fun N ↦ hw_sq_int.aestronglyMeasurable.indicator measurableSet_Ico) hw_sq_int
        (fun N ↦ .of_forall fun y ↦ by
          dsimp only [F]
          rw [Real.norm_eq_abs]
          by_cases hy : y ∈ Set.Ico (-(N : ℝ)) (N : ℝ)
          · simp [hy]
          · simp [hy])
        (.of_forall fun y ↦ ?_)
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (|y| + 1)) fun N hN ↦ ?_
      have hN' : |y| + 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
      have hy_mem : y ∈ Set.Ico (-(N : ℝ)) (N : ℝ) :=
        ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      simp [F, Set.indicator_of_mem hy_mem]
    simpa only [F, integral_indicator measurableSet_Ico, hw_norm_eq] using hlim
  let c : ℝ := (1 + a) / 2
  have hc_gt : a < c := by dsimp [c]; linarith
  have hc_lt : c < 1 := by dsimp [c]; linarith
  have hc_pos : 0 < c := ha.trans hc_gt
  obtain ⟨N₀, hN₀⟩ := (htend.eventually (Ioi_mem_nhds hc_lt)).exists
  let L : ℝ := (N₀ : ℝ)
  have hL_nonneg : 0 ≤ L := Nat.cast_nonneg N₀
  have hL_int : c ≤ ∫ y in Set.Ico (-L) L, ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume := hN₀.le
  let f : ℕ → ℤ → ℝ := fun n k ↦
    ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume
  have hrow : ∀ n : ℕ, Summable (f n) ∧ ∑' k : ℤ, f n k ≤ 1 := fun n ↦
    tsum_setIntegral_Ico_le_of_orthonormal_one hw n
  have hshift_int : ∀ k : ℤ,
      Integrable (fun x : ℝ ↦ ‖(w : ℝ → ℂ) (x - a * k)‖ ^ 2) volume := fun k ↦
    hw_sq_int.comp_sub_right (a * k)
  obtain ⟨M, hM_max⟩ := exists_nat_gt (max ((2 * L / a + 1) * c / (c / a - 1)) (2 * L + a))
  have hM_gt : (2 * L / a + 1) * c / (c / a - 1) < (M : ℝ) :=
    (le_max_left _ _).trans_lt hM_max
  have hM_gap : 2 * L + a < (M : ℝ) := (le_max_right _ _).trans_lt hM_max
  have hM_sum : ∑' k : ℤ, ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k),
      ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume ≤ (M : ℝ) := by
    have hsum_range : ∀ k : ℤ,
        (∑ n ∈ Finset.range M, f n k) =
          ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume := by
      intro k
      have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ)
          (fun n ↦ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := fun i _ j _ hij ↦
        pairwiseDisjoint_Ico_nat' hij
      rw [← integral_biUnion_finset (Finset.range M) (fun _ _ ↦ measurableSet_Ico) hdisj
          (fun n _ ↦ (hshift_int k).integrableOn),
        iUnion_range_Ico_nat M]
      have hpre : (fun x : ℝ ↦ x - a * (k : ℝ)) ⁻¹'
          Set.Ico (-a * (k : ℝ)) ((M : ℝ) - a * (k : ℝ)) = Set.Ico (0 : ℝ) (M : ℝ) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ico]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hmp := measurePreserving_sub_right (volume : Measure ℝ) (a * (k : ℝ))
      calc ∫ x in Set.Ico (0 : ℝ) (M : ℝ), ‖(w : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume
          = ∫ x in (fun x : ℝ ↦ x - a * (k : ℝ)) ⁻¹'
              Set.Ico (-a * (k : ℝ)) ((M : ℝ) - a * (k : ℝ)),
              ‖(w : ℝ → ℂ) (x - a * (k : ℝ))‖ ^ 2 ∂volume := by rw [hpre]
        _ = ∫ y in Set.Ico (-a * (k : ℝ)) ((M : ℝ) - a * (k : ℝ)),
              ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume :=
            hmp.setIntegral_preimage_emb (measurableEmbedding_subRight (a * (k : ℝ)))
              (fun y ↦ ‖(w : ℝ → ℂ) y‖ ^ 2) _
    have hsum_y : Summable (fun k : ℤ ↦
        ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume) :=
      Summable.congr (summable_sum fun n _ ↦ (hrow n).1) hsum_range
    calc ∑' k : ℤ, ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume
        = ∑' k : ℤ, ∑ n ∈ Finset.range M, f n k := tsum_congr fun k ↦ (hsum_range k).symm
      _ = ∑ n ∈ Finset.range M, ∑' k : ℤ, f n k := Summable.tsum_finsetSum fun n _ ↦ (hrow n).1
      _ ≤ ∑ n ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ (hrow n).2
      _ = (M : ℝ) := by simp
  have hsum_y : Summable (fun k : ℤ ↦
      ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume) := by
    refine Summable.congr
      (summable_sum (s := Finset.range M) fun n _ ↦ (hrow n).1) fun k ↦ ?_
    have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ)
        (fun n ↦ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := fun i _ j _ hij ↦
      pairwiseDisjoint_Ico_nat' hij
    rw [← integral_biUnion_finset (Finset.range M) (fun _ _ ↦ measurableSet_Ico) hdisj
        (fun n _ ↦ (hshift_int k).integrableOn),
      iUnion_range_Ico_nat M]
    have hpre : (fun x : ℝ ↦ x - a * (k : ℝ)) ⁻¹'
        Set.Ico (-a * (k : ℝ)) ((M : ℝ) - a * (k : ℝ)) = Set.Ico (0 : ℝ) (M : ℝ) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ico]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp := measurePreserving_sub_right (volume : Measure ℝ) (a * (k : ℝ))
    calc ∫ x in Set.Ico (0 : ℝ) (M : ℝ), ‖(w : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume
        = ∫ x in (fun x : ℝ ↦ x - a * (k : ℝ)) ⁻¹'
            Set.Ico (-a * (k : ℝ)) ((M : ℝ) - a * (k : ℝ)),
            ‖(w : ℝ → ℂ) (x - a * (k : ℝ))‖ ^ 2 ∂volume := by rw [hpre]
      _ = ∫ y in Set.Ico (-a * (k : ℝ)) ((M : ℝ) - a * (k : ℝ)),
            ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume :=
          hmp.setIntegral_preimage_emb (measurableEmbedding_subRight (a * (k : ℝ)))
            (fun y ↦ ‖(w : ℝ → ℂ) y‖ ^ 2) _
  let lo : ℤ := ⌈L / a⌉
  let hi : ℤ := ⌊((M : ℝ) - L) / a⌋
  let S : Finset ℤ := Finset.Icc lo hi
  have hterm_ge : ∀ k ∈ S, c ≤ ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k),
      ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hlo : L ≤ a * (k : ℝ) := mul_comm (k : ℝ) a ▸ (div_le_iff₀ ha).mp (Int.ceil_le.mp hk.1)
    have hhi : a * (k : ℝ) ≤ (M : ℝ) - L := by
      have h := (le_div_iff₀ ha).mp (Int.le_floor.mp hk.2)
      linarith
    have hsub : Set.Ico (-L) L ⊆ Set.Ico (-a * (k : ℝ)) ((M : ℝ) - a * (k : ℝ)) :=
      fun y ⟨hy1, hy2⟩ ↦ ⟨by linarith, by linarith⟩
    refine hL_int.trans (setIntegral_mono_set hw_sq_int.integrableOn
      (.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset)
  have hlow_sum : (S.card : ℝ) * c ≤ (M : ℝ) := by
    calc (S.card : ℝ) * c = ∑ _k ∈ S, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑' k : ℤ, ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w : ℝ → ℂ) y‖ ^ 2 ∂volume :=
          hsum_y.sum_le_tsum S fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      _ ≤ (M : ℝ) := hM_sum
  have hcard_ge : ((M : ℝ) - 2 * L) / a - 1 ≤ (S.card : ℝ) := by
    have hle_lh : lo ≤ hi + 1 := by
      have hceil : (lo : ℝ) < L / a + 1 := Int.ceil_lt_add_one _
      have hfloor : ((M : ℝ) - L) / a - 1 < (hi : ℝ) := Int.sub_one_lt_floor _
      have hgap : L / a + 1 < ((M : ℝ) - L) / a := by
        rw [lt_div_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne', one_mul]
        linarith
      exact_mod_cast (by linarith : (lo : ℝ) ≤ (hi : ℝ) + 1)
    have hsub : 0 ≤ hi + 1 - lo := sub_nonneg.mpr hle_lh
    dsimp only [S]
    rw [Int.card_Icc]
    have hto : ((hi + 1 - lo).toNat : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hsub
    rw [hto]
    have h1 : ((M : ℝ) - L) / a - 1 < (hi : ℝ) := Int.sub_one_lt_floor _
    have h2 : (lo : ℝ) < L / a + 1 := Int.ceil_lt_add_one _
    linarith [show ((M : ℝ) - L) / a - L / a = ((M : ℝ) - 2 * L) / a by ring]
  have hca : 0 < c / a - 1 := sub_pos.mpr ((one_lt_div ha).mpr hc_gt)
  have hcontra : (M : ℝ) * (c / a - 1) ≤ (2 * L / a + 1) * c := by
    have hmul : (((M : ℝ) - 2 * L) / a - 1) * c ≤ (M : ℝ) :=
      (mul_le_mul_of_nonneg_right hcard_ge hc_pos.le).trans hlow_sum
    have hid : (((M : ℝ) - 2 * L) / a - 1) * c - (M : ℝ) =
        (M : ℝ) * (c / a - 1) - (2 * L / a + 1) * c := by ring
    linarith
  have hcontra2 := (div_lt_iff₀ hca).mp hM_gt
  linarith

/-- **One-dimensional orthonormal Gabor density theorem**: if `gaborSystemLp w α β` is an
orthonormal family in `L²(ℝ, ℂ)`, then `1 ≤ |α * β|`. -/
theorem orthonormal_gaborSystemLp_one_le_abs_mul {w : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hw : Orthonormal ℂ (gaborSystemLp w α β)) : 1 ≤ |α * β| := by
  have hα : α ≠ 0 := by
    rintro rfl
    have h0 := hw.2 (show ((1, 0) : ℤ × ℤ) ≠ (0, 0) by decide)
    dsimp only at h0
    have h1 := hw.1 (0, 0)
    have heq : gaborSystemLp w 0 β (1, 0) = gaborSystemLp w 0 β (0, 0) := by
      simp [gaborSystemLp_apply]
    rw [heq, inner_self_eq_norm_sq_to_K, h1] at h0
    norm_num at h0
  have hβ : β ≠ 0 := by
    rintro rfl
    have h0 := hw.2 (show ((0, 1) : ℤ × ℤ) ≠ (0, 0) by decide)
    dsimp only at h0
    have h1 := hw.1 (0, 0)
    have heq : gaborSystemLp w α 0 (0, 1) = gaborSystemLp w α 0 (0, 0) := by
      simp [gaborSystemLp_apply]
    rw [heq, inner_self_eq_norm_sq_to_K, h1] at h0
    norm_num at h0
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  let e₁ : ℤ ≃ ℤ := if 0 < α then Equiv.refl ℤ else Equiv.neg ℤ
  let e₂ : ℤ ≃ ℤ := if 0 < β then Equiv.refl ℤ else Equiv.neg ℤ
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr e₁ e₂
  have hcomp : gaborSystemLp w |α| |β| = gaborSystemLp w α β ∘ σ := funext fun ⟨k, m⟩ ↦ by
    simp only [Function.comp_apply, σ, Equiv.prodCongr_apply, Prod.map_apply, gaborSystemLp_apply]
    have h1 : |α| * (k : ℝ) = α * ((e₁ k : ℤ) : ℝ) := by
      dsimp only [e₁]
      split_ifs with h
      · rw [Equiv.refl_apply, abs_of_pos h]
      · rw [Equiv.neg_apply, Int.cast_neg, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hα)]; ring
    have h2 : |β| * (m : ℝ) = β * ((e₂ m : ℤ) : ℝ) := by
      dsimp only [e₂]
      split_ifs with h
      · rw [Equiv.refl_apply, abs_of_pos h]
      · rw [Equiv.neg_apply, Int.cast_neg, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hβ)]; ring
    rw [h1, h2]
  have hw_abs : Orthonormal ℂ (gaborSystemLp w |α| |β|) := by
    rw [hcomp]
    exact hw.comp σ σ.injective
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ |β|⁻¹ (inv_ne_zero hβ_pos.ne')
  have hdil_sys : gaborSystemLp (D w) (|α| * |β|) 1 = fun km ↦ D (gaborSystemLp w |α| |β| km) :=
    funext fun ⟨k, m⟩ ↦ by
      simp only [gaborSystemLp_apply, D, dilateLinearIsometryEquiv_timeFreqShiftLp]
      congr 1; field_simp [hβ_pos.ne']
  have hw_one : Orthonormal ℂ (gaborSystemLp (D w) (|α| * |β|) 1) := by
    rw [hdil_sys]
    exact ⟨fun km ↦ by rw [D.norm_map]; exact hw_abs.1 km,
      fun km₁ km₂ hij ↦ by simpa [D.inner_map_map] using hw_abs.2 hij⟩
  simpa only [abs_mul] using one_le_of_orthonormal_one (mul_pos hα_pos hβ_pos) hw_one

/-- Orthonormal Gabor density theorem for nonnegative lattice steps `α, β ≥ 0`. -/
theorem orthonormal_gaborSystemLp_one_le_mul {w : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hw : Orthonormal ℂ (gaborSystemLp w α β)) : 1 ≤ α * β := by
  simpa only [abs_of_nonneg (mul_nonneg hα hβ)] using
    orthonormal_gaborSystemLp_one_le_abs_mul hw

/-- Overcritical obstruction: if `|α * β| < 1`, no `w ∈ L²(ℝ, ℂ)` makes `gaborSystemLp w α β`
orthonormal. -/
theorem not_orthonormal_gaborSystemLp_of_abs_mul_lt_one {w : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hlt : |α * β| < 1) : ¬ Orthonormal ℂ (gaborSystemLp w α β) :=
  fun hw ↦ hlt.not_ge (orthonormal_gaborSystemLp_one_le_abs_mul hw)

/-- Overcritical obstruction for nonnegative `α, β`: if `α * β < 1`, no `w ∈ L²(ℝ, ℂ)` makes
`gaborSystemLp w α β` orthonormal. -/
theorem not_orthonormal_gaborSystemLp_of_mul_lt_one {w : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hlt : α * β < 1) :
    ¬ Orthonormal ℂ (gaborSystemLp w α β) :=
  not_orthonormal_gaborSystemLp_of_abs_mul_lt_one
    (by simpa only [abs_of_nonneg (mul_nonneg hα hβ)] using hlt)

/-! ### Riesz-sequence and biorthogonal Gabor density theorems (`1 ≤ |α * β|`) -/

private def latShiftMul (α β : ℝ) (n m : ℤ) :
    lp (fun _ : ℤ × ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 :=
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.subRight n) (Equiv.subRight m)
  let σInv : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.addRight n) (Equiv.addRight m)
  let φ : ℤ × ℤ → ℂ := fun pq ↦
    Complex.exp (-2 * Real.pi * Complex.I * (α * (n : ℝ)) * (β * ((pq.2 - m : ℤ) : ℝ)))
  let φInv : ℤ × ℤ → ℂ := fun pq ↦
    Complex.exp (2 * Real.pi * Complex.I * (α * (n : ℝ)) * (β * (pq.2 : ℝ)))
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hφ_norm : ∀ pq, ‖φ pq‖ = 1 := fun pq ↦ by
    dsimp [φ]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (n : ℂ)) *
        ((β : ℂ) * ((pq.2 - m : ℤ) : ℂ)) =
      ((-2 * Real.pi * (α * n) * (β * (pq.2 - m : ℤ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hmem_φ : ∀ c : lp (fun _ : ℤ × ℤ ↦ ℂ) 2, Memℓp (fun pq ↦ φ pq * c (σ pq)) 2 := fun c ↦ by
    refine memℓp_gen ?_
    have hsum := σ.summable_iff.mpr ((lp.memℓp c).summable (by rw [h2]; positivity))
    refine hsum.congr fun pq ↦ ?_
    simp only [h2, Real.rpow_two, Function.comp_apply, norm_mul, hφ_norm pq, one_mul]
  have hφInv_norm : ∀ pq, ‖φInv pq‖ = 1 := fun pq ↦ by
    dsimp [φInv]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (n : ℂ)) * ((β : ℂ) * (pq.2 : ℂ)) =
      ((2 * Real.pi * (α * n) * (β * pq.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hmem_φInv : ∀ c : lp (fun _ : ℤ × ℤ ↦ ℂ) 2,
      Memℓp (fun pq ↦ φInv pq * c (σInv pq)) 2 := fun c ↦ by
    refine memℓp_gen ?_
    have hsum := σInv.summable_iff.mpr ((lp.memℓp c).summable (by rw [h2]; positivity))
    refine hsum.congr fun pq ↦ ?_
    simp only [h2, Real.rpow_two, Function.comp_apply, norm_mul, hφInv_norm pq, one_mul]
  let f : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 :=
    { toFun := fun c ↦ ⟨fun pq ↦ φ pq * c (σ pq), hmem_φ c⟩
      map_add' := fun c₁ c₂ ↦ by
        ext pq
        change φ pq * (c₁ (σ pq) + c₂ (σ pq)) = φ pq * c₁ (σ pq) + φ pq * c₂ (σ pq)
        ring
      map_smul' := fun r c ↦ by
        ext pq
        change φ pq * (r * c (σ pq)) = r * (φ pq * c (σ pq))
        ring
      norm_map' := fun c ↦ by
        have hcoe : ∀ pq : ℤ × ℤ,
            (⟨fun pq ↦ φ pq * c (σ pq), hmem_φ c⟩ : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) pq =
              φ pq * c (σ pq) := fun _ ↦ rfl
        have hn1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
          (⟨fun pq ↦ φ pq * c (σ pq), hmem_φ c⟩ : lp (fun _ : ℤ × ℤ ↦ ℂ) 2)
        have hn2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
        rw [h2] at hn1 hn2
        simp only [hcoe, Real.rpow_two, norm_mul, hφ_norm, one_mul] at hn1
        simp only [Real.rpow_two] at hn2
        have heq : ‖(⟨fun pq ↦ φ pq * c (σ pq), hmem_φ c⟩ : lp (fun _ : ℤ × ℤ ↦ ℂ) 2)‖ ^ 2 =
            ‖c‖ ^ 2 := by
          rw [hn1, hn2]
          exact σ.tsum_eq (fun pq ↦ ‖c pq‖ ^ 2)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq }
  let gInv : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 :=
    { toFun := fun c ↦ ⟨fun pq ↦ φInv pq * c (σInv pq), hmem_φInv c⟩
      map_add' := fun c₁ c₂ ↦ by
        ext pq
        change φInv pq * (c₁ (σInv pq) + c₂ (σInv pq)) =
          φInv pq * c₁ (σInv pq) + φInv pq * c₂ (σInv pq)
        ring
      map_smul' := fun r c ↦ by
        ext pq
        change φInv pq * (r * c (σInv pq)) = r * (φInv pq * c (σInv pq))
        ring }
  LinearIsometryEquiv.ofLinearIsometry f gInv
    (LinearMap.ext fun c ↦ by
      ext ⟨p, q⟩
      change φ (p, q) * (φInv (σ (p, q)) * c (σInv (σ (p, q)))) = c (p, q)
      have hσ : σInv (σ (p, q)) = (p, q) := by
        simp [σ, σInv, sub_add_cancel]
      rw [hσ, ← mul_assoc, show φ (p, q) * φInv (σ (p, q)) = 1 by
        dsimp [φ, φInv, σ]
        simp only [Equiv.prodCongr_apply, Equiv.subRight_apply, Prod.map_apply]
        rw [← Complex.exp_add, show -2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (n : ℂ)) *
            ((β : ℂ) * ((q - m : ℤ) : ℂ)) +
          2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (n : ℂ)) *
            ((β : ℂ) * ((q - m : ℤ) : ℂ)) = 0 by ring, Complex.exp_zero], one_mul])
    (LinearMap.ext fun c ↦ by
      ext ⟨p, q⟩
      change φInv (p, q) * (φ (σInv (p, q)) * c (σ (σInv (p, q)))) = c (p, q)
      have hσ : σ (σInv (p, q)) = (p, q) := by
        simp [σ, σInv, add_sub_cancel_right]
      rw [hσ, ← mul_assoc, show φInv (p, q) * φ (σInv (p, q)) = 1 by
        dsimp [φ, φInv, σInv]
        simp only [Equiv.prodCongr_apply, Equiv.coe_addRight, Prod.map_apply,
          add_sub_cancel_right]
        rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (n : ℂ)) *
            ((β : ℂ) * (q : ℂ)) +
          -2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (n : ℂ)) *
            ((β : ℂ) * (q : ℂ)) = 0 by ring, Complex.exp_zero], one_mul])

private lemma latShiftMul_single (α β : ℝ) (n m p q : ℤ) :
    latShiftMul α β n m (lp.single 2 (p, q) 1) =
      Complex.exp (-2 * Real.pi * Complex.I * (α * (n : ℝ)) * (β * (q : ℝ))) •
        lp.single 2 (p + n, q + m) 1 := by
  ext ⟨p', q'⟩
  simp only [latShiftMul, LinearIsometryEquiv.coe_ofLinearIsometry, LinearIsometry.coe_mk,
    LinearMap.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single,
    Pi.single_apply, Prod.ext_iff]
  by_cases h : p' = p + n ∧ q' = q + m
  · rcases h with ⟨rfl, rfl⟩
    simp [add_sub_cancel_right]
  · have h' : ¬ (p' - n = p ∧ q' - m = q) := fun ⟨h1, h2⟩ ↦ h ⟨by omega, by omega⟩
    simp [h, h']

private lemma latShiftMul_single_zero (α β : ℝ) (n m : ℤ) :
    latShiftMul α β n m (lp.single 2 ((0, 0) : ℤ × ℤ) 1) = lp.single 2 (n, m) 1 := by
  simpa using latShiftMul_single α β n m 0 0

private lemma timeFreqShiftLp_comp_timeFreqShiftLp' (a₁ b₁ a₂ b₂ : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqShiftLp a₁ b₁ (timeFreqShiftLp a₂ b₂ f) =
      Complex.exp (-2 * Real.pi * Complex.I * a₁ * b₂) •
        timeFreqShiftLp (a₁ + a₂) (b₁ + b₂) f := by
  simp only [timeFreqShiftLp_apply, translateLp_modulateLp_comm, map_smul,
    ← modulateLp_add, ← translateLp_add]

private lemma synthesisCLM_latShiftMul {g : Lp ℂ 2 (volume : Measure ℝ)} {α β B : ℝ}
    (hg : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) B) (n m : ℤ)
    (c : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) :
    hg.synthesisCLM (latShiftMul α β n m c) =
      timeFreqShiftLp (α * n) (β * m) (hg.synthesisCLM c) := by
  classical
  let Λ := latShiftMul α β n m
  let U := timeFreqShiftLp (α * n) (β * m)
  have hhas : HasSum (fun pq : ℤ × ℤ ↦ c pq • lp.single 2 pq (1 : ℂ)) c :=
    (lp.hasSum_single (E := fun _ : ℤ × ℤ ↦ ℂ) (p := 2) (by norm_num) c).congr_fun fun pq ↦ by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hs1 : HasSum (fun pq : ℤ × ℤ ↦ c pq • hg.synthesisCLM (Λ (lp.single 2 pq 1)))
      (hg.synthesisCLM (Λ c)) := by
    let L₁ : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      hg.synthesisCLM.comp Λ.toLinearIsometry.toContinuousLinearMap
    exact (hhas.map L₁.toLinearMap.toAddMonoidHom L₁.continuous).congr_fun fun pq ↦ by
      dsimp only [Function.comp_apply]
      change _ = L₁ (c pq • lp.single 2 pq 1)
      rw [map_smul]
      rfl
  have hs2 : HasSum (fun pq : ℤ × ℤ ↦ c pq • U (hg.synthesisCLM (lp.single 2 pq 1)))
      (U (hg.synthesisCLM c)) := by
    let L₂ : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
      U.toLinearIsometry.toContinuousLinearMap.comp hg.synthesisCLM
    exact (hhas.map L₂.toLinearMap.toAddMonoidHom L₂.continuous).congr_fun fun pq ↦ by
      dsimp only [Function.comp_apply]
      change _ = L₂ (c pq • lp.single 2 pq 1)
      rw [map_smul]
      rfl
  have hpt : ∀ pq : ℤ × ℤ, hg.synthesisCLM (Λ (lp.single 2 pq 1)) =
      U (hg.synthesisCLM (lp.single 2 pq 1)) := fun ⟨p, q⟩ ↦ by
    rw [show Λ (lp.single 2 (p, q) 1) =
        Complex.exp (-2 * Real.pi * Complex.I * (α * (n : ℝ)) * (β * (q : ℝ))) •
          lp.single 2 (p + n, q + m) 1 from latShiftMul_single α β n m p q,
      map_smul, hg.synthesisCLM_single, hg.synthesisCLM_single, one_smul, one_smul,
      gaborSystemLp_apply, gaborSystemLp_apply]
    dsimp only [U]
    rw [timeFreqShiftLp_comp_timeFreqShiftLp']
    congr 1
    · push_cast; ring
    · rw [show α * (n : ℝ) + α * (p : ℝ) = α * ((p + n : ℤ) : ℝ) by push_cast; ring,
        show β * (m : ℝ) + β * (q : ℝ) = β * ((q + m : ℤ) : ℝ) by push_cast; ring]
  simp_rw [hpt] at hs1
  exact hs1.unique hs2

private def rieszGramEquiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) {A : ℝ} (hA : 0 < A) (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) :
    E ≃L[ℂ] E := by
  let c : NNReal := ⟨A, hA.le⟩
  have hu : IsUnit (T.adjoint.comp T) :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (T.adjoint.comp T)
      (c := c) (by exact_mod_cast hA) fun x ↦ by
      calc ‖x‖ ^ 2 * (c : ℝ) = A * ‖x‖ ^ 2 := mul_comm _ _
        _ ≤ ‖T x‖ ^ 2 := hlow x
        _ = RCLike.re ⟪(T.adjoint.comp T) x, x⟫_ℂ := T.apply_norm_sq_eq_inner_adjoint_left x
        _ ≤ ‖⟪(T.adjoint.comp T) x, x⟫_ℂ‖ := RCLike.re_le_norm _
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  exact ContinuousLinearEquiv.ofBijective (T.adjoint.comp T)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

private lemma exists_orthonormal_window_of_isRieszSequence {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β A B : ℝ} (hr : InnerProductSpace.IsRieszSequence ℂ (gaborSystemLp g α β) A B) :
    ∃ w₀ : Lp ℂ 2 (volume : Measure ℝ), Orthonormal ℂ (gaborSystemLp w₀ α β) := by
  let hg := hr.isBesselFamily
  let T : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := hg.synthesisCLM
  let G : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 := T.adjoint.comp T
  let eG := rieszGramEquiv T (InnerProductSpace.isRieszSequence_iff.mp hr).1
    hr.le_norm_synthesisCLM_sq
  let Ginv : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 := eG.symm
  have instCFC_C : ContinuousFunctionalCalculus ℂ
      (lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  have instCFC_R : ContinuousFunctionalCalculus ℝ
      (lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let R : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 :=
    cfc (Real.sqrt : ℝ → ℝ) Ginv
  have hGGinv : G * Ginv = 1 := ContinuousLinearMap.ext fun x ↦ eG.apply_symm_apply x
  have hGinvG : Ginv * G = 1 := ContinuousLinearMap.ext fun x ↦ eG.symm_apply_apply x
  have hG_sa : IsSelfAdjoint G := (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint
  have hGinv_sa : IsSelfAdjoint Ginv := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    have hx : G (Ginv x) = x := eG.apply_symm_apply x
    have hy : G (Ginv y) = y := eG.apply_symm_apply y
    calc ⟪Ginv x, y⟫_ℂ = ⟪Ginv x, G (Ginv y)⟫_ℂ := by rw [hy]
      _ = ⟪G (Ginv x), Ginv y⟫_ℂ := (hG_sa.isSymmetric _ _).symm
      _ = ⟪x, Ginv y⟫_ℂ := by rw [hx]
  have hGinv_pos : ContinuousLinearMap.IsPositive Ginv := by
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hGinv_sa, fun x ↦ ?_⟩
    have hx : G (Ginv x) = x := eG.apply_symm_apply x
    calc (0 : ℝ) ≤ ‖T (Ginv x)‖ ^ 2 := sq_nonneg _
      _ = RCLike.re ⟪G (Ginv x), Ginv x⟫_ℂ := T.apply_norm_sq_eq_inner_adjoint_left (Ginv x)
      _ = RCLike.re ⟪Ginv x, x⟫_ℂ := by rw [hx, inner_re_symm]
  have hspec : ∀ x ∈ spectrum ℝ Ginv, 0 ≤ x :=
    SpectrumRestricts.nnreal_iff.mp hGinv_pos.spectrumRestricts
  have hR_sa : IsSelfAdjoint R := IsSelfAdjoint.cfc
  have hRR : R * R = Ginv := by
    rw [← cfc_mul Real.sqrt Real.sqrt Ginv Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    nth_rw 2 [← cfc_id ℝ Ginv hGinv_sa]
    exact cfc_congr fun x hx ↦ Real.mul_self_sqrt (hspec x hx)
  have hcomm_RG : Commute R G := Commute.cfc_real (hGinvG.trans hGGinv.symm) Real.sqrt
  let Λ : ℤ → ℤ →
      (lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2) := fun n m ↦
    (latShiftMul α β n m).toLinearIsometry.toContinuousLinearMap
  have hcomm_GΛ : ∀ n m : ℤ, Commute G (Λ n m) := fun n m ↦ by
    refine ContinuousLinearMap.ext fun c ↦ ?_
    change G (Λ n m c) = Λ n m (G c)
    apply ext_inner_right ℂ fun d ↦ ?_
    let Λe := latShiftMul α β n m
    let Ue := timeFreqShiftLp (α * n) (β * m)
    have hcd : ∀ d' : lp (fun _ : ℤ × ℤ ↦ ℂ) 2, ⟪G (Λ n m c), Λ n m d'⟫_ℂ = ⟪G c, d'⟫_ℂ := by
      intro d'
      change ⟪(T.adjoint.comp T) (Λe c), Λe d'⟫_ℂ = ⟪(T.adjoint.comp T) c, d'⟫_ℂ
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        T.adjoint_inner_left, T.adjoint_inner_left]
      change ⟪T (Λe c), T (Λe d')⟫_ℂ = ⟪T c, T d'⟫_ℂ
      rw [synthesisCLM_latShiftMul hg n m c, synthesisCLM_latShiftMul hg n m d', Ue.inner_map_map]
    calc ⟪G (Λ n m c), d⟫_ℂ = ⟪G (Λ n m c), Λ n m (Λe.symm d)⟫_ℂ := by simp [Λ, Λe]
      _ = ⟪G c, Λe.symm d⟫_ℂ := hcd (Λe.symm d)
      _ = ⟪Λ n m (G c), Λ n m (Λe.symm d)⟫_ℂ := (Λe.inner_map_map (G c) (Λe.symm d)).symm
      _ = ⟪Λ n m (G c), d⟫_ℂ := by simp [Λ, Λe]
  have hcomm_RΛ : ∀ n m : ℤ, Commute R (Λ n m) := fun n m ↦ by
    refine Commute.cfc_real ?_ Real.sqrt
    rw [Commute, SemiconjBy]
    calc Ginv * Λ n m = Ginv * (Λ n m * (G * Ginv)) := by rw [hGGinv, mul_one]
      _ = Ginv * ((Λ n m * G) * Ginv) := by rw [mul_assoc]
      _ = Ginv * ((G * Λ n m) * Ginv) := by rw [(hcomm_GΛ n m).eq]
      _ = (Ginv * G) * (Λ n m * Ginv) := by simp only [mul_assoc]
      _ = Λ n m * Ginv := by rw [hGinvG, one_mul]
  let w₀ : Lp ℂ 2 (volume : Measure ℝ) := T (R (lp.single 2 ((0, 0) : ℤ × ℤ) 1))
  have hw_sys : ∀ n m : ℤ, gaborSystemLp w₀ α β (n, m) = T (R (lp.single 2 (n, m) 1)) := by
    intro n m
    rw [gaborSystemLp_apply]
    change timeFreqShiftLp (α * n) (β * m) (T (R (lp.single 2 (0, 0) 1))) = _
    rw [← synthesisCLM_latShiftMul hg n m (R (lp.single 2 (0, 0) 1))]
    have hRL : Λ n m (R (lp.single 2 (0, 0) 1)) = R (Λ n m (lp.single 2 (0, 0) 1)) :=
      DFunLike.congr_fun (hcomm_RΛ n m).symm.eq (lp.single 2 (0, 0) 1)
    change T (Λ n m (R (lp.single 2 (0, 0) 1))) = _
    rw [hRL]
    change T (R (latShiftMul α β n m (lp.single 2 (0, 0) 1))) = _
    rw [latShiftMul_single_zero]
  refine ⟨w₀, orthonormal_iff_ite.mpr fun ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ ↦ ?_⟩
  rw [hw_sys n₁ m₁, hw_sys n₂ m₂]
  have hinner : ⟪T (R (lp.single 2 (n₁, m₁) 1)), T (R (lp.single 2 (n₂, m₂) 1))⟫_ℂ =
      ⟪lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (n₁, m₁) 1,
        lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (n₂, m₂) 1⟫_ℂ := by
    have h1 : ⟪T (R (lp.single 2 (n₁, m₁) 1)), T (R (lp.single 2 (n₂, m₂) 1))⟫_ℂ =
        ⟪G (R (lp.single 2 (n₁, m₁) 1)), R (lp.single 2 (n₂, m₂) 1)⟫_ℂ := by
      rw [← T.adjoint_inner_left]; rfl
    have hRGR : R * (G * R) = 1 := by
      calc R * (G * R) = (R * G) * R := (mul_assoc _ _ _).symm
        _ = (G * R) * R := by rw [hcomm_RG.eq]
        _ = G * (R * R) := mul_assoc _ _ _
        _ = G * Ginv := by rw [hRR]
        _ = 1 := hGGinv
    have hid : R (G (R (lp.single 2 (n₁, m₁) 1))) = lp.single 2 (n₁, m₁) 1 :=
      DFunLike.congr_fun hRGR (lp.single 2 (n₁, m₁) 1)
    exact h1.trans ((hR_sa.isSymmetric (G (R (lp.single 2 (n₁, m₁) 1)))
      (lp.single 2 (n₂, m₂) 1)).symm.trans (congrArg (⟪·, lp.single 2 (n₂, m₂) 1⟫_ℂ) hid))
  rw [hinner, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  by_cases heq : (n₁, m₁) = (n₂, m₂)
  · simp [heq]
  · simp [heq]

/-- **Gabor Riesz-sequence density theorem**: if `gaborSystemLp g α β` is an `(A, B)`-Riesz
sequence in `L²(ℝ, ℂ)`, then `1 ≤ |α * β|`. -/
theorem isRieszSequence_gaborSystemLp_one_le_abs_mul {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β A B : ℝ} (hr : InnerProductSpace.IsRieszSequence ℂ (gaborSystemLp g α β) A B) :
    1 ≤ |α * β| :=
  let ⟨_, hw⟩ := exists_orthonormal_window_of_isRieszSequence hr
  orthonormal_gaborSystemLp_one_le_abs_mul hw

/-- Gabor Riesz-sequence density theorem for nonnegative lattice steps `α, β ≥ 0`. -/
theorem isRieszSequence_gaborSystemLp_one_le_mul {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β A B : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hr : InnerProductSpace.IsRieszSequence ℂ (gaborSystemLp g α β) A B) : 1 ≤ α * β := by
  simpa only [abs_of_nonneg (mul_nonneg hα hβ)] using
    isRieszSequence_gaborSystemLp_one_le_abs_mul hr

/-- Overcritical obstruction for Gabor Riesz sequences: if `|α * β| < 1`, no `g ∈ L²(ℝ, ℂ)`
generates a Gabor Riesz sequence at `(α, β)`. -/
theorem not_isRieszSequence_gaborSystemLp_of_abs_mul_lt_one {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β A B : ℝ} (hlt : |α * β| < 1) :
    ¬ InnerProductSpace.IsRieszSequence ℂ (gaborSystemLp g α β) A B :=
  fun hr ↦ hlt.not_ge (isRieszSequence_gaborSystemLp_one_le_abs_mul hr)

/-- Overcritical obstruction for Gabor Riesz sequences with `α, β ≥ 0`. -/
theorem not_isRieszSequence_gaborSystemLp_of_mul_lt_one {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β A B : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hlt : α * β < 1) :
    ¬ InnerProductSpace.IsRieszSequence ℂ (gaborSystemLp g α β) A B :=
  not_isRieszSequence_gaborSystemLp_of_abs_mul_lt_one
    (by simpa only [abs_of_nonneg (mul_nonneg hα hβ)] using hlt)

/-- Alias for `isRieszSequence_gaborSystemLp_one_le_mul` noting Bessel membership is automatic
from `IsRieszSequence`. -/
theorem _root_.InnerProductSpace.IsRieszSequence.one_le_mul_of_isGaborBessel
    {g : Lp ℂ 2 (volume : Measure ℝ)} {α β A B : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hr : InnerProductSpace.IsRieszSequence ℂ (gaborSystemLp g α β) A B) : 1 ≤ α * β :=
  isRieszSequence_gaborSystemLp_one_le_mul hα hβ hr

/-- **Biorthogonal Gabor density theorem (`L²` form)**: any pair of biorthogonal Gabor Bessel
windows `g, γ ∈ L²(ℝ, ℂ)` satisfies `1 ≤ |α * β|`. -/
theorem IsBiorthogonalGaborLp.one_le_abs_mul_of_isGaborBesselLp
    {g γ : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} (hbi : IsBiorthogonalGaborLp g γ α β)
    (hg : IsGaborBesselLp g α β) (hγ : IsGaborBesselLp γ α β) : 1 ≤ |α * β| := by
  obtain ⟨A, B, hr⟩ := isBiorthogonalGaborLp_isRieszSequence hbi hg hγ
  exact isRieszSequence_gaborSystemLp_one_le_abs_mul hr

/-- Biorthogonal Gabor density theorem (`L²` form) for `α, β ≥ 0`. -/
theorem IsBiorthogonalGaborLp.one_le_mul_of_isGaborBesselLp
    {g γ : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbi : IsBiorthogonalGaborLp g γ α β) (hg : IsGaborBesselLp g α β)
    (hγ : IsGaborBesselLp γ α β) : 1 ≤ α * β := by
  simpa only [abs_of_nonneg (mul_nonneg hα hβ)] using
    hbi.one_le_abs_mul_of_isGaborBesselLp hg hγ

/-- **Biorthogonal Gabor density theorem**: any pair of biorthogonal Gabor Bessel windows
`g, γ : ℝ → ℂ` satisfies `1 ≤ |α * β|`. -/
theorem IsBiorthogonalGabor.one_le_abs_mul_of_isGaborBessel {g γ : ℝ → ℂ} {α β : ℝ}
    (hbi : IsBiorthogonalGabor g γ α β) (hg : IsGaborBessel g α β)
    (hγ : IsGaborBessel γ α β) : 1 ≤ |α * β| := by
  obtain ⟨hg2, hγ2, hbiLp⟩ := isBiorthogonalGabor_iff.mp hbi
  obtain ⟨hg2', hgB⟩ := isGaborBessel_iff.mp hg
  obtain ⟨hγ2', hγB⟩ := isGaborBessel_iff.mp hγ
  rw [MemLp.toLp_congr hg2' hg2 .rfl] at hgB
  rw [MemLp.toLp_congr hγ2' hγ2 .rfl] at hγB
  exact hbiLp.one_le_abs_mul_of_isGaborBesselLp hgB hγB

/-- Biorthogonal Gabor density theorem for nonnegative lattice steps `α, β ≥ 0`. -/
theorem IsBiorthogonalGabor.one_le_mul_of_isGaborBessel {g γ : ℝ → ℂ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hbi : IsBiorthogonalGabor g γ α β)
    (hg : IsGaborBessel g α β) (hγ : IsGaborBessel γ α β) : 1 ≤ α * β := by
  simpa only [abs_of_nonneg (mul_nonneg hα hβ)] using
    hbi.one_le_abs_mul_of_isGaborBessel hg hγ

/-- Overcritical obstruction (`L²` form): for `|α * β| < 1`, no pair of Gabor Bessel windows
can be biorthogonal. -/
theorem not_isBiorthogonalGaborLp_of_abs_mul_lt_one {g γ : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hlt : |α * β| < 1) (hg : IsGaborBesselLp g α β) (hγ : IsGaborBesselLp γ α β) :
    ¬ IsBiorthogonalGaborLp g γ α β :=
  fun hbi ↦ hlt.not_ge (hbi.one_le_abs_mul_of_isGaborBesselLp hg hγ)

/-- Overcritical obstruction (`L²` form) for `α, β ≥ 0`. -/
theorem not_isBiorthogonalGaborLp_of_mul_lt_one {g γ : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hlt : α * β < 1) (hg : IsGaborBesselLp g α β)
    (hγ : IsGaborBesselLp γ α β) : ¬ IsBiorthogonalGaborLp g γ α β :=
  not_isBiorthogonalGaborLp_of_abs_mul_lt_one
    (by simpa only [abs_of_nonneg (mul_nonneg hα hβ)] using hlt) hg hγ

/-- Overcritical obstruction: for `|α * β| < 1`, no pair of Gabor Bessel windows `g, γ : ℝ → ℂ`
can be biorthogonal. -/
theorem not_isBiorthogonalGabor_of_abs_mul_lt_one {g γ : ℝ → ℂ} {α β : ℝ}
    (hlt : |α * β| < 1) (hg : IsGaborBessel g α β) (hγ : IsGaborBessel γ α β) :
    ¬ IsBiorthogonalGabor g γ α β :=
  fun hbi ↦ hlt.not_ge (hbi.one_le_abs_mul_of_isGaborBessel hg hγ)

/-- Overcritical obstruction for nonnegative `α, β`: when `α * β < 1`, no pair of Gabor Bessel
windows `g, γ : ℝ → ℂ` can be biorthogonal. -/
theorem not_isBiorthogonalGabor_of_mul_lt_one {g γ : ℝ → ℂ} {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hlt : α * β < 1) (hg : IsGaborBessel g α β) (hγ : IsGaborBessel γ α β) :
    ¬ IsBiorthogonalGabor g γ α β :=
  not_isBiorthogonalGabor_of_abs_mul_lt_one
    (by simpa only [abs_of_nonneg (mul_nonneg hα hβ)] using hlt) hg hγ

/-! ### Non-vacuity and sharpness witnesses -/

/-- Critical-density orthonormal witness: `1_{[0, 1)}` generates an orthonormal Gabor basis at
`(1, 1)`. -/
theorem orthonormal_indicator_Ico_one_one :
    Orthonormal ℂ
      (gaborSystemLp
        (memWienerShiftSpace_indicator_Ico.memLp_two.toLp
          (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))) 1 1) := by
  let g : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hg := memWienerShiftSpace_indicator_Ico.memLp_two
  refine orthonormal_iff_ite.mpr fun km₂ km₁ ↦ ?_
  rcases km₂ with ⟨k₂, m₂⟩; rcases km₁ with ⟨k₁, m₁⟩
  simp only [gaborSystemLp_apply, one_mul]
  rw [L2.inner_def]
  have hint :
      (∫ x : ℝ, ⟪(⇑(timeFreqShiftLp (k₂ : ℝ) (m₂ : ℝ) (hg.toLp g)) : ℝ → ℂ) x,
          (⇑(timeFreqShiftLp (k₁ : ℝ) (m₁ : ℝ) (hg.toLp g)) : ℝ → ℂ) x⟫_ℂ ∂volume) =
        if k₂ = k₁ then
          ∫ x in Set.Ico (k₁ : ℝ) ((k₁ : ℝ) + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) * (x : ℂ)) ∂volume
        else 0 := by
    by_cases hk : k₂ = k₁
    · subst hk
      simp only [↓reduceIte]
      rw [← integral_indicator measurableSet_Ico]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_timeFreqShiftLp_toLp (k₂ : ℝ) (m₂ : ℝ) hg,
        coeFn_timeFreqShiftLp_toLp (k₂ : ℝ) (m₁ : ℝ) hg] with x hx2 hx1
      simp only [RCLike.inner_apply, hx2, hx1, timeFreqShiftFun_apply, g, Set.indicator_apply,
        Set.mem_Ico]
      have hmem : (0 ≤ x - (k₂ : ℝ) ∧ x - (k₂ : ℝ) < 1) ↔
          ((k₂ : ℝ) ≤ x ∧ x < (k₂ : ℝ) + 1) :=
        ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
      by_cases hxk : (k₂ : ℝ) ≤ x ∧ x < (k₂ : ℝ) + 1
      · have hxk' : 0 ≤ x - (k₂ : ℝ) ∧ x - (k₂ : ℝ) < 1 := hmem.mpr hxk
        simp only [hxk, hxk', and_self, ↓reduceIte, mul_one]
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_sub]
        push_cast; ring
      · have hxk' : ¬ (0 ≤ x - (k₂ : ℝ) ∧ x - (k₂ : ℝ) < 1) := mt hmem.mp hxk
        simp only [hxk, hxk', ↓reduceIte]
        simp
    · simp only [hk, ↓reduceIte]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [coeFn_timeFreqShiftLp_toLp (k₂ : ℝ) (m₂ : ℝ) hg,
        coeFn_timeFreqShiftLp_toLp (k₁ : ℝ) (m₁ : ℝ) hg] with x hx2 hx1
      simp only [Pi.zero_apply, RCLike.inner_apply, hx2, hx1, timeFreqShiftFun_apply, g,
        Set.indicator_apply, Set.mem_Ico]
      split_ifs with hA hB
      · exfalso
        have h1 : (k₂ : ℤ) < k₁ + 1 := by
          exact_mod_cast (show (k₂ : ℝ) < (k₁ : ℝ) + 1 by linarith)
        have h2 : (k₁ : ℤ) < k₂ + 1 := by
          exact_mod_cast (show (k₁ : ℝ) < (k₂ : ℝ) + 1 by linarith)
        exact hk (by omega)
      · simp
      · simp
      · simp
  rw [hint]
  by_cases hk : k₂ = k₁
  · subst hk
    simp only [↓reduceIte]
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (k₂ : ℝ) ≤ (k₂ : ℝ) + 1)]
    by_cases hm : m₂ = m₁
    · subst hm; simp
    · have hm' : ((m₁ - m₂ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hm))
      have hc : (2 * (Real.pi : ℂ) * Complex.I * ((m₁ - m₂ : ℤ) : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hm'
      have hne : (k₂, m₂) ≠ (k₂, m₁) := fun h ↦ hm (Prod.mk.inj h).2
      rw [integral_exp_mul_complex hc]
      simp only [hne, ↓reduceIte]
      have hdiff : Complex.exp (2 * Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) *
            (((k₂ : ℝ) + 1 : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) * (k₂ : ℂ)) := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) *
              (((k₂ : ℝ) + 1 : ℝ) : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) * (k₂ : ℂ) +
              ((m₁ - m₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp only [Complex.ofReal_intCast] at hdiff ⊢
      rw [hdiff, sub_self, zero_div]
  · simp [hk]

/-- Overcritical witness: no `w ∈ L²(ℝ, ℂ)` gives an orthonormal Gabor system at `(1/2, 1)`. -/
theorem not_orthonormal_gaborSystemLp_half_one (w : Lp ℂ 2 (volume : Measure ℝ)) :
    ¬ Orthonormal ℂ (gaborSystemLp w (1 / 2) 1) :=
  not_orthonormal_gaborSystemLp_of_mul_lt_one (by norm_num) zero_le_one (by norm_num)

/-- Overcritical witness: no `g ∈ L²(ℝ, ℂ)` generates a Gabor Riesz sequence at `(1/2, 1)`. -/
theorem not_isRieszSequence_gaborSystemLp_half_one (g : Lp ℂ 2 (volume : Measure ℝ)) (A B : ℝ) :
    ¬ InnerProductSpace.IsRieszSequence ℂ (gaborSystemLp g (1 / 2) 1) A B :=
  not_isRieszSequence_gaborSystemLp_of_mul_lt_one (by norm_num) zero_le_one (by norm_num)

/-- Overcritical biorthogonal witness: `gaussianWindow` and any Gabor Bessel window `γ` cannot be
biorthogonal at `(1/2, 1)`. -/
theorem not_isBiorthogonalGabor_gaussian_half_one {γ : ℝ → ℂ}
    (hγ : IsGaborBessel γ (1 / 2) 1) : ¬ IsBiorthogonalGabor gaussianWindow γ (1 / 2) 1 :=
  not_isBiorthogonalGabor_of_mul_lt_one (by norm_num) zero_le_one (by norm_num)
    (memWienerShiftSpace_gaussianWindow.isGaborBessel (by norm_num) zero_lt_one) hγ

end Gabor
