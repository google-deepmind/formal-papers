module

public import PaperLib.Analysis.Gabor.ShiftInvariant.Basic

import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.MeanInequalities

/-!
# Gabor Shift-Invariant Spaces: Periodization, Autocorrelation, and Dual Multi-Windows

Periodized modulated transforms on `UnitAddCircle`, discrete autocorrelation sequences on
`W(L∞, ℓ¹)`, Parseval-Fubini autocorrelation identities, multi-window biorthogonal dual windows,
and `L^p` coefficient lower bounds from biorthogonal integral recovery.

## Main declarations

- Periodization & autocorrelation (`Gabor`): `periodizeModCircle`, `periodizeModCircle_coe`,
  `fourierCoeff_periodizeModCircle`, `autocoCorr`, `autocoCorr_def`,
  `summable_norm_autocoCorr`, `tsum_autocoCorr_mul_fourier`.
- Dual multi-windows & biorthogonal recovery (`Gabor`): `dualMultiWindow`,
  `dualMultiWindow_def`, `dualMultiWindow_apply`, `memWienerShiftSpace_dualMultiWindow`,
  `integral_shiftSeries_mul_dualMultiWindow`, `lp_norm_le_of_biorthogonal_integral`.

## References

* Alexander Ulanovskii, Ilya Zlotnikov, *Periodic Non-uniqueness Sets for Shift-invariant Spaces
  and Parity-Based Obstructions to the Frame Property for Gabor Systems*, arXiv:2606.31450
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate ComplexOrder

namespace Gabor

/-! ### Private partition, normalization, and Hölder helpers -/

private lemma iUnion_Ico_int_si' : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

private lemma pairwiseDisjoint_Ico_int_si' :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
  have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
  omega

private lemma lintegral_eq_tsum_Ico_int_si' (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x ∂volume =
      ∑' k : ℤ, ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume := by
  rw [← setLIntegral_univ, ← iUnion_Ico_int_si',
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int_si']

private lemma setLIntegral_Ico_int_shift_si' (f : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume =
      ∫⁻ x in Set.Ico (0 : ℝ) 1, f (x + k) ∂volume := by
  have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ico]
    constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)
  rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (k : ℝ)) f]

private lemma setIntegral_Ico_int_shift_si' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℤ) :
    ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume =
      ∫ x in Set.Ico (0 : ℝ) 1, f (x + k) ∂volume := by
  have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ico]
    constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)
  rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (k : ℝ)) f]

private lemma sub_floor_mem_Ico_si' (x : ℝ) : x - (⌊x⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩

private lemma bddAbove_image_norm_of_mem_range' {c : ℤ → ℂ}
    (hc : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖c n‖ ≤ M := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨max 0 C, le_max_left 0 C, fun n ↦ (hC ⟨n, rfl⟩).trans (le_max_right 0 C)⟩

private lemma uniform_shift_bound_of_majorant' {g : ℝ → ℂ} {w : ℤ → ℝ}
    (hwsum : Summable w)
    (hbound : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k) (t : ℝ) :
    Summable (fun k : ℤ ↦ ‖g (t - k)‖) ∧ (∑' k : ℤ, ‖g (t - k)‖) ≤ ∑' m : ℤ, w m := by
  let n : ℤ := ⌊t⌋
  have hshift : Summable (fun k : ℤ ↦ w (n - k)) := (Equiv.subLeft n).summable_iff.mpr hwsum
  have hle : ∀ k : ℤ, ‖g (t - k)‖ ≤ w (n - k) := fun k ↦ by
    simpa only [show (t - (n : ℝ)) + ((n - k : ℤ) : ℝ) = t - (k : ℝ) by push_cast; ring] using
      hbound (n - k) (t - n) (sub_floor_mem_Ico_si' t)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hshift
  exact ⟨hsum, (hsum.tsum_le_tsum hle hshift).trans_eq ((Equiv.subLeft n).tsum_eq w)⟩

private lemma lintegral_enorm_le_majorant' {g : ℝ → ℂ} {w : ℤ → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hwsum : Summable w)
    (hbound : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k) :
    ∫⁻ x : ℝ, ‖g x‖ₑ ∂volume ≤ ENNReal.ofReal (∑' k : ℤ, w k) := by
  rw [lintegral_eq_tsum_Ico_int_si']
  refine (tsum_le_tsum fun k : ℤ ↦ ?_).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg hw0 hwsum).symm
  rw [setLIntegral_Ico_int_shift_si']
  refine (setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_).trans_eq (by
    rw [setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one])
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hbound k x hx)

private lemma norm_exp_neg_two_pi_I' (a : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (a : ℂ)))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) =
    ((-(2 * Real.pi * a) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_two_pi_I' (a : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma ofReal_lp_norm_rpow' {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    (c : lp (fun _ : ℤ ↦ ℂ) p) :
    (∑' n : ℤ, ‖c n‖ₑ ^ p.toReal) = ENNReal.ofReal (‖c‖ ^ p.toReal) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop
  have hhas := lp.hasSum_norm hq0 c
  rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hhas.summable]
  exact tsum_congr fun n ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]

/-! ### Periodized Fourier transform and autocorrelation -/

private lemma unitAddCircle_eq_coe_Ico' (t : UnitAddCircle) :
    ∃ ξ ∈ Set.Ico (0 : ℝ) 1, (ξ : UnitAddCircle) = t := by
  refine QuotientAddGroup.induction_on t fun r ↦ ⟨r - ⌊r⌋, sub_floor_mem_Ico_si' r, ?_⟩
  apply QuotientAddGroup.eq.mpr
  rw [neg_sub, sub_add_cancel]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨⌊r⌋, by simp⟩

private noncomputable def modAux (g : ℝ → ℂ) (_hcont : Continuous g) (ξ : ℝ) : C(ℝ, ℂ) :=
  ⟨fun t ↦ g t * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))), by fun_prop⟩

private lemma modAux_locally_summable {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) (ξ : ℝ) (K : TopologicalSpace.Compacts ℝ) :
    Summable fun n : ℤ ↦
      ‖((modAux g hcont ξ).comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ := by
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℤ := ⌈max 0 R⌉ + 1
  let I : Finset ℤ := Finset.Icc (-M) M
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_sum (s := I) fun m _ ↦ (Equiv.addLeft m).summable_iff.mpr hwsum)
  have hle_pt : ∀ x : K, ‖(modAux g hcont ξ) (x.val + (n : ℝ))‖ ≤ ∑ m ∈ I, w (m + n) := by
    rintro ⟨x, hx⟩
    have hrx : |x| ≤ R := by simpa [Real.dist_eq, sub_zero] using hR hx
    have hlt : ((-M : ℤ) : ℝ) < (⌊x⌋ : ℝ) + 1 := by
      push_cast [M]; linarith [Int.lt_floor_add_one x, neg_abs_le x, le_max_right 0 R,
        Int.le_ceil (max 0 R)]
    have hflo : -M ≤ ⌊x⌋ := by
      have : -M < ⌊x⌋ + 1 := by exact_mod_cast hlt
      omega
    have hfhi : ⌊x⌋ ≤ M := by
      exact_mod_cast (show (⌊x⌋ : ℝ) ≤ (M : ℝ) by
        push_cast [M]; linarith [Int.floor_le x, le_abs_self x, le_max_right 0 R,
          Int.le_ceil (max 0 R)])
    simp only [modAux, ContinuousMap.coe_mk, norm_mul]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * ((x + n : ℝ) : ℂ) * (ξ : ℂ)) =
      -(2 * Real.pi * Complex.I * (((x + n) * ξ : ℝ) : ℂ)) by push_cast; ring,
      norm_exp_neg_two_pi_I', mul_one]
    have hgn : ‖g (x + n)‖ ≤ w (⌊x⌋ + n) := by
      simpa only [show (x - (⌊x⌋ : ℝ)) + ((⌊x⌋ + n : ℤ) : ℝ) = x + (n : ℝ) by push_cast; ring] using
        hbound (⌊x⌋ + n) (x - ⌊x⌋) (sub_floor_mem_Ico_si' x)
    exact hgn.trans (Finset.single_le_sum (fun m _ ↦ hw0 (m + n)) (Finset.mem_Icc.mpr ⟨hflo, hfhi⟩))
  simpa only [Function.comp_apply, Equiv.coe_addLeft] using
    (ContinuousMap.norm_le _ (Finset.sum_nonneg fun _ _ ↦ hw0 _)).2 hle_pt

/-- `1`-periodization of `t ↦ g t * exp (-2π i t ξ)` as a continuous function on `UnitAddCircle`.
Its `m`-th Fourier coefficient is `𝓕 g (ξ + m)`. -/
def periodizeModCircle (g : ℝ → ℂ) (hcont : Continuous g) (ξ : ℝ) : C(UnitAddCircle, ℂ) :=
  ⟨Function.Periodic.lift ((modAux g hcont ξ).periodic_tsum_comp_add_zsmul 1),
    continuous_coinduced_dom.mpr (map_continuous _)⟩

/-- Pointwise series expansion of `periodizeModCircle g hcont ξ` at `(t : UnitAddCircle)`. -/
theorem periodizeModCircle_coe (g : ℝ → ℂ) (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) (ξ t : ℝ) :
    periodizeModCircle g hcont ξ (t : UnitAddCircle) =
      ∑' k : ℤ, g (t + k) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((t + k : ℝ) : ℂ) * (ξ : ℂ))) := by
  change Function.Periodic.lift ((modAux g hcont ξ).periodic_tsum_comp_add_zsmul 1)
    (t : UnitAddCircle) = _
  rw [Function.Periodic.lift_coe]
  have hsum : Summable fun n : ℤ ↦
      (modAux g hcont ξ).comp (ContinuousMap.addRight (n • (1 : ℝ))) :=
    (ContinuousMap.summable_of_locally_summable_norm
      (modAux_locally_summable hcont hg ξ)).congr fun n ↦ by simp
  rw [tsum_apply hsum]
  exact tsum_congr fun k ↦ by simp [modAux, ContinuousMap.coe_addRight]

/-- The `m`-th Fourier coefficient of `periodizeModCircle g hcont ξ` equals `𝓕 g (ξ + m)`. -/
theorem fourierCoeff_periodizeModCircle (g : ℝ → ℂ) (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) (ξ : ℝ) (m : ℤ) :
    AddCircle.fourierCoeff (periodizeModCircle g hcont ξ : UnitAddCircle → ℂ) m = 𝓕 g (ξ + m) := by
  have hfc := Real.fourierCoeff_tsum_comp_add (modAux_locally_summable hcont hg ξ) m
  change AddCircle.fourierCoeff (Function.Periodic.lift
    ((modAux g hcont ξ).periodic_tsum_comp_add_zsmul 1)) m = 𝓕 g (ξ + m)
  rw [hfc, Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [modAux, ContinuousMap.coe_mk, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm (g x) _, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Discrete cross-correlation sequence `∫ x, star (g₁ (x + r)) * g₂ x dx` for `r : ℤ`. -/
def autocoCorr (g₁ g₂ : ℝ → ℂ) (r : ℤ) : ℂ :=
  ∫ x : ℝ, star (g₁ (x + r)) * g₂ x ∂volume

theorem autocoCorr_def (g₁ g₂ : ℝ → ℂ) (r : ℤ) :
    autocoCorr g₁ g₂ r = ∫ x : ℝ, star (g₁ (x + r)) * g₂ x ∂volume := by rfl

/-- For `g₁, g₂ ∈ W(L∞, ℓ¹)`, the cross-correlation sequence `r ↦ autocoCorr g₁ g₂ r` belongs
to `ℓ¹(ℤ)`. -/
theorem summable_norm_autocoCorr {g₁ g₂ : ℝ → ℂ} (hg₁ : MemWienerShiftSpace g₁)
    (hg₂ : MemWienerShiftSpace g₂) :
    Summable fun r : ℤ ↦ ‖autocoCorr g₁ g₂ r‖ := by
  obtain ⟨_, w₁, hw₁0, hw₁sum, hbound₁⟩ := memWienerShiftSpace_iff.mp hg₁
  obtain ⟨_, w₂, hw₂0, hw₂sum, hbound₂⟩ := memWienerShiftSpace_iff.mp hg₂
  have htot : (∑' r : ℤ, ‖autocoCorr g₁ g₂ r‖ₑ) ≠ ⊤ := by
    have hle_r : ∀ r : ℤ, ‖autocoCorr g₁ g₂ r‖ₑ ≤
        ∑' k : ℤ, ENNReal.ofReal (w₁ (k + r)) * ENNReal.ofReal (w₂ k) := fun r ↦ by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [lintegral_eq_tsum_Ico_int_si']
      refine tsum_le_tsum fun k : ℤ ↦ ?_
      rw [setLIntegral_Ico_int_shift_si']
      refine (setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_).trans_eq (by
        rw [setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one])
      rw [eNorm_mul, ← ofReal_norm (star _), norm_star, ← ofReal_norm]
      have h1 : ‖g₁ (x + k + r)‖ ≤ w₁ (k + r) := by
        simpa only [show x + ((k + r : ℤ) : ℝ) = x + (k : ℝ) + (r : ℝ) by push_cast; ring] using
          hbound₁ (k + r) x hx
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal (hbound₂ k x hx))
    have hsum_le : ∑' r : ℤ, ‖autocoCorr g₁ g₂ r‖ₑ ≤
        ENNReal.ofReal ((∑' k : ℤ, w₂ k) * (∑' m : ℤ, w₁ m)) := by
      calc ∑' r : ℤ, ‖autocoCorr g₁ g₂ r‖ₑ
          ≤ ∑' r : ℤ, ∑' k : ℤ, ENNReal.ofReal (w₁ (k + r)) * ENNReal.ofReal (w₂ k) :=
            tsum_le_tsum hle_r
        _ = ∑' k : ℤ, ENNReal.ofReal (w₂ k) * ∑' r : ℤ, ENNReal.ofReal (w₁ (k + r)) := by
            rw [tsum_comm]
            exact tsum_congr fun k ↦ by
              rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun r ↦ mul_comm _ _
        _ = ∑' k : ℤ, ENNReal.ofReal (w₂ k) * ENNReal.ofReal (∑' m : ℤ, w₁ m) :=
            tsum_congr fun k ↦ by
              congr 1
              rw [show (fun r : ℤ ↦ ENNReal.ofReal (w₁ (k + r))) =
                fun r ↦ ENNReal.ofReal (w₁ (Equiv.addLeft k r)) from rfl,
                (Equiv.addLeft k).tsum_eq fun m ↦ ENNReal.ofReal (w₁ m),
                ← ENNReal.ofReal_tsum_of_nonneg hw₁0 hw₁sum]
        _ = ENNReal.ofReal ((∑' k : ℤ, w₂ k) * (∑' m : ℤ, w₁ m)) := by
            rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hw₂0 hw₂sum,
              ENNReal.ofReal_mul (tsum_nonneg hw₂0)]
    exact (hsum_le.trans_lt ENNReal.ofReal_lt_top).ne
  exact tsum_eNorm_ne_top_iff_summable_norm.mp htot

private noncomputable def autocoDoubleTerm (g₁ g₂ : ℝ → ℂ) (ξ : ℝ) (kl : ℤ × ℤ) (t : ℝ) : ℂ :=
  (star (g₁ (t + kl.1)) * g₂ (t + kl.2)) *
    Complex.exp (2 * Real.pi * Complex.I * ((kl.1 - kl.2 : ℤ) : ℂ) * (ξ : ℂ))

private lemma memWienerShiftSpace_star {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    MemWienerShiftSpace (fun x ↦ star (g x)) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  exact memWienerShiftSpace_iff.mpr ⟨continuous_star.comp_aestronglyMeasurable hmeas, w, hw0, hwsum,
    fun k x hx ↦ by simpa only [norm_star] using hbound k x hx⟩

private lemma autocoCorr_double_sum_eq {g₁ g₂ : ℝ → ℂ} (hg₁ : MemWienerShiftSpace g₁)
    (hg₂ : MemWienerShiftSpace g₂) (ξ : ℝ)
    (hf_sum_norm : Summable fun kl : ℤ × ℤ ↦
      ∫ t in Set.Ico (0 : ℝ) 1, ‖autocoDoubleTerm g₁ g₂ ξ kl t‖ ∂volume) :
    (∑' kl : ℤ × ℤ, ∫ t in Set.Ico (0 : ℝ) 1, autocoDoubleTerm g₁ g₂ ξ kl t ∂volume) =
      ∑' r : ℤ, autocoCorr g₁ g₂ r *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (ξ : ℂ)) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun rk ↦ (rk.2 + rk.1, rk.2)
      invFun := fun kl ↦ (kl.1 - kl.2, kl.2)
      left_inv := fun ⟨r, k⟩ ↦ by ext <;> simp
      right_inv := fun ⟨k, l⟩ ↦ by ext <;> simp }
  have hf_sum_int : Summable fun kl : ℤ × ℤ ↦
      ∫ t in Set.Ico (0 : ℝ) 1, autocoDoubleTerm g₁ g₂ ξ kl t ∂volume :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun kl ↦ norm_integral_le_integral_norm _) hf_sum_norm
  have hsum_e : Summable fun rk : ℤ × ℤ ↦
      ∫ t in Set.Ico (0 : ℝ) 1, autocoDoubleTerm g₁ g₂ ξ (e rk) t ∂volume :=
    e.summable_iff.mpr hf_sum_int
  rw [← e.tsum_eq fun kl ↦ ∫ t in Set.Ico (0 : ℝ) 1, autocoDoubleTerm g₁ g₂ ξ kl t ∂volume,
    hsum_e.tsum_prod' fun r ↦ hsum_e.comp_injective fun k₁ k₂ h ↦ by simpa using h]
  refine tsum_congr fun r ↦ ?_
  have hint_r : Integrable (fun x : ℝ ↦ star (g₁ (x + r)) * g₂ x) volume :=
    (((memWienerShiftSpace_star hg₁).memLp_two.comp_measurePreserving
      (measurePreserving_add_right volume (r : ℝ))).integrable_mul hg₂.memLp_two)
  have hsum_iUnion := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico)
    pairwiseDisjoint_Ico_int_si' hint_r.integrableOn
  rw [iUnion_Ico_int_si', Measure.restrict_univ] at hsum_iUnion
  have hk_eq : ∀ k : ℤ,
      ∫ t in Set.Ico (0 : ℝ) 1, autocoDoubleTerm g₁ g₂ ξ (e (r, k)) t ∂volume =
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (ξ : ℂ)) *
          ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), star (g₁ (x + r)) * g₂ x ∂volume := fun k ↦ by
    rw [setIntegral_Ico_int_shift_si', ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
    change (star (g₁ (t + ((k + r : ℤ) : ℝ))) * g₂ (t + (k : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((k + r - k : ℤ) : ℂ) * (ξ : ℂ)) = _
    rw [show (t + ((k + r : ℤ) : ℝ)) = t + (k : ℝ) + (r : ℝ) by push_cast; ring,
      show (k + r - k : ℤ) = r by omega]
    ring
  simp_rw [hk_eq, tsum_mul_left, hsum_iUnion.tsum_eq]
  exact mul_comm _ _

/-- Parseval--Fubini identity relating the trigonometric series of `autocoCorr g₁ g₂` to the
shifted inner product of Fourier transforms `∑' m : ℤ, 𝓕 g₂ (ξ + m) * star (𝓕 g₁ (ξ + m))`. -/
theorem tsum_autocoCorr_mul_fourier {g₁ g₂ : ℝ → ℂ}
    (hcont₁ : Continuous g₁) (hg₁ : MemWienerShiftSpace g₁)
    (hcont₂ : Continuous g₂) (hg₂ : MemWienerShiftSpace g₂) (ξ : ℝ) :
    Summable (fun m : ℤ ↦ ‖𝓕 g₁ (ξ + m)‖ ^ 2) ∧
    Summable (fun m : ℤ ↦ 𝓕 g₂ (ξ + m) * star (𝓕 g₁ (ξ + m))) ∧
    ∑' r : ℤ, autocoCorr g₁ g₂ r *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (ξ : ℂ)) =
        ∑' m : ℤ, 𝓕 g₂ (ξ + m) * star (𝓕 g₁ (ξ + m)) := by
  obtain ⟨_, w₁, hw₁0, hw₁sum, hbound₁⟩ := memWienerShiftSpace_iff.mp hg₁
  obtain ⟨_, w₂, hw₂0, hw₂sum, hbound₂⟩ := memWienerShiftSpace_iff.mp hg₂
  let P₁ := periodizeModCircle g₁ hcont₁ ξ
  let P₂ := periodizeModCircle g₂ hcont₂ ξ
  let L₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P₁
  let L₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P₂
  have hsq1 : Summable fun m : ℤ ↦ ‖𝓕 g₁ (ξ + m)‖ ^ 2 :=
    (AddCircle.hasSum_sq_fourierCoeff L₁).summable.congr fun m ↦ by
      rw [AddCircle.fourierCoeff_toLp, fourierCoeff_periodizeModCircle g₁ hcont₁ hg₁]
  have hsum_fourier : HasSum (fun m : ℤ ↦ 𝓕 g₂ (ξ + m) * star (𝓕 g₁ (ξ + m))) ⟪L₁, L₂⟫_ℂ :=
    (AddCircle.fourierBasis.hasSum_inner_mul_inner L₁ L₂).congr_fun fun m ↦ by
      rw [← inner_conj_symm L₁ (AddCircle.fourierBasis m), ← HilbertBasis.repr_apply_apply,
        ← HilbertBasis.repr_apply_apply, AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr,
        AddCircle.fourierCoeff_toLp, AddCircle.fourierCoeff_toLp, fourierCoeff_periodizeModCircle
            g₁ hcont₁ hg₁,
        fourierCoeff_periodizeModCircle g₂ hcont₂ hg₂, mul_comm]; rfl
  have hinner_eq : ⟪L₁, L₂⟫_ℂ =
      ∫ t in Set.Ico (0 : ℝ) 1, star (P₁ (t : UnitAddCircle)) * P₂ (t : UnitAddCircle) ∂volume := by
    rw [L2.inner_def]
    have hcongr : ∫ t : UnitAddCircle, ⟪L₁ t, L₂ t⟫_ℂ ∂AddCircle.haarAddCircle =
        ∫ t : UnitAddCircle, star (P₁ t) * P₂ t ∂AddCircle.haarAddCircle :=
      integral_congr_ae (by
        filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞))
          (μ := AddCircle.haarAddCircle (T := (1 : ℝ))) (𝕜 := ℂ) P₁,
          ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞))
          (μ := AddCircle.haarAddCircle (T := (1 : ℝ))) (𝕜 := ℂ) P₂] with t ht₁ ht₂
        rw [ht₁, ht₂, RCLike.inner_apply, mul_comm, RCLike.star_def])
    rw [hcongr, AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add,
      intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hf_int : ∀ kl : ℤ × ℤ,
      IntegrableOn (autocoDoubleTerm g₁ g₂ ξ kl) (Set.Ico (0 : ℝ) 1) volume := fun kl ↦ by
    have hcont_kl : Continuous (autocoDoubleTerm g₁ g₂ ξ kl) := by
      unfold autocoDoubleTerm; fun_prop
    exact hcont_kl.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hprod_w : Summable fun kl : ℤ × ℤ ↦ w₁ kl.1 * w₂ kl.2 :=
    (summable_prod_of_nonneg fun kl ↦ mul_nonneg (hw₁0 kl.1) (hw₂0 kl.2)).mpr
      ⟨fun k ↦ hw₂sum.mul_left (w₁ k), by
        simpa only [tsum_mul_left] using hw₁sum.mul_right (∑' l : ℤ, w₂ l)⟩
  have hf_sum_norm : Summable fun kl : ℤ × ℤ ↦
      ∫ t in Set.Ico (0 : ℝ) 1, ‖autocoDoubleTerm g₁ g₂ ξ kl t‖ ∂volume := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun kl ↦ ?_) hprod_w
    have hpt : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖autocoDoubleTerm g₁ g₂ ξ kl t‖ ≤ w₁ kl.1 * w₂ kl.2 :=
      fun t ht ↦ by
      simp only [autocoDoubleTerm, norm_mul, norm_star]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((kl.1 - kl.2 : ℤ) : ℂ) * (ξ : ℂ) =
        2 * Real.pi * Complex.I * ((((kl.1 - kl.2 : ℤ) : ℝ) * ξ : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I', mul_one]
      exact mul_le_mul (hbound₁ kl.1 t ht) (hbound₂ kl.2 t ht) (norm_nonneg _) (hw₁0 kl.1)
    simpa only [setIntegral_const, Real.volume_real_Ico_of_le zero_le_one, sub_zero,
      smul_eq_mul, one_mul] using
      setIntegral_mono_on (hf_int kl).norm (integrableOn_const (hs := by norm_num))
        measurableSet_Ico hpt
  have hpt_prod : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      star (P₁ (t : UnitAddCircle)) * P₂ (t : UnitAddCircle) =
        ∑' kl : ℤ × ℤ, autocoDoubleTerm g₁ g₂ ξ kl t := fun t ht ↦ by
    rw [periodizeModCircle_coe g₁ hcont₁ hg₁, periodizeModCircle_coe g₂ hcont₂ hg₂,
      RCLike.star_def, Complex.conj_tsum]
    have hs1 : Summable fun k : ℤ ↦
        ‖(starRingEnd ℂ) (g₁ (t + k) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((t + k : ℝ) : ℂ) * (ξ : ℂ))))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [← Complex.star_def, norm_star, norm_mul,
          show -(2 * (Real.pi : ℂ) * Complex.I * ((t + k : ℝ) : ℂ) * (ξ : ℂ)) =
            -(2 * Real.pi * Complex.I * (((t + k) * ξ : ℝ) : ℂ)) by push_cast; ring,
          norm_exp_neg_two_pi_I', mul_one]
        exact hbound₁ k t ht) hw₁sum
    have hs2 : Summable fun l : ℤ ↦
        ‖g₂ (t + l) * Complex.exp (-(2 * Real.pi * Complex.I * ((t + l : ℝ) : ℂ) * (ξ : ℂ)))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ by
        rw [norm_mul,
          show -(2 * (Real.pi : ℂ) * Complex.I * ((t + l : ℝ) : ℂ) * (ξ : ℂ)) =
            -(2 * Real.pi * Complex.I * (((t + l) * ξ : ℝ) : ℂ)) by push_cast; ring,
          norm_exp_neg_two_pi_I', mul_one]
        exact hbound₂ l t ht) hw₂sum
    rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
    refine tsum_congr fun kl ↦ ?_
    simp only [autocoDoubleTerm, map_mul, ← Complex.exp_conj, ← Complex.star_def,
      map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    calc star (g₁ (t + kl.1)) *
          Complex.exp (-(2 * (Real.pi : ℂ) * -Complex.I * ((t + kl.1 : ℝ) : ℂ) * (ξ : ℂ))) *
          (g₂ (t + kl.2) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((t + kl.2 : ℝ) : ℂ) * (ξ : ℂ))))
        = (star (g₁ (t + kl.1)) * g₂ (t + kl.2)) *
            (Complex.exp (-(2 * (Real.pi : ℂ) * -Complex.I * ((t + kl.1 : ℝ) : ℂ) * (ξ : ℂ))) *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((t + kl.2 : ℝ) : ℂ) * (ξ : ℂ)))) := by
          ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hinner_tsum : ⟪L₁, L₂⟫_ℂ =
      ∑' kl : ℤ × ℤ, ∫ t in Set.Ico (0 : ℝ) 1, autocoDoubleTerm g₁ g₂ ξ kl t ∂volume := by
    rw [hinner_eq, setIntegral_congr_fun measurableSet_Ico hpt_prod]
    exact (integral_tsum_of_summable_integral_norm hf_int hf_sum_norm).symm
  refine ⟨hsq1, hsum_fourier.summable, ?_⟩
  rw [← autocoCorr_double_sum_eq hg₁ hg₂ ξ hf_sum_norm, ← hinner_tsum,
    hsum_fourier.tsum_eq]

/-! ### Dual multi-window synthesis and biorthogonal `L^p` recovery -/

private lemma summable_conv_nonneg {a b : ℤ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (ha : Summable a)
    (hb0 : ∀ k, 0 ≤ b k) (hb : Summable b) :
    (∀ m : ℤ, Summable fun r : ℤ ↦ a r * b (m - r)) ∧
      Summable fun m : ℤ ↦ ∑' r : ℤ, a r * b (m - r) := by
  have heq : Summable fun rs : ℤ × ℤ ↦ a rs.1 * b rs.2 := by
    rw [summable_prod_of_nonneg fun rs ↦ mul_nonneg (ha0 rs.1) (hb0 rs.2)]
    refine ⟨fun r ↦ hb.mul_left (a r), ?_⟩
    simpa only [tsum_mul_left] using ha.mul_right (∑' s : ℤ, b s)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun mr ↦ (mr.2, mr.1 - mr.2)
      invFun := fun rs ↦ (rs.1 + rs.2, rs.1)
      left_inv := fun ⟨m, r⟩ ↦ by ext <;> simp
      right_inv := fun ⟨r, s⟩ ↦ by ext <;> simp }
  exact (summable_prod_of_nonneg fun mr ↦ mul_nonneg (ha0 mr.2) (hb0 (mr.1 - mr.2))).mp
    (e.summable_iff.mpr heq)

/-- Multi-window dual synthesis `x ↦ ∑' r : ℤ, ∑ k : Fin N, d r k * star (g k (x - r))`. -/
def dualMultiWindow {N : ℕ} (g : Fin N → ℝ → ℂ) (d : ℤ → Fin N → ℂ) (x : ℝ) : ℂ :=
  ∑' r : ℤ, ∑ k : Fin N, d r k * star (g k (x - r))

theorem dualMultiWindow_def {N : ℕ} (g : Fin N → ℝ → ℂ) (d : ℤ → Fin N → ℂ) (x : ℝ) :
    dualMultiWindow g d x = ∑' r : ℤ, ∑ k : Fin N, d r k * star (g k (x - r)) := by rfl

@[simp, grind =]
theorem dualMultiWindow_apply {N : ℕ} (g : Fin N → ℝ → ℂ) (d : ℤ → Fin N → ℂ) (x : ℝ) :
    dualMultiWindow g d x = ∑' r : ℤ, ∑ k : Fin N, d r k * star (g k (x - r)) := by rfl

private lemma summable_dualMultiWindow {N : ℕ} {g : Fin N → ℝ → ℂ}
    (hg : ∀ j : Fin N, MemWienerShiftSpace (g j)) {d : ℤ → Fin N → ℂ}
    (hd : ∀ k : Fin N, Summable fun r : ℤ ↦ ‖d r k‖) (x : ℝ) :
    Summable fun r : ℤ ↦ ∑ k : Fin N, d r k * star (g k (x - r)) := by
  let D : ℤ → ℝ := fun r ↦ ∑ k : Fin N, ‖d r k‖
  have hDsum : Summable D := summable_sum fun k _ ↦ hd k
  have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin N) (y : ℝ), ‖g k y‖ ≤ C := by
    choose _ w hw0 hwsum hbound using fun k ↦ memWienerShiftSpace_iff.mp (hg k)
    refine ⟨∑ k : Fin N, ∑' s : ℤ, w k s, Finset.sum_nonneg fun k _ ↦ tsum_nonneg (hw0 k),
      fun k y ↦ ?_⟩
    have hsub := uniform_shift_bound_of_majorant' (hwsum k) (hbound k) y
    have hy : ‖g k y‖ ≤ ∑' s : ℤ, w k s := by
      simpa only [Int.cast_zero, sub_zero] using
        (hsub.1.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans hsub.2
    exact hy.trans (Finset.single_le_sum (fun j _ ↦ tsum_nonneg (hw0 j)) (Finset.mem_univ k))
  obtain ⟨C, _, hC⟩ := hC
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (hDsum.mul_right C)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin N, ‖d r k * star (g k (x - r))‖
      = ∑ k : Fin N, ‖d r k‖ * ‖g k (x - r)‖ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_star]
    _ ≤ ∑ k : Fin N, ‖d r k‖ * C :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hC k _) (norm_nonneg _)
    _ = D r * C := (Finset.sum_mul _ _ _).symm

/-- When each generator `g j` belongs to `W(L∞, ℓ¹)` and each coefficient sequence `r ↦ d r k`
belongs to `ℓ¹(ℤ)`, `dualMultiWindow g d` belongs to `W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_dualMultiWindow {N : ℕ} {g : Fin N → ℝ → ℂ}
    (hg : ∀ j : Fin N, MemWienerShiftSpace (g j)) {d : ℤ → Fin N → ℂ}
    (hd : ∀ k : Fin N, Summable fun r : ℤ ↦ ‖d r k‖) :
    MemWienerShiftSpace (dualMultiWindow g d) := by
  choose hmeas w hw0 hwsum hbound using fun j ↦ memWienerShiftSpace_iff.mp (hg j)
  let W : ℤ → ℝ := fun n ↦ ∑ k : Fin N, w k n
  have hW0 : ∀ n, 0 ≤ W n := fun n ↦ Finset.sum_nonneg fun k _ ↦ hw0 k n
  have hWsum : Summable W := summable_sum fun k _ ↦ hwsum k
  let D : ℤ → ℝ := fun r ↦ ∑ k : Fin N, ‖d r k‖
  have hD0 : ∀ r, 0 ≤ D r := fun r ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  have hDsum : Summable D := summable_sum fun k _ ↦ hd k
  obtain ⟨hconv_r, hconv_sum⟩ := summable_conv_nonneg hD0 hDsum hW0 hWsum
  let u : ℤ → ℝ := fun m ↦ ∑' r : ℤ, D r * W (m - r)
  have hu0 : ∀ m, 0 ≤ u m := fun m ↦ tsum_nonneg fun r ↦ mul_nonneg (hD0 r) (hW0 (m - r))
  have hmeas_dual : AEStronglyMeasurable (dualMultiWindow g d) volume := by
    have hterm_meas : ∀ r : ℤ,
        AEStronglyMeasurable (fun x : ℝ ↦ ∑ k : Fin N, d r k * star (g k (x - r))) volume :=
      fun r ↦ Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        aestronglyMeasurable_const.mul (continuous_star.comp_aestronglyMeasurable
          ((hmeas k).comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume (r : ℝ)).quasiMeasurePreserving))
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun M : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.Icc (-(M : ℤ)) M) fun r _ ↦
        hterm_meas r) (.of_forall fun x ↦ ?_)
    refine (summable_dualMultiWindow hg hd x).hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦
      ⟨s.sup Int.natAbs, fun M hM r hr ↦ Finset.mem_Icc.mpr ⟨by
        have := (Finset.le_sup (f := Int.natAbs) hr).trans hM; omega, by
        have := (Finset.le_sup (f := Int.natAbs) hr).trans hM; omega⟩⟩)
  refine memWienerShiftSpace_iff.mpr ⟨hmeas_dual, u, hu0, hconv_sum, fun m x hx ↦ ?_⟩
  have hsum_pt := summable_dualMultiWindow hg hd (x + m)
  calc ‖dualMultiWindow g d (x + m)‖
      ≤ ∑' r : ℤ, ‖∑ k : Fin N, d r k * star (g k (x + m - r))‖ :=
        norm_tsum_le_tsum_norm hsum_pt.norm
    _ ≤ ∑' r : ℤ, D r * W (m - r) := by
        refine hsum_pt.norm.tsum_le_tsum (fun r ↦ (norm_sum_le _ _).trans ?_) (hconv_r m)
        calc ∑ k : Fin N, ‖d r k * star (g k (x + m - r))‖
            = ∑ k : Fin N, ‖d r k‖ * ‖g k (x + m - r)‖ :=
              Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_star]
          _ ≤ ∑ k : Fin N, ‖d r k‖ * W (m - r) := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have hk : ‖g k (x + m - r)‖ ≤ w k (m - r) := by
                simpa only [show x + ((m - r : ℤ) : ℝ) = x + (m : ℝ) - (r : ℝ) by
                  push_cast; ring] using hbound k (m - r) x hx
              exact hk.trans (Finset.single_le_sum (fun j _ ↦ hw0 j (m - r)) (Finset.mem_univ k))
          _ = D r * W (m - r) := (Finset.sum_mul _ _ _).symm

/-- Fubini pairing between `shiftSeries (g j) c` and `dualMultiWindow g d (· - m)`. -/
theorem integral_shiftSeries_mul_dualMultiWindow {N : ℕ} {g : Fin N → ℝ → ℂ}
    (hg : ∀ j : Fin N, MemWienerShiftSpace (g j)) {d : ℤ → Fin N → ℂ}
    (hd : ∀ k : Fin N, Summable fun r : ℤ ↦ ‖d r k‖)
    {c : ℤ → ℂ} (hc : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖)) (j : Fin N) (m : ℤ) :
    ∫ x : ℝ, shiftSeries (g j) c x * dualMultiWindow g d (x - m) ∂volume =
      ∑' n : ℤ, c n * ∑' r : ℤ, ∑ k : Fin N, autocoCorr (g k) (g j) (n - m - r) * d r k := by
  set h := dualMultiWindow g d
  have hh : MemWienerShiftSpace h := memWienerShiftSpace_dualMultiWindow hg hd
  obtain ⟨M, _, hM⟩ := bddAbove_image_norm_of_mem_range' hc
  obtain ⟨_, wj, hwj0, hwjsum, hboundj⟩ := memWienerShiftSpace_iff.mp (hg j)
  obtain ⟨_, wh, hwh0, hwhsum, hboundh⟩ := memWienerShiftSpace_iff.mp hh
  let Sj : ℝ := ∑' k : ℤ, wj k
  let Sh : ℝ := ∑' k : ℤ, wh k
  have hmeas_term : ∀ n : ℤ,
      AEStronglyMeasurable (fun x : ℝ ↦ (c n * g j (x - n)) * h (x - m)) volume := fun n ↦
    (aestronglyMeasurable_const.mul ((hg j).aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving)).mul
      (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume (m : ℝ)).quasiMeasurePreserving)
  have hint_prod : (∑' n : ℤ, ∫⁻ x : ℝ, ‖(c n * g j (x - n)) * h (x - m)‖ₑ ∂volume) ≠ ⊤ := by
    have hmeas_M : ∀ n : ℤ,
        AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal M * ‖g j (x - n)‖ₑ * ‖h (x - m)‖ₑ) volume :=
      fun n ↦ (aemeasurable_const.mul
        ((hg j).aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving).eNorm).mul
        ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume (m : ℝ)).quasiMeasurePreserving).eNorm)
    have hle : ∑' n : ℤ, ∫⁻ x : ℝ, ‖(c n * g j (x - n)) * h (x - m)‖ₑ ∂volume ≤
        ENNReal.ofReal M * ENNReal.ofReal Sj * ENNReal.ofReal Sh := by
      calc ∑' n : ℤ, ∫⁻ x : ℝ, ‖(c n * g j (x - n)) * h (x - m)‖ₑ ∂volume
          ≤ ∑' n : ℤ, ∫⁻ x : ℝ, ENNReal.ofReal M * ‖g j (x - n)‖ₑ * ‖h (x - m)‖ₑ ∂volume := by
            refine tsum_le_tsum fun n ↦ lintegral_mono fun x ↦ ?_
            rw [eNorm_mul, eNorm_mul, ← ofReal_norm (c n)]
            gcongr; exact hM n
        _ = ∫⁻ x : ℝ, ∑' n : ℤ, ENNReal.ofReal M * ‖g j (x - n)‖ₑ * ‖h (x - m)‖ₑ ∂volume :=
            (lintegral_tsum hmeas_M).symm
        _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal M * ENNReal.ofReal Sj * ‖h (x - m)‖ₑ ∂volume := by
            refine lintegral_mono fun x ↦ ?_
            simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
            gcongr
            have hsub := uniform_shift_bound_of_majorant' hwjsum hboundj x
            rw [show (∑' n : ℤ, ‖g j (x - n)‖ₑ) = ENNReal.ofReal (∑' n : ℤ, ‖g j (x - n)‖) from by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsub.1]
              exact tsum_congr fun n ↦ (ofReal_norm (g j (x - n))).symm]
            exact ENNReal.ofReal_le_ofReal hsub.2
        _ = ENNReal.ofReal M * ENNReal.ofReal Sj * ∫⁻ x : ℝ, ‖h (x - m)‖ₑ ∂volume :=
            lintegral_const_mul' _ _
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal Sj * ENNReal.ofReal Sh := by
            gcongr; rw [lintegral_sub_right_eq_self (fun x ↦ ‖h x‖ₑ) (m : ℝ)]
            exact lintegral_enorm_le_majorant' hwh0 hwhsum hboundh
    exact (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)).ne
  have hint_shift : ∀ x : ℝ,
      shiftSeries (g j) c x * h (x - m) = ∑' n : ℤ, (c n * g j (x - n)) * h (x - m) :=
    fun x ↦ by rw [shiftSeries_apply, ← tsum_mul_right]
  simp_rw [hint_shift]
  rw [integral_tsum hmeas_term hint_prod]
  refine tsum_congr fun n ↦ ?_
  simp_rw [show ∀ x : ℝ, (c n * g j (x - n)) * h (x - m) = c n * (g j (x - n) * h (x - m))
    from fun _ ↦ by ring, integral_const_mul]
  congr 1
  rw [← integral_add_right_eq_self (fun x : ℝ ↦ g j (x - n) * h (x - m)) (n : ℝ)]
  have hint_eq : (fun y : ℝ ↦ g j (y + n - n) * h (y + n - m)) =
      fun y : ℝ ↦ ∑' r : ℤ, g j y *
        ∑ k : Fin N, d r k * star (g k (y + ((n - m - r : ℤ) : ℝ))) := by
    funext y
    rw [add_sub_cancel_right]
    change g j y * (∑' r : ℤ, ∑ k : Fin N, d r k * star (g k (y + n - m - r))) = _
    rw [← tsum_mul_left]
    exact tsum_congr fun r ↦ by
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 3; push_cast; ring
  rw [hint_eq]
  choose hmeask wk hwk0 hwksum hboundk using fun k ↦ memWienerShiftSpace_iff.mp (hg k)
  let Sk : Fin N → ℝ := fun k ↦ ∑' s : ℤ, wk k s
  have hSk0 : ∀ k, 0 ≤ Sk k := fun k ↦ tsum_nonneg (hwk0 k)
  have hmeas_r : ∀ r : ℤ, AEStronglyMeasurable
      (fun y : ℝ ↦ g j y * ∑ k : Fin N, d r k * star (g k (y + ((n - m - r : ℤ) : ℝ))))
      volume := fun r ↦
    (hg j).aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      aestronglyMeasurable_const.mul (continuous_star.comp_aestronglyMeasurable
        ((hmeask k).comp_quasiMeasurePreserving
          (measurePreserving_add_right volume ((n - m - r : ℤ) : ℝ)).quasiMeasurePreserving)))
  have htot_r : (∑' r : ℤ, ∫⁻ y : ℝ,
      ‖g j y * ∑ k : Fin N, d r k * star (g k (y + ((n - m - r : ℤ) : ℝ)))‖ₑ ∂volume) ≠ ⊤ := by
    let D : ℝ := ∑' r : ℤ, ∑ k : Fin N, ‖d r k‖ * Sk k
    have hD_sum : Summable fun r : ℤ ↦ ∑ k : Fin N, ‖d r k‖ * Sk k :=
      summable_sum fun k _ ↦ (hd k).mul_right (Sk k)
    have hle_D : ∑' r : ℤ, ∫⁻ y : ℝ,
        ‖g j y * ∑ k : Fin N, d r k * star (g k (y + ((n - m - r : ℤ) : ℝ)))‖ₑ ∂volume ≤
        ENNReal.ofReal D * ENNReal.ofReal Sj := by
      calc ∑' r : ℤ, ∫⁻ y : ℝ, ‖g j y *
            ∑ k : Fin N, d r k * star (g k (y + ((n - m - r : ℤ) : ℝ)))‖ₑ ∂volume
          ≤ ∑' r : ℤ, ∫⁻ y : ℝ,
              ‖g j y‖ₑ * ENNReal.ofReal (∑ k : Fin N, ‖d r k‖ * Sk k) ∂volume := by
            refine tsum_le_tsum fun r ↦ lintegral_mono fun y ↦ ?_
            rw [eNorm_mul]; gcongr; rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
            rw [norm_mul, norm_star]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hsub := uniform_shift_bound_of_majorant' (hwksum k) (hboundk k)
              (y + ((n - m - r : ℤ) : ℝ))
            simpa only [Int.cast_zero, sub_zero] using
              (hsub.1.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans hsub.2
        _ = ∑' r : ℤ, (∫⁻ y : ℝ, ‖g j y‖ₑ ∂volume) *
              ENNReal.ofReal (∑ k : Fin N, ‖d r k‖ * Sk k) :=
            tsum_congr fun r ↦ lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ ∑' r : ℤ, ENNReal.ofReal Sj * ENNReal.ofReal (∑ k : Fin N, ‖d r k‖ * Sk k) :=
            tsum_le_tsum fun r ↦ by gcongr; exact lintegral_enorm_le_majorant' hwj0 hwjsum hboundj
        _ = ENNReal.ofReal D * ENNReal.ofReal Sj := by
            rw [ENNReal.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
              (fun r ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (hSk0 k)) hD_sum,
              mul_comm]
    exact (hle_D.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  rw [integral_tsum hmeas_r htot_r]
  refine tsum_congr fun r ↦ ?_
  have hint_k : ∀ k : Fin N, Integrable (fun y : ℝ ↦
      g j y * (d r k * star (g k (y + ((n - m - r : ℤ) : ℝ))))) volume := fun k ↦ by
    rw [show (fun y : ℝ ↦ g j y * (d r k * star (g k (y + ((n - m - r : ℤ) : ℝ))))) =
        fun y : ℝ ↦ d r k * (star (g k (y + ((n - m - r : ℤ) : ℝ))) * g j y) by ext; ring]
    exact (((memWienerShiftSpace_star (hg k)).memLp_two.comp_measurePreserving
      (measurePreserving_add_right volume ((n - m - r : ℤ) : ℝ))).integrable_mul
        (hg j).memLp_two).const_mul (d r k)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun y : ℝ ↦ g j y * (d r k * star (g k (y + ((n - m - r : ℤ) : ℝ))))) =
      fun y : ℝ ↦ d r k * (star (g k (y + ((n - m - r : ℤ) : ℝ))) * g j y) by ext; ring,
    integral_const_mul, mul_comm]; rfl

private lemma lintegral_mul_rpow_le_enorm' (a u : ℝ → ℝ≥0∞)
    (ha : AEMeasurable a volume) (hu : AEMeasurable u volume) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x : ℝ, a x * u x ∂volume) ^ q ≤
      (∫⁻ x : ℝ, a x ∂volume) ^ (q - 1) * ∫⁻ x : ℝ, a x * u x ^ q ∂volume := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  · have hq0 : 0 < q := zero_lt_one.trans hq1
    let r : ℝ := q / (q - 1)
    have hr1 : q⁻¹ + r⁻¹ = 1 := by
      have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'
      simp only [r, inv_div]; field_simp [hq0.ne']; ring
    have hconj : q.HolderConjugate r := Real.holderConjugate_iff.mpr ⟨hq1, hr1⟩
    have hr0 : 0 < r := hconj.symm.pos
    have hinvq : 0 < 1 / q := one_div_pos.mpr hq0
    have hinvr : 0 < 1 / r := one_div_pos.mpr hr0
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      ((ha.pow_const (1 / q)).mul hu) (ha.pow_const (1 / r))
    simp only [Pi.mul_apply] at hH
    have hlhs : ∫⁻ x : ℝ, a x ^ (1 / q) * u x * a x ^ (1 / r) ∂volume =
        ∫⁻ x : ℝ, a x * u x ∂volume := lintegral_congr fun x ↦ by
      rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ hinvq.le hinvr.le,
        one_div, one_div, hr1, ENNReal.rpow_one]
    have hf : ∫⁻ x : ℝ, (a x ^ (1 / q) * u x) ^ q ∂volume =
        ∫⁻ x : ℝ, a x * u x ^ q ∂volume := lintegral_congr fun x ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
        ENNReal.rpow_one]
    have hg : ∫⁻ x : ℝ, (a x ^ (1 / r)) ^ r ∂volume = ∫⁻ x : ℝ, a x ∂volume :=
      lintegral_congr fun x ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    rw [hlhs, hf, hg] at hH
    have hpow := ENNReal.rpow_le_rpow hH hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      show (1 / r) * q = q - 1 by
        have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'
        simp only [r, one_div_div]; field_simp [hq1_ne],
      mul_comm] at hpow
    exact hpow

/-- If `h ∈ W(L∞, ℓ¹)` recovers the coefficients `c m = ∫ f(x) h(x - m) dx`, then
`‖c‖_{ℓ^p} ≲ ‖f‖_{L^p}` simultaneously for all `1 ≤ p ≤ ∞`. -/
theorem lp_norm_le_of_biorthogonal_integral {h : ℝ → ℂ} (hh : MemWienerShiftSpace h)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : ℝ → ℂ) (c : lp (fun _ : ℤ ↦ ℂ) p),
      MemLp f p volume → (∀ m : ℤ, c m = ∫ x : ℝ, f x * h (x - m) ∂volume) →
      A * ‖c‖ ≤ (eLpNorm f p volume).toReal := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨_, wh, hwh0, hwhsum, hboundh⟩ := memWienerShiftSpace_iff.mp hh
  let Sh : ℝ := ∑' k : ℤ, wh k
  have hSh0 : 0 ≤ Sh := tsum_nonneg hwh0
  have hK0 : 0 < max 1 Sh := lt_of_lt_of_le zero_lt_one (le_max_left 1 Sh)
  have hShK : Sh ≤ max 1 Sh := le_max_right 1 Sh
  refine ⟨(max 1 Sh)⁻¹, inv_pos.mpr hK0, fun f c hf hbio ↦ ?_⟩
  rw [inv_mul_le_iff₀ hK0]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne p ⊤ with rfl | hptop
  · have hae : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
      rw [eLpNorm_exponent_top hf.aestronglyMeasurable]; exact ae_le_eLpNormEssSup
    have hpt_c : ∀ m : ℤ, ‖c m‖ ≤ Sh * (eLpNorm f ⊤ volume).toReal := fun m ↦ by
      have hen : ‖c m‖ₑ ≤ eLpNorm f ⊤ volume * ENNReal.ofReal Sh := by
        calc ‖c m‖ₑ = ‖∫ x : ℝ, f x * h (x - m) ∂volume‖ₑ := by rw [hbio m]
          _ ≤ ∫⁻ x : ℝ, ‖f x * h (x - m)‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ x : ℝ, ‖f x‖ₑ * ‖h (x - m)‖ₑ ∂volume := lintegral_congr fun x ↦ eNorm_mul _ _
          _ ≤ ∫⁻ x : ℝ, eLpNorm f ⊤ volume * ‖h (x - m)‖ₑ ∂volume :=
              lintegral_mono_ae (hae.mono fun x hx ↦ by gcongr)
          _ = eLpNorm f ⊤ volume * ∫⁻ x : ℝ, ‖h (x - m)‖ₑ ∂volume :=
              lintegral_const_mul' _ _ hf.eLpNorm_lt_top.ne
          _ ≤ eLpNorm f ⊤ volume * ENNReal.ofReal Sh := by
              gcongr; rw [lintegral_sub_right_eq_self (fun x ↦ ‖h x‖ₑ) (m : ℝ)]
              exact lintegral_enorm_le_majorant' hwh0 hwhsum hboundh
      have hr := (ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne
        ENNReal.ofReal_ne_top) hen).trans_eq
          (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hSh0])
      simpa only [toReal_eNorm, mul_comm] using hr
    exact (lp.norm_le_of_forall_le (mul_nonneg hSh0 ENNReal.toReal_nonneg) hpt_c).trans
      (mul_le_mul_of_nonneg_right hShK ENNReal.toReal_nonneg)
  · let q : ℝ := p.toReal
    have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hptop hp
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    have hmeas_f : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
    have hint_h : ∀ m : ℤ, ∫⁻ x : ℝ, ‖h (x - m)‖ₑ ∂volume ≤ ENNReal.ofReal Sh := fun m ↦ by
      rw [lintegral_sub_right_eq_self (fun x ↦ ‖h x‖ₑ) (m : ℝ)]
      exact lintegral_enorm_le_majorant' hwh0 hwhsum hboundh
    have hpt_c : ∀ m : ℤ, ‖c m‖ₑ ^ q ≤
        ENNReal.ofReal Sh ^ (q - 1) * ∫⁻ x : ℝ, ‖h (x - m)‖ₑ * ‖f x‖ₑ ^ q ∂volume :=
      fun m ↦ by
      have h1 : ‖c m‖ₑ ≤ ∫⁻ x : ℝ, ‖h (x - m)‖ₑ * ‖f x‖ₑ ∂volume := by
        calc ‖c m‖ₑ = ‖∫ x : ℝ, f x * h (x - m) ∂volume‖ₑ := by rw [hbio m]
          _ ≤ ∫⁻ x : ℝ, ‖f x * h (x - m)‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ x : ℝ, ‖h (x - m)‖ₑ * ‖f x‖ₑ ∂volume :=
              lintegral_congr fun x ↦ by rw [eNorm_mul, mul_comm]
      have h3 := lintegral_mul_rpow_le_enorm' (fun x ↦ ‖h (x - m)‖ₑ) (fun x ↦ ‖f x‖ₑ)
        ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume (m : ℝ)).quasiMeasurePreserving).eNorm)
        hmeas_f.eNorm hq1
      exact ((ENNReal.rpow_le_rpow h1 hq0.le).trans h3).trans (by gcongr; exact hint_h m)
    have hmeas_sum : ∀ m : ℤ, AEMeasurable (fun x : ℝ ↦ ‖h (x - m)‖ₑ * ‖f x‖ₑ ^ q) volume :=
      fun m ↦ ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume (m : ℝ)).quasiMeasurePreserving).eNorm).mul
        (hmeas_f.eNorm.pow_const q)
    have hsum_le : ENNReal.ofReal (‖c‖ ^ q) ≤
        ENNReal.ofReal Sh ^ q * ∫⁻ x : ℝ, ‖f x‖ₑ ^ q ∂volume := by
      calc ENNReal.ofReal (‖c‖ ^ q)
          = ∑' m : ℤ, ‖c m‖ₑ ^ q := (ofReal_lp_norm_rpow' hp hptop c).symm
        _ ≤ ∑' m : ℤ, ENNReal.ofReal Sh ^ (q - 1) *
              ∫⁻ x : ℝ, ‖h (x - m)‖ₑ * ‖f x‖ₑ ^ q ∂volume := tsum_le_tsum hpt_c
        _ = ENNReal.ofReal Sh ^ (q - 1) *
              ∫⁻ x : ℝ, ∑' m : ℤ, ‖h (x - m)‖ₑ * ‖f x‖ₑ ^ q ∂volume := by
            rw [ENNReal.tsum_mul_left, lintegral_tsum hmeas_sum]
        _ ≤ ENNReal.ofReal Sh ^ (q - 1) *
              ∫⁻ x : ℝ, ENNReal.ofReal Sh * ‖f x‖ₑ ^ q ∂volume := by
            gcongr with x
            rw [ENNReal.tsum_mul_right]; gcongr
            have hsub := uniform_shift_bound_of_majorant' hwhsum hboundh x
            rw [show (∑' m : ℤ, ‖h (x - m)‖ₑ) = ENNReal.ofReal (∑' m : ℤ, ‖h (x - m)‖) from by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsub.1]
              exact tsum_congr fun m ↦ (ofReal_norm (h (x - m))).symm]
            exact ENNReal.ofReal_le_ofReal hsub.2
        _ = ENNReal.ofReal Sh ^ q * ∫⁻ x : ℝ, ‖f x‖ₑ ^ q ∂volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]; congr 1
            rw [show ENNReal.ofReal Sh ^ (q - 1) * ENNReal.ofReal Sh =
                ENNReal.ofReal Sh ^ (q - 1) * ENNReal.ofReal Sh ^ (1 : ℝ) by rw [ENNReal.rpow_one],
              ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq1) zero_le_one, sub_add_cancel]
    have hel : ENNReal.ofReal ‖c‖ ≤ ENNReal.ofReal Sh * eLpNorm f p volume := by
      have hpow := ENNReal.rpow_le_rpow hsum_le (by positivity : 0 ≤ 1 / q)
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg c) q) (by positivity),
        ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hq0.ne', Real.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
        ← eLpNorm'_eq_lintegral_eNorm, ← eLpNorm_eq_eLpNorm' hp0 hptop hmeas_f] at hpow
      exact hpow
    have hreal := (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hf.eLpNorm_lt_top.ne) hel).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hSh0])
    rw [ENNReal.toReal_ofReal (norm_nonneg c)] at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_right hShK ENNReal.toReal_nonneg)

end Gabor
