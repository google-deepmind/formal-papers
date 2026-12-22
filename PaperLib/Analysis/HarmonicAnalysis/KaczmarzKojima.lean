module

public import PaperLib.Analysis.Fourier.FejerMaximal
public import PaperLib.Analysis.Fourier.RectangularPartialSum
public import PaperLib.Analysis.HarmonicAnalysis.KolmogorovSeliverstovPlessner

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Kaczmarz–Kojima $L^2$ Maximal Inequality and Almost-Everywhere Convergence on the Torus

This module establishes the multidimensional Kaczmarz–Kojima $L^2$ maximal inequality and
almost-everywhere Pringsheim convergence theorem for rectangular Fourier partial sums on the
arbitrary-period torus `ι → AddCircle T` (`{ι : Type*} [Fintype ι]`, `{T : ℝ} [Fact (0 < T)]`),
under the Weyl–Kaczmarz–Kojima logarithmic multiplier condition
`Summable (fun k ↦ ‖mFourierCoeff f k‖ ^ 2 * ∏ j, Real.log (|(k j : ℝ)| + 2))`.

## Main declarations

* `AddCircle.exists_lintegral_iSup_rectPartialSum_sq_le_tsum_prod_log`: multidimensional
  Kaczmarz–Kojima $L^2$ maximal inequality for rectangular partial sums on `ι → AddCircle T`.
* `AddCircle.kaczmarz_kojima_ae_tendsto_rectPartialSum`: almost-everywhere Pringsheim convergence
  of `rectPartialSum n f x` to `f x` under the `∏ j, log (|k j| + 2)` condition.
* `AddCircle.exists_lintegral_iSup_circlePartialSum_sq_le_tsum_log`,
  `AddCircle.kaczmarz_kojima_ae_tendsto_circlePartialSum`,
  `AddCircle.kaczmarz_kojima_ae_tendsto_rectPartialSum_of_finset_sum`: one-dimensional
  specializations and unconditional trigonometric-polynomial convergence corollary.

## References

* Ushangi Goginava, *A Critical-Scale Extension of Zhizhiashvili's Theorem for Rectangular
  Fourier Series*, arXiv:2606.21637 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Finset NNReal Topology

namespace AddCircle

/-! ### 1. Dyadic Indicator Decomposition and Elementary Estimates -/

section DyadicDecomposition

private def aPiece (s : ℕ) (k : ℤ) : ℂ := ((max 0 (1 - |(k : ℝ)| / (2 ^ s : ℝ)) : ℝ) : ℂ)

private def bPiece (s : ℕ) (k : ℤ) : ℂ :=
  if k.natAbs < 2 ^ s then ((|(k : ℝ)| / (2 ^ s : ℝ) : ℝ) : ℂ) else 0

private def rPiece (s n : ℕ) (k : ℤ) : ℂ :=
  if 2 ^ s ≤ k.natAbs ∧ k.natAbs ≤ n ∧ n < 2 ^ (s + 1) - 1 then 1 else 0

private def dyadShell (s : ℕ) (k : ℤ) : ℂ :=
  if 2 ^ s ≤ k.natAbs ∧ k.natAbs < 2 ^ (s + 1) - 1 then 1 else 0

private def piece (t : Fin 3) (s n : ℕ) (k : ℤ) : ℂ :=
  if t = 0 then aPiece s k else if t = 1 then bPiece s k else rPiece s n k

private lemma log_abs_add_two_nonneg (k : ℤ) : 0 ≤ Real.log (|(k : ℝ)| + 2) :=
  Real.log_nonneg (by linarith [abs_nonneg (k : ℝ)])

private lemma aPiece_add_bPiece (s : ℕ) (k : ℤ) :
    aPiece s k + bPiece s k = if k.natAbs < 2 ^ s then 1 else 0 := by
  dsimp only [aPiece, bPiece]; have h2pos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
  by_cases hk : k.natAbs < 2 ^ s
  · have hle : |(k : ℝ)| / (2 ^ s : ℝ) ≤ 1 := by
      rw [div_le_one h2pos, ← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hk.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
      max_eq_right (sub_nonneg.mpr hle)]; push_cast; ring
  · have hge : 1 ≤ |(k : ℝ)| / (2 ^ s : ℝ) := by
      rw [one_le_div h2pos, ← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast not_lt.mp hk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      max_eq_left (sub_nonpos.mpr hge)]; simp

private lemma aPiece_add_bPiece_add_rPiece (n : ℕ) (k : ℤ) :
    aPiece (Nat.log 2 (n + 1)) k + bPiece (Nat.log 2 (n + 1)) k +
        rPiece (Nat.log 2 (n + 1)) n k = if k.natAbs ≤ n then 1 else 0 := by
  set s := Nat.log 2 (n + 1)
  have hs_le : 2 ^ s ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hs_lt : n + 1 < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self one_lt_two (n + 1)
  rw [aPiece_add_bPiece]; dsimp only [rPiece]; split_ifs
  all_goals first | (norm_num; done) | (exfalso; omega)

private lemma rPiece_eq_ite_mul_dyadShell {s n : ℕ} (hn : n < 2 ^ (s + 1) - 1) (k : ℤ) :
    rPiece s n k = (if k.natAbs ≤ n then (1 : ℂ) else 0) * dyadShell s k := by
  dsimp only [rPiece, dyadShell]; split_ifs
  all_goals first | (simp; done) | (exfalso; omega)

private lemma dyadShell_eq_zero_of_ne_log {s : ℕ} {k : ℤ} (hs : s ≠ Nat.log 2 k.natAbs) :
    dyadShell s k = 0 := by
  dsimp only [dyadShell]; refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hs ?_)
  have hlog_le : 2 ^ Nat.log 2 k.natAbs ≤ k.natAbs := Nat.pow_log_le_self 2 (by omega)
  have hlog_lt : k.natAbs < 2 ^ (Nat.log 2 k.natAbs + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two k.natAbs
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (s + 1) ≤ 2 ^ Nat.log 2 k.natAbs := Nat.pow_le_pow_right (by norm_num) hlt; omega
  · have : 2 ^ (Nat.log 2 k.natAbs + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hgt; omega

private lemma log_two_pow_succ_add_two_le {s : ℕ} {k : ℤ} (h : 2 ^ s ≤ k.natAbs) :
    Real.log ((2 ^ (s + 1) : ℝ) + 2) ≤ 2 * Real.log (|(k : ℝ)| + 2) := by
  have hk : (2 ^ s : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast h
  have hpow : (2 ^ (s + 1) : ℝ) = 2 * (2 ^ s : ℝ) := by rw [pow_succ']
  exact (Real.log_le_log (by positivity) (by nlinarith [abs_nonneg (k : ℝ)])).trans_eq
    (Real.log_pow _ 2)

private lemma tsum_norm_bPiece_sq_le (k : ℤ) :
    (∑' s : ℕ, ENNReal.ofReal (‖bPiece s k‖ ^ 2)) ≤ (4 / 3 : ℝ≥0∞) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [show ∀ s, bPiece s 0 = 0 from fun s ↦ by dsimp only [bPiece]; split_ifs <;> simp]
  · set m₀ := Nat.log 2 k.natAbs + 1
    have hlt_m₀ : k.natAbs < 2 ^ m₀ := Nat.lt_pow_succ_log_self one_lt_two k.natAbs
    have hle_log : 2 ^ Nat.log 2 k.natAbs ≤ k.natAbs :=
      Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hk0)
    let f : ℕ → ℝ := fun s ↦ ‖bPiece s k‖ ^ 2
    have hzero (i : ℕ) (hi : i < m₀) : f i = 0 := by
      have hpow : 2 ^ i ≤ k.natAbs :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hle_log
      simp [f, bPiece, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hpow)]
    have htail (r : ℕ) : f (r + m₀) ≤ (1 / 4 : ℝ) ^ r := by
      have hlt_r : k.natAbs < 2 ^ (r + m₀) :=
        hlt_m₀.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
      have hbr : bPiece (r + m₀) k = ((|(k : ℝ)| / (2 ^ (r + m₀) : ℝ) : ℝ) : ℂ) := by
        dsimp only [bPiece]; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt_r h
      have hratio : |(k : ℝ)| / (2 ^ (r + m₀) : ℝ) ≤ (1 / 2 : ℝ) ^ r := by
        have h1 : |(k : ℝ)| ≤ (2 ^ m₀ : ℝ) := by
          rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hlt_m₀.le
        have h2 : (2 ^ (r + m₀) : ℝ) = (2 ^ r : ℝ) * (2 ^ m₀ : ℝ) := by norm_cast; rw [pow_add]
        calc |(k : ℝ)| / (2 ^ (r + m₀) : ℝ)
            ≤ (2 ^ m₀ : ℝ) / ((2 ^ r : ℝ) * (2 ^ m₀ : ℝ)) := by rw [h2]; gcongr
          _ = (1 / 2 : ℝ) ^ r := by
              rw [one_div, inv_pow]; have hm0 : (0 : ℝ) < (2 ^ m₀ : ℝ) := by positivity
              field_simp [hm0.ne']
      dsimp only [f]; rw [hbr, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (pow_le_pow_left₀ (by positivity) hratio 2).trans_eq
        (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
    have hgeom : Summable (fun r : ℕ ↦ (1 / 4 : ℝ) ^ r) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have htail_sum : Summable (fun r : ℕ ↦ f (r + m₀)) :=
      hgeom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) htail
    have hf_sum : Summable f := (summable_nat_add_iff m₀).mp htail_sum
    have hreal_le : ∑' s : ℕ, f s ≤ (4 / 3 : ℝ) := by
      rw [← hf_sum.sum_add_tsum_nat_add m₀,
        Finset.sum_eq_zero fun s hs ↦ hzero s (Finset.mem_range.mp hs), zero_add]
      exact (htail_sum.tsum_le_tsum htail hgeom).trans_eq
        (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hf_sum]
    refine (ENNReal.ofReal_le_ofReal hreal_le).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

private lemma iSup_pow_two_of_monotone {f : ℕ → ℝ≥0∞} (hf : Monotone f) :
    (⨆ m : ℕ, f m) ^ 2 = ⨆ m : ℕ, f m ^ 2 := by
  refine le_antisymm ?_ (iSup_le fun m ↦ pow_le_pow_left (le_iSup f m) 2)
  rw [sq, ENNReal.iSup_mul]; refine iSup_le fun m₁ ↦ ?_; rw [ENNReal.mul_iSup]
  exact iSup_le fun m₂ ↦ (mul_le_mul' (hf (le_max_left m₁ m₂)) (hf (le_max_right m₁ m₂))).trans_eq
    (sq _).symm |>.trans (le_iSup (fun m ↦ f m ^ 2) (max m₁ m₂))

private lemma iSup_sq_le_tsum_sq {α : Type*} (f : α → ℝ≥0∞) :
    (⨆ i : α, f i) ^ 2 ≤ ∑' i : α, f i ^ 2 := by
  rw [sq, ENNReal.iSup_mul]; refine iSup_le fun i ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_le fun j ↦ ?_; rcases le_total (f i) (f j) with hij | hji
  · exact (mul_le_mul_of_nonneg_right hij zero_le).trans_eq (sq _).symm |>.trans
      (le_tsum (fun k ↦ f k ^ 2) j)
  · exact (mul_le_mul_of_nonneg_left hji zero_le).trans_eq (sq _).symm |>.trans
      (le_tsum (fun k ↦ f k ^ 2) i)

private lemma two_mul_le_add_sq_ennreal (a b : ℝ≥0∞) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ∞ with rfl | ha; · rcases eq_or_ne b 0 with rfl | hb <;> simp [*]
  rcases eq_or_ne b ∞ with rfl | hb; · rcases eq_or_ne a 0 with rfl | ha' <;> simp [*]
  calc 2 * a * b = ENNReal.ofReal (2 * a.toReal * b.toReal) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb]
    _ ≤ ENNReal.ofReal (a.toReal ^ 2 + b.toReal ^ 2) :=
          ENNReal.ofReal_le_ofReal (two_mul_le_add_sq _ _)
    _ = a ^ 2 + b ^ 2 := by
          rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
            ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb]

private lemma finset_sum_sq_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hsq : (f a + ∑ i ∈ s, f i) ^ 2 =
        f a ^ 2 + ∑ i ∈ s, (2 * f a * f i) + (∑ i ∈ s, f i) ^ 2 := by
      rw [add_sq', Finset.mul_sum]; ring
    have hcross : ∑ i ∈ s, (2 * f a * f i) ≤ (s.card : ℝ≥0∞) * f a ^ 2 + ∑ i ∈ s, f i ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ two_mul_le_add_sq_ennreal (f a) (f i)).trans_eq (by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul])
    calc (f a + ∑ i ∈ s, f i) ^ 2 = f a ^ 2 + ∑ i ∈ s, (2 * f a * f i) + (∑ i ∈ s, f i) ^ 2 := hsq
      _ ≤ f a ^ 2 + ((s.card : ℝ≥0∞) * f a ^ 2 + ∑ i ∈ s, f i ^ 2) +
            (s.card : ℝ≥0∞) * ∑ i ∈ s, f i ^ 2 := by gcongr
      _ = ((s.card + 1 : ℕ) : ℝ≥0∞) * (f a ^ 2 + ∑ i ∈ s, f i ^ 2) := by push_cast; ring

end DyadicDecomposition

/-! ### 2. Coordinate Fejér Maximal Operator and Slice Cesàro Means -/

section CoordinateFejer

private def fejerMaxCoord {T : ℝ} [Fact (0 < T)] {ι : Type*} [DecidableEq ι]
    (j : ι) (g : (ι → AddCircle T) → ℝ≥0∞) (x : ι → AddCircle T) : ℝ≥0∞ :=
  ⨆ M : ℕ, ∫⁻ z : AddCircle T,
    ‖circleFejerKernel M (x j - z)‖ₑ * g (Function.update x j z) ∂haarAddCircle

private lemma measurable_fejerMaxCoord {T : ℝ} [Fact (0 < T)] {ι : Type*} [Finite ι]
    [DecidableEq ι] (j : ι) {g : (ι → AddCircle T) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fejerMaxCoord j g) := by
  refine Measurable.iSup fun M ↦ ?_
  have hupd : Continuous fun p : (ι → AddCircle T) × AddCircle T ↦ Function.update p.1 j p.2 := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; exact continuous_snd
    · simp only [Function.update_of_ne hi]; exact (continuous_apply i).comp continuous_fst
  exact Measurable.lintegral_prod_right' (ν := haarAddCircle (T := T))
    (((continuous_circleFejerKernel M).comp
      (((continuous_apply j).comp continuous_fst).sub continuous_snd)).measurable.eNorm.mul
      (hg.comp hupd.measurable))

private lemma exists_lintegral_iSup_fejerConv_sq_le :
    ∃ C : ℝ≥0, ∀ {T : ℝ} [Fact (0 < T)] {G : AddCircle T → ℝ≥0∞}, Measurable G →
      ∫⁻ w : AddCircle T, (⨆ M : ℕ, ∫⁻ z : AddCircle T,
          ‖circleFejerKernel M (w - z)‖ₑ * G z ∂haarAddCircle) ^ 2 ∂haarAddCircle ≤
        (C : ℝ≥0∞) * ∫⁻ z : AddCircle T, G z ^ 2 ∂haarAddCircle := by
  obtain ⟨C, hC⟩ := lintegral_iSup_circleCesaroMean_sq_le
  refine ⟨C, fun {T} _ G hG ↦ ?_⟩
  have hbdd {B : ℕ} {Gb : AddCircle T → ℝ≥0∞} (hGb : Measurable Gb) (hle : ∀ z, Gb z ≤ B) :
      ∫⁻ w : AddCircle T, (⨆ M : ℕ, ∫⁻ z : AddCircle T,
          ‖circleFejerKernel M (w - z)‖ₑ * Gb z ∂haarAddCircle) ^ 2 ∂haarAddCircle ≤
        (C : ℝ≥0∞) * ∫⁻ z : AddCircle T, Gb z ^ 2 ∂haarAddCircle := by
    let f : AddCircle T → ℂ := fun z ↦ (((Gb z).toReal : ℝ) : ℂ)
    have hGb_ne (z : AddCircle T) : Gb z ≠ ∞ :=
      (lt_of_le_of_lt (hle z) (ENNReal.natCast_lt_top B)).ne
    have hf_mem : MemLp f 2 haarAddCircle :=
      MemLp.of_bound (Complex.continuous_ofReal.measurable.comp
        hGb.ennreal_toReal).aestronglyMeasurable B (Eventually.of_forall fun z ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top B) (hle z))
    have hf_enorm (z : AddCircle T) : ‖f z‖ₑ = Gb z := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hGb_ne z)]
    have hmean_eq (M : ℕ) (w : AddCircle T) :
        ‖circleCesaroMean M f w‖ₑ =
          ∫⁻ z : AddCircle T, ‖circleFejerKernel M (w - z)‖ₑ * Gb z ∂haarAddCircle := by
      rw [circleCesaroMean_eq_circleConv M (hf_mem.integrable one_le_two), circleConv_eq_swap]
      have hpt (z : AddCircle T) : circleFejerKernel M (w - z) • f z =
          (((circleFejerKernel M (w - z)).re * (Gb z).toReal : ℝ) : ℂ) := by
        rw [smul_eq_mul]; conv_lhs => rw [← ofReal_re_circleFejerKernel M (w - z)]
        rw [Complex.ofReal_mul]
      have hint : Integrable (fun z : AddCircle T ↦
          (circleFejerKernel M (w - z)).re * (Gb z).toReal) haarAddCircle := by
        have hm : Measurable fun z : AddCircle T ↦
            (circleFejerKernel M (w - z)).re * (Gb z).toReal :=
          (Complex.continuous_re.measurable.comp ((continuous_circleFejerKernel M).comp
            (continuous_const.sub continuous_id)).measurable).mul hGb.ennreal_toReal
        refine Integrable.of_mem_Icc (0 : ℝ) ((M : ℝ) * B) hm.aemeasurable
          (Eventually.of_forall fun z ↦ ⟨mul_nonneg (circleFejerKernel_re_nonneg _ _)
            ENNReal.toReal_nonneg, ?_⟩)
        have hker : (circleFejerKernel M (w - z)).re ≤ M := by
          have h1 := norm_circleFejerKernel_le (T := T) M (w - z)
          rwa [← ofReal_re_circleFejerKernel M (w - z), Complex.norm_real,
            Real.norm_of_nonneg (circleFejerKernel_re_nonneg _ _)] at h1
        exact mul_le_mul hker
          (by simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top B) (hle z))
          ENNReal.toReal_nonneg (Nat.cast_nonneg M)
      have hint_nonneg : 0 ≤ ∫ z : AddCircle T,
          (circleFejerKernel M (w - z)).re * (Gb z).toReal ∂haarAddCircle :=
        integral_nonneg fun z ↦ mul_nonneg (circleFejerKernel_re_nonneg _ _) ENNReal.toReal_nonneg
      rw [integral_congr_ae (Eventually.of_forall hpt), integral_complex_ofReal, ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg hint_nonneg,
        ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z ↦
          mul_nonneg (circleFejerKernel_re_nonneg _ _) ENNReal.toReal_nonneg)]
      refine lintegral_congr fun z ↦ ?_
      rw [ENNReal.ofReal_mul (circleFejerKernel_re_nonneg _ _), ENNReal.ofReal_toReal (hGb_ne z)]
      conv_rhs => rw [← ofReal_norm, ← ofReal_re_circleFejerKernel M (w - z), Complex.norm_real,
        Real.norm_of_nonneg (circleFejerKernel_re_nonneg _ _)]
    have hbound := hC T f hf_mem; simp_rw [hmean_eq, hf_enorm] at hbound; exact hbound
  let Gm : ℕ → AddCircle T → ℝ≥0∞ := fun m z ↦ min (G z) (m : ℝ≥0∞)
  have hGm_meas (m : ℕ) : Measurable (Gm m) := hG.min measurable_const
  have hGm_mono : Monotone Gm := fun _ _ hm z ↦ min_le_min_left (G z) (Nat.cast_le.mpr hm)
  have hGm_sup (z : AddCircle T) : (⨆ m : ℕ, Gm m z) = G z := by
    refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) (le_iSup_iff.mpr fun b hb ↦ ?_)
    by_contra hlt; rw [not_le] at hlt; obtain ⟨m, hm⟩ := exists_nat_gt b.toReal
    have hbm : b < (m : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hlt.ne_top, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr
        (Nat.cast_pos.mp (lt_of_le_of_lt ENNReal.toReal_nonneg hm))) |>.mpr hm
    exact not_lt_of_ge (hb m) (lt_min hlt hbm)
  let S : ℕ → AddCircle T → ℝ≥0∞ := fun m w ↦
    ⨆ M : ℕ, ∫⁻ z : AddCircle T, ‖circleFejerKernel M (w - z)‖ₑ * Gm m z ∂haarAddCircle
  have hS_meas (m : ℕ) : Measurable (S m) := Measurable.iSup fun M ↦
    (((continuous_circleFejerKernel M).comp
      (continuous_fst.sub continuous_snd)).measurable.eNorm.mul
        ((hGm_meas m).comp measurable_snd)).lintegral_prod_right'
  have hS_mono : Monotone S := fun _ _ hm w ↦ iSup_le fun M ↦
    (lintegral_mono fun z ↦ mul_le_mul_right (hGm_mono hm z) _).trans
      (le_iSup (fun M : ℕ ↦ ∫⁻ z : AddCircle T,
        ‖circleFejerKernel M (w - z)‖ₑ * Gm _ z ∂haarAddCircle) M)
  have hS_eq (w : AddCircle T) :
      (⨆ M : ℕ, ∫⁻ z : AddCircle T, ‖circleFejerKernel M (w - z)‖ₑ * G z ∂haarAddCircle) =
        ⨆ m : ℕ, S m w := by
    have h1 (M : ℕ) : ∫⁻ z, ‖circleFejerKernel M (w - z)‖ₑ * G z ∂haarAddCircle =
        ⨆ m : ℕ, ∫⁻ z, ‖circleFejerKernel M (w - z)‖ₑ * Gm m z ∂haarAddCircle := by
      rw [show (fun z ↦ ‖circleFejerKernel M (w - z)‖ₑ * G z) =
          fun z ↦ ⨆ m : ℕ, ‖circleFejerKernel M (w - z)‖ₑ * Gm m z from
        funext fun z ↦ by rw [← hGm_sup z, ENNReal.mul_iSup]]
      exact lintegral_iSup (fun m ↦ ((continuous_circleFejerKernel M).comp
          (continuous_const.sub continuous_id)).measurable.eNorm.mul (hGm_meas m))
        (fun _ _ hm z ↦ mul_le_mul_right (hGm_mono hm z) _)
    simp_rw [h1]; exact iSup_comm
  simp_rw [hS_eq, fun w ↦ iSup_pow_two_of_monotone fun _ _ hm ↦ hS_mono hm w]
  rw [lintegral_iSup (fun m ↦ (hS_meas m).pow_const 2)
    (fun _ _ hm w ↦ pow_le_pow_left (hS_mono hm w) 2)]
  refine iSup_le fun m ↦ (hbdd (hGm_meas m) (fun _ ↦ min_le_right _ _)).trans ?_
  gcongr with z; exact min_le_left _ _

private lemma exists_lintegral_fejerMaxCoord_sq_le :
    ∃ C : ℝ≥0, ∀ {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι] [DecidableEq ι]
      (j : ι) {g : (ι → AddCircle T) → ℝ≥0∞}, Measurable g →
      ∫⁻ x : ι → AddCircle T, (fejerMaxCoord j g x) ^ 2 ∂(haarTorus T ι) ≤
        (C : ℝ≥0∞) * ∫⁻ x : ι → AddCircle T, g x ^ 2 ∂(haarTorus T ι) := by
  obtain ⟨C, hC⟩ := exists_lintegral_iSup_fejerConv_sq_le
  refine ⟨C, fun {T} _ {ι} _ _ j g hg ↦ ?_⟩
  let p : ι → Prop := fun i ↦ i = j
  have he1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι ↦ haarAddCircle (T := T)) p
  let _ : Unique {i : ι // p i} := ⟨⟨⟨j, rfl⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext hi⟩
  let e : (ι → AddCircle T) ≃ᵐ AddCircle T × ({i : ι // ¬ p i} → AddCircle T) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ AddCircle T) p).trans
      ((MeasurableEquiv.funUnique {i : ι // p i} (AddCircle T)).prodCongr
        (MeasurableEquiv.refl _))
  have he : MeasurePreserving e (haarTorus T ι)
      (haarAddCircle.prod (Measure.pi fun _ ↦ haarAddCircle (T := T))) := by
    have hpi : @Measure.pi {i : ι // p i} _ Unique.fintype _ (fun _ ↦ haarAddCircle (T := T)) =
        @Measure.pi {i : ι // p i} _ (Subtype.fintype p) _ (fun _ ↦ haarAddCircle (T := T)) := by
      congr 1; exact Subsingleton.elim _ _
    have he2 : MeasurePreserving
        ((MeasurableEquiv.funUnique {i : ι // p i} (AddCircle T)).prodCongr
          (MeasurableEquiv.refl ({i : ι // ¬ p i} → AddCircle T)))
        ((@Measure.pi {i : ι // p i} _ (Subtype.fintype p) _
            (fun _ ↦ haarAddCircle (T := T))).prod
          (Measure.pi fun _ : {i : ι // ¬ p i} ↦ haarAddCircle (T := T)))
        (haarAddCircle.prod (Measure.pi fun _ : {i : ι // ¬ p i} ↦ haarAddCircle (T := T))) := by
      rw [← hpi]
      exact (MeasureTheory.measurePreserving_funUnique (haarAddCircle (T := T))
        {i : ι // p i}).prod (MeasurePreserving.id _)
    rw [haarTorus_def]; exact he2.comp he1
  have he_symm_apply (w : AddCircle T) (y : {i : ι // ¬ p i} → AddCircle T) (i : ι) :
      e.symm (w, y) i = if h : i = j then w else y ⟨i, h⟩ := rfl
  have he_symm_upd (w z : AddCircle T) (y : {i : ι // ¬ p i} → AddCircle T) :
      Function.update (e.symm (w, y)) j z = e.symm (z, y) := by
    ext i; by_cases hi : i = j <;> simp [he_symm_apply, hi]
  have hLHS :
      ∫⁻ x : ι → AddCircle T, (fejerMaxCoord j g x) ^ 2 ∂(haarTorus T ι) =
        ∫⁻ y : {i : ι // ¬ p i} → AddCircle T,
          ∫⁻ w : AddCircle T, (fejerMaxCoord j g (e.symm (w, y))) ^ 2 ∂haarAddCircle
          ∂(Measure.pi fun _ ↦ haarAddCircle (T := T)) := by
    rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    exact lintegral_prod_symm _
      ((measurable_fejerMaxCoord j hg).pow_const 2 |>.comp e.symm.measurable).aemeasurable
  have hRHS :
      ∫⁻ x : ι → AddCircle T, g x ^ 2 ∂(haarTorus T ι) =
        ∫⁻ y : {i : ι // ¬ p i} → AddCircle T,
          ∫⁻ w : AddCircle T, g (e.symm (w, y)) ^ 2 ∂haarAddCircle
          ∂(Measure.pi fun _ ↦ haarAddCircle (T := T)) := by
    rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    exact lintegral_prod_symm _ ((hg.pow_const 2).comp e.symm.measurable).aemeasurable
  rw [hLHS, hRHS, ← lintegral_const_mul' (C : ℝ≥0∞) _ ENNReal.coe_ne_top]
  refine lintegral_mono fun y ↦ ?_
  have hfejer (w : AddCircle T) : fejerMaxCoord j g (e.symm (w, y)) =
      ⨆ M : ℕ, ∫⁻ z : AddCircle T,
        ‖circleFejerKernel M (w - z)‖ₑ * g (e.symm (z, y)) ∂haarAddCircle := by
    dsimp only [fejerMaxCoord]; congr 1; ext M
    simp_rw [show e.symm (w, y) j = w from by simp [he_symm_apply], he_symm_upd]
  simp_rw [hfejer]
  exact hC (hg.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))

private def sliceCesaro {T : ℝ} [Fact (0 < T)] {ι : Type*} [DecidableEq ι]
    (ℓ : ι) (M : ℕ) (F : (ι → AddCircle T) → ℂ) (x : ι → AddCircle T) : ℂ :=
  circleCesaroMean M (fun z ↦ F (Function.update x ℓ z)) (x ℓ)

private def iterSliceCesaro {T : ℝ} [Fact (0 < T)] {ι : Type*} [DecidableEq ι] :
    List ι → (ι → ℕ) → ((ι → AddCircle T) → ℂ) → (ι → AddCircle T) → ℂ
  | [], _, F => F
  | ℓ :: ls, σ, F => sliceCesaro ℓ (2 ^ σ ℓ) (iterSliceCesaro ls σ F)

private lemma sliceCesaro_finset_sum {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ℓ : ι) (m : ℕ) (s : Finset (ι → ℤ)) (d : (ι → ℤ) → ℂ)
    (x : ι → AddCircle T) :
    sliceCesaro ℓ (2 ^ m) (fun y ↦ ∑ k ∈ s, d k * mFourier k y) x =
      ∑ k ∈ s, aPiece m (k ℓ) * d k * mFourier k x := by
  dsimp only [sliceCesaro]; rw [circleCesaroMean_eq_sum]
  let α : (ι → ℤ) → ℂ := fun k ↦ d k * ∏ i ∈ Finset.univ.erase ℓ, fourier (k i) (x i)
  have hfun : (fun z : AddCircle T ↦ ∑ k ∈ s, d k * mFourier k (Function.update x ℓ z)) =
      ∑ k ∈ s, fun z : AddCircle T ↦ α k * fourier (k ℓ) z := by
    ext z; simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mFourier_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ),
      Function.update_self, Finset.prod_congr rfl fun i hi ↦
        by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]; dsimp only [α]; ring
  have hint : ∀ k ∈ s, Integrable (fun z : AddCircle T ↦ α k * fourier (k ℓ) z) haarAddCircle :=
    fun k _ ↦ (continuous_const.mul (fourier (k ℓ)).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hcoeff (r : ℤ) :
      fourierCoeff (fun z : AddCircle T ↦ ∑ k ∈ s, d k * mFourier k (Function.update x ℓ z)) r =
        ∑ k ∈ s, α k * (if r = k ℓ then (1 : ℂ) else 0) := by
    rw [hfun, congr_fun (fourierCoeff_sum s _ hint) r, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦
      by rw [fourierCoeff_const_mul, fourierCoeff_fourier, Pi.single_apply]
  simp_rw [hcoeff, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : (∑ r ∈ Finset.Ioo (-((2 ^ m : ℕ) : ℤ)) (2 ^ m : ℕ),
      ((1 - |(r : ℝ)| / ((2 ^ m : ℕ) : ℝ) : ℝ) : ℂ) *
        (fourier r (x ℓ) * (α k * if r = k ℓ then (1 : ℂ) else 0))) =
      ∑ r ∈ Finset.Ioo (-((2 ^ m : ℕ) : ℤ)) (2 ^ m : ℕ), if r = k ℓ then
        ((1 - |(r : ℝ)| / ((2 ^ m : ℕ) : ℝ) : ℝ) : ℂ) * fourier r (x ℓ) * α k else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  rw [hcongr, Finset.sum_ite_eq']; have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  by_cases hk : k ℓ ∈ Finset.Ioo (-((2 ^ m : ℕ) : ℤ)) (2 ^ m : ℕ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]; rw [Finset.mem_Ioo] at hk
    have hle : |(k ℓ : ℝ)| / (2 ^ m : ℝ) ≤ 1 := by
      rw [div_le_one h2m_pos]
      exact abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩
    dsimp only [aPiece, α]; rw [max_eq_right (sub_nonneg.mpr hle), mFourier_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]; push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; rw [Finset.mem_Ioo] at hk
    have hge : 1 ≤ |(k ℓ : ℝ)| / (2 ^ m : ℝ) := by
      rw [one_le_div h2m_pos, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast (by omega : 2 ^ m ≤ (k ℓ).natAbs)
    dsimp only [aPiece]; rw [max_eq_left (sub_nonpos.mpr hge)]; simp

private lemma iterSliceCesaro_finset_sum {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ls : List ι) (hnd : ls.Nodup) (σ : ι → ℕ) (s : Finset (ι → ℤ))
    (d : (ι → ℤ) → ℂ) (x : ι → AddCircle T) :
    iterSliceCesaro ls σ (fun y ↦ ∑ k ∈ s, d k * mFourier k y) x =
      ∑ k ∈ s, (∏ i ∈ ls.toFinset, aPiece (σ i) (k i)) * d k * mFourier k x := by
  induction ls generalizing x with
  | nil => simp [iterSliceCesaro]
  | cons ℓ ls ih =>
    rw [List.nodup_cons] at hnd
    have hfun : iterSliceCesaro ls σ (fun y ↦ ∑ k ∈ s, d k * mFourier k y) =
        fun y ↦ ∑ k ∈ s, ((∏ i ∈ ls.toFinset, aPiece (σ i) (k i)) * d k) * mFourier k y :=
      funext fun y ↦ ih hnd.2 y
    rw [iterSliceCesaro, hfun, sliceCesaro_finset_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hnd.1)]; ring

private lemma enorm_sliceCesaro_le_fejerMaxCoord {T : ℝ} [Fact (0 < T)] {ι : Type*}
    [DecidableEq ι] (ℓ : ι) (M : ℕ) {F : (ι → AddCircle T) → ℂ} (hF : Continuous F)
    {g : (ι → AddCircle T) → ℝ≥0∞} (hg : ∀ y, ‖F y‖ₑ ≤ g y) (x : ι → AddCircle T) :
    ‖sliceCesaro ℓ M F x‖ₑ ≤ fejerMaxCoord ℓ g x := by
  dsimp only [sliceCesaro]
  have hcont_z : Continuous fun z : AddCircle T ↦ F (Function.update x ℓ z) :=
    hF.comp (continuous_pi fun i ↦ by
      by_cases hi : i = ℓ
      · subst hi; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hi]; exact continuous_const)
  rw [circleCesaroMean_eq_circleConv M
      (hcont_z.integrable_of_hasCompactSupport (.of_compactSpace _)), circleConv_eq_swap]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun z ↦ ?_).trans
    (le_iSup (fun M : ℕ ↦ ∫⁻ z : AddCircle T,
      ‖circleFejerKernel M (x ℓ - z)‖ₑ * g (Function.update x ℓ z) ∂haarAddCircle) M))
  rw [smul_eq_mul, eNorm_mul]; exact mul_le_mul_right (hg (Function.update x ℓ z)) _

private lemma enorm_iterSliceCesaro_finset_sum_le {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ls : List ι) (hnd : ls.Nodup) (σ : ι → ℕ) (s : Finset (ι → ℤ))
    (d : (ι → ℤ) → ℂ) {g : (ι → AddCircle T) → ℝ≥0∞}
    (hg : ∀ y, ‖∑ k ∈ s, d k * mFourier k y‖ₑ ≤ g y) (x : ι → AddCircle T) :
    ‖iterSliceCesaro (T := T) ls σ (fun y ↦ ∑ k ∈ s, d k * mFourier k y) x‖ₑ ≤
      ls.foldr fejerMaxCoord g x := by
  induction ls generalizing x with
  | nil => simpa [iterSliceCesaro] using hg x
  | cons ℓ ls ih =>
    rw [List.nodup_cons] at hnd
    have hcont : Continuous
        (iterSliceCesaro (T := T) ls σ (fun y ↦ ∑ k ∈ s, d k * mFourier k y)) := by
      rw [show iterSliceCesaro (T := T) ls σ (fun y ↦ ∑ k ∈ s, d k * mFourier k y) =
          fun y ↦ ∑ k ∈ s, (∏ i ∈ ls.toFinset, aPiece (σ i) (k i)) * d k * mFourier k y from
        funext fun y ↦ iterSliceCesaro_finset_sum ls hnd.2 σ s d y]; fun_prop
    exact enorm_sliceCesaro_le_fejerMaxCoord ℓ (2 ^ σ ℓ) hcont (fun y ↦ ih hnd.2 y) x

private lemma lintegral_foldr_fejerMaxCoord_sq_le {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : ℝ≥0)
    (hC : ∀ (j : ι) {g : (ι → AddCircle T) → ℝ≥0∞}, Measurable g →
      ∫⁻ x : ι → AddCircle T, (fejerMaxCoord j g x) ^ 2 ∂(haarTorus T ι) ≤
        (C : ℝ≥0∞) * ∫⁻ x : ι → AddCircle T, g x ^ 2 ∂(haarTorus T ι))
    (ls : List ι) {g : (ι → AddCircle T) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (ls.foldr fejerMaxCoord g) ∧
      ∫⁻ x : ι → AddCircle T, (ls.foldr fejerMaxCoord g x) ^ 2 ∂(haarTorus T ι) ≤
        (C : ℝ≥0∞) ^ ls.length * ∫⁻ x : ι → AddCircle T, g x ^ 2 ∂(haarTorus T ι) := by
  induction ls with
  | nil => simpa using hg
  | cons ℓ ls ih =>
    refine ⟨measurable_fejerMaxCoord ℓ ih.1, ?_⟩
    calc ∫⁻ x, (fejerMaxCoord ℓ (ls.foldr fejerMaxCoord g) x) ^ 2 ∂(haarTorus T ι)
        ≤ (C : ℝ≥0∞) * ∫⁻ x, (ls.foldr fejerMaxCoord g x) ^ 2 ∂(haarTorus T ι) := hC ℓ ih.1
      _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) ^ ls.length * ∫⁻ x, g x ^ 2 ∂(haarTorus T ι)) := by
          gcongr; exact ih.2
      _ = (C : ℝ≥0∞) ^ (ℓ :: ls).length * ∫⁻ x, g x ^ 2 ∂(haarTorus T ι) := by
          rw [List.length_cons, pow_succ', mul_assoc]

end CoordinateFejer

/-! ### 3. Trigonometric-Polynomial Maximal Inequality -/

section TrigPolyMaximal

private def trigSum {T : ℝ} {ι : Type*} [Fintype ι] (s : Finset (ι → ℤ))
    (c : (ι → ℤ) → ℂ) (x : ι → AddCircle T) : ℂ :=
  ∑ k ∈ s, c k * mFourier k x

private lemma mFourierCoeff_finset_sum {T : ℝ} [Fact (0 < T)] {α ι : Type*} [Fintype ι]
    (s : Finset α) (d : α → ℂ) (f : α → ι → ℤ) (m : ι → ℤ) :
    mFourierCoeff (fun x : ι → AddCircle T ↦ ∑ a ∈ s, d a * mFourier (f a) x) m =
      ∑ a ∈ s, d a * (if m = f a then (1 : ℂ) else 0) := by
  have hint : ∀ a ∈ s, Integrable (fun x : ι → AddCircle T ↦
      mFourier (-m) x • (d a * mFourier (f a) x)) (haarTorus T ι) := fun a _ ↦
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [mFourierCoeff_def]; simp_rw [Finset.smul_sum]; rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show (fun x : ι → AddCircle T ↦ mFourier (-m) x • (d a * mFourier (f a) x)) =
      fun x ↦ d a • (mFourier (-m) x • mFourier (f a) x) from
      funext fun x ↦ by simp [smul_eq_mul]; ring,
    integral_smul, ← mFourierCoeff_def, mFourierCoeff_mFourier (T := T), smul_eq_mul]

private lemma mFourierCoeff_trigSum {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (k : ι → ℤ) :
    mFourierCoeff (trigSum (T := T) s c) k = if k ∈ s then c k else 0 := by
  classical
  rw [show trigSum (T := T) s c = fun x ↦ ∑ k ∈ s, c k * mFourier k x from rfl,
    mFourierCoeff_finset_sum]
  rw [show (∑ a ∈ s, c a * if k = a then (1 : ℂ) else 0) = ∑ a ∈ s, if a = k then c a else 0 from
    Finset.sum_congr rfl fun a _ ↦ by by_cases h : k = a <;> simp [h, eq_comm], Finset.sum_ite_eq']

private lemma lintegral_enorm_trigSum_sq {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) :
    ∫⁻ x : ι → AddCircle T, ‖trigSum s c x‖ₑ ^ 2 ∂(haarTorus T ι) =
      ENNReal.ofReal (∑ k ∈ s, ‖c k‖ ^ 2) := by
  classical
  have hmem : MemLp (trigSum (T := T) s c) 2 (haarTorus T ι) :=
    (by rw [show trigSum (T := T) s c = fun x ↦ ∑ k ∈ s, c k * mFourier k x from rfl]
        fun_prop : Continuous _).memLp_of_hasCompactSupport (.of_compactSpace _)
  have htsum :
      (∑' k : ι → ℤ, ‖mFourierCoeff (trigSum (T := T) s c) k‖ ^ 2) = ∑ k ∈ s, ‖c k‖ ^ 2 := by
    simp_rw [mFourierCoeff_trigSum]
    rw [tsum_eq_sum (s := s) fun k hk ↦ by simp [ite_eq_right_iff.mpr fun h ↦ absurd h hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  rw [← htsum, (hasSum_sq_mFourierCoeff hmem).tsum_eq,
    ofReal_integral_eq_lintegral_ofReal (hmem.integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma rectPartialSum_trigSum {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (x : ι → AddCircle T) :
    rectPartialSum (T := T) n (trigSum s c) x =
      ∑ k ∈ s, (∏ j : ι, if (k j).natAbs ≤ n j then (1 : ℂ) else 0) * c k * mFourier k x := by
  classical
  rw [rectPartialSum_apply]; simp_rw [mFourierCoeff_trigSum]
  have hprod (k : ι → ℤ) :
      (∏ j : ι, if (k j).natAbs ≤ n j then (1 : ℂ) else 0) = if k ∈ rectBox n then 1 else 0 := by
    by_cases h : k ∈ rectBox n
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      exact Finset.prod_eq_one fun j _ ↦
        ite_eq_left_iff.mpr fun h' ↦ absurd (by have := (mem_rectBox_iff _ _).mp h j; omega) h'
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      have hex : ∃ j : ι, ¬ (k j).natAbs ≤ n j := by
        by_contra hall; push Not at hall
        exact h ((mem_rectBox_iff _ _).mpr fun j ↦ by have := hall j; omega)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h' ↦ absurd h' hj)
  have h1 : ∑ k ∈ rectBox n, mFourier k x • (if k ∈ s then c k else 0) =
      ∑ k ∈ rectBox n ∩ s, c k * mFourier k x := by
    rw [← Finset.sum_ite_mem]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [mul_comm]
  have h2 : ∑ k ∈ s, (∏ j : ι, if (k j).natAbs ≤ n j then (1 : ℂ) else 0) * c k * mFourier k x =
      ∑ k ∈ s ∩ rectBox n, c k * mFourier k x := by
    simp_rw [hprod]; rw [← Finset.sum_ite_mem]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  rw [h1, h2, Finset.inter_comm]

private lemma ofReal_prod_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    ENNReal.ofReal (∏ a ∈ s, f a) = ∏ a ∈ s, ENNReal.ofReal (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private def coeffJK {ι : Type*} (J K : Finset ι) (c : (ι → ℤ) → ℂ)
    (s_J : {j // j ∈ J} → ℕ) (s_K : {j // j ∈ K} → ℕ) (k : ι → ℤ) : ℂ :=
  (∏ j : {j // j ∈ J}, dyadShell (s_J j) (k j.val)) *
    (∏ j : {j // j ∈ K}, bPiece (s_K j) (k j.val)) * c k

private def innerTrig {T : ℝ} {ι : Type*} [Fintype ι] (J K : Finset ι) (s : Finset (ι → ℤ))
    (c : (ι → ℤ) → ℂ) (s_J : {j // j ∈ J} → ℕ) (s_K : {j // j ∈ K} → ℕ)
    (n_J : {j // j ∈ J} → ℕ) (y : ι → AddCircle T) : ℂ :=
  ∑ k ∈ s, (∏ j : {j // j ∈ J}, rPiece (s_J j) (n_J j) (k j.val)) *
    (∏ j : {j // j ∈ K}, bPiece (s_K j) (k j.val)) * c k * mFourier k y

private def innerTrigMax {T : ℝ} {ι : Type*} [Fintype ι] (J K : Finset ι) (s : Finset (ι → ℤ))
    (c : (ι → ℤ) → ℂ) (s_J : {j // j ∈ J} → ℕ) (s_K : {j // j ∈ K} → ℕ)
    (y : ι → AddCircle T) : ℝ≥0∞ :=
  ⨆ n_J ∈ rectNatBox (fun j : {j // j ∈ J} ↦ 2 ^ (s_J j + 1) - 2),
    ‖innerTrig (T := T) J K s c s_J s_K n_J y‖ₑ

private lemma measurable_innerTrigMax {T : ℝ} {ι : Type*} [Fintype ι]
    (J K : Finset ι) (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (s_J : {j // j ∈ J} → ℕ) (s_K : {j // j ∈ K} → ℕ) :
    Measurable (innerTrigMax (T := T) J K s c s_J s_K) := by
  classical
  refine Measurable.biSup _ (rectNatBox _).countable_toSet fun n_J _ ↦ ?_
  rw [show innerTrig (T := T) J K s c s_J s_K n_J = fun y ↦
      ∑ k ∈ s, (∏ j : {j // j ∈ J}, rPiece (s_J j) (n_J j) (k j.val)) *
        (∏ j : {j // j ∈ K}, bPiece (s_K j) (k j.val)) * c k * mFourier k y from rfl]
  exact (by fun_prop : Continuous _).measurable.eNorm

private lemma lintegral_iSup_sq_le_tsum {T : ℝ} [Fact (0 < T)] {ι α : Type*} [Fintype ι]
    [Countable α] (u : α → (ι → AddCircle T) → ℝ≥0∞) (hu : ∀ a, Measurable (u a)) :
    ∫⁻ y : ι → AddCircle T, (⨆ a : α, u a y) ^ 2 ∂(haarTorus T ι) ≤
      ∑' a : α, ∫⁻ y : ι → AddCircle T, u a y ^ 2 ∂(haarTorus T ι) :=
  (lintegral_mono fun y ↦ iSup_sq_le_tsum_sq fun a ↦ u a y).trans_eq
    (lintegral_tsum fun a ↦ ((hu a).pow_const 2).aemeasurable)

private lemma mFourier_piEquivPiSubtypeProd {T : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (k : ι → ℤ) (z_J : {j // j ∈ J} → AddCircle T)
    (y_rest : {j // j ∉ J} → AddCircle T) :
    mFourier (T := T) k ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ AddCircle T)
        (· ∈ J)).symm (z_J, y_rest)) =
      (∏ j : {j // j ∉ J}, fourier (k j.val) (y_rest j)) *
        mFourier (T := T) (ι := {j // j ∈ J}) (fun j ↦ k j.val) z_J := by
  let eJ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ AddCircle T) (fun j ↦ j ∈ J)
  have heJ_symm (i : ι) :
      eJ.symm (z_J, y_rest) i = if h : i ∈ J then z_J ⟨i, h⟩ else y_rest ⟨i, h⟩ := rfl
  rw [mFourier_apply, mFourier_apply, ← Finset.prod_filter_mul_prod_filter_not (p := fun j ↦ j ∈ J),
    show (∏ i ∈ Finset.univ.filter (fun j ↦ j ∈ J), fourier (k i) (eJ.symm (z_J, y_rest) i)) =
      ∏ j : {j // j ∈ J}, fourier (k j.val) (z_J j) from by
        rw [← Finset.prod_coe_sort (Finset.univ.filter (fun j ↦ j ∈ J))]
        exact Finset.prod_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) (fun _ ↦ by simp)
          fun i _ ↦ by simp [heJ_symm, (Finset.mem_filter.mp i.property).2]; rfl,
    show (∏ i ∈ Finset.univ.filter (fun j ↦ j ∉ J), fourier (k i) (eJ.symm (z_J, y_rest) i)) =
      ∏ j : {j // j ∉ J}, fourier (k j.val) (y_rest j) from by
        rw [← Finset.prod_coe_sort (Finset.univ.filter (fun j ↦ j ∉ J))]
        exact Finset.prod_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) (fun _ ↦ by simp)
          fun i _ ↦ by simp [heJ_symm, (Finset.mem_filter.mp i.property).2]; rfl, mul_comm]

private lemma rectPartialSum_innerTrig_eq {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (J K : Finset ι) (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (s_J : {j // j ∈ J} → ℕ) (s_K : {j // j ∈ K} → ℕ) {n_J : {j // j ∈ J} → ℕ}
    (hn_J : n_J ∈ rectNatBox (fun j : {j // j ∈ J} ↦ 2 ^ (s_J j + 1) - 2))
    (z_J : {j // j ∈ J} → AddCircle T) (y_rest : {j // j ∉ J} → AddCircle T) :
    let eJ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ AddCircle T) (fun j ↦ j ∈ J)
    rectPartialSum (T := T) (ι := {j // j ∈ J}) n_J
        (fun w ↦ trigSum s (coeffJK J K c s_J s_K) (eJ.symm (w, y_rest))) z_J =
      innerTrig (T := T) J K s c s_J s_K n_J (eJ.symm (z_J, y_rest)) := by
  intro eJ
  have hfun_eq : (fun w : {j // j ∈ J} → AddCircle T ↦
        trigSum (T := T) s (coeffJK J K c s_J s_K) (eJ.symm (w, y_rest))) =
      fun w ↦ ∑ k ∈ s, (coeffJK J K c s_J s_K k *
          ∏ j : {j // j ∉ J}, fourier (k j.val) (y_rest j)) *
        mFourier (T := T) (ι := {j // j ∈ J}) (fun j ↦ k j.val) w := by
    ext w; dsimp only [trigSum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mFourier_piEquivPiSubtypeProd]; ring
  rw [rectPartialSum_apply, hfun_eq]
  simp_rw [mFourierCoeff_finset_sum, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  dsimp only [innerTrig]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (∑ m ∈ rectBox n_J, mFourier m z_J * ((coeffJK J K c s_J s_K k *
        ∏ j : {j // j ∉ J}, fourier (k j.val) (y_rest j)) *
        if m = (fun j : {j // j ∈ J} ↦ k j.val) then (1 : ℂ) else 0)) =
      ∑ m ∈ rectBox n_J, if m = (fun j : {j // j ∈ J} ↦ k j.val) then
        (coeffJK J K c s_J s_K k * ∏ j : {j // j ∉ J}, fourier (k j.val) (y_rest j)) *
          mFourier m z_J else 0 from Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring,
    Finset.sum_ite_eq']
  have hnj (j : {j // j ∈ J}) : n_J j < 2 ^ (s_J j + 1) - 1 := by
    have := (mem_rectNatBox_iff _ n_J).mp hn_J j
    have := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_pos (s_J j)); omega
  by_cases hmem : (fun j : {j // j ∈ J} ↦ k j.val) ∈ rectBox n_J
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, mFourier_piEquivPiSubtypeProd]
    dsimp only [coeffJK]
    rw [show (∏ j : {j // j ∈ J}, dyadShell (s_J j) (k j.val)) =
        ∏ j : {j // j ∈ J}, rPiece (s_J j) (n_J j) (k j.val) from
      Finset.prod_congr rfl fun j _ ↦ by
        have hkj : (k j.val).natAbs ≤ n_J j := by have := (mem_rectBox_iff n_J _).mp hmem j; omega
        rw [rPiece_eq_ite_mul_dyadShell (hnj j), ite_eq_left_iff.mpr fun h ↦ absurd hkj h, one_mul]]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
    have hex : ∃ j : {j // j ∈ J}, ¬ (k j.val).natAbs ≤ n_J j := by
      by_contra hall; push Not at hall
      exact hmem ((mem_rectBox_iff n_J _).mpr fun j ↦ by have := hall j; omega)
    obtain ⟨j, hj⟩ := hex
    rw [Finset.prod_eq_zero (f := fun i : {i // i ∈ J} ↦ rPiece (s_J i) (n_J i) (k i.val))
      (Finset.mem_univ j) (by rw [rPiece_eq_ite_mul_dyadShell (hnj j),
        ite_eq_right_iff.mpr fun h ↦ absurd h hj, zero_mul])]; simp

private lemma lintegral_innerTrigMax_sq_le {T : ℝ} [Fact (0 < T)] {ι : Type u} [Fintype ι]
    (J K : Finset ι) (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (cKSP : ℝ≥0) (hcKSP1 : 1 ≤ cKSP)
    (hcKSP : ∀ {T : ℝ} [Fact (0 < T)] {κ : Type u} [Fintype κ]
      (M : κ → ℕ) (f : (κ → AddCircle T) → ℂ), MemLp f 2 (haarTorus T κ) →
      ∫⁻ x : κ → AddCircle T, (⨆ n ∈ rectNatBox M,
        ‖rectPartialSum n f x‖ₑ / ENNReal.ofReal (∏ j, Real.sqrt (Real.log ((n j : ℝ) + 2)))) ^ 2
        ∂(haarTorus T κ) ≤
        (cKSP : ℝ≥0∞) ^ Fintype.card κ * ∫⁻ x : κ → AddCircle T, ‖f x‖ₑ ^ 2 ∂(haarTorus T κ))
    (s_J : {j // j ∈ J} → ℕ) (s_K : {j // j ∈ K} → ℕ) :
    ∫⁻ y : ι → AddCircle T, innerTrigMax (T := T) J K s c s_J s_K y ^ 2 ∂(haarTorus T ι) ≤
      (cKSP : ℝ≥0∞) ^ Fintype.card ι *
        ∑ k ∈ s, ENNReal.ofReal (‖c k‖ ^ 2) *
          (∏ j : {j // j ∈ J}, ENNReal.ofReal
            (Real.log ((2 ^ (s_J j + 1) : ℝ) + 2) * ‖dyadShell (s_J j) (k j.val)‖ ^ 2)) *
          (∏ j : {j // j ∈ K}, ENNReal.ofReal (‖bPiece (s_K j) (k j.val)‖ ^ 2)) := by
  classical
  let κ := {j // j ∈ J}; let κ' := {j // j ∈ K}
  let eJ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ AddCircle T) (fun j ↦ j ∈ J)
  have heJ : MeasurePreserving eJ (haarTorus T ι)
      ((haarTorus T κ).prod (Measure.pi fun _ : {j // j ∉ J} ↦ haarAddCircle (T := T))) := by
    rw [haarTorus_def, haarTorus_def]
    convert MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : ι ↦ haarAddCircle (T := T)) (fun j ↦ j ∈ J)
  let M_J : κ → ℕ := fun j ↦ 2 ^ (s_J j + 1) - 2
  let H : (ι → AddCircle T) → ℂ := trigSum s (coeffJK J K c s_J s_K)
  have hH_cont : Continuous H := by
    rw [show H = fun x ↦ ∑ k ∈ s, coeffJK J K c s_J s_K k * mFourier k x from rfl]; fun_prop
  have hlog_j (j : κ) : 0 ≤ Real.log ((2 ^ (s_J j + 1) : ℝ) + 2) := Real.log_nonneg (by
    linarith [show (1 : ℝ) ≤ 2 ^ (s_J j + 1) by norm_cast; exact Nat.one_le_two_pow])
  let L_J : ℝ := ∏ j : κ, Real.log ((2 ^ (s_J j + 1) : ℝ) + 2)
  let W : ℝ := ∏ j : κ, Real.sqrt (Real.log ((2 ^ (s_J j + 1) : ℝ) + 2))
  have hW_pos : 0 < W := Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (Real.log_pos (by
    linarith [show (1 : ℝ) ≤ 2 ^ (s_J j + 1) by norm_cast; exact Nat.one_le_two_pow]))
  have hW_sq : ENNReal.ofReal W ^ 2 = ENNReal.ofReal L_J := by
    rw [← ENNReal.ofReal_pow hW_pos.le]; congr 1; dsimp only [W, L_J]; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (hlog_j j)
  have hslice (y_rest : {j // j ∉ J} → AddCircle T) :
      ∫⁻ z_J : κ → AddCircle T,
          innerTrigMax (T := T) J K s c s_J s_K (eJ.symm (z_J, y_rest)) ^ 2 ∂(haarTorus T κ) ≤
        ((cKSP : ℝ≥0∞) ^ Fintype.card κ * ENNReal.ofReal L_J) *
          ∫⁻ z_J : κ → AddCircle T, ‖H (eJ.symm (z_J, y_rest))‖ₑ ^ 2 ∂(haarTorus T κ) := by
    let Fy : (κ → AddCircle T) → ℂ := fun z_J ↦ H (eJ.symm (z_J, y_rest))
    have heJ_cont : Continuous fun z_J : κ → AddCircle T ↦ eJ.symm (z_J, y_rest) :=
      continuous_pi fun i ↦ by
        change Continuous fun z_J : κ → AddCircle T ↦
          if h : i ∈ J then z_J ⟨i, h⟩ else y_rest ⟨i, h⟩
        by_cases hi : i ∈ J
        · simp only [hi, ↓reduceDIte]; exact continuous_apply (⟨i, hi⟩ : κ)
        · simp only [hi, ↓reduceDIte]; exact continuous_const
    have hFy_mem : MemLp Fy 2 (haarTorus T κ) :=
      (hH_cont.comp heJ_cont).memLp_of_hasCompactSupport (.of_compactSpace _)
    have hpt (z_J : κ → AddCircle T) :
        innerTrigMax (T := T) J K s c s_J s_K (eJ.symm (z_J, y_rest)) ^ 2 ≤
          ENNReal.ofReal L_J * (⨆ n_J ∈ rectNatBox M_J, ‖rectPartialSum n_J Fy z_J‖ₑ /
            ENNReal.ofReal (∏ j : κ, Real.sqrt (Real.log ((n_J j : ℝ) + 2)))) ^ 2 := by
      rw [← hW_sq, ← mul_pow]; refine pow_le_pow_left ?_ 2
      dsimp only [innerTrigMax]; simp_rw [ENNReal.mul_iSup]
      refine iSup₂_le fun n_J hn_J ↦ le_iSup₂_of_le n_J hn_J ?_
      have hrect_eq := rectPartialSum_innerTrig_eq (T := T) J K s c s_J s_K hn_J z_J y_rest
      dsimp only at hrect_eq; rw [← hrect_eq]
      let wn : ℝ := ∏ j : κ, Real.sqrt (Real.log ((n_J j : ℝ) + 2))
      have hwn_pos : 0 < wn := Finset.prod_pos fun j _ ↦
        Real.sqrt_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n_J j)]))
      have hwn_le : wn ≤ W := Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ by
        refine Real.sqrt_le_sqrt (Real.log_le_log
          (by linarith [Nat.cast_nonneg (α := ℝ) (n_J j)]) ?_)
        have hcast : (n_J j : ℝ) ≤ (2 ^ (s_J j + 1) : ℝ) := by
          exact_mod_cast ((mem_rectNatBox_iff M_J n_J).mp hn_J j).trans (Nat.sub_le _ _)
        linarith
      calc ‖rectPartialSum n_J Fy z_J‖ₑ
          = ENNReal.ofReal wn * (‖rectPartialSum n_J Fy z_J‖ₑ / ENNReal.ofReal wn) :=
              (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hwn_pos).ne'
                ENNReal.ofReal_ne_top).symm
        _ ≤ ENNReal.ofReal W * (‖rectPartialSum n_J Fy z_J‖ₑ / ENNReal.ofReal wn) := by gcongr
    calc _ ≤ ∫⁻ z_J, ENNReal.ofReal L_J * (⨆ n_J ∈ rectNatBox M_J, ‖rectPartialSum n_J Fy z_J‖ₑ /
            ENNReal.ofReal (∏ j : κ, Real.sqrt (Real.log ((n_J j : ℝ) + 2)))) ^ 2
            ∂(haarTorus T κ) := lintegral_mono hpt
      _ = ENNReal.ofReal L_J * ∫⁻ z_J, (⨆ n_J ∈ rectNatBox M_J, ‖rectPartialSum n_J Fy z_J‖ₑ /
            ENNReal.ofReal (∏ j : κ, Real.sqrt (Real.log ((n_J j : ℝ) + 2)))) ^ 2
            ∂(haarTorus T κ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal L_J * ((cKSP : ℝ≥0∞) ^ Fintype.card κ *
            ∫⁻ z_J, ‖Fy z_J‖ₑ ^ 2 ∂(haarTorus T κ)) := by gcongr; exact hcKSP M_J Fy hFy_mem
      _ = _ := by ring
  have hterm_eq :
      ENNReal.ofReal (L_J * ∑ k ∈ s, ‖coeffJK J K c s_J s_K k‖ ^ 2) =
        ∑ k ∈ s, ENNReal.ofReal (‖c k‖ ^ 2) *
          (∏ j : κ, ENNReal.ofReal
            (Real.log ((2 ^ (s_J j + 1) : ℝ) + 2) * ‖dyadShell (s_J j) (k j.val)‖ ^ 2)) *
          (∏ j : κ', ENNReal.ofReal (‖bPiece (s_K j) (k j.val)‖ ^ 2)) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (Finset.prod_nonneg fun j _ ↦ hlog_j j) (sq_nonneg _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff_sq : L_J * ‖coeffJK J K c s_J s_K k‖ ^ 2 =
        (∏ j : κ, Real.log ((2 ^ (s_J j + 1) : ℝ) + 2) * ‖dyadShell (s_J j) (k j.val)‖ ^ 2) *
          (∏ j : κ', ‖bPiece (s_K j) (k j.val)‖ ^ 2) * ‖c k‖ ^ 2 := by
      dsimp only [L_J, coeffJK]
      rw [norm_mul, norm_mul, norm_prod, norm_prod, mul_pow, mul_pow, ← Finset.prod_pow,
        ← Finset.prod_pow, ← mul_assoc (∏ j : κ, _), ← mul_assoc (∏ j : κ, _),
        ← Finset.prod_mul_distrib]
    rw [hcoeff_sq, ENNReal.ofReal_mul (mul_nonneg
        (Finset.prod_nonneg fun j _ ↦ mul_nonneg (hlog_j j) (sq_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)),
      ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ mul_nonneg (hlog_j j) (sq_nonneg _)),
      ofReal_prod_nonneg _ _ fun j _ ↦ mul_nonneg (hlog_j j) (sq_nonneg _),
      ofReal_prod_nonneg _ _ fun _ _ ↦ sq_nonneg _]; ring
  calc ∫⁻ y, innerTrigMax (T := T) J K s c s_J s_K y ^ 2 ∂(haarTorus T ι)
      = ∫⁻ y_rest, ∫⁻ z_J, innerTrigMax (T := T) J K s c s_J s_K (eJ.symm (z_J, y_rest)) ^ 2
          ∂(haarTorus T κ) ∂(Measure.pi fun _ ↦ haarAddCircle (T := T)) := by
          rw [← heJ.symm.lintegral_comp_emb eJ.symm.measurableEmbedding]
          exact lintegral_prod_symm _ (((measurable_innerTrigMax J K s c s_J s_K).pow_const 2).comp
            eJ.symm.measurable).aemeasurable
    _ ≤ ((cKSP : ℝ≥0∞) ^ Fintype.card κ * ENNReal.ofReal L_J) *
          ∫⁻ y_rest, ∫⁻ z_J, ‖H (eJ.symm (z_J, y_rest))‖ₑ ^ 2 ∂(haarTorus T κ)
            ∂(Measure.pi fun _ ↦ haarAddCircle (T := T)) := by
          rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
            ENNReal.ofReal_ne_top)]; exact lintegral_mono hslice
    _ = (cKSP : ℝ≥0∞) ^ Fintype.card κ *
          ENNReal.ofReal (L_J * ∑ k ∈ s, ‖coeffJK J K c s_J s_K k‖ ^ 2) := by
          rw [show (∫⁻ y_rest : {j // j ∉ J} → AddCircle T, ∫⁻ z_J : κ → AddCircle T,
              ‖H (eJ.symm (z_J, y_rest))‖ₑ ^ 2 ∂(haarTorus T κ)
              ∂(Measure.pi fun _ ↦ haarAddCircle (T := T))) =
              ENNReal.ofReal (∑ k ∈ s, ‖coeffJK J K c s_J s_K k‖ ^ 2) from by
            rw [← lintegral_enorm_trigSum_sq (T := T) s (coeffJK J K c s_J s_K),
              ← heJ.symm.lintegral_comp_emb eJ.symm.measurableEmbedding]
            exact (lintegral_prod_symm _ ((hH_cont.measurable.eNorm.pow_const 2).comp
              eJ.symm.measurable).aemeasurable).symm,
            mul_assoc, ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ hlog_j j)]
    _ ≤ (cKSP : ℝ≥0∞) ^ Fintype.card ι *
          ENNReal.ofReal (L_J * ∑ k ∈ s, ‖coeffJK J K c s_J s_K k‖ ^ 2) :=
          mul_le_mul_left (pow_le_pow_right₀ (ENNReal.one_le_coe_iff.mpr hcKSP1)
            (Fintype.card_subtype_le _)) _
    _ = _ := by rw [hterm_eq]

private def cLog2Inv : ℝ≥0 := max 1 ⟨(Real.log 2)⁻¹, inv_nonneg.mpr (Real.log_pos (by norm_num)).le⟩

private lemma one_le_cLog2Inv_mul_log (m : ℤ) :
    (1 : ℝ≥0∞) ≤ (cLog2Inv : ℝ≥0∞) * ENNReal.ofReal (Real.log (|(m : ℝ)| + 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 : ℝ) ≤ (cLog2Inv : ℝ) * Real.log (|(m : ℝ)| + 2) := by
    have hinv : (Real.log 2)⁻¹ ≤ (cLog2Inv : ℝ) := by
      exact_mod_cast (le_max_right (1 : ℝ≥0) ⟨(Real.log 2)⁻¹, inv_nonneg.mpr hlog2.le⟩)
    calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
      _ ≤ (cLog2Inv : ℝ) * Real.log (|(m : ℝ)| + 2) := mul_le_mul hinv
            (Real.log_le_log (by norm_num) (by linarith [abs_nonneg (m : ℝ)]))
            hlog2.le (NNReal.coe_nonneg cLog2Inv)
  have h1e := ENNReal.ofReal_le_ofReal h1
  rwa [ENNReal.ofReal_one, ENNReal.ofReal_mul (NNReal.coe_nonneg cLog2Inv),
    ENNReal.ofReal_coe_nnreal] at h1e

private lemma tsum_prod_le_prod_tsum {α : Type*} [Fintype α] (u : α → ℕ → ℝ≥0∞) :
    (∑' f : α → ℕ, ∏ i : α, u i (f i)) ≤ ∏ i : α, ∑' m : ℕ, u i m := by
  classical
  rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
  let N : ℕ := F.sup fun f ↦ Finset.univ.sup fun i : α ↦ f i
  have hF_sub : F ⊆ Fintype.piFinset fun _ : α ↦ Finset.Iic N := fun f hf ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr
      ((Finset.le_sup (f := fun j : α ↦ f j) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun g ↦ Finset.univ.sup fun j : α ↦ g j) hf))
  exact (Finset.sum_le_sum_of_subset hF_sub).trans
    ((Finset.sum_prod_piFinset (Finset.Iic N) u).le.trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le) fun _ _ ↦ sum_le_tsum _))

private lemma tsum_dyadShell_bPiece_le {ι : Type*} [Fintype ι] (J K : Finset ι)
    (c : (ι → ℤ) → ℂ) (k : ι → ℤ) :
    (∑' p : ({j // j ∈ J} → ℕ) × ({j // j ∈ K} → ℕ), ENNReal.ofReal (‖c k‖ ^ 2) *
        (∏ j : {j // j ∈ J}, ENNReal.ofReal
          (Real.log ((2 ^ (p.1 j + 1) : ℝ) + 2) * ‖dyadShell (p.1 j) (k j.val)‖ ^ 2)) *
        (∏ j : {j // j ∈ K}, ENNReal.ofReal (‖bPiece (p.2 j) (k j.val)‖ ^ 2))) ≤
      ((2 : ℝ≥0∞) * cLog2Inv * (4 / 3 : ℝ≥0∞)) ^ Fintype.card ι *
        ENNReal.ofReal (‖c k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) := by
  classical
  let κ := {j // j ∈ J}; let κ' := {j // j ∈ K}
  let L : ι → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (Real.log (|(k j : ℝ)| + 2))
  have hfactor :
      (∑' p : (κ → ℕ) × (κ' → ℕ), ENNReal.ofReal (‖c k‖ ^ 2) *
          (∏ j : κ, ENNReal.ofReal
            (Real.log ((2 ^ (p.1 j + 1) : ℝ) + 2) * ‖dyadShell (p.1 j) (k j.val)‖ ^ 2)) *
          (∏ j : κ', ENNReal.ofReal (‖bPiece (p.2 j) (k j.val)‖ ^ 2))) =
        ENNReal.ofReal (‖c k‖ ^ 2) *
          (∑' s_J : κ → ℕ, ∏ j : κ, ENNReal.ofReal
            (Real.log ((2 ^ (s_J j + 1) : ℝ) + 2) * ‖dyadShell (s_J j) (k j.val)‖ ^ 2)) *
          (∑' s_K : κ' → ℕ, ∏ j : κ', ENNReal.ofReal (‖bPiece (s_K j) (k j.val)‖ ^ 2)) := by
    rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  have hK_tsum : (∑' s_K : κ' → ℕ, ∏ j : κ', ENNReal.ofReal (‖bPiece (s_K j) (k j.val)‖ ^ 2)) ≤
      (4 / 3 : ℝ≥0∞) ^ Fintype.card ι := by
    have h143 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
    calc _ ≤ ∏ j : κ', ∑' m : ℕ, ENNReal.ofReal (‖bPiece m (k j.val)‖ ^ 2) :=
          tsum_prod_le_prod_tsum fun (j : κ') (m : ℕ) ↦ ENNReal.ofReal (‖bPiece m (k j.val)‖ ^ 2)
      _ ≤ ∏ _j : κ', (4 / 3 : ℝ≥0∞) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le) fun j _ ↦ tsum_norm_bPiece_sq_le (k j.val)
      _ ≤ (4 / 3 : ℝ≥0∞) ^ Fintype.card ι := by
          rw [Finset.prod_const, Finset.card_univ]
          exact pow_le_pow_right₀ h143 (Fintype.card_subtype_le _)
  let s_J0 : κ → ℕ := fun j ↦ Nat.log 2 (k j.val).natAbs
  have hc1 : (1 : ℝ≥0∞) ≤ cLog2Inv := by exact_mod_cast (le_max_left 1 _ : (1 : ℝ≥0) ≤ cLog2Inv)
  have hsingle : (∑' s_J : κ → ℕ, ∏ j : κ, ENNReal.ofReal
        (Real.log ((2 ^ (s_J j + 1) : ℝ) + 2) * ‖dyadShell (s_J j) (k j.val)‖ ^ 2)) =
      ∏ j : κ, ENNReal.ofReal
        (Real.log ((2 ^ (s_J0 j + 1) : ℝ) + 2) * ‖dyadShell (s_J0 j) (k j.val)‖ ^ 2) := by
    refine tsum_eq_single s_J0 fun s_J hs_J ↦ ?_; obtain ⟨j, hj⟩ := Function.ne_iff.mp hs_J
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [dyadShell_eq_zero_of_ne_log hj]; simp)
  have hfac_le (j : κ) : ENNReal.ofReal
      (Real.log ((2 ^ (s_J0 j + 1) : ℝ) + 2) * ‖dyadShell (s_J0 j) (k j.val)‖ ^ 2) ≤
      (2 : ℝ≥0∞) * L j.val := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_; dsimp only [dyadShell]; split_ifs with h
    · simpa using log_two_pow_succ_add_two_le h.1
    · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (by norm_num) (log_abs_add_two_nonneg _)
  have hJ_compl : (∏ j : κ, L j.val) ≤ (cLog2Inv : ℝ≥0∞) ^ Fintype.card ι * ∏ j : ι, L j :=
    calc _ = ∏ j ∈ J, L j := Finset.prod_coe_sort J _
      _ ≤ (∏ j ∈ J, (cLog2Inv : ℝ≥0∞) * L j) * (∏ j ∈ Jᶜ, (cLog2Inv : ℝ≥0∞) * L j) :=
          (mul_one _).symm.trans_le (mul_le_mul'
            (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le) fun _ _ ↦ le_mul_of_one_le_left zero_le hc1)
            (Finset.one_le_prod fun j _ ↦ one_le_cLog2Inv_mul_log (k j)))
      _ = ∏ j : ι, (cLog2Inv : ℝ≥0∞) * L j := Finset.prod_mul_prod_compl J _
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hJ_tsum : (∑' s_J : κ → ℕ, ∏ j : κ, ENNReal.ofReal
        (Real.log ((2 ^ (s_J j + 1) : ℝ) + 2) * ‖dyadShell (s_J j) (k j.val)‖ ^ 2)) ≤
      ((2 : ℝ≥0∞) * cLog2Inv) ^ Fintype.card ι * ∏ j : ι, L j :=
    calc _ = ∏ j : κ, ENNReal.ofReal
            (Real.log ((2 ^ (s_J0 j + 1) : ℝ) + 2) * ‖dyadShell (s_J0 j) (k j.val)‖ ^ 2) := hsingle
      _ ≤ ∏ j : κ, (2 : ℝ≥0∞) * L j.val := by gcongr with j _; exact hfac_le j
      _ = (2 : ℝ≥0∞) ^ Fintype.card κ * ∏ j : κ, L j.val := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ (2 : ℝ≥0∞) ^ Fintype.card ι * ((cLog2Inv : ℝ≥0∞) ^ Fintype.card ι * ∏ j : ι, L j) :=
          mul_le_mul' (pow_le_pow_right₀ (by norm_num) (Fintype.card_subtype_le _)) hJ_compl
      _ = _ := by rw [← mul_assoc, ← mul_pow]
  have hprod_log : ENNReal.ofReal (‖c k‖ ^ 2) * ∏ j : ι, L j =
      ENNReal.ofReal (‖c k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) := by
    rw [← ofReal_prod_nonneg _ _ fun j _ ↦ log_abs_add_two_nonneg _,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  calc _ = _ := hfactor
    _ ≤ ENNReal.ofReal (‖c k‖ ^ 2) * (((2 : ℝ≥0∞) * cLog2Inv) ^ Fintype.card ι * ∏ j : ι, L j) *
          (4 / 3 : ℝ≥0∞) ^ Fintype.card ι := by gcongr
    _ = _ := by rw [← hprod_log, mul_pow, mul_pow]; ring

private def phiTermWeight {ι : Type*} (J K : Finset ι) (c : (ι → ℤ) → ℂ)
    (k : ι → ℤ) (p : ({j // j ∈ J} → ℕ) × ({j // j ∈ K} → ℕ)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖c k‖ ^ 2) *
    (∏ j : {j // j ∈ J}, ENNReal.ofReal
      (Real.log ((2 ^ (p.1 j + 1) : ℝ) + 2) * ‖dyadShell (p.1 j) (k j.val)‖ ^ 2)) *
    (∏ j : {j // j ∈ K}, ENNReal.ofReal (‖bPiece (p.2 j) (k j.val)‖ ^ 2))

private lemma phiTerm_le_foldr_fejerMaxCoord {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (φ : ι → Fin 3) (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ)
    (n : ι → ℕ) (x : ι → AddCircle T) :
    let L : Finset ι := Finset.univ.filter fun j ↦ φ j = 0
    let K : Finset ι := Finset.univ.filter fun j ↦ φ j = 1
    let J : Finset ι := Finset.univ.filter fun j ↦ φ j = 2
    ‖∑ k ∈ s, (∏ j : ι, piece (φ j) (Nat.log 2 (n j + 1)) (n j) (k j)) *
        c k * mFourier k x‖ₑ ≤
      L.toList.foldr fejerMaxCoord (fun y ↦
        ⨆ p : ({j // j ∈ J} → ℕ) × ({j // j ∈ K} → ℕ),
          innerTrigMax (T := T) J K s c p.1 p.2 y) x := by
  intro L K J; let κ := {j // j ∈ J}; let κ' := {j // j ∈ K}
  let σ := fun j ↦ Nat.log 2 (n j + 1)
  let s_J : κ → ℕ := fun j ↦ σ j.val; let s_K : κ' → ℕ := fun j ↦ σ j.val
  let n_J : κ → ℕ := fun j ↦ n j.val
  have hn_J : n_J ∈ rectNatBox (fun j : κ ↦ 2 ^ (s_J j + 1) - 2) := by
    rw [mem_rectNatBox_iff]; intro j
    have := Nat.lt_pow_succ_log_self one_lt_two (n j.val + 1)
    change n j.val ≤ 2 ^ (Nat.log 2 (n j.val + 1) + 1) - 2; omega
  let d : (ι → ℤ) → ℂ := fun k ↦
    (∏ j : κ, rPiece (s_J j) (n_J j) (k j.val)) * (∏ j : κ', bPiece (s_K j) (k j.val)) * c k
  have hphi_eq :
      (∑ k ∈ s, (∏ j : ι, piece (φ j) (σ j) (n j) (k j)) * c k * mFourier k x) =
        iterSliceCesaro (T := T) L.toList σ (fun y ↦ ∑ k ∈ s, d k * mFourier k y) x := by
    rw [iterSliceCesaro_finset_sum L.toList (Finset.nodup_toList L)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit : (∏ j : ι, piece (φ j) (σ j) (n j) (k j)) =
        (∏ j ∈ L, aPiece (σ j) (k j)) * (∏ j ∈ K, bPiece (σ j) (k j)) *
          (∏ j ∈ J, rPiece (σ j) (n j) (k j)) := by
      have hfac (j : ι) : piece (φ j) (σ j) (n j) (k j) =
          (if φ j = 0 then aPiece (σ j) (k j) else 1) *
            (if φ j = 1 then bPiece (σ j) (k j) else 1) *
            (if φ j = 2 then rPiece (σ j) (n j) (k j) else 1) := by
        dsimp only [piece]; rcases φ j with ⟨v, hv⟩; interval_cases v <;> simp
      dsimp only [L, K, J]
      simp_rw [hfac, Finset.prod_mul_distrib,
        ← Finset.prod_filter (fun j ↦ φ j = 0) fun j ↦ aPiece (σ j) (k j),
        ← Finset.prod_filter (fun j ↦ φ j = 1) fun j ↦ bPiece (σ j) (k j),
        ← Finset.prod_filter (fun j ↦ φ j = 2) fun j ↦ rPiece (σ j) (n j) (k j)]
    rw [hsplit, show (∏ i ∈ L.toList.toFinset, aPiece (σ i) (k i)) = ∏ i ∈ L, aPiece (σ i) (k i)
      from by simp, ← Finset.prod_coe_sort K _, ← Finset.prod_coe_sort J _]
    dsimp only [d]; ring
  rw [hphi_eq]
  refine enorm_iterSliceCesaro_finset_sum_le L.toList (Finset.nodup_toList L) σ s d (fun y ↦ ?_) x
  exact (le_iSup₂ (f := fun m (_ : m ∈ rectNatBox (fun j : κ ↦ 2 ^ (s_J j + 1) - 2)) ↦
      ‖innerTrig (T := T) J K s c s_J s_K m y‖ₑ) n_J hn_J).trans
    (le_iSup (fun p : (κ → ℕ) × (κ' → ℕ) ↦ innerTrigMax J K s c p.1 p.2 y) (s_J, s_K))

private lemma phiTerm_ksp_tsum_le {T : ℝ} [Fact (0 < T)] {ι : Type u} [Fintype ι]
    (J K : Finset ι) (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (cKSP : ℝ≥0) (hcKSP1 : 1 ≤ cKSP)
    (hcKSP : ∀ {T : ℝ} [Fact (0 < T)] {κ : Type u} [Fintype κ]
      (M : κ → ℕ) (f : (κ → AddCircle T) → ℂ), MemLp f 2 (haarTorus T κ) →
      ∫⁻ x : κ → AddCircle T, (⨆ n ∈ rectNatBox M,
        ‖rectPartialSum n f x‖ₑ / ENNReal.ofReal (∏ j, Real.sqrt (Real.log ((n j : ℝ) + 2)))) ^ 2
        ∂(haarTorus T κ) ≤
        (cKSP : ℝ≥0∞) ^ Fintype.card κ * ∫⁻ x : κ → AddCircle T, ‖f x‖ₑ ^ 2 ∂(haarTorus T κ)) :
    (∑' p : ({j // j ∈ J} → ℕ) × ({j // j ∈ K} → ℕ),
        ∫⁻ y : ι → AddCircle T, innerTrigMax (T := T) J K s c p.1 p.2 y ^ 2 ∂(haarTorus T ι)) ≤
      (cKSP : ℝ≥0∞) ^ Fintype.card ι *
        ∑ k ∈ s, ∑' p : ({j // j ∈ J} → ℕ) × ({j // j ∈ K} → ℕ), phiTermWeight J K c k p := by
  classical
  have htsum_swap :
      (∑' p : ({j // j ∈ J} → ℕ) × ({j // j ∈ K} → ℕ), ∑ k ∈ s, phiTermWeight J K c k p) =
        ∑ k ∈ s, ∑' p : ({j // j ∈ J} → ℕ) × ({j // j ∈ K} → ℕ), phiTermWeight J K c k p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [tsum_add, ih]
  have hpt (p : ({j // j ∈ J} → ℕ) × ({j // j ∈ K} → ℕ)) :
      ∫⁻ y : ι → AddCircle T, innerTrigMax (T := T) J K s c p.1 p.2 y ^ 2 ∂(haarTorus T ι) ≤
        (cKSP : ℝ≥0∞) ^ Fintype.card ι * ∑ k ∈ s, phiTermWeight J K c k p :=
    lintegral_innerTrigMax_sq_le J K s c cKSP hcKSP1 hcKSP p.1 p.2
  calc _ ≤ ∑' p : ({j // j ∈ J} → ℕ) × ({j // j ∈ K} → ℕ),
          (cKSP : ℝ≥0∞) ^ Fintype.card ι * ∑ k ∈ s, phiTermWeight J K c k p := tsum_le_tsum hpt
    _ = _ := by rw [ENNReal.tsum_mul_left, htsum_swap]

private lemma exists_lintegral_iSup_phiTerm_sq_le (ι : Type*) [Fintype ι] :
    ∃ C : ℝ≥0, ∀ {T : ℝ} [Fact (0 < T)] (φ : ι → Fin 3) (s : Finset (ι → ℤ))
      (c : (ι → ℤ) → ℂ),
      ∫⁻ x : ι → AddCircle T,
        (⨆ n : ι → ℕ, ‖∑ k ∈ s,
          (∏ j : ι, piece (φ j) (Nat.log 2 (n j + 1)) (n j) (k j)) *
            c k * mFourier k x‖ₑ) ^ 2 ∂(haarTorus T ι) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (∑ k ∈ s, ‖c k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) := by
  classical
  obtain ⟨cFej, hcFej⟩ := exists_lintegral_fejerMaxCoord_sq_le
  obtain ⟨cKSP, hcKSP1, hcKSP⟩ := exists_lintegral_sup_rectPartialSum_div_sqrt_log_sq_le
  let C : ℝ≥0 := (max 1 cFej * cKSP * (4 / 3 : ℝ≥0) * 2 * cLog2Inv) ^ Fintype.card ι
  refine ⟨C, fun {T} _ φ s c ↦ ?_⟩
  let L : Finset ι := Finset.univ.filter fun j ↦ φ j = 0
  let K : Finset ι := Finset.univ.filter fun j ↦ φ j = 1
  let J : Finset ι := Finset.univ.filter fun j ↦ φ j = 2
  let κ := {j // j ∈ J}; let κ' := {j // j ∈ K}
  let g : (ι → AddCircle T) → ℝ≥0∞ := fun y ↦
    ⨆ p : (κ → ℕ) × (κ' → ℕ), innerTrigMax (T := T) J K s c p.1 p.2 y
  have hg_meas : Measurable g := Measurable.iSup fun p ↦ measurable_innerTrigMax J K s c p.1 p.2
  have hfold_bd :
      ∫⁻ x : ι → AddCircle T, (L.toList.foldr fejerMaxCoord g x) ^ 2 ∂(haarTorus T ι) ≤
        (cFej : ℝ≥0∞) ^ L.card * ∫⁻ y : ι → AddCircle T, g y ^ 2 ∂(haarTorus T ι) := by
    have hfold := (lintegral_foldr_fejerMaxCoord_sq_le cFej hcFej L.toList hg_meas).2
    rw [Finset.length_toList] at hfold; exact hfold
  have hg_sq_bd :
      ∫⁻ y : ι → AddCircle T, g y ^ 2 ∂(haarTorus T ι) ≤
        ∑' p : (κ → ℕ) × (κ' → ℕ),
          ∫⁻ y : ι → AddCircle T, innerTrigMax (T := T) J K s c p.1 p.2 y ^ 2 ∂(haarTorus T ι) :=
    lintegral_iSup_sq_le_tsum (fun p : (κ → ℕ) × (κ' → ℕ) ↦ innerTrigMax (T := T) J K s c p.1 p.2)
      fun p ↦ measurable_innerTrigMax J K s c p.1 p.2
  have hFej_le : (cFej : ℝ≥0∞) ^ L.card ≤ (max 1 cFej : ℝ≥0∞) ^ Fintype.card ι :=
    (pow_le_pow_left (by exact_mod_cast le_max_right 1 cFej) L.card).trans
      (pow_le_pow_right₀ (by exact_mod_cast le_max_left 1 cFej) (Finset.card_le_univ L))
  have hKSP_tsum := phiTerm_ksp_tsum_le (T := T) J K s c cKSP hcKSP1 hcKSP
  calc ∫⁻ x : ι → AddCircle T,
          (⨆ n : ι → ℕ, ‖∑ k ∈ s,
            (∏ j : ι, piece (φ j) (Nat.log 2 (n j + 1)) (n j) (k j)) *
              c k * mFourier k x‖ₑ) ^ 2 ∂(haarTorus T ι)
      ≤ ∫⁻ x, (L.toList.foldr fejerMaxCoord g x) ^ 2 ∂(haarTorus T ι) :=
          lintegral_mono fun x ↦ pow_le_pow_left
            (iSup_le fun n ↦ phiTerm_le_foldr_fejerMaxCoord φ s c n x) 2
    _ ≤ (cFej : ℝ≥0∞) ^ L.card * ∫⁻ y, g y ^ 2 ∂(haarTorus T ι) := hfold_bd
    _ ≤ (max 1 cFej : ℝ≥0∞) ^ Fintype.card ι * ∑' p : (κ → ℕ) × (κ' → ℕ),
          ∫⁻ y, innerTrigMax (T := T) J K s c p.1 p.2 y ^ 2 ∂(haarTorus T ι) :=
          mul_le_mul' hFej_le hg_sq_bd
    _ ≤ (max 1 cFej : ℝ≥0∞) ^ Fintype.card ι * ((cKSP : ℝ≥0∞) ^ Fintype.card ι *
          ∑ k ∈ s, ∑' p : (κ → ℕ) × (κ' → ℕ), phiTermWeight J K c k p) :=
          mul_le_mul_right hKSP_tsum _
    _ = ((max 1 cFej : ℝ≥0∞) * cKSP) ^ Fintype.card ι *
          ∑ k ∈ s, ∑' p : (κ → ℕ) × (κ' → ℕ), phiTermWeight J K c k p := by
          rw [← mul_assoc, ← mul_pow]
    _ ≤ ((max 1 cFej : ℝ≥0∞) * cKSP) ^ Fintype.card ι *
          ∑ k ∈ s, ((2 : ℝ≥0∞) * cLog2Inv * (4 / 3 : ℝ≥0∞)) ^ Fintype.card ι *
            ENNReal.ofReal (‖c k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) :=
          mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ tsum_dyadShell_bPiece_le J K c k) _
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (∑ k ∈ s, ‖c k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) := by
          rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ log_abs_add_two_nonneg _)]
          have h43 : (((4 / 3 : ℝ≥0) : ℝ≥0∞)) = 4 / 3 := by
            rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
          have hmax : ((max 1 cFej : ℝ≥0) : ℝ≥0∞) = max 1 (cFej : ℝ≥0∞) := by
            rw [ENNReal.coe_max, ENNReal.coe_one]
          have hC_eq : (C : ℝ≥0∞) = ((max 1 cFej : ℝ≥0∞) * cKSP) ^ Fintype.card ι *
              ((2 : ℝ≥0∞) * cLog2Inv * (4 / 3 : ℝ≥0∞)) ^ Fintype.card ι := by
            dsimp only [C]
            rw [ENNReal.coe_pow, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul,
              ENNReal.coe_mul, ENNReal.coe_ofNat, h43, hmax, ← mul_pow]; congr 1; ring
          rw [hC_eq]; ring

private lemma exists_lintegral_iSup_trigSum_sq_le (ι : Type*) [Fintype ι] :
    ∃ C : ℝ≥0, ∀ {T : ℝ} [Fact (0 < T)] (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ),
      ∫⁻ x : ι → AddCircle T,
        (⨆ n : ι → ℕ, ‖rectPartialSum n (trigSum s c) x‖ₑ) ^ 2 ∂(haarTorus T ι) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (∑ k ∈ s, ‖c k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_lintegral_iSup_phiTerm_sq_le ι
  refine ⟨9 ^ Fintype.card ι * C₀, fun {T} _ s c ↦ ?_⟩
  let phiSum : (ι → Fin 3) → (ι → ℕ) → (ι → AddCircle T) → ℂ := fun φ n x ↦
    ∑ k ∈ s, (∏ j : ι, piece (φ j) (Nat.log 2 (n j + 1)) (n j) (k j)) * c k * mFourier k x
  have hdecomp (n : ι → ℕ) (x : ι → AddCircle T) :
      rectPartialSum (T := T) n (trigSum s c) x = ∑ φ : ι → Fin 3, phiSum φ n x := by
    rw [rectPartialSum_trigSum]
    have hprod_sum (k : ι → ℤ) :
        (∏ j : ι, if (k j).natAbs ≤ n j then (1 : ℂ) else 0) =
          ∑ φ : ι → Fin 3, ∏ j : ι, piece (φ j) (Nat.log 2 (n j + 1)) (n j) (k j) := by
      have h1 : (∏ j : ι, if (k j).natAbs ≤ n j then (1 : ℂ) else 0) =
          ∏ j : ι, ∑ t : Fin 3, piece t (Nat.log 2 (n j + 1)) (n j) (k j) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [Fin.sum_univ_three]; dsimp only [piece]; simp [aPiece_add_bPiece_add_rPiece]
      rw [h1, Fintype.prod_sum]
    simp_rw [hprod_sum, Finset.sum_mul]; exact Finset.sum_comm
  have hpt (x : ι → AddCircle T) :
      (⨆ n : ι → ℕ, ‖rectPartialSum (T := T) n (trigSum s c) x‖ₑ) ^ 2 ≤
        (3 ^ Fintype.card ι : ℝ≥0∞) * ∑ φ : ι → Fin 3, (⨆ n : ι → ℕ, ‖phiSum φ n x‖ₑ) ^ 2 := by
    have h1 : (⨆ n : ι → ℕ, ‖rectPartialSum (T := T) n (trigSum s c) x‖ₑ) ≤
        ∑ φ : ι → Fin 3, ⨆ n : ι → ℕ, ‖phiSum φ n x‖ₑ := iSup_le fun n ↦ by
      rw [hdecomp n x]; exact (eNorm_sum_le _ _).trans
        (Finset.sum_le_sum fun φ _ ↦ le_iSup (fun m ↦ ‖phiSum φ m x‖ₑ) n)
    calc _ ≤ (∑ φ : ι → Fin 3, ⨆ n : ι → ℕ, ‖phiSum φ n x‖ₑ) ^ 2 := pow_le_pow_left h1 2
      _ ≤ ((Finset.univ : Finset (ι → Fin 3)).card : ℝ≥0∞) *
            ∑ φ : ι → Fin 3, (⨆ n : ι → ℕ, ‖phiSum φ n x‖ₑ) ^ 2 :=
            finset_sum_sq_le_card_mul_sum_sq _ _
      _ = _ := by simp
  have hmeas (φ : ι → Fin 3) :
      Measurable fun x : ι → AddCircle T ↦ (⨆ n : ι → ℕ, ‖phiSum φ n x‖ₑ) ^ 2 :=
    (Measurable.iSup fun n ↦
      (by dsimp only [phiSum]; fun_prop : Continuous (phiSum φ n)).measurable.eNorm).pow_const 2
  let S0 : ℝ≥0∞ := ENNReal.ofReal (∑ k ∈ s, ‖c k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2))
  calc ∫⁻ x, (⨆ n : ι → ℕ, ‖rectPartialSum n (trigSum s c) x‖ₑ) ^ 2 ∂(haarTorus T ι)
      ≤ ∫⁻ x, (3 ^ Fintype.card ι : ℝ≥0∞) *
          ∑ φ : ι → Fin 3, (⨆ n : ι → ℕ, ‖phiSum φ n x‖ₑ) ^ 2 ∂(haarTorus T ι) := lintegral_mono hpt
    _ = (3 ^ Fintype.card ι : ℝ≥0∞) * ∑ φ : ι → Fin 3,
          ∫⁻ x, (⨆ n : ι → ℕ, ‖phiSum φ n x‖ₑ) ^ 2 ∂(haarTorus T ι) := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num)),
            lintegral_finsetSum _ fun φ _ ↦ hmeas φ]
    _ ≤ (3 ^ Fintype.card ι : ℝ≥0∞) * ∑ _φ : ι → Fin 3, (C₀ : ℝ≥0∞) * S0 := by
          gcongr with φ; exact hC₀ φ s c
    _ = ((9 ^ Fintype.card ι * C₀ : ℝ≥0) : ℝ≥0∞) * S0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ENNReal.coe_mul, ENNReal.coe_pow,
            ENNReal.coe_ofNat, ← mul_assoc, ← mul_pow, show (3 * 3 : ℝ≥0∞) = 9 by norm_num]; ring

end TrigPolyMaximal

/-! ### 4. Main Theorems and Corollaries -/

section MainTheorems

/-- **Multidimensional Kaczmarz–Kojima $L^2$ maximal inequality** on `ι → AddCircle T`
(`{ι : Type*} [Fintype ι]`, `{T : ℝ} [Fact (0 < T)]`): if `f ∈ L²(haarTorus T ι)` satisfies
`Summable (fun k ↦ ‖mFourierCoeff f k‖ ^ 2 * ∏ j, Real.log (|(k j : ℝ)| + 2))`, then the
unrestricted rectangular maximal function is bounded in `L²` with constant `C : ℝ≥0`
independent of `T` and `f`. -/
theorem exists_lintegral_iSup_rectPartialSum_sq_le_tsum_prod_log
    (ι : Type*) [Fintype ι] :
    ∃ C : ℝ≥0, ∀ {T : ℝ} [Fact (0 < T)] {f : (ι → AddCircle T) → ℂ},
      MemLp f 2 (haarTorus T ι) →
      Summable (fun k : ι → ℤ ↦
        ‖mFourierCoeff f k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) →
      ∫⁻ x : ι → AddCircle T, (⨆ n : ι → ℕ, ‖rectPartialSum n f x‖ₑ) ^ 2
          ∂(haarTorus T ι) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (∑' k : ι → ℤ,
          ‖mFourierCoeff f k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) := by
  classical
  obtain ⟨C, hC⟩ := exists_lintegral_iSup_trigSum_sq_le ι
  refine ⟨C, fun {T} _ {f} _ hlog ↦ ?_⟩
  let S : ℕ → (ι → AddCircle T) → ℝ≥0∞ := fun R x ↦
    ⨆ n ∈ rectNatBox (fun _ : ι ↦ R), ‖rectPartialSum n f x‖ₑ
  have hS_meas (R : ℕ) : Measurable fun x : ι → AddCircle T ↦ S R x ^ 2 :=
    (Measurable.biSup _ (rectNatBox (fun _ : ι ↦ R)).countable_toSet fun n _ ↦
      (continuous_rectPartialSum n f).measurable.eNorm).pow_const 2
  have hS_base : Monotone S := fun R₁ R₂ hR x ↦ iSup₂_le fun n hn ↦
    le_iSup₂ (f := fun m (_ : m ∈ rectNatBox (fun _ : ι ↦ R₂)) ↦ ‖rectPartialSum m f x‖ₑ) n
      ((mem_rectNatBox_iff _ _).mpr fun j ↦ ((mem_rectNatBox_iff _ _).mp hn j).trans hR)
  have hiSup_eq (x : ι → AddCircle T) :
      (⨆ n : ι → ℕ, ‖rectPartialSum n f x‖ₑ) ^ 2 = ⨆ R : ℕ, S R x ^ 2 := by
    have h1 : (⨆ n : ι → ℕ, ‖rectPartialSum n f x‖ₑ) = ⨆ R : ℕ, S R x :=
      le_antisymm (iSup_le fun n ↦
        (le_iSup₂ (f := fun m (_ : m ∈ rectNatBox (fun _ : ι ↦ Finset.univ.sup n)) ↦
            ‖rectPartialSum m f x‖ₑ) n
          ((mem_rectNatBox_iff _ _).mpr fun j ↦ Finset.le_sup (Finset.mem_univ j))).trans
          (le_iSup (fun R ↦ S R x) (Finset.univ.sup n)))
        (iSup_le fun _ ↦ iSup₂_le fun n _ ↦ le_iSup (fun m ↦ ‖rectPartialSum m f x‖ₑ) n)
    rw [h1]; exact iSup_pow_two_of_monotone fun _ _ hR ↦ hS_base hR x
  have hR_bd (R : ℕ) :
      ∫⁻ x : ι → AddCircle T, S R x ^ 2 ∂(haarTorus T ι) ≤ (C : ℝ≥0∞) * ENNReal.ofReal
        (∑' k : ι → ℤ, ‖mFourierCoeff f k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) := by
    let P_R := trigSum (T := T) (rectBox (fun _ : ι ↦ R)) (mFourierCoeff f)
    have hP_eq : P_R = rectPartialSum (fun _ : ι ↦ R) f := by
      ext x; simp [P_R, trigSum, rectPartialSum_apply, smul_eq_mul, mul_comm]
    have hpt (x : ι → AddCircle T) : S R x ^ 2 ≤ (⨆ n : ι → ℕ, ‖rectPartialSum n P_R x‖ₑ) ^ 2 := by
      refine pow_le_pow_left (iSup₂_le fun n hn ↦ ?_) 2
      have hrect_eq : rectPartialSum n P_R x = rectPartialSum n f x := by
        rw [hP_eq, rectPartialSum_rectPartialSum]
        congr 1; ext j; exact min_eq_left ((mem_rectNatBox_iff _ _).mp hn j)
      rw [← hrect_eq]; exact le_iSup (fun m ↦ ‖rectPartialSum m P_R x‖ₑ) n
    have hsum_le := hlog.sum_le_tsum (rectBox (fun _ : ι ↦ R)) fun k _ ↦
      mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ log_abs_add_two_nonneg _)
    exact (lintegral_mono hpt).trans
      ((hC (T := T) (rectBox fun _ : ι ↦ R) (mFourierCoeff f)).trans (by gcongr))
  simp_rw [hiSup_eq]
  rw [lintegral_iSup hS_meas fun _ _ hR x ↦ pow_le_pow_left (hS_base hR x) 2]; exact iSup_le hR_bd

/-- **Kaczmarz–Kojima almost-everywhere Pringsheim convergence theorem**: if
`f ∈ L²(haarTorus T ι)` satisfies the logarithmic Fourier weight summability condition
`Summable (fun k ↦ ‖mFourierCoeff f k‖ ^ 2 * ∏ j, Real.log (|(k j : ℝ)| + 2))`, then the
rectangular Fourier partial sums `rectPartialSum n f x` converge to `f x` as `n → Filter.atTop`
for `haarTorus T ι`-almost every `x`. -/
theorem kaczmarz_kojima_ae_tendsto_rectPartialSum
    {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]
    {f : (ι → AddCircle T) → ℂ} (hf : MemLp f 2 (haarTorus T ι))
    (hlog : Summable fun k : ι → ℤ ↦
      ‖mFourierCoeff f k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) :
    ∀ᵐ x ∂(haarTorus T ι),
      Filter.Tendsto (fun n : ι → ℕ ↦ rectPartialSum n f x) Filter.atTop (𝓝 (f x)) := by
  classical
  obtain ⟨C, hC⟩ := exists_lintegral_iSup_rectPartialSum_sq_le_tsum_prod_log ι
  let f₀ : (ι → AddCircle T) → ℂ := hf.aestronglyMeasurable.mk f
  have hf₀_ae : f =ᵐ[haarTorus T ι] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_mem : MemLp f₀ 2 (haarTorus T ι) := hf.ae_eq hf₀_ae
  have hf₀_int : Integrable f₀ (haarTorus T ι) := hf₀_mem.integrable one_le_two
  have hlog₀ : Summable fun k : ι → ℤ ↦
      ‖mFourierCoeff f₀ k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2) := by
    simpa only [mFourierCoeff_congr_ae hf₀_ae.symm] using hlog
  let P : ℕ → (ι → AddCircle T) → ℂ := fun R ↦ rectPartialSum (fun _ : ι ↦ R) f₀
  let M_R : ℕ → (ι → AddCircle T) → ℝ≥0∞ := fun R x ↦
    (⨆ n : ι → ℕ, ‖rectPartialSum n (f₀ - P R) x‖ₑ) + ‖f₀ x - P R x‖ₑ
  let G : (ι → AddCircle T) → ℝ≥0∞ := fun x ↦ ⨅ R : ℕ, M_R R x
  have hM_meas (R : ℕ) : Measurable (M_R R) :=
    (Measurable.iSup fun n ↦ (continuous_rectPartialSum n (f₀ - P R)).measurable.eNorm).add
      (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.sub
        (continuous_rectPartialSum _ f₀).measurable).eNorm
  have hP_int (R : ℕ) : Integrable (P R) (haarTorus T ι) :=
    (continuous_rectPartialSum _ f₀).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdiff_mem (R : ℕ) : MemLp (f₀ - P R) 2 (haarTorus T ι) :=
    hf₀_mem.sub ((continuous_rectPartialSum _ f₀).memLp_of_hasCompactSupport (.of_compactSpace _))
  have hcoeff_diff (R : ℕ) (k : ι → ℤ) :
      mFourierCoeff (f₀ - P R) k =
        if k ∈ rectBox (fun _ : ι ↦ R) then 0 else mFourierCoeff f₀ k := by
    have hneg : mFourierCoeff (-P R) k = -mFourierCoeff (P R) k := by
      simpa only [neg_one_smul] using mFourierCoeff_smul (-1) (P R) k
    rw [sub_eq_add_neg, mFourierCoeff_add hf₀_int (hP_int R).neg k, hneg,
      mFourierCoeff_rectPartialSum]; split_ifs <;> simp
  have hlog_diff (R : ℕ) : Summable fun k : ι → ℤ ↦
      ‖mFourierCoeff (f₀ - P R) k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ log_abs_add_two_nonneg _)) (fun k ↦ ?_) hlog₀
    rw [hcoeff_diff R k]; split_ifs
    · rw [norm_zero, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ log_abs_add_two_nonneg _)
    · exact le_rfl
  let w : (ι → ℤ) → ℝ := fun k ↦ ‖mFourierCoeff f₀ k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)
  let tailLog : ℕ → ℝ := fun R ↦ (∑' k : ι → ℤ, w k) - ∑ k ∈ rectBox (fun _ : ι ↦ R), w k
  have htail_eq (R : ℕ) :
      (∑' k : ι → ℤ, ‖mFourierCoeff (f₀ - P R) k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) =
        tailLog R := by
    have hrect : ∑ k ∈ rectBox (fun _ : ι ↦ R), w k =
        ∑' k : ι → ℤ, if k ∈ rectBox (fun _ : ι ↦ R) then w k else 0 := by
      rw [tsum_eq_sum (s := rectBox (fun _ : ι ↦ R)) fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
    have h1 : (∑' k : ι → ℤ, ‖mFourierCoeff (f₀ - P R) k‖ ^ 2 *
          ∏ j : ι, Real.log (|(k j : ℝ)| + 2)) + ∑ k ∈ rectBox (fun _ : ι ↦ R), w k =
        ∑' k : ι → ℤ, w k := by
      rw [hrect, ← (hlog_diff R).tsum_add
        (summable_of_ne_finset_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)]
      refine tsum_congr fun k ↦ ?_; rw [hcoeff_diff R k]; dsimp only [w]; split_ifs <;> simp
    linarith [h1]
  have htail_tendsto : Filter.Tendsto tailLog Filter.atTop (𝓝 0) := by
    have hhas := hlog₀.hasSum; rw [HasSum, SummationFilter.unconditional_filter] at hhas
    have hbox : Filter.Tendsto (fun R : ℕ ↦ rectBox (fun _ : ι ↦ R)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro s
      refine ⟨s.sup fun k ↦ Finset.univ.sup fun j ↦ (k j).natAbs, fun R hR k hk ↦ ?_⟩
      rw [mem_rectBox_iff]; intro j
      have hkj : (k j).natAbs ≤ R :=
        ((Finset.le_sup (f := fun i : ι ↦ (k i).natAbs) (Finset.mem_univ j)).trans
          (Finset.le_sup (f := fun m : ι → ℤ ↦ Finset.univ.sup fun i ↦ (m i).natAbs) hk)).trans hR
      omega
    have hsub := tendsto_const_nhds (x := ∑' k : ι → ℤ, w k) |>.sub (hhas.comp hbox)
    dsimp only [Function.comp_def, w] at hsub; rwa [sub_self] at hsub
  have hl2_tendsto : Filter.Tendsto (fun R : ℕ ↦
      ∫ x : ι → AddCircle T, ‖f₀ x - P R x‖ ^ 2 ∂(haarTorus T ι)) Filter.atTop (𝓝 0) :=
    (tendsto_integral_sq_norm_sub_rectPartialSum hf₀_mem).comp
      (Filter.tendsto_atTop_atTop.mpr fun a ↦
        ⟨Finset.univ.sup a, fun R hR j ↦ (Finset.le_sup (Finset.mem_univ j)).trans hR⟩)
  have hmarkov (t : ℝ≥0) (ht : 0 < t) : haarTorus T ι {x | (t : ℝ≥0∞) < G x} = 0 := by
    have hbd (R : ℕ) : (t : ℝ≥0∞) ^ 2 * haarTorus T ι {x | (t : ℝ≥0∞) < G x} ≤
        2 * ((C : ℝ≥0∞) * ENNReal.ofReal (tailLog R) +
          ENNReal.ofReal (∫ x, ‖f₀ x - P R x‖ ^ 2 ∂(haarTorus T ι))) := by
      have hsub : {x | (t : ℝ≥0∞) < G x} ⊆ {x | (t : ℝ≥0∞) < M_R R x} :=
        fun x hx ↦ lt_of_lt_of_le hx (iInf_le (fun r ↦ M_R r x) R)
      have hM_sq (x : ι → AddCircle T) : M_R R x ^ 2 ≤
          2 * ((⨆ n : ι → ℕ, ‖rectPartialSum n (f₀ - P R) x‖ₑ) ^ 2 + ‖f₀ x - P R x‖ₑ ^ 2) := by
        dsimp only [M_R]; rw [add_sq']
        have hcross := two_mul_le_add_sq_ennreal
          (⨆ n : ι → ℕ, ‖rectPartialSum n (f₀ - P R) x‖ₑ) ‖f₀ x - P R x‖ₑ
        calc _ ≤ (⨆ n, ‖rectPartialSum n (f₀ - P R) x‖ₑ) ^ 2 + ‖f₀ x - P R x‖ₑ ^ 2 +
              ((⨆ n, ‖rectPartialSum n (f₀ - P R) x‖ₑ) ^ 2 + ‖f₀ x - P R x‖ₑ ^ 2) := by gcongr
          _ = _ := by ring
      have hl2_eq : ∫⁻ x, ‖f₀ x - P R x‖ₑ ^ 2 ∂(haarTorus T ι) =
          ENNReal.ofReal (∫ x, ‖f₀ x - P R x‖ ^ 2 ∂(haarTorus T ι)) := by
        have hint : Integrable (fun x ↦ ‖f₀ x - P R x‖ ^ 2) (haarTorus T ι) := by
          simpa only [Pi.sub_apply] using (hdiff_mem R).integrable_norm_pow (by norm_num)
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have hmeas_sup : Measurable fun x ↦ (⨆ n : ι → ℕ, ‖rectPartialSum n (f₀ - P R) x‖ₑ) ^ 2 :=
        (Measurable.iSup fun n ↦
          (continuous_rectPartialSum n (f₀ - P R)).measurable.eNorm).pow_const 2
      calc (t : ℝ≥0∞) ^ 2 * haarTorus T ι {x | (t : ℝ≥0∞) < G x}
          ≤ (t : ℝ≥0∞) ^ 2 * haarTorus T ι {x | (t : ℝ≥0∞) < M_R R x} := by gcongr
        _ ≤ ∫⁻ x in {x | (t : ℝ≥0∞) < M_R R x}, M_R R x ^ 2 ∂(haarTorus T ι) := by
              rw [← setLIntegral_const]
              exact setLIntegral_mono' (measurableSet_lt measurable_const (hM_meas R))
                fun x hx ↦ pow_le_pow_left (le_of_lt hx) 2
        _ ≤ ∫⁻ x, M_R R x ^ 2 ∂(haarTorus T ι) := setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ x, 2 * ((⨆ n : ι → ℕ, ‖rectPartialSum n (f₀ - P R) x‖ₑ) ^ 2 +
              ‖f₀ x - P R x‖ₑ ^ 2) ∂(haarTorus T ι) := lintegral_mono hM_sq
        _ = 2 * (∫⁻ x, (⨆ n : ι → ℕ, ‖rectPartialSum n (f₀ - P R) x‖ₑ) ^ 2 ∂(haarTorus T ι) +
              ∫⁻ x, ‖f₀ x - P R x‖ₑ ^ 2 ∂(haarTorus T ι)) := by
              rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hmeas_sup]
        _ ≤ _ := by
              gcongr
              · exact (hC (hdiff_mem R) (hlog_diff R)).trans_eq (by rw [htail_eq])
              · exact hl2_eq.le
    have hrhs : Filter.Tendsto (fun R : ℕ ↦ 2 * ((C : ℝ≥0∞) * ENNReal.ofReal (tailLog R) +
        ENNReal.ofReal (∫ x, ‖f₀ x - P R x‖ ^ 2 ∂(haarTorus T ι)))) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun R ↦ ENNReal.ofReal (tailLog R)) Filter.atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal htail_tendsto
      have h2 : Filter.Tendsto (fun R ↦
          ENNReal.ofReal (∫ x, ‖f₀ x - P R x‖ ^ 2 ∂(haarTorus T ι))) Filter.atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal hl2_tendsto
      simpa using ENNReal.Tendsto.const_mul
        ((ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.coe_ne_top)).add h2) (Or.inr (by norm_num))
    exact (_root_.mul_eq_zero.mp (le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs hbd) zero_le)).resolve_left
      (by simp [ht.ne'])
  have hG_zero : ∀ᵐ x ∂(haarTorus T ι), G x = 0 := by
    have hcov : {x : ι → AddCircle T | 0 < G x} ⊆
        ⋃ m : ℕ, {x : ι → AddCircle T | (((m : ℝ≥0) + 1)⁻¹ : ℝ≥0∞) < G x} := by
      intro x hx; rw [Set.mem_iUnion]; obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hx)
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      refine ⟨m - 1, ?_⟩
      have hcast : (((((m - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) + 1)) = (m : ℝ≥0∞) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
      change (((((m - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) + 1)⁻¹) < G x; rw [hcast]; exact hm
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ pos_iff_ne_zero.mpr hx) (measure_mono_null hcov
      (measure_iUnion_null fun m ↦ by exact_mod_cast hmarkov (((m : ℝ≥0) + 1)⁻¹) (by positivity)))
  refine (hG_zero.and hf₀_ae).mono fun x ⟨hxG, hxf⟩ ↦ ?_
  simp_rw [fun n ↦ congrFun (rectPartialSum_congr_ae n hf₀_ae) x, hxf]
  rw [tendsto_atTop_pi_nat_iff_min_ge]; intro ε hε
  obtain ⟨R, hR⟩ := iInf_lt_iff.mp (by rw [hxG]; exact ENNReal.ofReal_pos.mpr hε :
    G x < ENNReal.ofReal ε)
  refine ⟨R, fun n hn ↦ ?_⟩
  have hPR : rectPartialSum n (P R) x = P R x := by
    dsimp only [P]; rw [rectPartialSum_rectPartialSum]; congr 1; ext j; exact min_eq_right (hn j)
  have hneg : rectPartialSum n (-P R) = -rectPartialSum n (P R) := by
    simpa only [neg_one_smul] using rectPartialSum_smul n (-1) (P R)
  have hdiff_eq :
      rectPartialSum n f₀ x - f₀ x = rectPartialSum n (f₀ - P R) x - (f₀ x - P R x) := by
    rw [show f₀ - P R = f₀ + -P R from sub_eq_add_neg _ _,
      congrFun (rectPartialSum_add n hf₀_int (hP_int R).neg) x, Pi.add_apply, hneg, Pi.neg_apply,
      hPR]; ring
  have henorm : ‖rectPartialSum n f₀ x - f₀ x‖ₑ < ENNReal.ofReal ε :=
    calc ‖rectPartialSum n f₀ x - f₀ x‖ₑ
        = ‖rectPartialSum n (f₀ - P R) x - (f₀ x - P R x)‖ₑ := by rw [hdiff_eq]
      _ ≤ ‖rectPartialSum n (f₀ - P R) x‖ₑ + ‖f₀ x - P R x‖ₑ := eNorm_sub_le
      _ ≤ M_R R x := by
          dsimp only [M_R]; gcongr; exact le_iSup (fun m ↦ ‖rectPartialSum m (f₀ - P R) x‖ₑ) n
      _ < ENNReal.ofReal ε := hR
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at henorm
  simpa [Complex.dist_eq] using henorm

private lemma unit_haar_bridge {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℂ) :
    let e := MeasurableEquiv.funUnique Unit (AddCircle T)
    MeasurePreserving e (haarTorus T Unit) haarAddCircle ∧
      (∀ k : Unit → ℤ, mFourierCoeff (f ∘ e) k = fourierCoeff f (k ())) ∧
      (∀ (n : Unit → ℕ) (y : AddCircle T),
        rectPartialSum n (f ∘ e) (e.symm y) = circlePartialSum (n ()) f y) ∧
      ((fun k : Unit → ℤ ↦ ‖mFourierCoeff (f ∘ e) k‖ ^ 2 * ∏ j : Unit, Real.log (|(k j : ℝ)| + 2)) =
        (fun m : ℤ ↦ ‖fourierCoeff f m‖ ^ 2 * Real.log (|(m : ℝ)| + 2)) ∘
          (Equiv.funUnique Unit ℤ)) := by
  intro e
  have he_mp : MeasurePreserving e (haarTorus T Unit) haarAddCircle := by
    rw [haarTorus_def]; exact MeasureTheory.measurePreserving_funUnique haarAddCircle Unit
  have hcoeff (k : Unit → ℤ) : mFourierCoeff (f ∘ e) k = fourierCoeff f (k ()) := by
    rw [mFourierCoeff_def, fourierCoeff, show (fun x : Unit → AddCircle T ↦
        mFourier (-k) x • (f ∘ e) x) = fun x ↦ fourier (-(k ())) (e x) • f (e x) from
      funext fun x ↦ by rw [Function.comp_apply, mFourier_apply, Fintype.prod_unique]; rfl]
    exact he_mp.integral_comp' (fun y : AddCircle T ↦ fourier (-(k ())) y • f y)
  have hrect (n : Unit → ℕ) (y : AddCircle T) :
      rectPartialSum n (f ∘ e) (e.symm y) = circlePartialSum (n ()) f y := by
    rw [rectPartialSum_apply, circlePartialSum_apply]
    refine Finset.sum_equiv (Equiv.funUnique Unit ℤ)
      (fun k ↦ by simp only [mem_rectBox_iff, Finset.mem_Icc]; exact ⟨fun h ↦ h (), fun h _ ↦ h⟩)
      (fun k _ ↦ by rw [mFourier_apply, Fintype.prod_unique, hcoeff]; rfl)
  exact ⟨he_mp, hcoeff, hrect, funext fun k ↦ by simp [hcoeff]⟩

/-- **One-dimensional Kaczmarz–Kojima $L^2$ maximal inequality** on `AddCircle T` (`T > 0`):
under `Summable (fun k ↦ ‖fourierCoeff f k‖ ^ 2 * Real.log (|(k : ℝ)| + 2))`, the unrestricted
partial-sum maximal operator `x ↦ ⨆ n : ℕ, ‖circlePartialSum n f x‖ₑ` is bounded in `L²` with
period-independent constant `C : ℝ≥0`. -/
theorem exists_lintegral_iSup_circlePartialSum_sq_le_tsum_log :
    ∃ C : ℝ≥0, ∀ {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}, MemLp f 2 haarAddCircle →
      Summable (fun k : ℤ ↦ ‖fourierCoeff f k‖ ^ 2 * Real.log (|(k : ℝ)| + 2)) →
      ∫⁻ x : AddCircle T, (⨆ n : ℕ, ‖circlePartialSum n f x‖ₑ) ^ 2 ∂haarAddCircle ≤
        (C : ℝ≥0∞) * ENNReal.ofReal
          (∑' k : ℤ, ‖fourierCoeff f k‖ ^ 2 * Real.log (|(k : ℝ)| + 2)) := by
  obtain ⟨C, hC⟩ := exists_lintegral_iSup_rectPartialSum_sq_le_tsum_prod_log Unit
  refine ⟨C, fun {T} _ {f} hf hlog ↦ ?_⟩
  let e := MeasurableEquiv.funUnique Unit (AddCircle T)
  obtain ⟨he_mp, _, hrect, hfun⟩ := unit_haar_bridge f
  have hlog' : Summable fun k : Unit → ℤ ↦
      ‖mFourierCoeff (f ∘ e) k‖ ^ 2 * ∏ j : Unit, Real.log (|(k j : ℝ)| + 2) := by
    rw [hfun]; exact (Equiv.funUnique Unit ℤ).summable_iff.mpr hlog
  have hsup (y : AddCircle T) : (⨆ n : ℕ, ‖circlePartialSum n f y‖ₑ) =
      ⨆ n : Unit → ℕ, ‖rectPartialSum n (f ∘ e) (e.symm y)‖ₑ := by
    refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ ?_)
    · rw [← hrect (fun _ ↦ n) y]; exact le_iSup (fun m ↦ ‖rectPartialSum m (f ∘ e) (e.symm y)‖ₑ) _
    · rw [hrect n y]; exact le_iSup (fun m ↦ ‖circlePartialSum m f y‖ₑ) (n ())
  rw [show (∫⁻ y : AddCircle T, (⨆ n : ℕ, ‖circlePartialSum n f y‖ₑ) ^ 2 ∂haarAddCircle) =
      ∫⁻ x : Unit → AddCircle T, (⨆ n : Unit → ℕ, ‖rectPartialSum n (f ∘ e) x‖ₑ) ^ 2
        ∂(haarTorus T Unit) by
      simp_rw [hsup]; rw [← he_mp.symm.lintegral_comp_emb e.symm.measurableEmbedding],
    ← show (∑' k : Unit → ℤ,
        ‖mFourierCoeff (f ∘ e) k‖ ^ 2 * ∏ j : Unit, Real.log (|(k j : ℝ)| + 2)) =
      ∑' m : ℤ, ‖fourierCoeff f m‖ ^ 2 * Real.log (|(m : ℝ)| + 2) by
      rw [hfun]; exact (Equiv.funUnique Unit ℤ).tsum_eq
        (fun m : ℤ ↦ ‖fourierCoeff f m‖ ^ 2 * Real.log (|(m : ℝ)| + 2))]
  exact hC (hf.comp_measurePreserving he_mp) hlog'

/-- **One-dimensional Kaczmarz–Kojima almost-everywhere convergence theorem** on `AddCircle T`:
if `f ∈ L²(haarAddCircle)` satisfies
`Summable (fun k : ℤ ↦ ‖fourierCoeff f k‖ ^ 2 * Real.log (|(k : ℝ)| + 2))`, then
`circlePartialSum n f x` converges to `f x` for `haarAddCircle`-almost every `x`. -/
theorem kaczmarz_kojima_ae_tendsto_circlePartialSum {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle)
    (hlog : Summable fun k : ℤ ↦ ‖fourierCoeff f k‖ ^ 2 * Real.log (|(k : ℝ)| + 2)) :
    ∀ᵐ x ∂haarAddCircle,
      Filter.Tendsto (fun n : ℕ ↦ circlePartialSum n f x) Filter.atTop (𝓝 (f x)) := by
  let e := MeasurableEquiv.funUnique Unit (AddCircle T)
  obtain ⟨he_mp, _, hrect, hfun⟩ := unit_haar_bridge f
  have hlog' : Summable fun k : Unit → ℤ ↦
      ‖mFourierCoeff (f ∘ e) k‖ ^ 2 * ∏ j : Unit, Real.log (|(k j : ℝ)| + 2) := by
    rw [hfun]; exact (Equiv.funUnique Unit ℤ).summable_iff.mpr hlog
  refine (he_mp.symm.quasiMeasurePreserving.tendsto_ae.eventually
    (kaczmarz_kojima_ae_tendsto_rectPartialSum (hf.comp_measurePreserving he_mp) hlog')).mono
    fun y hy ↦ ?_
  rw [Function.comp_apply, MeasurableEquiv.apply_symm_apply] at hy
  exact Filter.Tendsto.congr (fun n ↦ hrect (fun _ ↦ n) y)
    (hy.comp (Filter.tendsto_atTop_atTop.mpr fun a ↦ ⟨a (), fun n hn _ ↦ hn⟩))

/-- **Unconditional trigonometric-polynomial specialization** of
`AddCircle.kaczmarz_kojima_ae_tendsto_rectPartialSum`: every finite multivariate trigonometric
polynomial on `ι → AddCircle T` satisfies almost-everywhere Pringsheim convergence of its
rectangular Fourier partial sums without any external summability hypothesis. -/
theorem kaczmarz_kojima_ae_tendsto_rectPartialSum_of_finset_sum {T : ℝ} [Fact (0 < T)] {ι : Type*}
    [Fintype ι] (s : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) :
    ∀ᵐ x ∂(haarTorus T ι), Filter.Tendsto
      (fun n : ι → ℕ ↦ rectPartialSum n (fun y ↦ ∑ k ∈ s, mFourier k y • c k) x)
      Filter.atTop (𝓝 (∑ k ∈ s, mFourier k x • c k)) := by
  classical
  let f : (ι → AddCircle T) → ℂ := fun y ↦ ∑ k ∈ s, mFourier k y • c k
  have hf_eq : f = trigSum s c := by ext y; simp [f, trigSum, smul_eq_mul, mul_comm]
  have hf_mem : MemLp f 2 (haarTorus T ι) :=
    (by dsimp only [f]; fun_prop : Continuous f).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine kaczmarz_kojima_ae_tendsto_rectPartialSum hf_mem
    (summable_of_ne_finset_zero (s := s) fun k hk ↦ ?_)
  change ‖mFourierCoeff f k‖ ^ 2 * ∏ j : ι, Real.log (|(k j : ℝ)| + 2) = 0
  rw [hf_eq, mFourierCoeff_trigSum, ite_eq_right_iff.mpr fun h ↦ absurd h hk]; simp

end MainTheorems

end AddCircle
