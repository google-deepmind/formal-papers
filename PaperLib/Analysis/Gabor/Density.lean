module

public import PaperLib.Analysis.Gabor.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Gabor Analysis: Phase-Space Density Theorem for Regular Gabor Frames

Necessary density condition $\alpha\beta \le 1$ (Rieffel / Daubechies / Ramanathan--Steger
density barrier) for one-dimensional regular Gabor frames $\mathcal{G}(g, \alpha, \beta)$ on
$L^2(\mathbb{R}, \mathbb{C})$ without extra decay or regularity assumptions on the window $g$.

## Main declarations

- Density theorem (`Gabor`): `IsGaborFrameLp.mul_le_one`, `IsGaborFrame.mul_le_one`,
  `not_isGaborFrameLp_of_one_lt_mul`, `not_isGaborFrame_of_one_lt_mul`,
  `mem_gaborFrameSet_le_one`.
- Witnesses (`Gabor`): `not_isGaborFrame_indicator_Ico_three_halves_one`,
  `not_isGaborFrame_indicator_Ico_sqrt_two_one`, `isGaborFrame_indicator_Ico_critical_witness`.

## References

* Yurii Belov, Aleksei Kulikov, *Gabor frames for functions supported on a semi-axis*,
  arXiv:2505.14207 (2025) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Gabor

private lemma timeFreqShiftLp_comp_timeFreqShiftLp (a b a' b' : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqShiftLp a b (timeFreqShiftLp a' b' f) =
      Complex.exp (-2 * Real.pi * Complex.I * a * b') •
        timeFreqShiftLp (a + a') (b + b') f := by
  simp only [timeFreqShiftLp_apply, translateLp_modulateLp_comm, map_smul,
    ← modulateLp_add, ← translateLp_add]

private def unitIcoLp (n : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Ico n (n + 1)) measurableSet_Ico
    (by rw [Real.volume_Ico, add_sub_cancel_left]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

private lemma norm_unitIcoLp (n : ℝ) : ‖unitIcoLp n‖ = 1 := by
  rw [unitIcoLp, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp [Measure.real, Real.volume_Ico]

private lemma exists_parseval_window_one {g : Lp ℂ 2 (volume : Measure ℝ)} {a : ℝ}
    (hf : IsGaborFrameLp g a 1) :
    ∃ w₀ : Lp ℂ 2 (volume : Measure ℝ),
      InnerProductSpace.IsParsevalFrame ℂ (gaborSystemLp w₀ a 1) ∧ ‖w₀‖ ^ 2 ≤ 1 := by
  obtain ⟨A, B, hf'⟩ := isGaborFrameLp_iff.mp hf
  have instCFC_C : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  have instCFC_R : ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let S : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    hf'.isBesselFamily.frameCLM
  let Sinv : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (hf'.frameEquiv.symm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
  let R : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    cfc (Real.sqrt : ℝ → ℝ) Sinv
  let U : ℤ → ℤ → (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := fun k m ↦
    (timeFreqShiftLp (a * (k : ℝ)) (m : ℝ)).toLinearIsometry.toContinuousLinearMap
  have hSinv_sa : IsSelfAdjoint Sinv := hf'.isSelfAdjoint_frameEquiv_symm
  have hR_sa : IsSelfAdjoint R := IsSelfAdjoint.cfc
  have hspec : ∀ x ∈ spectrum ℝ Sinv, 0 ≤ x :=
    SpectrumRestricts.nnreal_iff.mp hf'.isPositive_frameEquiv_symm.spectrumRestricts
  have hRR : R * R = Sinv := by
    rw [← cfc_mul Real.sqrt Real.sqrt Sinv Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    nth_rw 2 [← cfc_id ℝ Sinv hSinv_sa]
    exact cfc_congr fun x hx ↦ Real.mul_self_sqrt (hspec x hx)
  have hSinvS : Sinv * S = 1 := ContinuousLinearMap.ext fun x ↦ hf'.frameEquiv_symm_frameCLM x
  have hSSinv : S * Sinv = 1 := ContinuousLinearMap.ext fun x ↦ hf'.frameCLM_frameEquiv_symm x
  have hcomm_RS : Commute R S := Commute.cfc_real (hSinvS.trans hSSinv.symm) Real.sqrt
  have hcomm_U : ∀ k m : ℤ, Commute S (U k m) := by
    intro k m
    let e := timeFreqShiftLp (a * (k : ℝ)) (m : ℝ)
    have hsymm :
        (e.symm.toLinearIsometry.toContinuousLinearMap.comp S).comp
          e.toLinearIsometry.toContinuousLinearMap = S := by
      refine ContinuousLinearMap.coe_injective ((_root_.ext_inner_map _ _).mp fun x ↦ ?_)
      change ⟪e.symm (S (e x)), x⟫_ℂ = ⟪S x, x⟫_ℂ
      have h1 : ⟪e.symm (S (e x)), x⟫_ℂ = ⟪S (e x), e x⟫_ℂ :=
        (e.inner_map_map (e.symm (S (e x))) x).symm.trans (by simp)
      rw [h1, hf'.isBesselFamily.inner_frameCLM_self, hf'.isBesselFamily.inner_frameCLM_self]
      congr 1; norm_cast
      let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.addLeft k) (Equiv.addLeft m)
      rw [← σ.tsum_eq (fun pq ↦ ‖⟪gaborSystemLp g a 1 pq, e x⟫_ℂ‖ ^ 2)]
      refine tsum_congr fun ⟨p, q⟩ ↦ ?_
      have hshift : e (gaborSystemLp g a 1 (p, q)) =
          Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (k : ℂ)) * q) •
            gaborSystemLp g a 1 (σ (p, q)) := by
        simp only [gaborSystemLp_apply, one_mul, σ, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.coe_addLeft, Int.cast_add, mul_add, e]
        simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using
          timeFreqShiftLp_comp_timeFreqShiftLp (a * k) m (a * p) q g
      have hnorm_u : ‖Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (k : ℂ)) * q)‖ = 1 := by
        rw [show -2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (k : ℂ)) * (q : ℂ) =
          ((-2 * Real.pi * (a * k) * q : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      calc ‖⟪gaborSystemLp g a 1 (σ (p, q)), e x⟫_ℂ‖ ^ 2
          = (‖star (Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (k : ℂ)) * q))‖ *
              ‖⟪gaborSystemLp g a 1 (σ (p, q)), e x⟫_ℂ‖) ^ 2 := by
            rw [norm_star, hnorm_u, one_mul]
        _ = ‖⟪Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (k : ℂ)) * q) •
              gaborSystemLp g a 1 (σ (p, q)), e x⟫_ℂ‖ ^ 2 := by
            rw [inner_smul_left, norm_mul, RCLike.star_def]
        _ = ‖⟪e (gaborSystemLp g a 1 (p, q)), e x⟫_ℂ‖ ^ 2 := by rw [← hshift]
        _ = ‖⟪gaborSystemLp g a 1 (p, q), x⟫_ℂ‖ ^ 2 := by rw [e.inner_map_map]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change S (e x) = e (S x)
    have hpt := DFunLike.congr_fun hsymm x
    change e.symm (S (e x)) = S x at hpt
    rw [← hpt, e.apply_symm_apply]
  have hcomm_RU : ∀ k m : ℤ, Commute R (U k m) := fun k m ↦ by
    refine Commute.cfc_real ?_ Real.sqrt
    rw [Commute, SemiconjBy]
    calc Sinv * U k m = Sinv * (U k m * (S * Sinv)) := by rw [hSSinv, mul_one]
      _ = Sinv * ((U k m * S) * Sinv) := by rw [mul_assoc]
      _ = Sinv * ((S * U k m) * Sinv) := by rw [(hcomm_U k m).eq]
      _ = (Sinv * S) * (U k m * Sinv) := by simp only [mul_assoc]
      _ = U k m * Sinv := by rw [hSinvS, one_mul]
  let w₀ : Lp ℂ 2 (volume : Measure ℝ) := R g
  have hw_sys : ∀ km : ℤ × ℤ, gaborSystemLp w₀ a 1 km = R (gaborSystemLp g a 1 km) := by
    intro ⟨k, m⟩
    simp only [gaborSystemLp_apply, one_mul]
    change U k m (R g) = R (U k m g)
    exact DFunLike.congr_fun (hcomm_RU k m).symm.eq g
  have hparseval : InnerProductSpace.IsParsevalFrame ℂ (gaborSystemLp w₀ a 1) := by
    refine InnerProductSpace.isParsevalFrame_iff.mpr
      (InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
    have hinner : ∀ km : ℤ × ℤ,
        ⟪gaborSystemLp w₀ a 1 km, x⟫_ℂ = ⟪gaborSystemLp g a 1 km, R x⟫_ℂ := fun km ↦ by
      rw [hw_sys]
      exact hR_sa.isSymmetric _ _
    simp_rw [hinner]
    have hRx := (InnerProductSpace.isHilbertFrame_iff.mp hf').2.2 (R x)
    have htsum : (∑' km : ℤ × ℤ, ‖⟪gaborSystemLp g a 1 km, R x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by
      have hc : ⟪S (R x), R x⟫_ℂ =
          ((∑' km : ℤ × ℤ, ‖⟪gaborSystemLp g a 1 km, R x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
        hf'.isBesselFamily.inner_frameCLM_self (R x)
      have hRSR : R (S (R x)) = x := by
        calc R (S (R x)) = (R * (S * R)) x := rfl
          _ = (R * (R * S)) x := by rw [hcomm_RS.eq]
          _ = ((R * R) * S) x := by rw [mul_assoc]
          _ = (Sinv * S) x := by rw [hRR]
          _ = x := by rw [hSinvS]; rfl
      have hsymm_R : ⟪S (R x), R x⟫_ℂ = ⟪R (S (R x)), x⟫_ℂ := (hR_sa.isSymmetric (S (R x)) x).symm
      rw [hsymm_R, hRSR, inner_self_eq_norm_sq_to_K] at hc
      have hre := congrArg Complex.re hc
      simpa [← Complex.ofReal_pow] using hre.symm
    exact ⟨hRx.1, by rw [one_mul, htsum], by rw [one_mul, htsum]⟩
  have hnorm_sq : ‖w₀‖ ^ 2 ≤ 1 := by
    have hsum := (InnerProductSpace.isHilbertFrame_iff.mp
      (InnerProductSpace.isParsevalFrame_iff.mp hparseval)).2.2 w₀
    have hle := (hsum.1.le_tsum (0, 0) fun _ _ ↦ sq_nonneg _).trans hsum.2.2
    rw [one_mul] at hle
    have h00 : ‖⟪gaborSystemLp w₀ a 1 (0, 0), w₀⟫_ℂ‖ ^ 2 = (‖w₀‖ ^ 2) ^ 2 := by
      rw [gaborSystemLp_apply, Int.cast_zero, mul_zero, mul_zero, timeFreqShiftLp_zero_zero,
        inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [h00] at hle
    nlinarith [sq_nonneg ‖w₀‖]
  exact ⟨w₀, hparseval, hnorm_sq⟩

private lemma tsum_setIntegral_Ico_of_isParsevalFrame_one {w₀ : Lp ℂ 2 (volume : Measure ℝ)}
    {a : ℝ} (hw : InnerProductSpace.IsParsevalFrame ℂ (gaborSystemLp w₀ a 1)) (n : ℕ) :
    Summable (fun k : ℤ ↦
      ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w₀ : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume) ∧
    (∑' k : ℤ,
      ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w₀ : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume) = 1 := by
  have hn_lt : (n : ℝ) < (n : ℝ) + 1 := by linarith
  have hrow : ∀ k : ℤ,
      HasSum (fun m : ℤ ↦ ‖⟪gaborSystemLp w₀ a 1 (k, m), unitIcoLp n⟫_ℂ‖ ^ 2)
        (∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w₀ : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume) := by
    intro k
    let w_tr : ℝ → ℂ := fun x ↦ star ((translateLp (a * k) w₀ : ℝ → ℂ) x)
    have hinner : ∀ m : ℤ,
        ⟪gaborSystemLp w₀ a 1 (k, m), unitIcoLp n⟫_ℂ = AddCircle.fourierCoeffOn hn_lt w_tr m := by
      intro m
      rw [gaborSystemLp_apply, one_mul, L2.inner_def, AddCircle.fourierCoeffOn_eq_integral]
      simp only [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, one_div_one, one_smul]
      rw [intervalIntegral.integral_of_le hn_lt.le,
        ← Measure.restrict_congr_set Ico_ae_eq_Ioc, ← integral_indicator measurableSet_Ico]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_modulateLp (m : ℝ) (translateLp (a * k) w₀),
        indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ico (a := (n : ℝ)) (b := n + 1))
          (hμs := by rw [Real.volume_Ico, add_sub_cancel_left]; exact ENNReal.ofReal_ne_top)
          (c := (1 : ℂ))] with x hm hf
      simp only [RCLike.inner_apply, show (unitIcoLp n : ℝ → ℂ) x =
        (Set.Ico (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ (1 : ℂ)) x from hf,
        Set.indicator_apply, Set.mem_Ico]
      split_ifs with hxn
      · rw [one_mul, timeFreqShiftLp_apply, hm, modulateFun_apply, smul_eq_mul, map_mul,
          show w_tr x = starRingEnd ℂ ((translateLp (a * k) w₀ : ℝ → ℂ) x) from rfl]
        congr 1
        rw [← Complex.exp_conj, AddCircle.fourier_coe_apply]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_neg]
        push_cast; simp
      · rw [zero_mul]
    have hw_mem : MemLp w_tr 2 (volume.restrict (Set.Ioc (n : ℝ) ((n : ℝ) + 1))) :=
      ((Lp.memLp (translateLp (a * k) w₀)).restrict _).norm.mono'
        (continuous_star.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable _).restrict))
        (.of_forall fun x ↦ by simp [w_tr])
    have hP := AddCircle.hasSum_sq_fourierCoeffOn hn_lt hw_mem
    simp only [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, inv_one, one_smul] at hP
    rw [intervalIntegral.integral_of_le hn_lt.le,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP
    have heq_int : (∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖w_tr x‖ ^ 2 ∂volume) =
        ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w₀ : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [(coeFn_translateLp (a * k) w₀).filter_mono ae_restrict_le] with x hx
      dsimp only [w_tr]
      rw [norm_star, hx, translateFun_apply]
    rw [heq_int] at hP
    simpa only [hinner] using hP
  have hparse := InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isParsevalFrame_iff.mp hw) |>.2.2 (unitIcoLp n)
  have hsum_prod : Summable (fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp w₀ a 1 km, unitIcoLp n⟫_ℂ‖ ^ 2) :=
    hparse.1
  have htsum_eq : ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp w₀ a 1 km, unitIcoLp n⟫_ℂ‖ ^ 2 = 1 := by
    have h1 := le_antisymm hparse.2.2 hparse.2.1
    rw [one_mul, norm_unitIcoLp, one_pow] at h1
    exact h1
  have houter := ((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hsum_prod).2
  simp_rw [(hrow _).tsum_eq] at houter
  refine ⟨houter, ?_⟩
  calc ∑' k : ℤ, ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w₀ : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume
      = ∑' k : ℤ, ∑' m : ℤ, ‖⟪gaborSystemLp w₀ a 1 (k, m), unitIcoLp n⟫_ℂ‖ ^ 2 :=
        tsum_congr fun k ↦ (hrow k).tsum_eq.symm
    _ = ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp w₀ a 1 km, unitIcoLp n⟫_ℂ‖ ^ 2 :=
        hsum_prod.tsum_prod.symm
    _ = 1 := htsum_eq

private lemma iUnion_range_Ico (M : ℕ) :
    (⋃ n ∈ Finset.range M, Set.Ico (n : ℝ) ((n : ℝ) + 1)) = Set.Ico (0 : ℝ) (M : ℝ) := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ico]
  constructor
  · rintro ⟨n, hn, hx1, hx2⟩
    refine ⟨(Nat.cast_nonneg n).trans hx1, hx2.trans_le ?_⟩
    exact_mod_cast hn
  · rintro ⟨hx0, hxM⟩
    refine ⟨⌊x⌋₊, Nat.floor_lt hx0 |>.mpr hxM, Nat.floor_le hx0, Nat.lt_floor_add_one x⟩

private lemma pairwiseDisjoint_Ico_nat :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
  have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
  omega

private lemma nat_le_div_add_one_of_isParsevalFrame_one {w₀ : Lp ℂ 2 (volume : Measure ℝ)}
    {a : ℝ} (hw : InnerProductSpace.IsParsevalFrame ℂ (gaborSystemLp w₀ a 1))
    (hw_norm : ‖w₀‖ ^ 2 ≤ 1) (ha : 0 < a) {M : ℕ} (hM : 0 < M) :
    (M : ℝ) ≤ (M : ℝ) / a + 1 := by
  let f : ℕ → ℤ → ℝ := fun n k ↦
    ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖(w₀ : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume
  have hrow : ∀ n : ℕ, Summable (f n) ∧ ∑' k : ℤ, f n k = 1 := fun n ↦
    tsum_setIntegral_Ico_of_isParsevalFrame_one hw n
  have hw_sq_int : Integrable (fun y : ℝ ↦ ‖(w₀ : ℝ → ℂ) y‖ ^ 2) volume :=
    (Lp.memLp w₀).norm.integrable_sq
  have hw_shift_int : ∀ k : ℤ,
      Integrable (fun x : ℝ ↦ ‖(w₀ : ℝ → ℂ) (x - a * k)‖ ^ 2) volume := fun k ↦
    hw_sq_int.comp_sub_right (a * k)
  have hsum_range : ∀ k : ℤ,
      (∑ n ∈ Finset.range M, f n k) =
        ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w₀ : ℝ → ℂ) y‖ ^ 2 ∂volume := by
    intro k
    have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ)
        (fun n ↦ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := fun i _ j _ hij ↦
      pairwiseDisjoint_Ico_nat hij
    rw [← integral_biUnion_finset (Finset.range M) (fun _ _ ↦ measurableSet_Ico) hdisj
        (fun n _ ↦ (hw_shift_int k).integrableOn),
      iUnion_range_Ico M]
    have hpre : (fun x : ℝ ↦ x - a * (k : ℝ)) ⁻¹' Set.Ico (-a * (k : ℝ)) ((M : ℝ) - a * (k : ℝ)) =
        Set.Ico (0 : ℝ) (M : ℝ) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ico]
      constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
    have hmp := measurePreserving_sub_right (volume : Measure ℝ) (a * (k : ℝ))
    calc ∫ x in Set.Ico (0 : ℝ) (M : ℝ), ‖(w₀ : ℝ → ℂ) (x - a * k)‖ ^ 2 ∂volume
        = ∫ x in (fun x : ℝ ↦ x - a * (k : ℝ)) ⁻¹'
            Set.Ico (-a * (k : ℝ)) ((M : ℝ) - a * (k : ℝ)),
            ‖(w₀ : ℝ → ℂ) (x - a * (k : ℝ))‖ ^ 2 ∂volume := by rw [hpre]
      _ = ∫ y in Set.Ico (-a * (k : ℝ)) ((M : ℝ) - a * (k : ℝ)),
            ‖(w₀ : ℝ → ℂ) y‖ ^ 2 ∂volume :=
          hmp.setIntegral_preimage_emb (measurableEmbedding_subRight (a * (k : ℝ)))
            (fun y ↦ ‖(w₀ : ℝ → ℂ) y‖ ^ 2) _
  have hM_eq : (M : ℝ) =
      ∑' k : ℤ, ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w₀ : ℝ → ℂ) y‖ ^ 2 ∂volume := by
    calc (M : ℝ) = ∑ n ∈ Finset.range M, (1 : ℝ) := by simp
      _ = ∑ n ∈ Finset.range M, ∑' k : ℤ, f n k :=
          Finset.sum_congr rfl fun n _ ↦ (hrow n).2.symm
      _ = ∑' k : ℤ, ∑ n ∈ Finset.range M, f n k :=
          (Summable.tsum_finsetSum fun n _ ↦ (hrow n).1).symm
      _ = ∑' k : ℤ, ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w₀ : ℝ → ℂ) y‖ ^ 2 ∂volume :=
          tsum_congr hsum_range
  have hsum_y : Summable (fun k : ℤ ↦
      ∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w₀ : ℝ → ℂ) y‖ ^ 2 ∂volume) :=
    Summable.congr (summable_sum fun n _ ↦ (hrow n).1) hsum_range
  let g₀ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖(w₀ : ℝ → ℂ) y‖ ^ 2)
  have hg₀_meas : AEMeasurable g₀ volume :=
    ((continuous_pow 2).comp continuous_norm |>.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable w₀)).aemeasurable.ennreal_ofReal
  have h_enn : ENNReal.ofReal (M : ℝ) =
      ∫⁻ y : ℝ, ∑' k : ℤ, (Set.Ico (-a * k) ((M : ℝ) - a * k)).indicator g₀ y ∂volume := by
    nth_rw 1 [hM_eq]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_y]
    have hswap : (∑' k : ℤ, ENNReal.ofReal
        (∫ y in Set.Ico (-a * k) ((M : ℝ) - a * k), ‖(w₀ : ℝ → ℂ) y‖ ^ 2 ∂volume)) =
        ∑' k : ℤ, ∫⁻ y : ℝ, (Set.Ico (-a * k) ((M : ℝ) - a * k)).indicator g₀ y ∂volume := by
      refine tsum_congr fun k ↦ ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hw_sq_int.integrableOn)
          (.of_forall fun _ ↦ sq_nonneg _),
        lintegral_indicator measurableSet_Ico]
    rw [hswap, ← lintegral_tsum fun k ↦ hg₀_meas.indicator measurableSet_Ico]
  have hpt : ∀ y : ℝ,
      (∑' k : ℤ, (Set.Ico (-a * k) ((M : ℝ) - a * k)).indicator g₀ y) ≤
        ENNReal.ofReal ((M : ℝ) / a + 1) * g₀ y := by
    intro y
    let lo : ℤ := ⌈-y / a⌉
    let hi : ℤ := ⌊((M : ℝ) - y) / a⌋
    let S_y : Finset ℤ := Finset.Icc lo hi
    have hsupp : ∀ k : ℤ, k ∉ S_y →
        (Set.Ico (-a * k) ((M : ℝ) - a * k)).indicator g₀ y = 0 := fun k hk ↦ by
      refine Set.indicator_of_notMem (s := Set.Ico (-a * k) ((M : ℝ) - a * k))
        (fun ⟨h1, h2⟩ ↦ hk (Finset.mem_Icc.mpr ⟨?_, ?_⟩)) _
      · exact Int.ceil_le.mpr (by rw [div_le_iff₀ ha]; linarith)
      · exact Int.le_floor.mpr (by rw [le_div_iff₀ ha]; linarith)
    rw [tsum_eq_sum hsupp]
    have hcard : (S_y.card : ℝ) ≤ (M : ℝ) / a + 1 := by
      dsimp only [S_y]
      rw [Int.card_Icc]
      by_cases hpos : 0 ≤ hi + 1 - lo
      · have hto : ((hi + 1 - lo).toNat : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hpos
        rw [hto]
        have h1 : (hi : ℝ) ≤ ((M : ℝ) - y) / a := Int.floor_le _
        have h2 : -y / a ≤ (lo : ℝ) := Int.le_ceil _
        calc (hi : ℝ) + 1 - (lo : ℝ) ≤ ((M : ℝ) - y) / a + 1 - (-y / a) := by linarith
          _ = (M : ℝ) / a + 1 := by ring
      · have h0 : (hi + 1 - lo).toNat = 0 := Int.toNat_of_nonpos (not_le.mp hpos).le
        rw [h0, Nat.cast_zero]
        positivity
    calc ∑ k ∈ S_y, (Set.Ico (-a * k) ((M : ℝ) - a * k)).indicator g₀ y
        ≤ ∑ _k ∈ S_y, g₀ y := Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self _ _ _
      _ = (S_y.card : ℝ≥0∞) * g₀ y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((M : ℝ) / a + 1) * g₀ y := by
          gcongr
          simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have hw_lint : ∫⁻ y : ℝ, g₀ y ∂volume = ENNReal.ofReal (‖w₀‖ ^ 2) := by
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := w₀) (g := w₀))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner w₀ w₀)] at h
    have hnorm_eq : ∫ y : ℝ, ‖(w₀ : ℝ → ℂ) y‖ ^ 2 ∂volume = ‖w₀‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq] using h.symm
    rw [← hnorm_eq, ofReal_integral_eq_lintegral_ofReal hw_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
  have hle_enn : ENNReal.ofReal (M : ℝ) ≤
      ENNReal.ofReal (((M : ℝ) / a + 1) * ‖w₀‖ ^ 2) := by
    calc ENNReal.ofReal (M : ℝ)
        = ∫⁻ y : ℝ, ∑' k : ℤ, (Set.Ico (-a * k) ((M : ℝ) - a * k)).indicator g₀ y ∂volume :=
          h_enn
      _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal ((M : ℝ) / a + 1) * g₀ y ∂volume := lintegral_mono hpt
      _ = ENNReal.ofReal ((M : ℝ) / a + 1) * ∫⁻ y : ℝ, g₀ y ∂volume := lintegral_const_mul' _ _
            (ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal (((M : ℝ) / a + 1) * ‖w₀‖ ^ 2) := by
          rw [hw_lint, ← ENNReal.ofReal_mul (by positivity)]
  have hle_real : (M : ℝ) ≤ ((M : ℝ) / a + 1) * ‖w₀‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  exact hle_real.trans (mul_le_of_le_one_right (by positivity) hw_norm)

private lemma le_one_of_isGaborFrameLp_one {g : Lp ℂ 2 (volume : Measure ℝ)} {a : ℝ}
    (ha : 0 < a) (hf : IsGaborFrameLp g a 1) : a ≤ 1 := by
  obtain ⟨w₀, hw_parse, hw_norm⟩ := exists_parseval_window_one hf
  by_contra! ha_gt
  have hpos : 0 < 1 - 1 / a := sub_pos.mpr ((div_lt_one ha).mpr ha_gt)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
  have hM := nat_le_div_add_one_of_isParsevalFrame_one hw_parse hw_norm ha (Nat.succ_pos N)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  push_cast at hM
  have hdiv : 1 ≤ 1 / a + 1 / ((N : ℝ) + 1) := by
    have hdiv0 := div_le_div_of_nonneg_right hM hN_pos.le
    rw [div_self hN_pos.ne', add_div, div_div, mul_comm a ((N : ℝ) + 1), ← div_div,
      div_self hN_pos.ne'] at hdiv0
    exact hdiv0
  linarith

/-- **One-dimensional Gabor density theorem (`L²` form)**: if `g ∈ L²(ℝ, ℂ)` generates a Gabor
frame `𝒢(g, α, β)` over `α ℤ × β ℤ`, then `α * β ≤ 1`. -/
theorem IsGaborFrameLp.mul_le_one {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : α * β ≤ 1 := by
  rcases lt_trichotomy α 0 with hα | rfl | hα <;>
    rcases lt_trichotomy β 0 with hβ | rfl | hβ
  · have hf_neg : IsGaborFrameLp g (-α) (-β) := by
      let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)
      have hcomp : gaborSystemLp g (-α) (-β) = gaborSystemLp g α β ∘ σ :=
        funext fun ⟨k, m⟩ ↦ by simp [σ, gaborSystemLp_apply, mul_neg, neg_mul]
      simpa only [isGaborFrameLp_iff, hcomp, InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]
        using hf
    have hdil : IsGaborFrameLp
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (-β)⁻¹ (inv_ne_zero (neg_pos.mpr hβ).ne') g)
        ((-α) * (-β)) 1 := by
      rw [isGaborFrameLp_dilate_iff,
        show (-β)⁻¹ * ((-α) * (-β)) = -α by
          rw [mul_comm (-α), ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hβ.ne), one_mul],
        div_inv_eq_mul, one_mul]
      exact hf_neg
    have hle := le_one_of_isGaborFrameLp_one (mul_pos (neg_pos.mpr hα) (neg_pos.mpr hβ)) hdil
    linarith
  · simp
  · nlinarith
  · simp
  · simp
  · simp
  · nlinarith
  · simp
  · have hdil : IsGaborFrameLp
        (Lp.dilateLinearIsometryEquiv ℝ ℂ β⁻¹ (inv_ne_zero hβ.ne') g) (α * β) 1 := by
      rw [isGaborFrameLp_dilate_iff,
        show β⁻¹ * (α * β) = α by rw [mul_comm α, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul],
        div_inv_eq_mul, one_mul]
      exact hf
    exact le_one_of_isGaborFrameLp_one (mul_pos hα hβ) hdil

/-- **One-dimensional Gabor density theorem**: if `g : ℝ → ℂ` generates a Gabor frame
`𝒢(g, α, β)` over `α ℤ × β ℤ`, then `α * β ≤ 1`. -/
theorem IsGaborFrame.mul_le_one {g : ℝ → ℂ} {α β : ℝ} (hf : IsGaborFrame g α β) :
    α * β ≤ 1 :=
  (isGaborFrame_iff.mp hf).2.mul_le_one

/-- Supercritical-density obstruction (`L²` form): whenever `1 < α * β`, no `g ∈ L²(ℝ, ℂ)` can
generate a Gabor frame at `(α, β)`. -/
theorem not_isGaborFrameLp_of_one_lt_mul {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (h : 1 < α * β) : ¬ IsGaborFrameLp g α β := fun hf ↦ not_le_of_gt h hf.mul_le_one

/-- Supercritical-density obstruction: whenever `1 < α * β`, no window `g : ℝ → ℂ` can generate
a Gabor frame at `(α, β)`. -/
theorem not_isGaborFrame_of_one_lt_mul {g : ℝ → ℂ} {α β : ℝ} (h : 1 < α * β) :
    ¬ IsGaborFrame g α β := fun hf ↦ not_le_of_gt h hf.mul_le_one

/-- Every lattice pair `(α, β)` in the Gabor frame set `gaborFrameSet g` satisfies `α * β ≤ 1`. -/
theorem mem_gaborFrameSet_le_one {g : ℝ → ℂ} {p : ℝ × ℝ} (hp : p ∈ gaborFrameSet g) :
    p.1 * p.2 ≤ 1 :=
  (mem_gaborFrameSet_iff.mp hp).2.2.mul_le_one

/-- Rational supercritical witness: `1_{[0, 1)}` does not generate a Gabor frame at `(3 / 2, 1)`. -/
theorem not_isGaborFrame_indicator_Ico_three_halves_one :
    ¬ IsGaborFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) (3 / 2) 1 :=
  not_isGaborFrame_of_one_lt_mul (by norm_num)

/-- Irrational supercritical witness: `1_{[0, 1)}` does not generate a Gabor frame at
`(√2, 1)`. -/
theorem not_isGaborFrame_indicator_Ico_sqrt_two_one :
    ¬ IsGaborFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) (Real.sqrt 2) 1 :=
  not_isGaborFrame_of_one_lt_mul (by
    rw [mul_one]
    exact Real.lt_sqrt_of_sq_lt (by norm_num))

/-- Critical-density witness: `(1, 1)` belongs to `gaborFrameSet 1_{[0, 1)}` and saturates
`α * β = 1`. -/
theorem isGaborFrame_indicator_Ico_critical_witness :
    (1, 1) ∈ gaborFrameSet (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) ∧
      (1 : ℝ) * 1 = 1 :=
  ⟨mem_gaborFrameSet_indicator_Ico, mul_one 1⟩

end Gabor
