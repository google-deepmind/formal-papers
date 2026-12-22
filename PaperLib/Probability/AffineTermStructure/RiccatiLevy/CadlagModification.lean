module

public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.MarkovExtension
public import PaperLib.Probability.SkorokhodSpace.Cylindrical

import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Martingale.Upcrossing

/-!
# Measurable Skorokhod Modification for Conservative CBI Raw Laws

This module formalizes, applying
Doob's maximal and upcrossing inequalities to the discrete-grid exponential Riccati martingales on
`ℝ≥0 → ℝ≥0` under `cbiRawLaw P hcons x` to construct a Borel-measurable nonnegative Skorokhod
modification `cbiCadlagMod : (ℝ≥0 → ℝ≥0) → SkorokhodSpace ℝ`.

## Main declarations

* `ProbabilityTheory.cbiHasRatUpcrossing`, `ProbabilityTheory.cbiGoodSet`,
  `ProbabilityTheory.measurableSet_cbiGoodSet`, `ProbabilityTheory.ae_mem_cbiGoodSet_cbiRawLaw`.
* `ProbabilityTheory.cbiCadlagRaw`, `ProbabilityTheory.isCadlag_cbiCadlagRaw`,
  `ProbabilityTheory.cbiCadlagMod`, `ProbabilityTheory.cbiCadlagMod_nonneg`,
  `ProbabilityTheory.measurable_cbiCadlagMod`,
  `ProbabilityTheory.tendsto_cbiCadlagMod_dyadic_of_good`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Rational Grids, Maximal Boundedness, and Finite Upcrossings -/

private lemma toNNReal_coe_nnreal (r : ℝ≥0) : (r : ℝ).toNNReal = r :=
  NNReal.eq (Real.coe_toNNReal (r : ℝ) r.coe_nonneg)

private def ratTime (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

private lemma coe_ratTime_of_nonneg {q : ℚ} (hq : 0 ≤ q) : (ratTime q : ℝ) = (q : ℝ) :=
  Real.coe_toNNReal (q : ℝ) (Rat.cast_nonneg.mpr hq)

private def ratDecodeTime (N k : ℕ) : ℝ≥0 :=
  match Encodable.decode (α := ℚ) k with
  | some q => min (ratTime q) (N : ℝ≥0)
  | none => 0

private def ratFinset (N m : ℕ) : Finset ℝ≥0 :=
  insert 0 (insert (N : ℝ≥0) ((Finset.range m).image (ratDecodeTime N)))

private lemma zero_mem_ratFinset (N m : ℕ) : (0 : ℝ≥0) ∈ ratFinset N m :=
  Finset.mem_insert_self 0 _

private lemma nat_mem_ratFinset (N m : ℕ) : (N : ℝ≥0) ∈ ratFinset N m :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self (N : ℝ≥0) _)

private lemma card_ratFinset_pos (N m : ℕ) : 0 < (ratFinset N m).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_ratFinset N m⟩

private lemma ratFinset_le (N m : ℕ) {r : ℝ≥0} (hr : r ∈ ratFinset N m) : r ≤ (N : ℝ≥0) := by
  rcases Finset.mem_insert.mp hr with rfl | hr1
  · exact zero_le
  · rcases Finset.mem_insert.mp hr1 with rfl | hr2
    · exact le_rfl
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr2
      dsimp only [ratDecodeTime]
      cases Encodable.decode (α := ℚ) k with
      | none => exact zero_le
      | some q => exact min_le_right _ _

private lemma ratFinset_mono (N : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ratFinset N m₁ ⊆ ratFinset N m₂ := by
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr1
  · exact zero_mem_ratFinset N m₂
  · rcases Finset.mem_insert.mp hr1 with rfl | hr2
    · exact nat_mem_ratFinset N m₂
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr2
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hm))))

private lemma ratTime_mem_ratFinset {N m : ℕ} {q : ℚ} (hq_le : ratTime q ≤ (N : ℝ≥0))
    (hm : Encodable.encode q < m) : ratTime q ∈ ratFinset N m := by
  have hdec : ratDecodeTime N (Encodable.encode q) = ratTime q := by
    dsimp only [ratDecodeTime]
    rw [Encodable.encodek]
    exact min_eq_left hq_le
  rw [← hdec]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)))

private def ratGridSeq (N m j : ℕ) : ℝ≥0 :=
  if hj : j < (ratFinset N m).card then
    (ratFinset N m).orderEmbOfFin rfl ⟨j, hj⟩
  else
    (N : ℝ≥0)

private lemma ratGridSeq_le (N m j : ℕ) : ratGridSeq N m j ≤ (N : ℝ≥0) := by
  dsimp only [ratGridSeq]
  split_ifs with hj
  · exact ratFinset_le N m (Finset.orderEmbOfFin_mem (ratFinset N m) rfl ⟨j, hj⟩)
  · exact le_rfl

private lemma monotone_ratGridSeq (N m : ℕ) : Monotone (ratGridSeq N m) := by
  intro i j hij
  dsimp only [ratGridSeq]
  split_ifs with hi hj hj
  · exact (Finset.orderEmbOfFin (ratFinset N m) rfl).monotone hij
  · exact ratFinset_le N m (Finset.orderEmbOfFin_mem (ratFinset N m) rfl ⟨i, hi⟩)
  · exact absurd (hij.trans_lt hj) hi
  · exact le_rfl

private lemma ratGridSeq_zero (N m : ℕ) : ratGridSeq N m 0 = 0 := by
  have hc := card_ratFinset_pos N m
  dsimp only [ratGridSeq]
  simp only [hc, ↓reduceDIte]
  let idx0 := ((ratFinset N m).orderIsoOfFin rfl).symm ⟨0, zero_mem_ratFinset N m⟩
  have h0_eq : (ratFinset N m).orderEmbOfFin rfl idx0 = 0 :=
    congrArg Subtype.val (((ratFinset N m).orderIsoOfFin rfl).apply_symm_apply _)
  have hle : (ratFinset N m).orderEmbOfFin rfl ⟨0, hc⟩ ≤
      (ratFinset N m).orderEmbOfFin rfl idx0 :=
    (Finset.orderEmbOfFin (ratFinset N m) rfl).monotone (Nat.zero_le idx0.val)
  exact le_antisymm (hle.trans_eq h0_eq) zero_le

private lemma exists_ratGridSeq_eq {N m : ℕ} {r : ℝ≥0} (hr : r ∈ ratFinset N m) :
    ∃ j < (ratFinset N m).card, ratGridSeq N m j = r := by
  let idx := ((ratFinset N m).orderIsoOfFin rfl).symm ⟨r, hr⟩
  refine ⟨idx.val, idx.isLt, ?_⟩
  dsimp only [ratGridSeq]
  simp only [idx.isLt, ↓reduceDIte]
  exact congrArg Subtype.val (((ratFinset N m).orderIsoOfFin rfl).apply_symm_apply ⟨r, hr⟩)

private lemma cbiPhi_zero_lam_mod (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) :
    cbiPhi P hcons t 0 = 0 := by
  rw [cbiPhi_of_nonneg P hcons t le_rfl]
  have hcongr : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
      P.immigrationMechanism (cbiPsiTrajectory P hcons 0 s) = 0 := fun s hs ↦ by
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [cbiPsiTrajectory_zero_lam P hcons hs.1, P.immigrationMechanism_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private lemma exp_neg_two_le_half : Real.exp (-2) ≤ (1 / 2 : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hm := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-2)).le
  rw [← Real.exp_add, show (2 : ℝ) + -2 = 0 by ring, Real.exp_zero] at hm
  linarith

private lemma ae_rat_bounded_cbiRawLaw (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) :
    ∀ᵐ ω ∂(cbiRawLaw P hcons x), ∀ N : ℕ, ∃ K : ℕ,
      ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) → (ω (ratTime q) : ℝ) ≤ (K : ℝ) := by
  let μ := cbiRawLaw P hcons x
  let _ := isProbabilityMeasure_cbiRawLaw P hcons x
  rw [ae_all_iff]
  intro N
  let N1 : ℝ≥0 := ((N + 1 : ℕ) : ℝ≥0)
  let lam_fn (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hlam_pos : ∀ k : ℕ, 0 < lam_fn k := fun k ↦ by
    dsimp only [lam_fn]
    positivity
  have hK_ex : ∀ k : ℕ, ∃ K : ℕ, ∀ r : ℝ≥0, r ≤ N1 →
      2 ≤ (K : ℝ) * cbiPsi P hcons (N1 - r) (lam_fn k) := fun k ↦ by
    let f_psi : ℝ → ℝ := fun s ↦ cbiPsi P hcons (N1 - s.toNNReal) (lam_fn k)
    have hf_cont : Continuous f_psi :=
      (continuous_cbiPsi_time P hcons (hlam_pos k).le).comp
        (continuous_const.sub continuous_real_toNNReal)
    obtain ⟨s₀, _, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr N1.coe_nonneg) hf_cont.continuousOn
    have hc_pos : 0 < f_psi s₀ := cbiPsi_pos P hcons (hlam_pos k) _
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / f_psi s₀)
    refine ⟨K, fun r hr ↦ ?_⟩
    have hr_mem : (r : ℝ) ∈ Icc (0 : ℝ) (N1 : ℝ) := ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hr⟩
    have hmin_r : f_psi s₀ ≤ cbiPsi P hcons (N1 - r) (lam_fn k) := by
      have h1 : f_psi s₀ ≤ f_psi (r : ℝ) := hs₀_min hr_mem
      dsimp only [f_psi] at h1
      rwa [toNNReal_coe_nnreal] at h1
    have h2K : 2 < (K : ℝ) * f_psi s₀ := (div_lt_iff₀ hc_pos).mp hK
    exact h2K.le.trans (mul_le_mul_of_nonneg_left hmin_r K.cast_nonneg)
  choose K_fn hK_fn using hK_ex
  let E_set (k m : ℕ) : Set (ℝ≥0 → ℝ≥0) :=
    ⋃ r ∈ ratFinset (N + 1) m, {ω | (K_fn k : ℝ) ≤ (ω r : ℝ)}
  have hE_mono : ∀ k : ℕ, Monotone (E_set k) := fun k m₁ m₂ hm ω hω ↦ by
    obtain ⟨r, hr, hK⟩ := mem_iUnion₂.mp hω
    exact mem_iUnion₂.mpr ⟨r, ratFinset_mono (N + 1) hm hr, hK⟩
  let err_fn (k : ℕ) : ℝ :=
    1 - Real.exp (-cbiPhi P hcons N1 (lam_fn k) - (x : ℝ) * cbiPsi P hcons N1 (lam_fn k))
  have hE_bound : ∀ k m : ℕ, μ (E_set k m) ≤ 2 * ENNReal.ofReal (err_fn k) := fun k m ↦ by
    let τ := ratGridSeq (N + 1) m
    let n_m : ℕ := (ratFinset (N + 1) m).card - 1
    have hnm_card : n_m + 1 = (ratFinset (N + 1) m).card :=
      Nat.sub_add_cancel (card_ratFinset_pos (N + 1) m)
    let M_proc : ℕ → (ℝ≥0 → ℝ≥0) → ℝ := fun j ω ↦
      Real.exp (-cbiPhi P hcons (N1 - τ j) (lam_fn k) -
        (ω (τ j) : ℝ) * cbiPsi P hcons (N1 - τ j) (lam_fn k))
    have hM_mart : Martingale M_proc (cbiGridFiltration τ) μ :=
      martingale_cbiRawExp_grid P hcons x N1 (hlam_pos k).le
        (monotone_ratGridSeq (N + 1) m) (ratGridSeq_le (N + 1) m)
    let Y_proc : ℕ → (ℝ≥0 → ℝ≥0) → ℝ := (fun _ _ ↦ (1 : ℝ)) - M_proc
    have hY_mart : Martingale Y_proc (cbiGridFiltration τ) μ :=
      (martingale_const (cbiGridFiltration τ) μ (1 : ℝ)).sub hM_mart
    have hY_nn : 0 ≤ Y_proc := fun j ω ↦ by
      change 0 ≤ 1 - M_proc j ω
      dsimp only [M_proc]
      have hexp_le : Real.exp (-cbiPhi P hcons (N1 - τ j) (lam_fn k) -
          (ω (τ j) : ℝ) * cbiPsi P hcons (N1 - τ j) (lam_fn k)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (by nlinarith [cbiPhi_nonneg P hcons (N1 - τ j) (lam_fn k),
            cbiPsi_nonneg P hcons (N1 - τ j) (lam_fn k), (ω (τ j)).coe_nonneg])
      linarith
    let ε₀ : ℝ≥0 := (2 : ℝ≥0)⁻¹
    have hmax := maximal_ineq hY_mart.submartingale hY_nn (ε := ε₀) n_m
    let S_max : Set (ℝ≥0 → ℝ≥0) :=
      {ω | (ε₀ : ℝ) ≤ (Finset.range (n_m + 1)).sup' Finset.nonempty_range_add_one
        fun j ↦ Y_proc j ω}
    have hsub_max : E_set k m ⊆ S_max := fun ω hω ↦ by
      obtain ⟨r, hr, hKr⟩ := mem_iUnion₂.mp hω
      obtain ⟨j, hj_lt, hj_eq⟩ := exists_ratGridSeq_eq hr
      have hj_mem : j ∈ Finset.range (n_m + 1) := by
        rw [Finset.mem_range, hnm_card]
        exact hj_lt
      have hr_le : τ j ≤ N1 := ratGridSeq_le (N + 1) m j
      have hprod_ge : 2 ≤ (ω (τ j) : ℝ) * cbiPsi P hcons (N1 - τ j) (lam_fn k) := by
        have h1 := hK_fn k (τ j) hr_le
        have h2 : (K_fn k : ℝ) ≤ (ω (τ j) : ℝ) := by
          dsimp only [τ]
          rwa [hj_eq]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (cbiPsi_nonneg _ _ _ _))
      have hM_le : M_proc j ω ≤ (1 / 2 : ℝ) := by
        dsimp only [M_proc]
        refine (Real.exp_le_exp.mpr ?_).trans exp_neg_two_le_half
        nlinarith [cbiPhi_nonneg P hcons (N1 - τ j) (lam_fn k)]
      have hY_ge : (ε₀ : ℝ) ≤ Y_proc j ω := by
        have hε_val : (ε₀ : ℝ) = 1 / 2 := by
          dsimp only [ε₀]
          norm_num
        rw [hε_val]
        change (1 / 2 : ℝ) ≤ 1 - M_proc j ω
        linarith
      exact hY_ge.trans (Finset.le_sup' (fun i ↦ Y_proc i ω) hj_mem)
    have hint_le : ∫ ω in S_max, Y_proc n_m ω ∂μ ≤ err_fn k := by
      have h1 : ∫ ω in S_max, Y_proc n_m ω ∂μ ≤ ∫ ω, Y_proc n_m ω ∂μ :=
        setIntegral_le_integral (hY_mart.integrable n_m)
          (Eventually.of_forall fun ω ↦ hY_nn n_m ω)
      have h2 : ∫ ω, Y_proc n_m ω ∂μ = ∫ ω, Y_proc 0 ω ∂μ := by
        have hs := hY_mart.setIntegral_eq (Nat.zero_le n_m) MeasurableSet.univ
        rw [setIntegral_univ, setIntegral_univ] at hs
        exact hs.symm
      have h3 : ∫ ω, Y_proc 0 ω ∂μ = err_fn k := by
        have hτ0 : τ 0 = 0 := ratGridSeq_zero (N + 1) m
        have hae : ∀ᵐ ω ∂μ, Y_proc 0 ω = err_fn k := by
          filter_upwards [cbiRawLaw_ae_eval_zero P hcons x] with ω hω0
          dsimp only [Y_proc, M_proc, err_fn, Pi.sub_apply]
          rw [hτ0, tsub_zero, hω0]
        rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
      linarith
    have hmul_le : (ε₀ : ℝ≥0∞) * μ (E_set k m) ≤ ENNReal.ofReal (err_fn k) :=
      (mul_le_mul_right (measure_mono hsub_max) _).trans
        (hmax.trans (ENNReal.ofReal_le_ofReal hint_le))
    have h2ε : (2 : ℝ≥0∞) * (ε₀ : ℝ≥0∞) = 1 := by
      have hc : ((2 : ℝ≥0) : ℝ≥0∞) * (ε₀ : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.coe_one]
      exact hc
    calc μ (E_set k m) = (1 : ℝ≥0∞) * μ (E_set k m) := (one_mul _).symm
      _ = ((2 : ℝ≥0∞) * (ε₀ : ℝ≥0∞)) * μ (E_set k m) := by rw [h2ε]
      _ = 2 * ((ε₀ : ℝ≥0∞) * μ (E_set k m)) := mul_assoc _ _ _
      _ ≤ 2 * ENNReal.ofReal (err_fn k) := mul_le_mul_right hmul_le 2
  have hU_bound : ∀ k : ℕ, μ (⋃ m : ℕ, E_set k m) ≤ 2 * ENNReal.ofReal (err_fn k) := fun k ↦
    le_of_tendsto' (MeasureTheory.tendsto_measure_iUnion_atTop (hE_mono k)) (hE_bound k)
  let Bad_N : Set (ℝ≥0 → ℝ≥0) := ⋂ k : ℕ, ⋃ m : ℕ, E_set k m
  have hBad_zero : μ Bad_N = 0 := by
    have hlam_tend : Tendsto lam_fn atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlam_nhds : Tendsto lam_fn atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlam_tend
        (Eventually.of_forall fun k ↦ (hlam_pos k).le)
    have hphi_tend : Tendsto (fun k ↦ cbiPhi P hcons N1 (lam_fn k)) atTop (𝓝 0) := by
      rw [← cbiPhi_zero_lam_mod P hcons N1]
      exact ((isBernsteinFunction_cbiPhi P hcons N1).continuousOn 0 le_rfl).tendsto.comp hlam_nhds
    have hpsi_tend : Tendsto (fun k ↦ cbiPsi P hcons N1 (lam_fn k)) atTop (𝓝 0) := by
      rw [← cbiPsi_zero_lam P hcons N1]
      exact ((isBernsteinFunction_cbiPsi P hcons N1).continuousOn 0 le_rfl).tendsto.comp hlam_nhds
    have herr_tend : Tendsto err_fn atTop (𝓝 0) := by
      have hexp_tend : Tendsto (fun k ↦ Real.exp (-cbiPhi P hcons N1 (lam_fn k) -
          (x : ℝ) * cbiPsi P hcons N1 (lam_fn k))) atTop (𝓝 1) := by
        rw [← Real.exp_zero]
        refine Real.continuous_exp.continuousAt.tendsto.comp ?_
        have hlin := hphi_tend.neg.sub (hpsi_tend.const_mul (x : ℝ))
        simpa using hlin
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_tend
      rwa [sub_self] at hsub
    have hrhs_tend : Tendsto (fun k ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (err_fn k)) atTop (𝓝 0) := by
      have hof : Tendsto (fun k ↦ ENNReal.ofReal (err_fn k)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp herr_tend
      have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      have hm := ENNReal.Tendsto.const_mul hof (Or.inr h2ne)
      rwa [mul_zero] at hm
    have hle_k : ∀ k : ℕ, μ Bad_N ≤ 2 * ENNReal.ofReal (err_fn k) := fun k ↦
      (measure_mono (iInter_subset _ k)).trans (hU_bound k)
    exact le_antisymm (ge_of_tendsto' hrhs_tend hle_k) zero_le
  have hBad_ae : ∀ᵐ ω ∂μ, ω ∉ Bad_N :=
    ae_iff.mpr (by simpa using hBad_zero)
  filter_upwards [hBad_ae] with ω hω
  simp only [Bad_N, mem_iInter, mem_iUnion, not_forall, not_exists] at hω
  obtain ⟨k, hk⟩ := hω
  refine ⟨K_fn k, fun q hq0 hqN ↦ ?_⟩
  have hrt_le : ratTime q ≤ N1 := by
    rw [← NNReal.coe_le_coe, coe_ratTime_of_nonneg hq0]
    exact hqN
  have hmem : ratTime q ∈ ratFinset (N + 1) (Encodable.encode q + 1) :=
    ratTime_mem_ratFinset hrt_le (Nat.lt_succ_self _)
  by_contra! hgt
  exact hk (Encodable.encode q + 1) (mem_iUnion₂.mpr ⟨ratTime q, hmem, hgt.le⟩)

/-- Event of coordinate paths admitting a strict rational `(a, b)`-upcrossing chain of length `k`
on `[0, N + 1]` for the exponential Riccati observable at `λ = 1`. -/
def cbiHasRatUpcrossing (P : CBIParams) (hcons : P.IsConservative)
    (N : ℕ) (a b : ℚ) (k : ℕ) : Set (ℝ≥0 → ℝ≥0) :=
  ⋃ (u : Fin (2 * k) → ℚ)
    (_ : StrictMono u ∧ ∀ i : Fin (2 * k), 0 ≤ u i ∧ (u i : ℝ) ≤ ((N + 1 : ℕ) : ℝ)),
    ⋂ j : Fin k,
      {ω |
        Real.exp (-cbiPhi P hcons (((N + 1 : ℕ) : ℝ≥0) - (u ⟨2 * j.val, by omega⟩ : ℝ).toNNReal) 1 -
          (ω (u ⟨2 * j.val, by omega⟩ : ℝ).toNNReal : ℝ) *
            cbiPsi P hcons (((N + 1 : ℕ) : ℝ≥0) - (u ⟨2 * j.val, by omega⟩ : ℝ).toNNReal) 1) <
            (a : ℝ) ∧
        (b : ℝ) <
          Real.exp (-cbiPhi P hcons
              (((N + 1 : ℕ) : ℝ≥0) - (u ⟨2 * j.val + 1, by omega⟩ : ℝ).toNNReal) 1 -
            (ω (u ⟨2 * j.val + 1, by omega⟩ : ℝ).toNNReal : ℝ) *
              cbiPsi P hcons (((N + 1 : ℕ) : ℝ≥0) - (u ⟨2 * j.val + 1, by omega⟩ : ℝ).toNNReal) 1)}

private def cbiZFn (P : CBIParams) (hcons : P.IsConservative) (N : ℕ)
    (ω : ℝ≥0 → ℝ≥0) (q : ℚ) : ℝ :=
  Real.exp (-cbiPhi P hcons (((N + 1 : ℕ) : ℝ≥0) - ratTime q) 1 -
    (ω (ratTime q) : ℝ) * cbiPsi P hcons (((N + 1 : ℕ) : ℝ≥0) - ratTime q) 1)

private def ValidUpcrossingTuple (N k : ℕ) (u : Fin (2 * k) → ℚ) : Prop :=
  StrictMono u ∧ ∀ i : Fin (2 * k), 0 ≤ u i ∧ (u i : ℝ) ≤ ((N + 1 : ℕ) : ℝ)

private lemma measurableSet_cbiHasRatUpcrossing (P : CBIParams) (hcons : P.IsConservative)
    (N : ℕ) (a b : ℚ) (k : ℕ) : MeasurableSet (cbiHasRatUpcrossing P hcons N a b k) := by
  have hz_meas : ∀ q : ℚ, Measurable (fun ω : ℝ≥0 → ℝ≥0 ↦ cbiZFn P hcons N ω q) := fun q ↦ by
    dsimp only [cbiZFn, ratTime]
    fun_prop
  exact MeasurableSet.biUnion (to_countable _) fun u _ ↦
    MeasurableSet.iInter fun j ↦
      (measurableSet_lt (hz_meas _) measurable_const).inter
        (measurableSet_lt measurable_const (hz_meas _))

private lemma upcrossingsBefore_ge_of_chain {f : ℕ → (ℝ≥0 → ℝ≥0) → ℝ} {a b : ℝ} (hab : a < b)
    {k : ℕ} (hk : 1 ≤ k) {idx : Fin (2 * k) → ℕ} (hidx : StrictMono idx)
    {c_m : ℕ} (hc_m : ∀ i, idx i < c_m) {ω : ℝ≥0 → ℝ≥0}
    (hchain : ∀ j : Fin k, f (idx ⟨2 * j.val, by omega⟩) ω < a ∧
      b < f (idx ⟨2 * j.val + 1, by omega⟩) ω) :
    k ≤ upcrossingsBefore a b f c_m ω := by
  have hstep : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k),
      r ≤ upcrossingsBefore a b f (idx ⟨2 * r - 1, by omega⟩ + 1) ω := by
    intro r
    induction r with
    | zero =>
      intro hr1
      omega
    | succ r' ih =>
      intro _ hrk
      by_cases hr0 : r' = 0
      · subst hr0
        have hj := hchain ⟨0, hk⟩
        have h01 : idx ⟨0, by omega⟩ ≤ idx ⟨1, by omega⟩ :=
          hidx.monotone (Fin.mk_le_mk.mpr (by omega))
        have hlt := upcrossingsBefore_lt_of_exists_upcrossing hab (N := 0) (Nat.zero_le _)
          hj.1 h01 hj.2
        rw [upcrossingsBefore_zero] at hlt
        exact Nat.succ_le_of_lt hlt
      · have hr1' : 1 ≤ r' := Nat.pos_of_ne_zero hr0
        have hprev := ih hr1' (Nat.le_of_succ_le hrk)
        have hj := hchain ⟨r', hrk⟩
        have hlt_prev : idx ⟨2 * r' - 1, by omega⟩ < idx ⟨2 * r', by omega⟩ :=
          hidx (Fin.mk_lt_mk.mpr (by omega))
        have hle_prev : idx ⟨2 * r' - 1, by omega⟩ + 1 ≤ idx ⟨2 * r', by omega⟩ :=
          Nat.succ_le_of_lt hlt_prev
        have hle_pair : idx ⟨2 * r', by omega⟩ ≤ idx ⟨2 * r' + 1, by omega⟩ :=
          hidx.monotone (Fin.mk_le_mk.mpr (by omega))
        have hlt := upcrossingsBefore_lt_of_exists_upcrossing hab hle_prev hj.1 hle_pair hj.2
        have hidx_eq : (⟨2 * (r' + 1) - 1, by omega⟩ : Fin (2 * k)) =
            ⟨2 * r' + 1, by omega⟩ := Fin.ext (by
              dsimp only
              omega)
        rw [hidx_eq]
        exact Nat.succ_le_of_lt (hprev.trans_lt hlt)
  have hk_le := hstep k hk le_rfl
  have hlast_le : idx ⟨2 * k - 1, by omega⟩ + 1 ≤ c_m :=
    Nat.succ_le_of_lt (hc_m ⟨2 * k - 1, by omega⟩)
  exact hk_le.trans (upcrossingsBefore_mono hab hlast_le ω)

private lemma ae_finite_upcrossings_cbiRawLaw (P : CBIParams) (hcons : P.IsConservative)
    (x : ℝ≥0) :
    ∀ᵐ ω ∂(cbiRawLaw P hcons x), ∀ (N : ℕ) (a b : ℚ), a < b →
      ∃ k : ℕ, ω ∉ cbiHasRatUpcrossing P hcons N a b (k + 1) := by
  let μ := cbiRawLaw P hcons x
  let _ := isProbabilityMeasure_cbiRawLaw P hcons x
  rw [ae_all_iff]
  intro N
  rw [ae_all_iff]
  intro a
  rw [ae_all_iff]
  intro b
  by_cases hab : a < b
  · have hab_r : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
    have hba_pos : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab_r
    let N1 : ℝ≥0 := ((N + 1 : ℕ) : ℝ≥0)
    let C_a : ℝ := 1 + |(a : ℝ)|
    have hCa_nn : 0 ≤ C_a := by
      dsimp only [C_a]
      positivity
    let Z_grid (m j : ℕ) (ω : ℝ≥0 → ℝ≥0) : ℝ :=
      Real.exp (-cbiPhi P hcons (N1 - ratGridSeq (N + 1) m j) 1 -
        (ω (ratGridSeq (N + 1) m j) : ℝ) * cbiPsi P hcons (N1 - ratGridSeq (N + 1) m j) 1)
    let U_fn (m : ℕ) (ω : ℝ≥0 → ℝ≥0) : ℕ :=
      upcrossingsBefore (a : ℝ) (b : ℝ) (Z_grid m) (ratFinset (N + 1) m).card ω
    have hU_meas : ∀ m : ℕ, Measurable (U_fn m) := fun m ↦ by
      have hm_mart := martingale_cbiRawExp_grid P hcons x N1 zero_le_one
        (monotone_ratGridSeq (N + 1) m) (ratGridSeq_le (N + 1) m)
      exact hm_mart.stronglyAdapted.measurable_upcrossingsBefore hab_r
    have hU_markov : ∀ k m : ℕ,
        μ {ω | k + 1 ≤ U_fn m ω} ≤
          ENNReal.ofReal (C_a / (((b : ℝ) - (a : ℝ)) * ((k + 1 : ℕ) : ℝ))) := fun k m ↦ by
      let c_m := (ratFinset (N + 1) m).card
      have hm_mart : Martingale (Z_grid m) (cbiGridFiltration (ratGridSeq (N + 1) m)) μ :=
        martingale_cbiRawExp_grid P hcons x N1 zero_le_one
          (monotone_ratGridSeq (N + 1) m) (ratGridSeq_le (N + 1) m)
      have hdoob := hm_mart.submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part
        (a : ℝ) (b : ℝ) c_m
      have hpos_bd : ∫ ω, (Z_grid m c_m ω - (a : ℝ))⁺ ∂μ ≤ C_a := by
        have hint : Integrable (fun ω ↦ (Z_grid m c_m ω - (a : ℝ))⁺) μ :=
          ((hm_mart.integrable c_m).sub (integrable_const (a : ℝ))).pos_part
        refine (integral_mono hint (integrable_const C_a) fun ω ↦ ?_).trans_eq (by
          rw [integral_const, probReal_univ, one_smul])
        have hZ_le : Z_grid m c_m ω ≤ 1 := by
          dsimp only [Z_grid]
          exact Real.exp_le_one_iff.mpr
            (by nlinarith [cbiPhi_nonneg P hcons (N1 - ratGridSeq (N + 1) m c_m) 1,
              cbiPsi_nonneg P hcons (N1 - ratGridSeq (N + 1) m c_m) 1,
              (ω (ratGridSeq (N + 1) m c_m)).coe_nonneg])
        have h1 : Z_grid m c_m ω - (a : ℝ) ≤ C_a := by
          dsimp only [C_a]
          linarith [neg_le_abs (a : ℝ)]
        exact max_le h1 hCa_nn
      let S_km : Set (ℝ≥0 → ℝ≥0) := {ω | k + 1 ≤ U_fn m ω}
      have hS_meas : MeasurableSet S_km :=
        measurableSet_le measurable_const (hU_meas m)
      have hU_int : Integrable (fun ω ↦ (U_fn m ω : ℝ)) μ :=
        hm_mart.stronglyAdapted.integrable_upcrossingsBefore hab_r
      have hcheb : ((k + 1 : ℕ) : ℝ) * (μ S_km).toReal ≤ ∫ ω, (U_fn m ω : ℝ) ∂μ := by
        have h1 : ∫ ω in S_km, ((k + 1 : ℕ) : ℝ) ∂μ ≤ ∫ ω in S_km, (U_fn m ω : ℝ) ∂μ :=
          setIntegral_mono_on (integrable_const _).integrableOn hU_int.integrableOn hS_meas
            fun ω hω ↦ Nat.cast_le.mpr hω
        have h2 : ∫ ω in S_km, (U_fn m ω : ℝ) ∂μ ≤ ∫ ω, (U_fn m ω : ℝ) ∂μ :=
          setIntegral_le_integral hU_int (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
        rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at h1
        exact h1.trans h2
      have hprod_le : (((b : ℝ) - (a : ℝ)) * ((k + 1 : ℕ) : ℝ)) * (μ S_km).toReal ≤ C_a := by
        calc (((b : ℝ) - (a : ℝ)) * ((k + 1 : ℕ) : ℝ)) * (μ S_km).toReal
            = ((b : ℝ) - (a : ℝ)) * (((k + 1 : ℕ) : ℝ) * (μ S_km).toReal) := mul_assoc _ _ _
          _ ≤ ((b : ℝ) - (a : ℝ)) * ∫ ω, (U_fn m ω : ℝ) ∂μ :=
              mul_le_mul_of_nonneg_left hcheb hba_pos.le
          _ ≤ ∫ ω, (Z_grid m c_m ω - (a : ℝ))⁺ ∂μ := hdoob
          _ ≤ C_a := hpos_bd
      have hden_pos : 0 < ((b : ℝ) - (a : ℝ)) * ((k + 1 : ℕ) : ℝ) :=
        mul_pos hba_pos (Nat.cast_pos.mpr (Nat.succ_pos k))
      have htoReal_le : (μ S_km).toReal ≤ C_a / (((b : ℝ) - (a : ℝ)) * ((k + 1 : ℕ) : ℝ)) :=
        (le_div_iff₀' hden_pos).mpr hprod_le
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ S_km)]
      exact ENNReal.ofReal_le_ofReal htoReal_le
    have hchain_bound : ∀ k : ℕ,
        μ (cbiHasRatUpcrossing P hcons N a b (k + 1)) ≤
          ENNReal.ofReal (C_a / (((b : ℝ) - (a : ℝ)) * ((k + 1 : ℕ) : ℝ))) := fun k ↦ by
      let A_set (M : ℕ) : Set (ℝ≥0 → ℝ≥0) := ⋂ (m : ℕ) (_ : M ≤ m), {ω | k + 1 ≤ U_fn m ω}
      have hA_mono : Monotone A_set := fun M₁ M₂ hM ω hω ↦ by
        simp only [A_set, mem_iInter] at hω ⊢
        intro m hm
        exact hω m (hM.trans hm)
      have hsub_liminf : cbiHasRatUpcrossing P hcons N a b (k + 1) ⊆ ⋃ M : ℕ, A_set M := by
        intro ω hω
        obtain ⟨u, hu_val, hu_ch⟩ := mem_iUnion₂.mp hω
        let M_u : ℕ := Finset.sup Finset.univ fun i : Fin (2 * (k + 1)) ↦ Encodable.encode (u i) + 1
        refine mem_iUnion.mpr ⟨M_u, mem_iInter₂.mpr fun m hm ↦ ?_⟩
        have hmem_m : ∀ i : Fin (2 * (k + 1)), ratTime (u i) ∈ ratFinset (N + 1) m := fun i ↦ by
          have hrt_le : ratTime (u i) ≤ N1 := by
            rw [← NNReal.coe_le_coe, coe_ratTime_of_nonneg (hu_val.2 i).1]
            exact (hu_val.2 i).2
          have henc_le : Encodable.encode (u i) + 1 ≤ M_u :=
            Finset.le_sup (f := fun l ↦ Encodable.encode (u l) + 1) (Finset.mem_univ i)
          exact ratTime_mem_ratFinset hrt_le (Nat.lt_of_succ_le (henc_le.trans hm))
        let idx (i : Fin (2 * (k + 1))) : ℕ :=
          (((ratFinset (N + 1) m).orderIsoOfFin rfl).symm ⟨ratTime (u i), hmem_m i⟩).val
        have hidx_lt : ∀ i, idx i < (ratFinset (N + 1) m).card := fun i ↦
          (((ratFinset (N + 1) m).orderIsoOfFin rfl).symm ⟨ratTime (u i), hmem_m i⟩).isLt
        have hidx_strict : StrictMono idx := fun i₁ i₂ hi ↦ by
          have hu_lt : (u i₁ : ℝ) < (u i₂ : ℝ) := Rat.cast_lt.mpr (hu_val.1 hi)
          have hrt_lt : ratTime (u i₁) < ratTime (u i₂) := by
            rw [← NNReal.coe_lt_coe, coe_ratTime_of_nonneg (hu_val.2 i₁).1,
              coe_ratTime_of_nonneg (hu_val.2 i₂).1]
            exact hu_lt
          exact (((ratFinset (N + 1) m).orderIsoOfFin rfl).symm.strictMono
            (Subtype.mk_lt_mk.mpr hrt_lt))
        have hZ_eq : ∀ i, Z_grid m (idx i) ω = cbiZFn P hcons N ω (u i) := fun i ↦ by
          have hτ_eq : ratGridSeq (N + 1) m (idx i) = ratTime (u i) := by
            dsimp only [ratGridSeq]
            simp only [hidx_lt i, ↓reduceDIte]
            exact congrArg Subtype.val
              (((ratFinset (N + 1) m).orderIsoOfFin rfl).apply_symm_apply _)
          dsimp only [Z_grid, cbiZFn]
          rw [hτ_eq]
        refine upcrossingsBefore_ge_of_chain hab_r (Nat.succ_pos k) hidx_strict hidx_lt fun j ↦ ?_
        have hj := mem_iInter.mp hu_ch j
        rw [hZ_eq, hZ_eq]
        exact hj
      have hA_le : ∀ M : ℕ,
          μ (A_set M) ≤ ENNReal.ofReal (C_a / (((b : ℝ) - (a : ℝ)) * ((k + 1 : ℕ) : ℝ))) :=
        fun M ↦ (measure_mono fun ω hω ↦ mem_iInter₂.mp hω M le_rfl).trans (hU_markov k M)
      exact (measure_mono hsub_liminf).trans
        (le_of_tendsto' (MeasureTheory.tendsto_measure_iUnion_atTop hA_mono) hA_le)
    let InfUp : Set (ℝ≥0 → ℝ≥0) := ⋂ k : ℕ, cbiHasRatUpcrossing P hcons N a b (k + 1)
    have hInf_zero : μ InfUp = 0 := by
      have hrhs_tend : Tendsto
          (fun k : ℕ ↦ ENNReal.ofReal (C_a / (((b : ℝ) - (a : ℝ)) * ((k + 1 : ℕ) : ℝ))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (C_a / ((b : ℝ) - (a : ℝ))) * (1 / ((k : ℝ) + 1)))
            atTop (𝓝 0) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
            (C_a / ((b : ℝ) - (a : ℝ)))
          rwa [mul_zero] at h0
        have h2 : Tendsto (fun k : ℕ ↦ C_a / (((b : ℝ) - (a : ℝ)) * ((k + 1 : ℕ) : ℝ)))
            atTop (𝓝 0) := h1.congr fun k ↦ by
              push_cast
              rw [div_mul_div_comm, mul_one]
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
      have hle_k : ∀ k : ℕ,
          μ InfUp ≤ ENNReal.ofReal (C_a / (((b : ℝ) - (a : ℝ)) * ((k + 1 : ℕ) : ℝ))) := fun k ↦
        (measure_mono (iInter_subset _ k)).trans (hchain_bound k)
      exact le_antisymm (ge_of_tendsto' hrhs_tend hle_k) zero_le
    have hInf_ae : ∀ᵐ ω ∂μ, ω ∉ InfUp :=
      ae_iff.mpr (by simpa using hInf_zero)
    filter_upwards [hInf_ae] with ω hω _
    simpa only [InfUp, mem_iInter, not_forall] using hω
  · exact Eventually.of_forall fun _ h ↦ (hab h).elim

/-- Measurable full-measure regularity event on `ℝ≥0 → ℝ≥0` collecting rational sample-path
boundedness and finite rational upcrossings of the exponential Riccati martingales. -/
def cbiGoodSet (P : CBIParams) (hcons : P.IsConservative) : Set (ℝ≥0 → ℝ≥0) :=
  (⋂ N : ℕ, ⋃ K : ℕ, ⋂ (q : ℚ) (_ : 0 ≤ q ∧ (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ)),
    {ω | (ω (q : ℝ).toNNReal : ℝ) ≤ (K : ℝ)}) ∩
  (⋂ (N : ℕ) (a : ℚ) (b : ℚ) (_ : a < b), ⋃ k : ℕ,
    (cbiHasRatUpcrossing P hcons N a b (k + 1))ᶜ)

/-- `cbiGoodSet P hcons` is measurable in the product cylinder $\sigma$-algebra on
`ℝ≥0 → ℝ≥0`. -/
theorem measurableSet_cbiGoodSet (P : CBIParams) (hcons : P.IsConservative) :
    MeasurableSet (cbiGoodSet P hcons) := by
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun K ↦
      MeasurableSet.biInter (to_countable _) fun q _ ↦ ?_
    exact measurableSet_le (NNReal.continuous_coe.measurable.comp (measurable_pi_apply _))
      measurable_const
  · exact MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun a ↦
      MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iUnion fun k ↦
          (measurableSet_cbiHasRatUpcrossing P hcons N a b (k + 1)).compl

/-- Under `cbiRawLaw P hcons x`, almost every coordinate path belongs to `cbiGoodSet P hcons`. -/
theorem ae_mem_cbiGoodSet_cbiRawLaw (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) :
    ∀ᵐ ω ∂(cbiRawLaw P hcons x), ω ∈ cbiGoodSet P hcons := by
  filter_upwards [ae_rat_bounded_cbiRawLaw P hcons x,
    ae_finite_upcrossings_cbiRawLaw P hcons x] with ω hbd hup
  refine ⟨?_, ?_⟩
  · simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    intro N
    obtain ⟨K, hK⟩ := hbd N
    exact ⟨K, fun q hq ↦ hK q hq.1 hq.2⟩
  · simp only [mem_iInter, mem_iUnion, mem_compl_iff]
    exact fun N a b hab ↦ hup N a b hab

/-! ### 2. One-Sided Rational Limits and Measurable Skorokhod Modification -/

private lemma exists_rat_right_limit_of_no_upcrossings {N : ℕ} {z : ℚ → ℝ}
    (hz_bd : ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) → 0 ≤ z q ∧ z q ≤ 1)
    (hz_up : ∀ a b : ℚ, a < b → ∃ k : ℕ,
      ¬ ∃ u : Fin (2 * (k + 1)) → ℚ, ValidUpcrossingTuple N (k + 1) u ∧
        ∀ j : Fin (k + 1), z (u ⟨2 * j.val, by omega⟩) < (a : ℝ) ∧
          (b : ℝ) < z (u ⟨2 * j.val + 1, by omega⟩))
    {t : ℝ} (ht0 : 0 ≤ t) (htN : t < ((N + 1 : ℕ) : ℝ)) :
    ∃ L ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0,
      ∀ q : ℚ, t < (q : ℝ) → (q : ℝ) < t + δ → (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) → |z q - L| < ε := by
  let S_up : Set ℝ := {y : ℝ | ∃ δ > 0, ∀ q : ℚ,
    t < (q : ℝ) → (q : ℝ) < t + δ → (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) → z q ≤ y}
  let S_low : Set ℝ := {y : ℝ | ∃ δ > 0, ∀ q : ℚ,
    t < (q : ℝ) → (q : ℝ) < t + δ → (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) → y ≤ z q}
  have h1_up : (1 : ℝ) ∈ S_up := ⟨1, zero_lt_one, fun q hqt _ hqN ↦
    (hz_bd q (Rat.cast_nonneg.mp (ht0.trans hqt.le)) hqN).2⟩
  have h0_low : (0 : ℝ) ∈ S_low := ⟨1, zero_lt_one, fun q hqt _ hqN ↦
    (hz_bd q (Rat.cast_nonneg.mp (ht0.trans hqt.le)) hqN).1⟩
  have hlow_le_up : ∀ y₁ ∈ S_low, ∀ y₂ ∈ S_up, y₁ ≤ y₂ := by
    rintro y₁ ⟨δ₁, hδ₁, hy₁⟩ y₂ ⟨δ₂, hδ₂, hy₂⟩
    let r_top : ℝ := min (t + min δ₁ δ₂) ((N + 1 : ℕ) : ℝ)
    have hlt_top : t < r_top := lt_min (lt_add_of_pos_right t (lt_min hδ₁ hδ₂)) htN
    obtain ⟨q, hqt, hqr⟩ := exists_rat_btwn hlt_top
    have hqN : (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := hqr.le.trans (min_le_right _ _)
    have hqr1 : (q : ℝ) < t + min δ₁ δ₂ := hqr.trans_le (min_le_left _ _)
    have hq1 : (q : ℝ) < t + δ₁ := by linarith [min_le_left δ₁ δ₂]
    have hq2 : (q : ℝ) < t + δ₂ := by linarith [min_le_right δ₁ δ₂]
    exact (hy₁ q hqt hq1 hqN).trans (hy₂ q hqt hq2 hqN)
  have hup_bdd : BddBelow S_up := ⟨0, fun y hy ↦ hlow_le_up 0 h0_low y hy⟩
  have hlow_bdd : BddAbove S_low := ⟨1, fun y hy ↦ hlow_le_up y hy 1 h1_up⟩
  let L_sup : ℝ := sInf S_up
  let L_inf : ℝ := sSup S_low
  have hinf_le_sup : L_inf ≤ L_sup :=
    csSup_le ⟨0, h0_low⟩ fun y₁ hy₁ ↦ le_csInf ⟨1, h1_up⟩ fun y₂ hy₂ ↦ hlow_le_up y₁ hy₁ y₂ hy₂
  have hnot_lt : ¬ L_inf < L_sup := by
    intro hlt
    obtain ⟨a, ha_gt, ha_lt⟩ := exists_rat_btwn hlt
    obtain ⟨b, hb_gt, hb_lt⟩ := exists_rat_btwn ha_lt
    have hab : a < b := Rat.cast_lt.mp hb_gt
    obtain ⟨k, hk_no⟩ := hz_up a b hab
    have hex_below : ∀ r > t, r ≤ ((N + 1 : ℕ) : ℝ) →
        ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < r ∧ z q < (a : ℝ) := by
      intro r hr _
      by_contra! hall
      have ha_mem : (a : ℝ) ∈ S_low :=
        ⟨r - t, sub_pos.mpr hr, fun q hqt hqd _ ↦ hall q hqt (by linarith)⟩
      exact not_le_of_gt ha_gt (le_csSup hlow_bdd ha_mem)
    have hex_above : ∀ r > t, r ≤ ((N + 1 : ℕ) : ℝ) →
        ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < r ∧ (b : ℝ) < z q := by
      intro r hr _
      by_contra! hall
      have hb_mem : (b : ℝ) ∈ S_up :=
        ⟨r - t, sub_pos.mpr hr, fun q hqt hqd _ ↦ hall q hqt (by linarith)⟩
      exact not_lt_of_ge (csInf_le hup_bdd hb_mem) hb_lt
    have hdesc : ∃ p : ℕ → ℚ, (∀ m, t < (p m : ℝ) ∧ (p m : ℝ) ≤ ((N + 1 : ℕ) : ℝ)) ∧
        (∀ m, p (m + 1) < p m) ∧
        (∀ m, (b : ℝ) < z (p (2 * m)) ∧ z (p (2 * m + 1)) < (a : ℝ)) := by
      have hp0_ex := hex_above ((N + 1 : ℕ) : ℝ) htN le_rfl
      let step_fn (m : ℕ) (qm : {q : ℚ // t < (q : ℝ) ∧ (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ)}) :
          {q : ℚ // t < (q : ℝ) ∧ (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ)} :=
        if m % 2 = 0 then
          let h := hex_below (qm.val : ℝ) qm.property.1 qm.property.2
          ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1.le.trans qm.property.2⟩
        else
          let h := hex_above (qm.val : ℝ) qm.property.1 qm.property.2
          ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1.le.trans qm.property.2⟩
      let seq : ℕ → {q : ℚ // t < (q : ℝ) ∧ (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ)} :=
        Nat.rec ⟨hp0_ex.choose, hp0_ex.choose_spec.1, hp0_ex.choose_spec.2.1.le⟩ step_fn
      refine ⟨fun m ↦ (seq m).val, fun m ↦ (seq m).property, fun m ↦ ?_, fun m ↦ ?_⟩
      · change (step_fn m (seq m)).val < (seq m).val
        dsimp only [step_fn]
        split_ifs with hm
        · exact Rat.cast_lt.mp (hex_below _ (seq m).property.1 (seq m).property.2).choose_spec.2.1
        · exact Rat.cast_lt.mp (hex_above _ (seq m).property.1 (seq m).property.2).choose_spec.2.1
      · constructor
        · cases m with
          | zero => exact hp0_ex.choose_spec.2.2
          | succ m' =>
            have hidx : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
            rw [hidx]
            change (b : ℝ) < z (step_fn (2 * m' + 1) (seq (2 * m' + 1))).val
            have hmod : (2 * m' + 1) % 2 ≠ 0 := by omega
            dsimp only [step_fn]
            simp only [hmod, ↓reduceIte]
            exact (hex_above _ (seq (2 * m' + 1)).property.1 (seq (2 * m' +
                1)).property.2).choose_spec.2.2
        · change z (step_fn (2 * m) (seq (2 * m))).val < (a : ℝ)
          have hmod : (2 * m) % 2 = 0 := by omega
          dsimp only [step_fn]
          simp only [hmod, ↓reduceIte]
          exact (hex_below _ (seq (2 * m)).property.1 (seq (2 * m)).property.2).choose_spec.2.2
    obtain ⟨p, hp_in, hp_anti, hp_alt⟩ := hdesc
    have hp_strictAnti : StrictAnti p := strictAnti_nat_of_succ_lt hp_anti
    let u : Fin (2 * (k + 1)) → ℚ := fun i ↦ p (2 * (k + 1) - 1 - i.val)
    refine hk_no ⟨u, ⟨fun i₁ i₂ hi ↦ hp_strictAnti (by omega), fun i ↦ ?_⟩, fun j ↦ ?_⟩
    · have hpi := hp_in (2 * (k + 1) - 1 - i.val)
      exact ⟨Rat.cast_nonneg.mp (ht0.trans hpi.1.le), hpi.2⟩
    · let m_j : ℕ := k - j.val
      have hm1 : 2 * (k + 1) - 1 - 2 * j.val = 2 * m_j + 1 := by omega
      have hm2 : 2 * (k + 1) - 1 - (2 * j.val + 1) = 2 * m_j := by omega
      dsimp only [u]
      rw [hm1, hm2]
      exact ⟨(hp_alt m_j).2, (hp_alt m_j).1⟩
  have heq : L_inf = L_sup := le_antisymm hinf_le_sup (not_lt.mp hnot_lt)
  refine ⟨L_sup, ⟨(le_csSup hlow_bdd h0_low).trans_eq heq, csInf_le hup_bdd h1_up⟩,
    fun ε hε ↦ ?_⟩
  have hup_ex : ∃ y ∈ S_up, y < L_sup + ε := exists_lt_of_csInf_lt ⟨1, h1_up⟩ (by linarith)
  have hlow_ex : ∃ y ∈ S_low, L_sup - ε < y :=
    exists_lt_of_lt_csSup ⟨0, h0_low⟩ (by linarith [heq])
  obtain ⟨y₂, ⟨δ₂, hδ₂, hy₂⟩, hy₂_lt⟩ := hup_ex
  obtain ⟨y₁, ⟨δ₁, hδ₁, hy₁⟩, hy₁_gt⟩ := hlow_ex
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hqt hqd hqN ↦ abs_lt.mpr ⟨?_, ?_⟩⟩
  · have hq1 : (q : ℝ) < t + δ₁ := by linarith [min_le_left δ₁ δ₂]
    have h1 := hy₁ q hqt hq1 hqN
    linarith
  · have hq2 : (q : ℝ) < t + δ₂ := by linarith [min_le_right δ₁ δ₂]
    have h2 := hy₂ q hqt hq2 hqN
    linarith

private lemma exists_rat_left_limit_of_no_upcrossings {N : ℕ} {z : ℚ → ℝ}
    (hz_bd : ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) → 0 ≤ z q ∧ z q ≤ 1)
    (hz_up : ∀ a b : ℚ, a < b → ∃ k : ℕ,
      ¬ ∃ u : Fin (2 * (k + 1)) → ℚ, ValidUpcrossingTuple N (k + 1) u ∧
        ∀ j : Fin (k + 1), z (u ⟨2 * j.val, by omega⟩) < (a : ℝ) ∧
          (b : ℝ) < z (u ⟨2 * j.val + 1, by omega⟩))
    {t : ℝ} (ht0 : 0 < t) (htN : t ≤ ((N + 1 : ℕ) : ℝ)) :
    ∃ L ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0,
      ∀ q : ℚ, 0 ≤ q → t - δ < (q : ℝ) → (q : ℝ) < t → |z q - L| < ε := by
  let S_up : Set ℝ := {y : ℝ | ∃ δ > 0, ∀ q : ℚ,
    0 ≤ q → t - δ < (q : ℝ) → (q : ℝ) < t → z q ≤ y}
  let S_low : Set ℝ := {y : ℝ | ∃ δ > 0, ∀ q : ℚ,
    0 ≤ q → t - δ < (q : ℝ) → (q : ℝ) < t → y ≤ z q}
  have h1_up : (1 : ℝ) ∈ S_up := ⟨1, zero_lt_one, fun q hq0 _ hqt ↦
    (hz_bd q hq0 (hqt.le.trans htN)).2⟩
  have h0_low : (0 : ℝ) ∈ S_low := ⟨1, zero_lt_one, fun q hq0 _ hqt ↦
    (hz_bd q hq0 (hqt.le.trans htN)).1⟩
  have hlow_le_up : ∀ y₁ ∈ S_low, ∀ y₂ ∈ S_up, y₁ ≤ y₂ := by
    rintro y₁ ⟨δ₁, hδ₁, hy₁⟩ y₂ ⟨δ₂, hδ₂, hy₂⟩
    let r_bot : ℝ := max 0 (t - min δ₁ δ₂)
    have hlt_t : r_bot < t := max_lt ht0 (sub_lt_self t (lt_min hδ₁ hδ₂))
    obtain ⟨q, hqr, hqt⟩ := exists_rat_btwn hlt_t
    have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((le_max_left _ _).trans hqr.le)
    have hqr_sub : t - min δ₁ δ₂ < (q : ℝ) := (le_max_right _ _).trans_lt hqr
    have hq1 : t - δ₁ < (q : ℝ) := by linarith [min_le_left δ₁ δ₂]
    have hq2 : t - δ₂ < (q : ℝ) := by linarith [min_le_right δ₁ δ₂]
    exact (hy₁ q hq0 hq1 hqt).trans (hy₂ q hq0 hq2 hqt)
  have hup_bdd : BddBelow S_up := ⟨0, fun y hy ↦ hlow_le_up 0 h0_low y hy⟩
  have hlow_bdd : BddAbove S_low := ⟨1, fun y hy ↦ hlow_le_up y hy 1 h1_up⟩
  let L_sup : ℝ := sInf S_up
  let L_inf : ℝ := sSup S_low
  have hinf_le_sup : L_inf ≤ L_sup :=
    csSup_le ⟨0, h0_low⟩ fun y₁ hy₁ ↦ le_csInf ⟨1, h1_up⟩ fun y₂ hy₂ ↦ hlow_le_up y₁ hy₁ y₂ hy₂
  have hnot_lt : ¬ L_inf < L_sup := by
    intro hlt
    obtain ⟨a, ha_gt, ha_lt⟩ := exists_rat_btwn hlt
    obtain ⟨b, hb_gt, hb_lt⟩ := exists_rat_btwn ha_lt
    have hab : a < b := Rat.cast_lt.mp hb_gt
    obtain ⟨k, hk_no⟩ := hz_up a b hab
    have hex_below : ∀ r ≥ (0 : ℝ), r < t →
        ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < t ∧ z q < (a : ℝ) := by
      intro r _ hrt
      by_contra! hall
      have ha_mem : (a : ℝ) ∈ S_low :=
        ⟨t - r, sub_pos.mpr hrt, fun q _ hqd hqt ↦ hall q (by linarith) hqt⟩
      exact not_le_of_gt ha_gt (le_csSup hlow_bdd ha_mem)
    have hex_above : ∀ r ≥ (0 : ℝ), r < t →
        ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < t ∧ (b : ℝ) < z q := by
      intro r _ hrt
      by_contra! hall
      have hb_mem : (b : ℝ) ∈ S_up :=
        ⟨t - r, sub_pos.mpr hrt, fun q _ hqd hqt ↦ hall q (by linarith) hqt⟩
      exact not_lt_of_ge (csInf_le hup_bdd hb_mem) hb_lt
    have hasc : ∃ p : ℕ → ℚ, (∀ m, 0 ≤ p m ∧ (p m : ℝ) < t) ∧
        (∀ m, p m < p (m + 1)) ∧
        (∀ m, z (p (2 * m)) < (a : ℝ) ∧ (b : ℝ) < z (p (2 * m + 1))) := by
      have hp0_ex := hex_below 0 le_rfl ht0
      let step_fn (m : ℕ) (qm : {q : ℚ // 0 ≤ q ∧ (q : ℝ) < t}) :
          {q : ℚ // 0 ≤ q ∧ (q : ℝ) < t} :=
        if m % 2 = 0 then
          let h := hex_above (qm.val : ℝ) (Rat.cast_nonneg.mpr qm.property.1) qm.property.2
          ⟨h.choose, Rat.cast_nonneg.mp
              ((Rat.cast_nonneg.mpr qm.property.1).trans h.choose_spec.1.le),
            h.choose_spec.2.1⟩
        else
          let h := hex_below (qm.val : ℝ) (Rat.cast_nonneg.mpr qm.property.1) qm.property.2
          ⟨h.choose, Rat.cast_nonneg.mp
              ((Rat.cast_nonneg.mpr qm.property.1).trans h.choose_spec.1.le),
            h.choose_spec.2.1⟩
      let seq : ℕ → {q : ℚ // 0 ≤ q ∧ (q : ℝ) < t} :=
        Nat.rec ⟨hp0_ex.choose, Rat.cast_nonneg.mp hp0_ex.choose_spec.1.le,
          hp0_ex.choose_spec.2.1⟩ step_fn
      refine ⟨fun m ↦ (seq m).val, fun m ↦ (seq m).property, fun m ↦ ?_, fun m ↦ ?_⟩
      · change (seq m).val < (step_fn m (seq m)).val
        dsimp only [step_fn]
        split_ifs with hm
        · exact Rat.cast_lt.mp (hex_above _ (Rat.cast_nonneg.mpr (seq m).property.1)
            (seq m).property.2).choose_spec.1
        · exact Rat.cast_lt.mp (hex_below _ (Rat.cast_nonneg.mpr (seq m).property.1)
            (seq m).property.2).choose_spec.1
      · constructor
        · cases m with
          | zero => exact hp0_ex.choose_spec.2.2
          | succ m' =>
            have hidx : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
            rw [hidx]
            change z (step_fn (2 * m' + 1) (seq (2 * m' + 1))).val < (a : ℝ)
            have hmod : (2 * m' + 1) % 2 ≠ 0 := by omega
            dsimp only [step_fn]
            simp only [hmod, ↓reduceIte]
            exact (hex_below _ (Rat.cast_nonneg.mpr (seq (2 * m' + 1)).property.1)
              (seq (2 * m' + 1)).property.2).choose_spec.2.2
        · change (b : ℝ) < z (step_fn (2 * m) (seq (2 * m))).val
          have hmod : (2 * m) % 2 = 0 := by omega
          dsimp only [step_fn]
          simp only [hmod, ↓reduceIte]
          exact (hex_above _ (Rat.cast_nonneg.mpr (seq (2 * m)).property.1)
            (seq (2 * m)).property.2).choose_spec.2.2
    obtain ⟨p, hp_in, hp_mono, hp_alt⟩ := hasc
    have hp_strictMono : StrictMono p := strictMono_nat_of_lt_succ hp_mono
    let u : Fin (2 * (k + 1)) → ℚ := fun i ↦ p i.val
    refine hk_no ⟨u, ⟨fun i₁ i₂ hi ↦ hp_strictMono hi, fun i ↦ ?_⟩, fun j ↦ hp_alt j.val⟩
    exact ⟨(hp_in i.val).1, (hp_in i.val).2.le.trans htN⟩
  have heq : L_inf = L_sup := le_antisymm hinf_le_sup (not_lt.mp hnot_lt)
  refine ⟨L_sup, ⟨(le_csSup hlow_bdd h0_low).trans_eq heq, csInf_le hup_bdd h1_up⟩,
    fun ε hε ↦ ?_⟩
  obtain ⟨y₂, ⟨δ₂, hδ₂, hy₂⟩, hy₂_lt⟩ :=
    exists_lt_of_csInf_lt ⟨1, h1_up⟩ (show L_sup < L_sup + ε by linarith)
  obtain ⟨y₁, ⟨δ₁, hδ₁, hy₁⟩, hy₁_gt⟩ :=
    exists_lt_of_lt_csSup ⟨0, h0_low⟩ (show L_sup - ε < L_inf by linarith [heq])
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq0 hqd hqt ↦ abs_lt.mpr ⟨?_, ?_⟩⟩
  · have hq1 : t - δ₁ < (q : ℝ) := by linarith [min_le_left δ₁ δ₂]
    have h1 := hy₁ q hq0 hq1 hqt
    linarith
  · have hq2 : t - δ₂ < (q : ℝ) := by linarith [min_le_right δ₁ δ₂]
    have h2 := hy₂ q hq0 hq2 hqt
    linarith

private lemma exists_rat_limits_on_cbiGoodSet (P : CBIParams) (hcons : P.IsConservative)
    {ω : ℝ≥0 → ℝ≥0} (hω : ω ∈ cbiGoodSet P hcons) :
    (∀ t : ℝ≥0, ∃ W ≥ (0 : ℝ), ∀ ε > 0, ∃ δ > 0,
      ∀ q : ℚ, (t : ℝ) < (q : ℝ) → (q : ℝ) < (t : ℝ) + δ →
        |(ω (ratTime q) : ℝ) - W| < ε) ∧
    (∀ t : ℝ≥0, 0 < t → ∃ W ≥ (0 : ℝ), ∀ ε > 0, ∃ δ > 0,
      ∀ q : ℚ, 0 ≤ q → (t : ℝ) - δ < (q : ℝ) → (q : ℝ) < (t : ℝ) →
        |(ω (ratTime q) : ℝ) - W| < ε) := by
  let hbd_all := hω.1
  let hup_all := hω.2
  simp only [mem_iInter, mem_iUnion, mem_ofPred_eq] at hbd_all
  simp only [mem_iInter, mem_iUnion, mem_compl_iff] at hup_all
  have hz_props : ∀ N : ℕ,
      (∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) →
        0 ≤ cbiZFn P hcons N ω q ∧ cbiZFn P hcons N ω q ≤ 1) ∧
      (∀ a b : ℚ, a < b → ∃ k : ℕ,
        ¬ ∃ u : Fin (2 * (k + 1)) → ℚ, ValidUpcrossingTuple N (k + 1) u ∧
          ∀ j : Fin (k + 1), cbiZFn P hcons N ω (u ⟨2 * j.val, by omega⟩) < (a : ℝ) ∧
            (b : ℝ) < cbiZFn P hcons N ω (u ⟨2 * j.val + 1, by omega⟩)) := fun N ↦ by
    refine ⟨fun q _ _ ↦ ⟨(Real.exp_pos _).le, ?_⟩, fun a b hab ↦ ?_⟩
    · dsimp only [cbiZFn]
      exact Real.exp_le_one_iff.mpr
        (by nlinarith [cbiPhi_nonneg P hcons (((N + 1 : ℕ) : ℝ≥0) - ratTime q) 1,
          cbiPsi_nonneg P hcons (((N + 1 : ℕ) : ℝ≥0) - ratTime q) 1,
          (ω (ratTime q)).coe_nonneg])
    · obtain ⟨k, hk⟩ := hup_all N a b hab
      refine ⟨k, fun ⟨u, hu, hch⟩ ↦ hk ?_⟩
      dsimp only [cbiHasRatUpcrossing]
      exact mem_iUnion₂.mpr ⟨u, hu, mem_iInter.mpr fun j ↦ hch j⟩
  have hz_low : ∀ N : ℕ, ∃ η > (0 : ℝ), ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) →
      η ≤ cbiZFn P hcons N ω q := fun N ↦ by
    obtain ⟨K, hK⟩ := hbd_all N
    let N1 : ℝ≥0 := ((N + 1 : ℕ) : ℝ≥0)
    have hphi_cont : Continuous (fun s : ℝ ↦ cbiPhi P hcons (N1 - s.toNNReal) 1) :=
      (continuous_cbiPhi_time P hcons zero_le_one).comp
        (continuous_const.sub continuous_real_toNNReal)
    have hpsi_cont : Continuous (fun s : ℝ ↦ cbiPsi P hcons (N1 - s.toNNReal) 1) :=
      (continuous_cbiPsi_time P hcons zero_le_one).comp
        (continuous_const.sub continuous_real_toNNReal)
    obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr N1.coe_nonneg) hphi_cont.continuousOn
    obtain ⟨s₂, _, hs₂⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr N1.coe_nonneg) hpsi_cont.continuousOn
    let M_phi := cbiPhi P hcons (N1 - s₁.toNNReal) 1
    let M_psi := cbiPsi P hcons (N1 - s₂.toNNReal) 1
    refine ⟨Real.exp (-M_phi - (K : ℝ) * M_psi), Real.exp_pos _, fun q hq0 hqN ↦ ?_⟩
    have hq_mem : (q : ℝ) ∈ Icc (0 : ℝ) (N1 : ℝ) := ⟨Rat.cast_nonneg.mpr hq0, hqN⟩
    have h1 : cbiPhi P hcons (N1 - ratTime q) 1 ≤ M_phi := hs₁ hq_mem
    have h2 : cbiPsi P hcons (N1 - ratTime q) 1 ≤ M_psi := hs₂ hq_mem
    have h3 : (ω (ratTime q) : ℝ) ≤ (K : ℝ) := hK q ⟨hq0, hqN⟩
    dsimp only [cbiZFn]
    refine Real.exp_le_exp.mpr ?_
    have hm : (ω (ratTime q) : ℝ) * cbiPsi P hcons (N1 - ratTime q) 1 ≤ (K : ℝ) * M_psi :=
      mul_le_mul h3 h2 (cbiPsi_nonneg _ _ _ _) K.cast_nonneg
    linarith
  have hinv_eq : ∀ (N : ℕ) (q : ℚ), (ω (ratTime q) : ℝ) =
      (-Real.log (cbiZFn P hcons N ω q) -
        cbiPhi P hcons (((N + 1 : ℕ) : ℝ≥0) - ratTime q) 1) /
      cbiPsi P hcons (((N + 1 : ℕ) : ℝ≥0) - ratTime q) 1 := fun N q ↦ by
    have hpsi_ne : cbiPsi P hcons (((N + 1 : ℕ) : ℝ≥0) - ratTime q) 1 ≠ 0 :=
      (cbiPsi_pos P hcons zero_lt_one _).ne'
    dsimp only [cbiZFn]
    rw [Real.log_exp]
    field_simp [hpsi_ne]
    ring
  constructor
  · intro t
    let N : ℕ := ⌊(t : ℝ)⌋₊
    let N1 : ℝ≥0 := ((N + 1 : ℕ) : ℝ≥0)
    have htN : (t : ℝ) < (N1 : ℝ) := by
      dsimp only [N1, N]
      exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
    obtain ⟨Lz, _, hLz⟩ := exists_rat_right_limit_of_no_upcrossings (hz_props N).1
      (hz_props N).2 t.coe_nonneg htN
    obtain ⟨η, hη_pos, hη_le⟩ := hz_low N
    have hLz_pos : 0 < Lz := by
      have hge : η / 2 ≤ Lz := by
        obtain ⟨δ, hδ, hδ_lt⟩ := hLz (η / 2) (half_pos hη_pos)
        obtain ⟨q, hqt, hqr⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right (t : ℝ) hδ) htN)
        have hq0 : 0 ≤ q := Rat.cast_nonneg.mp (t.coe_nonneg.trans hqt.le)
        have hqN : (q : ℝ) ≤ (N1 : ℝ) := hqr.le.trans (min_le_right _ _)
        have hqd : (q : ℝ) < (t : ℝ) + δ := hqr.trans_le (min_le_left _ _)
        have hd := (abs_lt.mp (hδ_lt q hqt hqd hqN)).2
        have hηq := hη_le q hq0 hqN
        linarith
      linarith
    let inv_fn : ℝ × ℝ → ℝ := fun p ↦
      (-Real.log p.1 - cbiPhi P hcons (N1 - p.2.toNNReal) 1) /
        cbiPsi P hcons (N1 - p.2.toNNReal) 1
    have hinv_cont : ContinuousAt inv_fn (Lz, (t : ℝ)) := by
      have hc_log : ContinuousAt (fun p : ℝ × ℝ ↦ -Real.log p.1) (Lz, (t : ℝ)) :=
        (ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hLz_pos.ne')
          continuousAt_fst).neg
      have hc_phi : Continuous (fun p : ℝ × ℝ ↦ cbiPhi P hcons (N1 - p.2.toNNReal) 1) :=
        (continuous_cbiPhi_time P hcons zero_le_one).comp
          (continuous_const.sub (continuous_real_toNNReal.comp continuous_snd))
      have hc_psi : Continuous (fun p : ℝ × ℝ ↦ cbiPsi P hcons (N1 - p.2.toNNReal) 1) :=
        (continuous_cbiPsi_time P hcons zero_le_one).comp
          (continuous_const.sub (continuous_real_toNNReal.comp continuous_snd))
      exact (hc_log.sub hc_phi.continuousAt).div hc_psi.continuousAt
        (cbiPsi_pos P hcons zero_lt_one _).ne'
    let W : ℝ := inv_fn (Lz, (t : ℝ))
    have hW_lim : ∀ ε > 0, ∃ δ > 0,
        ∀ q : ℚ, (t : ℝ) < (q : ℝ) → (q : ℝ) < (t : ℝ) + δ →
          |(ω (ratTime q) : ℝ) - W| < ε := by
      intro ε hε
      obtain ⟨γ, hγ_pos, hγ⟩ := Metric.continuousAt_iff.mp hinv_cont ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := hLz (γ / 2) (half_pos hγ_pos)
      refine ⟨min δ₁ (min (γ / 2) ((N1 : ℝ) - (t : ℝ))),
        lt_min hδ₁ (lt_min (half_pos hγ_pos) (sub_pos.mpr htN)),
        fun q hqt hqd ↦ ?_⟩
      have hm1 : min δ₁ (min (γ / 2) ((N1 : ℝ) - (t : ℝ))) ≤ δ₁ := min_le_left _ _
      have hm2 : min δ₁ (min (γ / 2) ((N1 : ℝ) - (t : ℝ))) ≤ γ / 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hm3 : min δ₁ (min (γ / 2) ((N1 : ℝ) - (t : ℝ))) ≤ (N1 : ℝ) - (t : ℝ) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hqd1 : (q : ℝ) < (t : ℝ) + δ₁ := by linarith
      have hqd2 : (q : ℝ) < (t : ℝ) + γ / 2 := by linarith
      have hqN : (q : ℝ) ≤ (N1 : ℝ) := by linarith
      have hdist_p : dist (cbiZFn P hcons N ω q, (q : ℝ)) (Lz, (t : ℝ)) < γ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        refine ⟨(hδ₁_lt q hqt hqd1 hqN).trans (by linarith), ?_⟩
        rw [abs_of_pos (sub_pos.mpr hqt)]
        linarith
      have hval := hγ hdist_p
      rw [Real.dist_eq] at hval
      have heval_q : inv_fn (cbiZFn P hcons N ω q, (q : ℝ)) = (ω (ratTime q) : ℝ) :=
        (hinv_eq N q).symm
      rwa [heval_q] at hval
    have hW_nn : 0 ≤ W := by
      by_contra! hneg
      obtain ⟨δ, hδ, hδ_lt⟩ := hW_lim (-W / 2) (by linarith)
      obtain ⟨q, hqt, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hδ)
      have hd := (abs_lt.mp (hδ_lt q hqt hqr)).2
      have hnn := (ω (ratTime q)).coe_nonneg
      linarith
    exact ⟨W, hW_nn, hW_lim⟩
  · intro t ht_pos
    let N : ℕ := ⌊(t : ℝ)⌋₊
    let N1 : ℝ≥0 := ((N + 1 : ℕ) : ℝ≥0)
    have ht0_r : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
    have htN : (t : ℝ) ≤ (N1 : ℝ) := by
      dsimp only [N1, N]
      have hfl := Nat.lt_floor_add_one (t : ℝ)
      exact hfl.le.trans_eq (by
        push_cast
        rfl)
    obtain ⟨Lz, _, hLz⟩ := exists_rat_left_limit_of_no_upcrossings (hz_props N).1
      (hz_props N).2 ht0_r htN
    obtain ⟨η, hη_pos, hη_le⟩ := hz_low N
    have hLz_pos : 0 < Lz := by
      have hge : η / 2 ≤ Lz := by
        obtain ⟨δ, hδ, hδ_lt⟩ := hLz (η / 2) (half_pos hη_pos)
        obtain ⟨q, hqr, hqt⟩ := exists_rat_btwn (max_lt ht0_r (sub_lt_self (t : ℝ) hδ))
        have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((le_max_left _ _).trans hqr.le)
        have hqd : (t : ℝ) - δ < (q : ℝ) := (le_max_right _ _).trans_lt hqr
        have hd := (abs_lt.mp (hδ_lt q hq0 hqd hqt)).2
        have hηq := hη_le q hq0 (hqt.le.trans htN)
        linarith
      linarith
    let inv_fn : ℝ × ℝ → ℝ := fun p ↦
      (-Real.log p.1 - cbiPhi P hcons (N1 - p.2.toNNReal) 1) /
        cbiPsi P hcons (N1 - p.2.toNNReal) 1
    have hinv_cont : ContinuousAt inv_fn (Lz, (t : ℝ)) := by
      have hc_log : ContinuousAt (fun p : ℝ × ℝ ↦ -Real.log p.1) (Lz, (t : ℝ)) :=
        (ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hLz_pos.ne')
          continuousAt_fst).neg
      have hc_phi : Continuous (fun p : ℝ × ℝ ↦ cbiPhi P hcons (N1 - p.2.toNNReal) 1) :=
        (continuous_cbiPhi_time P hcons zero_le_one).comp
          (continuous_const.sub (continuous_real_toNNReal.comp continuous_snd))
      have hc_psi : Continuous (fun p : ℝ × ℝ ↦ cbiPsi P hcons (N1 - p.2.toNNReal) 1) :=
        (continuous_cbiPsi_time P hcons zero_le_one).comp
          (continuous_const.sub (continuous_real_toNNReal.comp continuous_snd))
      exact (hc_log.sub hc_phi.continuousAt).div hc_psi.continuousAt
        (cbiPsi_pos P hcons zero_lt_one _).ne'
    let W : ℝ := inv_fn (Lz, (t : ℝ))
    have hW_lim : ∀ ε > 0, ∃ δ > 0,
        ∀ q : ℚ, 0 ≤ q → (t : ℝ) - δ < (q : ℝ) → (q : ℝ) < (t : ℝ) →
          |(ω (ratTime q) : ℝ) - W| < ε := by
      intro ε hε
      obtain ⟨γ, hγ_pos, hγ⟩ := Metric.continuousAt_iff.mp hinv_cont ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := hLz (γ / 2) (half_pos hγ_pos)
      refine ⟨min δ₁ (γ / 2), lt_min hδ₁ (half_pos hγ_pos), fun q hq0 hqd hqt ↦ ?_⟩
      have hqd1 : (t : ℝ) - δ₁ < (q : ℝ) := by linarith [min_le_left δ₁ (γ / 2)]
      have hqd2 : (t : ℝ) - γ / 2 < (q : ℝ) := by linarith [min_le_right δ₁ (γ / 2)]
      have hdist_p : dist (cbiZFn P hcons N ω q, (q : ℝ)) (Lz, (t : ℝ)) < γ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        refine ⟨(hδ₁_lt q hq0 hqd1 hqt).trans (by linarith), ?_⟩
        rw [abs_of_neg (sub_neg.mpr hqt)]
        linarith
      have hval := hγ hdist_p
      rw [Real.dist_eq] at hval
      have heval_q : inv_fn (cbiZFn P hcons N ω q, (q : ℝ)) = (ω (ratTime q) : ℝ) :=
        (hinv_eq N q).symm
      rwa [heval_q] at hval
    have hW_nn : 0 ≤ W := by
      by_contra! hneg
      obtain ⟨δ, hδ, hδ_lt⟩ := hW_lim (-W / 2) (by linarith)
      obtain ⟨q, hqr, hqt⟩ := exists_rat_btwn (max_lt ht0_r (sub_lt_self (t : ℝ) hδ))
      have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((le_max_left _ _).trans hqr.le)
      have hqd : (t : ℝ) - δ < (q : ℝ) := (le_max_right _ _).trans_lt hqr
      have hd := (abs_lt.mp (hδ_lt q hq0 hqd hqt)).2
      have hnn := (ω (ratTime q)).coe_nonneg
      linarith
    exact ⟨W, hW_nn, hW_lim⟩

private def dyadicRightRat (m : ℕ) (t : ℝ≥0) : ℚ :=
  ((⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊ : ℚ) + 1) / (2 : ℚ) ^ m

private lemma dyadicRightRat_nonneg (m : ℕ) (t : ℝ≥0) : 0 ≤ dyadicRightRat m t := by
  dsimp only [dyadicRightRat]
  positivity

private lemma dyadicRightRat_bounds (m : ℕ) (t : ℝ≥0) :
    (t : ℝ) < (dyadicRightRat m t : ℝ) ∧
      (dyadicRightRat m t : ℝ) ≤ (t : ℝ) + (1 / 2 : ℝ) ^ m := by
  have hcast : (dyadicRightRat m t : ℝ) =
      ((⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) + 1) / (2 : ℝ) ^ m := by
    dsimp only [dyadicRightRat]
    push_cast
    rfl
  rw [hcast]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    exact Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ m)
  · rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow]
    have hmul_one : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [hmul_one, one_pow]
    linarith [Nat.floor_le (show 0 ≤ (t : ℝ) * (2 : ℝ) ^ m by positivity)]

/-- Raw `ℝ≥0`-valued dyadic right-limit evaluation on `cbiGoodSet P hcons` (and `0` outside). -/
def cbiCadlagRaw (P : CBIParams) (hcons : P.IsConservative)
    (ω : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  @ite ℝ≥0 (ω ∈ cbiGoodSet P hcons) (Classical.propDecidable _)
    (limsup
      (fun m : ℕ ↦ ω (((((⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊ : ℚ) + 1) / (2 : ℚ) ^ m : ℚ) : ℝ).toNNReal))
      atTop)
    0

@[simp]
theorem cbiCadlagRaw_of_notMem (P : CBIParams) (hcons : P.IsConservative)
    {ω : ℝ≥0 → ℝ≥0} (hω : ω ∉ cbiGoodSet P hcons) (t : ℝ≥0) :
    cbiCadlagRaw P hcons ω t = 0 := by
  dsimp only [cbiCadlagRaw]
  simp only [hω, ↓reduceIte]

private lemma cbiCadlagRaw_eq_of_good (P : CBIParams) (hcons : P.IsConservative)
    {ω : ℝ≥0 → ℝ≥0} (hω : ω ∈ cbiGoodSet P hcons) (t : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (ω (ratTime (dyadicRightRat m t)) : ℝ)) atTop
      (𝓝 (cbiCadlagRaw P hcons ω t : ℝ)) := by
  classical
  obtain ⟨W, hW_nn, hW_lim⟩ := (exists_rat_limits_on_cbiGoodSet P hcons hω).1 t
  have htend_W : Tendsto (fun m : ℕ ↦ (ω (ratTime (dyadicRightRat m t)) : ℝ)) atTop (𝓝 W) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := hW_lim ε hε
    have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow0) δ hδ
    refine ⟨M, fun m hm ↦ ?_⟩
    have hbm := dyadicRightRat_bounds m t
    have hpm : (1 / 2 : ℝ) ^ m < δ := by
      have hd := hM m hm
      rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
    rw [Real.dist_eq]
    exact hδ_lt (dyadicRightRat m t) hbm.1 (hbm.2.trans_lt (by linarith))
  have htend_nn : Tendsto (fun m : ℕ ↦ ω (ratTime (dyadicRightRat m t))) atTop
      (𝓝 W.toNNReal) := by
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal W hW_nn]
    exact htend_W
  have hraw : cbiCadlagRaw P hcons ω t = W.toNNReal := by
    dsimp only [cbiCadlagRaw]
    simp only [hω, ↓reduceIte]
    exact htend_nn.limsup_eq
  rw [hraw, Real.coe_toNNReal W hW_nn]
  exact htend_W

/-- Every trajectory `t ↦ (cbiCadlagRaw P hcons ω t : ℝ)` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_cbiCadlagRaw (P : CBIParams) (hcons : P.IsConservative)
    (ω : ℝ≥0 → ℝ≥0) : IsCadlag (fun t : ℝ≥0 ↦ (cbiCadlagRaw P hcons ω t : ℝ)) := by
  classical
  by_cases hω : ω ∈ cbiGoodSet P hcons
  · obtain ⟨hright, hleft⟩ := exists_rat_limits_on_cbiGoodSet P hcons hω
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨W, _, hW_lim⟩ := hright t
      obtain ⟨δ, hδ, hδ_lt⟩ := hW_lim (ε / 2) (half_pos hε)
      have hWt : (cbiCadlagRaw P hcons ω t : ℝ) = W := by
        have ht1 := cbiCadlagRaw_eq_of_good P hcons hω t
        have ht2 : Tendsto (fun m : ℕ ↦ (ω (ratTime (dyadicRightRat m t)) : ℝ)) atTop (𝓝 W) := by
          rw [Metric.tendsto_atTop]
          intro η hη
          obtain ⟨δ', hδ', hδ'_lt⟩ := hW_lim η hη
          have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
          obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow0) δ' hδ'
          refine ⟨M, fun m hm ↦ ?_⟩
          have hbm := dyadicRightRat_bounds m t
          have hpm : (1 / 2 : ℝ) ^ m < δ' := by
            have hd := hM m hm
            rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
          rw [Real.dist_eq]
          exact hδ'_lt (dyadicRightRat m t) hbm.1 (hbm.2.trans_lt (by linarith))
        exact tendsto_nhds_unique ht1 ht2
      refine ⟨δ / 2, half_pos hδ, fun s (hts : t < s) hdist ↦ ?_⟩
      have hs_lt : (s : ℝ) < (t : ℝ) + δ / 2 := by
        change |(s : ℝ) - (t : ℝ)| < δ / 2 at hdist
        rw [abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hts))] at hdist
        linarith
      have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow0) (δ / 2) (half_pos hδ)
      have hev : ∀ᶠ m : ℕ in atTop,
          |(ω (ratTime (dyadicRightRat m s)) : ℝ) - W| ≤ ε / 2 := by
        filter_upwards [eventually_ge_atTop M] with m hm
        have hbm := dyadicRightRat_bounds m s
        have hpm : (1 / 2 : ℝ) ^ m < δ / 2 := by
          have hd := hM m hm
          rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
        exact (hδ_lt (dyadicRightRat m s)
          ((NNReal.coe_lt_coe.mpr hts).trans hbm.1)
          (hbm.2.trans_lt (by linarith))).le
      have hlim_s := ((cbiCadlagRaw_eq_of_good P hcons hω s).sub_const W).abs
      have hle_half : |(cbiCadlagRaw P hcons ω s : ℝ) - W| ≤ ε / 2 :=
        le_of_tendsto hlim_s hev
      rw [Real.dist_eq, hWt]
      linarith
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
      · refine ⟨0, ?_⟩
        have hempty : Iio (0 : ℝ≥0) = ∅ := by
          ext u
          simp
        rw [nhdsWithin, hempty, Filter.principal_empty, inf_bot_eq]
        exact tendsto_bot
      · obtain ⟨WL, _, hWL_lim⟩ := hleft t ht_pos
        refine ⟨WL, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
        obtain ⟨δ, hδ, hδ_lt⟩ := hWL_lim (ε / 2) (half_pos hε)
        refine ⟨δ, hδ, fun s (hst : s < t) hdist ↦ ?_⟩
        have hs_gt : (t : ℝ) - δ < (s : ℝ) := by
          change |(s : ℝ) - (t : ℝ)| < δ at hdist
          rw [abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hst))] at hdist
          linarith
        have hgap : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
        have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow0) ((t : ℝ) - (s : ℝ)) hgap
        have hev : ∀ᶠ m : ℕ in atTop,
            |(ω (ratTime (dyadicRightRat m s)) : ℝ) - WL| ≤ ε / 2 := by
          filter_upwards [eventually_ge_atTop M] with m hm
          have hbm := dyadicRightRat_bounds m s
          have hpm : (1 / 2 : ℝ) ^ m < (t : ℝ) - (s : ℝ) := by
            have hd := hM m hm
            rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
          exact (hδ_lt (dyadicRightRat m s) (dyadicRightRat_nonneg m s)
            (hs_gt.trans hbm.1) (hbm.2.trans_lt (by linarith))).le
        have hlim_s := ((cbiCadlagRaw_eq_of_good P hcons hω s).sub_const WL).abs
        have hle_half : |(cbiCadlagRaw P hcons ω s : ℝ) - WL| ≤ ε / 2 :=
          le_of_tendsto hlim_s hev
        rw [Real.dist_eq]
        linarith
  · have hzero : (fun t : ℝ≥0 ↦ (cbiCadlagRaw P hcons ω t : ℝ)) = fun _ ↦ 0 := by
      funext t
      dsimp only [cbiCadlagRaw]
      simp only [hω, ↓reduceIte, NNReal.coe_zero]
    rw [hzero]
    exact ⟨fun _ ↦ continuousWithinAt_const, fun _ ↦ ⟨0, tendsto_const_nhds⟩⟩

/-- Canonical measurable Skorokhod modification of coordinate paths `(ℝ≥0 → ℝ≥0) → SkorokhodSpace ℝ`
for a conservative parameter tuple `P : CBIParams`. -/
def cbiCadlagMod (P : CBIParams) (hcons : P.IsConservative) (ω : ℝ≥0 → ℝ≥0) :
    SkorokhodSpace ℝ :=
  ⟨fun t ↦ (cbiCadlagRaw P hcons ω t : ℝ), isCadlag_cbiCadlagRaw P hcons ω⟩

/-- Every evaluation `cbiCadlagMod P hcons ω t` is nonnegative everywhere. -/
theorem cbiCadlagMod_nonneg (P : CBIParams) (hcons : P.IsConservative)
    (ω : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : 0 ≤ cbiCadlagMod P hcons ω t := by
  change 0 ≤ (cbiCadlagRaw P hcons ω t : ℝ)
  exact (cbiCadlagRaw P hcons ω t).coe_nonneg

/-- The canonical Skorokhod modification `cbiCadlagMod P hcons` is Borel measurable from
`ℝ≥0 → ℝ≥0` into `SkorokhodSpace ℝ`. -/
theorem measurable_cbiCadlagMod (P : CBIParams) (hcons : P.IsConservative) :
    Measurable (cbiCadlagMod P hcons) := by
  classical
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (cbiCadlagMod P hcons)
    (inferInstance : MeasurableSpace (SkorokhodSpace ℝ)) ≤ _
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have hlim_meas : Measurable (fun ω : ℝ≥0 → ℝ≥0 ↦
      limsup (fun m : ℕ ↦ ω (ratTime (dyadicRightRat m t))) atTop) :=
    Measurable.limsup fun m ↦ measurable_pi_apply _
  have hraw_meas : Measurable (fun ω : ℝ≥0 → ℝ≥0 ↦ cbiCadlagRaw P hcons ω t) :=
    Measurable.ite (measurableSet_cbiGoodSet P hcons) hlim_meas measurable_const
  exact NNReal.continuous_coe.measurable.comp hraw_meas

/-- On `cbiGoodSet P hcons`, the dyadic right-approximants converge pointwise to
`cbiCadlagMod P hcons ω t`. -/
theorem tendsto_cbiCadlagMod_dyadic_of_good (P : CBIParams) (hcons : P.IsConservative)
    {ω : ℝ≥0 → ℝ≥0} (hω : ω ∈ cbiGoodSet P hcons) (t : ℝ≥0) :
    Tendsto
      (fun m : ℕ ↦ (ω (((((⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊ : ℚ) + 1) / (2 : ℚ) ^ m : ℚ) : ℝ).toNNReal) :
        ℝ))
      atTop (𝓝 (cbiCadlagMod P hcons ω t)) := by
  change Tendsto (fun m : ℕ ↦ (ω (ratTime (dyadicRightRat m t)) : ℝ)) atTop
    (𝓝 (cbiCadlagRaw P hcons ω t : ℝ))
  exact cbiCadlagRaw_eq_of_good P hcons hω t

end ProbabilityTheory

end
