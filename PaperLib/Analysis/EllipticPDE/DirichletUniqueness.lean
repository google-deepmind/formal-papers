module

public import PaperLib.Analysis.EllipticPDE.DirichletBootstrap

import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Sobolev
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding

/-!
# Calderón–Zygmund `W^{2,p}` Dirichlet Uniqueness via ABP Maximum Principle

This module proves uniqueness for the homogeneous Dirichlet problem
`strongNonDivergenceOp a b c u = 0` with `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` on a bounded `C^{1,1}`
domain `Ω ⊆ ℝⁿ` when `c ≤ 0` almost everywhere:

1. Bootstrap `u` from `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` to `W^{2,n+1}(Ω) ∩ W^{1,n+1}_0(Ω)` via
   `exists_wkp2_bootstrap`, then drop to `W^{2,n}(Ω)`.
2. Obtain a globally continuous representative `ū` vanishing on `Ωᶜ` via the supercritical
   Morrey embedding `W1p0.morreyEmbedding`.
3. Apply the bounded-slope Aleksandrov measure estimate
   `addHaar_ball_le_lintegral_abs_det_iteratedGradient_of_le` on the positivity set
   `Ω⁺ = {x ∈ Ω | 0 < ū x}` for slopes `r_k = R / (k + 1) → 0` and let `k → ∞` via downward
   measure continuity to deduce `ū ≤ 0` (and similarly `-ū ≤ 0`), hence `u = 0`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter InnerProductSpace Matrix Module
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace TauCeti.PDE.DirichletW2p

/-- Symmetrization of `a x` preserves `UniformlyEllipticOn`. -/
private lemma symmetrize_uniformlyEllipticOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn Ω a lam Lam) :
    UniformlyEllipticOn Ω (fun x ↦ (2⁻¹ : ℝ) • (a x + (a x)ᵀ)) lam Lam := by
  rw [uniformlyEllipticOn_iff]
  refine ⟨ha.pos, ha.le, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · have hT :
        dotProduct ξ.ofLp ((a x)ᵀ.mulVec ξ.ofLp) = dotProduct ξ.ofLp ((a x).mulVec ξ.ofLp) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hq : ((2⁻¹ : ℝ) • (a x + (a x)ᵀ)).toQuadraticForm' ξ = (a x).toQuadraticForm' ξ := by
      simp only [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_smul, dotProduct_add, hT, smul_eq_mul]
      ring
    rw [hq]
    exact ha.lower_bound hx ξ
  · have hT :
        dotProduct η.ofLp ((a x)ᵀ.mulVec ξ.ofLp) = dotProduct ξ.ofLp ((a x).mulVec η.ofLp) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hval : dotProduct η.ofLp (((2⁻¹ : ℝ) • (a x + (a x)ᵀ)).mulVec ξ.ofLp) =
        2⁻¹ * (dotProduct η.ofLp ((a x).mulVec ξ.ofLp) +
          dotProduct ξ.ofLp ((a x).mulVec η.ofLp)) := by
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hT,
        smul_eq_mul]
    rw [hval, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have h1 := ha.upper_bound hx η ξ
    have h2 := ha.upper_bound hx ξ η
    have htri := abs_add_le (dotProduct η.ofLp ((a x).mulVec ξ.ofLp))
      (dotProduct ξ.ofLp ((a x).mulVec η.ofLp))
    linarith [mul_comm ‖η‖ ‖ξ‖]

private lemma inner_eq_of_neg_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : (-T).IsPositive)
    (u v : E) : ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := by
  have h1 : ⟪(-T) u, v⟫_ℝ = ⟪u, (-T) v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right (-T), hT.isSelfAdjoint.adjoint_eq]
  simp only [neg_apply, inner_neg_left, inner_neg_right, neg_inj] at h1
  exact h1

/-- One-sided maximum principle for `W^{2,n}` solutions of `strongNonDivergenceOp a b c w = 0`
admitting a continuous representative vanishing outside `Ω`. -/
private lemma nonpos_of_w2n_pde_zero {n : ℕ} (hn : 0 < n) [Fact (1 ≤ (n : ℝ≥0∞))]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β : ℝ}
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), c x ≤ 0)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (n : ℝ≥0∞) 2)
    (hw_PDE : strongNonDivergenceOp a b c w =ᵐ[volume.restrict (Omega : Set _)] 0)
    {ū : EuclideanSpace ℝ (Fin n) → ℝ} (hū_cont : Continuous ū)
    (hū_val : (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega] ū)
    (hū_compl : ∀ z, z ∉ (Omega : Set (EuclideanSpace ℝ (Fin n))) → ū z = 0) :
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ū x ≤ 0 := by
  intro x hx
  by_contra hpos
  push Not at hpos
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin] using hn)
  let Ωpos : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Omega : Set _) ∩ {z | 0 < ū z}, Omega.isOpen.inter (isOpen_lt continuous_const hū_cont)⟩
  have hΩpos_le : Ωpos ≤ Omega := fun _ hz ↦ hz.1
  have hΩpos_b : Bornology.IsBounded (Ωpos : Set (EuclideanSpace ℝ (Fin n))) :=
    hΩb.subset hΩpos_le
  have hfr : ∀ z ∈ frontier (Ωpos : Set (EuclideanSpace ℝ (Fin n))), ū z ≤ 0 := fun z hz ↦ by
    have hz_not : z ∉ (Ωpos : Set (EuclideanSpace ℝ (Fin n))) :=
      Ωpos.isOpen.interior_eq ▸ hz.2
    by_cases hzΩ : z ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · by_contra hgt
      push Not at hgt
      exact hz_not ⟨hzΩ, hgt⟩
    · rw [hū_compl z hzΩ]
  have hd_pos : 0 < diam (Ωpos : Set (EuclideanSpace ℝ (Fin n))) :=
    diam_pos (infinite_of_mem_nhds x (Ωpos.isOpen.mem_nhds ⟨hx, hpos⟩)).nontrivial hΩpos_b
  let R : ℝ := (ū x - 0) / diam (Ωpos : Set (EuclideanSpace ℝ (Fin n)))
  have hR_pos : 0 < R := div_pos (by linarith) hd_pos
  let w_pos : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ωpos (n : ℝ≥0∞) 2 :=
    Wkp.restrictL hΩpos_le 2 w
  have hw_pos_val : (Wkp.value 2 w_pos : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Ωpos] ū :=
    (Wkp.value_restrictL_ae hΩpos_le 2 w).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩpos_le) hū_val)
  have hlo : Wkp.lowerOrder 1 w_pos = Wkp.restrictL hΩpos_le 1 (Wkp.lowerOrder 1 w) :=
    Wkp.lowerOrder_restrictL hΩpos_le 1 w
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w_pos)
  have hG_meas : Measurable G := (Lp.stronglyMeasurable _).measurable
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ (Ωpos : Set _) ∩ {y | G y ≠ 0 ∧ ‖G y‖ ≤ R / ((k : ℝ) + 1)}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    Ωpos.isOpen.measurableSet.inter
      (((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl.preimage hG_meas).inter
        (measurableSet_le hG_meas.norm measurable_const))
  have ha_sym_ell := symmetrize_uniformlyEllipticOn ha_ell
  let a_sym : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun z ↦ (2⁻¹ : ℝ) • (a z + (a z)ᵀ)
  have ha_symm : ∀ z, (a_sym z).IsSymm := fun z ↦ by
    dsimp only [a_sym]
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  have hbound : ∀ k : ℕ,
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
        ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n) * volume (S k) := fun k ↦ by
    let r : ℝ := R / ((k : ℝ) + 1)
    have hr0 : 0 < r := div_pos hR_pos (by positivity)
    have hr_le : r ≤ (ū x - 0) / diam (Ωpos : Set (EuclideanSpace ℝ (Fin n))) :=
      div_le_self hR_pos.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    have habp := addHaar_ball_le_lintegral_abs_det_iteratedGradient_of_le hΩpos_b
      (by rw [finrank_euclideanSpace_fin]) w_pos hū_cont.continuousOn hw_pos_val hfr ⟨hx, hpos⟩
      hr_le
    let E_r : Set (EuclideanSpace ℝ (Fin n)) := (Ωpos : Set _) ∩ {y | ‖G y‖ ≤ r}
    have hE_meas : MeasurableSet E_r :=
      Ωpos.isOpen.measurableSet.inter (measurableSet_le hG_meas.norm measurable_const)
    have habp' : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤
        ∫⁻ y in E_r,
          {y | (-(Wkp.iteratedGradient 1 w_pos y :
              EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).IsPositive}.indicator
            (fun y ↦ ENNReal.ofReal |(Wkp.iteratedGradient 1 w_pos y :
              EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|) y ∂volume :=
      habp.trans (lintegral_mono_set (inter_subset_inter_left _ (fun _ hy ↦ hy.1)))
    have hle_ind : ∀ᵐ y ∂volume.restrict E_r,
        {y | (-(Wkp.iteratedGradient 1 w_pos y :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).IsPositive}.indicator
          (fun y ↦ ENNReal.ofReal |(Wkp.iteratedGradient 1 w_pos y :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|) y ≤
        (S k).indicator
          (fun _ ↦ ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n * r ^ n)) y := by
      have hae_pos : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
          (∀ᵐ y ∂volume.restrict (Ωpos : Set (EuclideanSpace ℝ (Fin n))), P y) →
            ∀ᵐ y ∂volume.restrict E_r, P y :=
        fun hP ↦ ae_restrict_of_ae_restrict_of_subset inter_subset_left hP
      have hae_Ω : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
          (∀ᵐ y ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), P y) →
            ∀ᵐ y ∂volume.restrict E_r, P y :=
        fun hP ↦ ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans hΩpos_le) hP
      filter_upwards [hae_Ω hw_PDE, hae_Ω hbβ, hae_Ω hc_nonpos,
        hae_pos (Wkp.value_restrictL_ae hΩpos_le 2 w),
        hae_pos (Wkp.iteratedGradient_restrictL_ae hΩpos_le 0 (Wkp.lowerOrder 1 w)),
        hae_pos (Wkp.iteratedGradient_restrictL_ae hΩpos_le 1 w),
        hae_pos hw_pos_val, ae_restrict_mem hE_meas] with
        y hpy hby hcy hv_eq hg_eq hh_eq hū_eq ⟨hy_pos, hy_norm⟩
      let T := Wkp.iteratedGradient 1 w_pos y
      by_cases hT : (-T).IsPositive
      · rw [indicator_of_mem hT]
        have hTsymm : ∀ i j : Fin n, T (EuclideanSpace.single j 1) i =
            ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := fun i j ↦ by
          have h1 := inner_eq_of_neg_isPositive hT
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          rw [EuclideanSpace.inner_single_left] at h1
          simpa using h1.symm
        have hsum_sym : ∑ i : Fin n, ∑ j : Fin n, a_sym y i j * T (EuclideanSpace.single j 1) i =
            ∑ i : Fin n, ∑ j : Fin n,
              a y i j * ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
          have hswap : ∑ i : Fin n, ∑ j : Fin n,
              a y j i * ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
              ∑ i : Fin n, ∑ j : Fin n,
                a y i j * ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hcomm : ⟪T (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ =
                ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
              rw [inner_eq_of_neg_isPositive hT, real_inner_comm]
            rw [hcomm]
          dsimp only [a_sym]
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
            hTsymm, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [hswap]
          ring
        have hpde_y : ∑ i : Fin n, ∑ j : Fin n,
            a_sym y i j * T (EuclideanSpace.single j 1) i +
            ⟪b y, G y⟫_ℝ + c y * ū y = 0 := by
          rw [hsum_sym]
          have h0 : strongNonDivergenceOp a b c w y = 0 := hpy
          rw [strongNonDivergenceOp_apply, ← hv_eq, hū_eq] at h0
          rw [show G y = Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) y from by
                dsimp only [G]; rw [hlo, hg_eq],
            show T = Wkp.iteratedGradient 1 w y from hh_eq]
          exact h0
        have hcu : c y * ū y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcy hy_pos.2.le
        have hgrad_in : -(max β 0 * ‖G y‖) ≤
            ∑ i : Fin n, ∑ j : Fin n, a_sym y i j * T (EuclideanSpace.single j 1) i := by
          have hcs := abs_real_inner_le_norm (b y) (G y)
          have hbb : ‖b y‖ * ‖G y‖ ≤ max β 0 * ‖G y‖ :=
            mul_le_mul_of_nonneg_right (hby.trans (le_max_left _ _)) (norm_nonneg _)
          linarith [(abs_le.1 hcs).2]
        have hT_lm : (-(T.toLinearMap)).IsPositive := by
          rw [← ContinuousLinearMap.toLinearMap_neg]
          exact hT.toLinearMap
        have hdet_le := abs_det_le_negPart_div_card_pow_div_det hT_lm
          (ha_sym_ell.posDef hy_pos.1 (ha_symm y)) hgrad_in
        have hneg_eq : (-(max β 0 * ‖G y‖))⁻ = max β 0 * ‖G y‖ := by
          rw [negPart_neg, posPart_eq_self.2 (by positivity)]
        rw [hneg_eq, Fintype.card_fin] at hdet_le
        have hdet_pos : lam ^ n ≤ (a_sym y).det := by
          simpa only [Fintype.card_fin] using ha_sym_ell.pow_card_le_det hy_pos.1 (ha_symm y)
        have hdet_T : |(T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| ≤
            (max β 0 / ((n : ℝ) * lam)) ^ n * ‖G y‖ ^ n := by
          have h1 : ((max β 0 * ‖G y‖) / (n : ℝ)) ^ n / (a_sym y).det ≤
              ((max β 0 * ‖G y‖) / (n : ℝ)) ^ n / lam ^ n :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos ha_ell.pos n) hdet_pos
          have h2 : ((max β 0 * ‖G y‖) / (n : ℝ)) ^ n / lam ^ n =
              (max β 0 / ((n : ℝ) * lam)) ^ n * ‖G y‖ ^ n := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
            have hlam0 : lam ≠ 0 := ha_ell.pos.ne'
            rw [← div_pow, ← mul_pow]
            congr 1
            field_simp [hn0, hlam0]
          exact hdet_le.trans (h1.trans_eq h2)
        by_cases hG0 : G y = 0
        · rw [hG0, norm_zero, zero_pow hn.ne', mul_zero] at hdet_T
          rw [ENNReal.ofReal_eq_zero.2 hdet_T]
          exact zero_le
        · rw [indicator_of_mem (show y ∈ S k from ⟨hy_pos, hG0, hy_norm⟩)]
          refine ENNReal.ofReal_le_ofReal (hdet_T.trans ?_)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hy_norm n)
            (pow_nonneg (div_nonneg (le_max_right _ _)
              (mul_nonneg (Nat.cast_nonneg n) ha_ell.pos.le)) n)
      · rw [indicator_of_notMem hT]
        exact zero_le
    have hball_le : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤
        ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n * r ^ n) * volume (S k) := by
      calc volume (ball (0 : EuclideanSpace ℝ (Fin n)) r)
          ≤ ∫⁻ y in E_r, (S k).indicator
              (fun _ ↦ ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n * r ^ n)) y ∂volume :=
              habp'.trans (lintegral_mono_ae hle_ind)
        _ ≤ ∫⁻ y, (S k).indicator
              (fun _ ↦ ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n * r ^ n)) y ∂volume :=
              setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n * r ^ n) * volume (S k) := by
              rw [lintegral_indicator (hS_meas k), setLIntegral_const]
    rw [Measure.addHaar_ball volume 0 hr0.le, finrank_euclideanSpace_fin,
      mul_comm ((max β 0 / ((n : ℝ) * lam)) ^ n), ENNReal.ofReal_mul (pow_nonneg hr0.le n),
      mul_assoc] at hball_le
    exact (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.2 (pow_pos hr0 n)).ne' ENNReal.ofReal_ne_top).1 hball_le
  have hS_anti : Antitone S := fun i j hij y hy ↦ ⟨hy.1, hy.2.1, hy.2.2.trans
    (div_le_div_of_nonneg_left hR_pos.le (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).2 hij]))⟩
  have hS_inter : (⋂ k, S k) = ∅ := by
    ext y
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_contra h
    push Not at h
    have hGne : G y ≠ 0 := (h 0).2.1
    have hlim_r : Tendsto (fun k : ℕ ↦ R / ((k : ℝ) + 1)) atTop (nhds 0) := by
      simpa only [mul_one_div, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R
    have hnorm0 : ‖G y‖ ≤ 0 := ge_of_tendsto hlim_r (Eventually.of_forall fun k ↦ (h k).2.2)
    exact (norm_pos_iff.2 hGne).not_ge hnorm0
  have hS_tend : Tendsto (fun k ↦ volume (S k)) atTop (nhds 0) := by
    have hfin : volume (S 0) ≠ ∞ :=
      ne_top_of_le_ne_top hΩpos_b.measure_lt_top.ne (measure_mono inter_subset_left)
    have ht := tendsto_measure_iInter_atTop (μ := volume) (s := S)
      (fun k ↦ (hS_meas k).nullMeasurableSet) hS_anti ⟨0, hfin⟩
    simpa only [Function.comp_def, hS_inter, measure_empty] using ht
  have hrhs_tend : Tendsto (fun k ↦ ENNReal.ofReal ((max β 0 / ((n : ℝ) * lam)) ^ n) *
      volume (S k)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hS_tend (Or.inr ENNReal.ofReal_ne_top)
  have hball0 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ 0 :=
    ge_of_tendsto hrhs_tend (Eventually.of_forall hbound)
  exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).not_ge hball0

/-- **Global `W^{2,p}` Dirichlet uniqueness on bounded `C^{1,1}` domains.**
For `1 < p < ∞`, uniformly elliptic `a` continuous on `closure Ω`, `b, c ∈ L^∞(Ω)` with `c ≤ 0`
almost everywhere, any `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfying
`strongNonDivergenceOp a b c u = 0` a.e. on `Ω` is identically zero. -/
theorem calderonZygmund_dirichlet_w2p_uniqueness
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), c x ≤ 0)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (hPDE : strongNonDivergenceOp a b c u =ᵐ[volume.restrict (Omega : Set _)] 0) :
    u = 0 := by
  let Qnn : ℝ≥0 := (n : ℝ≥0) + 1
  have hQ_gt1 : 1 < (Qnn : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
    exact lt_add_of_pos_left 1 (Nat.cast_pos.2 hn)
  let _ : Fact (1 ≤ (Qnn : ℝ≥0∞)) := Fact.mk hQ_gt1.le
  obtain ⟨vQ, hvQ0, hvQ_val⟩ := exists_wkp2_bootstrap hn hp hp_top hQ_gt1 ENNReal.coe_ne_top
    hΩ ha_cont ha_ell hb hbβ hc hcγ (MemLp.zero (p := (Qnn : ℝ≥0∞))) u hu0 hPDE
  have hQ_gt_n : (n : ℝ≥0) < Qnn := lt_add_of_pos_right (n : ℝ≥0) zero_lt_one
  have hQ_gt_dim : (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0) < Qnn := by
    simpa only [finrank_euclideanSpace_fin] using hQ_gt_n
  let wQ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (Qnn : ℝ≥0∞) :=
    ⟨Wkp.firstOrder 1 vQ, hvQ0⟩
  let ū : EuclideanSpace ℝ (Fin n) → ℝ := W1p0.morreyEmbedding hQ_gt_dim wQ
  have hū_cont : Continuous ū := (W1p0.morreyEmbedding hQ_gt_dim wQ).continuous
  have hū_val : (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega] ū :=
    hvQ_val.symm.trans
      ((Wkp.value_firstOrder 1 vQ).symm ▸ W1p0.value_ae_eq_morreyEmbedding hQ_gt_dim wQ)
  have hū_compl : ∀ z, z ∉ (Omega : Set (EuclideanSpace ℝ (Fin n))) → ū z = 0 := fun _ hz ↦
    W1p0.morreyEmbedding_apply_of_notMem hQ_gt_dim wQ hz
  have hn_le_Q : (n : ℝ≥0∞) ≤ (Qnn : ℝ≥0∞) := by exact_mod_cast hQ_gt_n.le
  have h1_le_n : 1 ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  let _ : Fact (1 ≤ (n : ℝ≥0∞)) := Fact.mk h1_le_n
  obtain ⟨vn, hvn_val, -⟩ := exists_wkp2_of_le_of_isBounded hΩ.isBounded hn_le_Q vQ
  have hvn_u : (Wkp.value 2 vn : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
      Wkp.value 2 u := hvn_val.trans hvQ_val
  have hvn_PDE : strongNonDivergenceOp a b c vn =ᵐ[volume.restrict (Omega : Set _)] 0 := by
    obtain ⟨hgr, hhe⟩ := wkp2_ae_eq_of_value_ae_eq hvn_u
    filter_upwards [hvn_u, hgr, hhe, hPDE] with z h1 h2 h3 h4
    rw [strongNonDivergenceOp_apply, ← h4, strongNonDivergenceOp_apply, h1, h2, h3]
  have hvn_neg_PDE : strongNonDivergenceOp a b c (-vn) =ᵐ[volume.restrict (Omega : Set _)] 0 := by
    filter_upwards [strongNonDivergenceOp_neg_ae a b c vn, hvn_PDE] with z h1 h2
    simp only [h1, Pi.neg_apply, Pi.zero_apply, h2, neg_zero]
  have hū_le : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ū x ≤ 0 :=
    nonpos_of_w2n_pde_zero hn hΩ.isBounded ha_ell hbβ hc_nonpos vn hvn_PDE hū_cont
      (hvn_u.trans hū_val) hū_compl
  have hū_ge : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), -ū x ≤ 0 :=
    nonpos_of_w2n_pde_zero hn hΩ.isBounded ha_ell hbβ hc_nonpos (-vn) hvn_neg_PDE hū_cont.neg
      ((Wkp.value_neg_ae 2 vn).trans (hvn_u.trans hū_val).neg)
      (fun z hz ↦ by simp [hū_compl z hz])
  have hu_val_zero : (Wkp.value 2 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega]
      Wkp.value 2 (0 : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2) := by
    filter_upwards [hū_val, Wkp.value_zero_ae (mu := volume) (Omega := Omega) (p := p) 2,
      ae_restrict_mem Omega.isOpen.measurableSet] with x h1 h2 hxΩ
    rw [h1, h2, Pi.zero_apply]
    linarith [hū_le x hxΩ, hū_ge x hxΩ]
  exact Wkp.ext 2 (Lp.ext hu_val_zero)

end TauCeti.PDE.DirichletW2p
