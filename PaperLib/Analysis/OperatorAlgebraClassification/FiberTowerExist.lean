/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberMatrixCoding

import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Existence of Borel-Coded Matrix-Unit Towers on Fibers

This module constructs a Borel code `c : ℕ → ℕ → ℂ` satisfying
`IsFiberAFDTowerMatrix sk x c` on every nontrivial AFD good fiber
(`exists_isFiberAFDTowerMatrix`).
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section FiberTowerExist

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma norm_matrixUnit_le_one {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B : StarSubalgebra ℂ (E →L[ℂ] E)} (sys : FinMatrixUnits B)
    {r i j : ℕ} (hr : r < sys.R) (hi : i < sys.d r) (hj : j < sys.d r) :
    ‖sys.e r i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hsq : ‖sys.e r i j v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hin : (‖sys.e r i j v‖ ^ 2 : ℝ) = (⟪sys.e r i j v, sys.e r i j v⟫_ℂ).re := by
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (sys.e r i j v)).symm
    have hadj : ⟪sys.e r i j v, sys.e r i j v⟫_ℂ = ⟪sys.e r j j v, v⟫_ℂ := by
      calc ⟪sys.e r i j v, sys.e r i j v⟫_ℂ
          = ⟪v, (ContinuousLinearMap.adjoint (sys.e r i j) * sys.e r i j) v⟫_ℂ := by
            rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪v, (star (sys.e r i j) * sys.e r i j) v⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint]
        _ = ⟪v, sys.e r j j v⟫_ℂ := by
            rw [sys.hstar r i j hr hi hj, sys.hmul r r j i i j hr hr hj hi hi hj]; simp
        _ = ⟪sys.e r j j v, v⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
              sys.hstar r j j hr hj hj]
    have hjj : ‖sys.e r j j v‖ ^ 2 ≤ ‖v‖ * ‖sys.e r j j v‖ := by
      have h1 : (‖sys.e r j j v‖ ^ 2 : ℝ) = (⟪sys.e r j j v, sys.e r j j v⟫_ℂ).re := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (sys.e r j j v)).symm
      have h2 : ⟪sys.e r j j v, sys.e r j j v⟫_ℂ = ⟪sys.e r j j v, v⟫_ℂ := by
        calc ⟪sys.e r j j v, sys.e r j j v⟫_ℂ
            = ⟪v, (star (sys.e r j j) * sys.e r j j) v⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
                ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪v, sys.e r j j v⟫_ℂ := by
              rw [sys.hstar r j j hr hj hj, sys.hmul r r j j j j hr hr hj hj hj hj]; simp
          _ = ⟪sys.e r j j v, v⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left,
                ← ContinuousLinearMap.star_eq_adjoint, sys.hstar r j j hr hj hj]
      rw [h1, h2]
      exact ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (by rw [mul_comm])
    have hjj_norm : ‖sys.e r j j v‖ ≤ ‖v‖ := by
      nlinarith [norm_nonneg (sys.e r j j v), norm_nonneg v]
    rw [hin, hadj, sq]
    exact ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_right hjj_norm (norm_nonneg v))
  exact le_of_sq_le_sq hsq (norm_nonneg v)

private lemma exists_starAlgebra_adjoin_sot_approx {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {G : Set (E →L[ℂ] E)} {T : E →L[ℂ] E}
    (hT : T ∈ adjoin G) {B : ℝ} (hB_pos : 0 < B) (hT_norm : ‖T‖ ≤ B)
    (v : ℕ → E) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A ∈ StarAlgebra.adjoin ℂ G, ‖A‖ ≤ B ∧ ∀ m < M, ‖A (v m) - T (v m)‖ < δ := by
  let S : StarSubalgebra ℂ (E →L[ℂ] E) := StarAlgebra.adjoin ℂ G
  let T0 : E →L[ℂ] E := (B⁻¹ : ℂ) • T
  have hT0_norm : ‖T0‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB_pos.le,
      inv_mul_le_iff₀ hB_pos, mul_one]
    exact hT_norm
  have hT0_S : T0 ∈ (S : Set (E →L[ℂ] E)).centralizer.centralizer := by
    have h1 : T0 ∈ adjoin G := SMulMemClass.smul_mem (B⁻¹ : ℂ) hT
    rwa [← adjoin_starAlgebraAdjoin, ← SetLike.mem_coe, coe_adjoin_coe] at h1
  let qCLM := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E
  have hcl : qCLM T0 ∈ closure (qCLM '' ((S : Set (E →L[ℂ] E)) ∩ Metric.closedBall 0 1)) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_closedBall]
    exact ⟨T0, ⟨hT0_S, by rw [Metric.mem_closedBall, dist_zero_right]; exact hT0_norm⟩, rfl⟩
  let U : Set (E →Lₚₜ[ℂ] E) := ⋂ m : Fin M, {F | ‖F (v m.val) - T0 (v m.val)‖ < δ / B}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun m ↦
      isOpen_lt ((continuous_eval_const (v m.val)).sub continuous_const).norm continuous_const
  have hTU : qCLM T0 ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro m; change ‖T0 (v m.val) - T0 (v m.val)‖ < δ / B
    simpa using div_pos hδ hB_pos
  obtain ⟨_, hAU, A0, ⟨hA0S, hA0ball⟩, rfl⟩ := mem_closure_iff.mp hcl U hU_open hTU
  rw [Metric.mem_closedBall, dist_zero_right] at hA0ball
  refine ⟨(B : ℂ) • A0, SMulMemClass.smul_mem (B : ℂ) hA0S, ?_, fun m hm ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hB_pos.le]
    simpa using mul_le_of_le_one_right hB_pos.le hA0ball
  · have hmA : ‖A0 (v m) - T0 (v m)‖ < δ / B := Set.mem_iInter.mp hAU ⟨m, hm⟩
    have hT_m : T (v m) = (B : ℂ) • T0 (v m) := by
      dsimp only [T0]
      rw [smul_apply, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hB_pos.ne'), one_smul]
    change ‖(B : ℂ) • A0 (v m) - T (v m)‖ < δ
    rw [hT_m, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB_pos.le]
    calc B * ‖A0 (v m) - T0 (v m)‖
        < B * (δ / B) := mul_lt_mul_of_pos_left hmA hB_pos
      _ = δ := mul_div_cancel₀ _ hB_pos.ne'

private noncomputable def ratMatrixUnitSum {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {B : StarSubalgebra ℂ (E →L[ℂ] E)}
    (sys : FinMatrixUnits B) (q : ℕ →₀ ℚ × ℚ) : E →L[ℂ] E :=
  ∑ r : Fin sys.R, ∑ i : Fin (sys.d r), ∑ j : Fin (sys.d r),
    complexRat (q (triCode r.val i.val j.val)) • sys.e r i j

private lemma exists_ratMatrixUnitSum_approx {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {B : StarSubalgebra ℂ (E →L[ℂ] E)}
    (sys : FinMatrixUnits B) {s : E →L[ℂ] E} (hs : s ∈ B) {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ q : ℕ →₀ ℚ × ℚ, ‖ratMatrixUnitSum sys q - s‖ < δ := by
  obtain ⟨coeff, hcoeff⟩ := sys.hspan s hs
  have hs_eq : s = ∑ r : Fin sys.R, ∑ i : Fin (sys.d r),
      ∑ j : Fin (sys.d r), coeff r.val i.val j.val • sys.e r i j := by
    rw [hcoeff]
    simp only [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_range.mp hr, ↓reduceDIte]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_range.mp hi, ↓reduceDIte]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Finset.mem_range.mp hj]
  let Ksum : ℕ := ∑ r : Fin sys.R, (sys.d r * sys.d r) + 1
  have hK_pos : (0 : ℝ) < Ksum := Nat.cast_pos.mpr (Nat.succ_pos _)
  let η : ℝ := δ / Ksum
  have hη_pos : 0 < η := div_pos hδ_pos hK_pos
  have hq_ex : ∀ p : (r : Fin sys.R) × Fin (sys.d r) × Fin (sys.d r),
      ∃ qp : ℚ × ℚ, ‖complexRat qp - coeff p.1.val p.2.1.val p.2.2.val‖ < η := fun p ↦
    complexRat_dense _ hη_pos
  choose qf hqf using hq_ex
  have htri_inj : ∀ r₁ r₂ : Fin sys.R,
      ∀ i₁ : Fin (sys.d r₁), ∀ j₁ : Fin (sys.d r₁),
      ∀ i₂ : Fin (sys.d r₂), ∀ j₂ : Fin (sys.d r₂),
      triCode r₁.val i₁.val j₁.val = triCode r₂.val i₂.val j₂.val →
        r₁ = r₂ ∧ HEq i₁ i₂ ∧ HEq j₁ j₂ :=
    fun r₁ r₂ i₁ j₁ i₂ j₂ htri ↦ by
    simp_rw [triCode_def] at htri
    have h1 := Prod.ext_iff.mp
      (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair htri)
    have h2 := Prod.ext_iff.mp
      (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h1.2)
    obtain rfl : r₁ = r₂ := Fin.ext h1.1
    exact ⟨rfl, heq_of_eq (Fin.ext h2.1), heq_of_eq (Fin.ext h2.2)⟩
  let q : ℕ →₀ ℚ × ℚ :=
    Finset.sum Finset.univ fun r : Fin sys.R ↦
      Finset.sum Finset.univ fun i : Fin (sys.d r) ↦
        Finset.sum Finset.univ fun j : Fin (sys.d r) ↦
          Finsupp.single (triCode r.val i.val j.val) (qf ⟨r, i, j⟩)
  have hq_val : ∀ (r : Fin sys.R) (i j : Fin (sys.d r)),
      q (triCode r.val i.val j.val) = qf ⟨r, i, j⟩ := fun r i j ↦ by
    let app := FunLike.evalAddMonoidHom (ℕ →₀ ℚ × ℚ) (triCode r.val i.val j.val)
    change app q = qf ⟨r, i, j⟩
    dsimp only [q]
    rw [map_sum, Finset.sum_eq_single r _ (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    · rw [map_sum, Finset.sum_eq_single i _ (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      · rw [map_sum, Finset.sum_eq_single j _ (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        · exact Finsupp.single_eq_same
        · intro j' _ hj'
          refine Finsupp.single_eq_of_ne fun h ↦ hj' ?_
          exact eq_of_heq (htri_inj r r i j' i j h.symm).2.2
      · intro i' _ hi'
        rw [map_sum]
        refine Finset.sum_eq_zero fun j' _ ↦ Finsupp.single_eq_of_ne fun h ↦ hi' ?_
        exact eq_of_heq (htri_inj r r i' j' i j h.symm).2.1
    · intro r' _ hr'
      rw [map_sum]
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun j' _ ↦ Finsupp.single_eq_of_ne fun h ↦ hr' ?_
      exact (htri_inj r' r i' j' i j h.symm).1
  refine ⟨q, ?_⟩
  have hsub : ratMatrixUnitSum sys q - s =
      ∑ r : Fin sys.R, ∑ i : Fin (sys.d r), ∑ j : Fin (sys.d r),
        (complexRat (qf ⟨r, i, j⟩) - coeff r.val i.val j.val) • sys.e r i j := by
    dsimp only [ratMatrixUnitSum]
    rw [hs_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hq_val r i j, sub_smul]
  rw [hsub]
  calc ‖∑ r : Fin sys.R, ∑ i : Fin (sys.d r), ∑ j : Fin (sys.d r),
          (complexRat (qf ⟨r, i, j⟩) - coeff r.val i.val j.val) • sys.e r i j‖
      ≤ ∑ r : Fin sys.R, ∑ i : Fin (sys.d r), ∑ j : Fin (sys.d r),
          ‖(complexRat (qf ⟨r, i, j⟩) - coeff r.val i.val j.val) • sys.e r i j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _))
    _ ≤ ∑ r : Fin sys.R, ∑ i : Fin (sys.d r), ∑ j : Fin (sys.d r), η := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul]
        calc ‖complexRat (qf ⟨r, i, j⟩) - coeff r.val i.val j.val‖ * ‖sys.e r i j‖
            ≤ ‖complexRat (qf ⟨r, i, j⟩) - coeff r.val i.val j.val‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_matrixUnit_le_one sys r.isLt i.isLt j.isLt)
                (norm_nonneg _)
          _ ≤ η := by rw [mul_one]; exact (hqf ⟨r, i, j⟩).le
    _ < Ksum * η := by
        have hcard : (∑ r : Fin sys.R, ∑ _i : Fin (sys.d r), ∑ _j : Fin (sys.d r), η) =
            ((∑ r : Fin sys.R, (sys.d r * sys.d r) : ℕ) : ℝ) * η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sum, Nat.cast_mul]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hcard]
        have hlt : ((∑ r : Fin sys.R, (sys.d r * sys.d r) : ℕ) : ℝ) < Ksum := by
          dsimp only [Ksum]; push_cast; linarith
        exact mul_lt_mul_of_pos_right hlt hη_pos
    _ = δ := by dsimp only [η]; exact mul_div_cancel₀ _ hK_pos.ne'

private lemma inner_ratMatrixUnitSum_self {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {B : StarSubalgebra ℂ (E →L[ℂ] E)}
    (sys : FinMatrixUnits B) (q : ℕ →₀ ℚ × ℚ) (w : E) :
    ⟪ratMatrixUnitSum sys q w, ratMatrixUnitSum sys q w⟫_ℂ =
      ∑ r : Fin sys.R, ∑ i : Fin (sys.d r), ∑ j : Fin (sys.d r), ∑ j' : Fin (sys.d r),
        star (complexRat (q (triCode r.val i.val j.val))) *
          complexRat (q (triCode r.val i.val j'.val)) *
          ⟪sys.e r j' j w, w⟫_ℂ := by
  dsimp only [ratMatrixUnitSum]
  simp only [sum_apply, smul_apply, sum_inner]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_sum, Finset.mul_sum]
  rw [Finset.sum_eq_single r _ (fun hr ↦ absurd (Finset.mem_univ r) hr)]
  · rw [inner_sum, Finset.mul_sum,
      Finset.sum_eq_single i _ (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    · rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [inner_smul_right, starRingEnd_apply, ← mul_assoc]
      congr 1
      calc ⟪sys.e r i j w, sys.e r i j' w⟫_ℂ
          = ⟪w, (star (sys.e r i j) * sys.e r i j') w⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
              ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪w, sys.e r j j' w⟫_ℂ := by
            rw [sys.hstar r i j r.isLt i.isLt j.isLt,
              sys.hmul r r j i i j' r.isLt r.isLt j.isLt i.isLt i.isLt j'.isLt]
            simp
        _ = ⟪sys.e r j' j w, w⟫_ℂ := by
            rw [← sys.hstar r j' j r.isLt j'.isLt j.isLt, ContinuousLinearMap.star_eq_adjoint,
              ← ContinuousLinearMap.adjoint_inner_right]
    · intro i' _ hi'
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      rw [inner_smul_right]
      have hmul0 : sys.e r j i * sys.e r i' j' = 0 := by
        rw [sys.hmul r r j i i' j' r.isLt r.isLt j.isLt i.isLt i'.isLt j'.isLt]
        have hne : i.val ≠ i'.val := fun h ↦ hi' (Fin.ext h.symm)
        simp [hne]
      have h0 : ⟪sys.e r i j w, sys.e r i' j' w⟫_ℂ = 0 := by
        calc ⟪sys.e r i j w, sys.e r i' j' w⟫_ℂ
            = ⟪w, (star (sys.e r i j) * sys.e r i' j') w⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
                ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪w, (sys.e r j i * sys.e r i' j') w⟫_ℂ := by
              rw [sys.hstar r i j r.isLt i.isLt j.isLt]
          _ = 0 := by rw [hmul0, zero_apply, inner_zero_right]
      rw [h0, mul_zero, mul_zero]
  · intro r' _ hr'
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    rw [inner_smul_right]
    have hmul0 : sys.e r j i * sys.e r' i' j' = 0 := by
      rw [sys.hmul r r' j i i' j' r.isLt r'.isLt j.isLt i.isLt i'.isLt j'.isLt]
      have hne : r.val ≠ r'.val := fun h ↦ hr' (Fin.ext h.symm)
      simp [hne]
    have h0 : ⟪sys.e r i j w, sys.e r' i' j' w⟫_ℂ = 0 := by
      calc ⟪sys.e r i j w, sys.e r' i' j' w⟫_ℂ
          = ⟪w, (star (sys.e r i j) * sys.e r' i' j') w⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
              ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪w, (sys.e r j i * sys.e r' i' j') w⟫_ℂ := by
            rw [sys.hstar r i j r.isLt i.isLt j.isLt]
        _ = 0 := by rw [hmul0, zero_apply, inner_zero_right]
    rw [h0, mul_zero, mul_zero]

private lemma inner_ratMatrixUnitSum_left {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {B : StarSubalgebra ℂ (E →L[ℂ] E)}
    (sys : FinMatrixUnits B) (q : ℕ →₀ ℚ × ℚ) (u w : E) :
    ⟪ratMatrixUnitSum sys q u, w⟫_ℂ =
      ∑ r : Fin sys.R, ∑ i : Fin (sys.d r), ∑ j : Fin (sys.d r),
        star (complexRat (q (triCode r.val i.val j.val))) * ⟪sys.e r i j u, w⟫_ℂ := by
  dsimp only [ratMatrixUnitSum]
  simp only [sum_apply, smul_apply, sum_inner, inner_smul_left, starRingEnd_apply]

private lemma fiberOp_norm_approx_starSubalgebra' {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {A : fiberSubspace sk x →L[ℂ] fiberSubspace sk x}
    (hA : A ∈ StarAlgebra.adjoin ℂ (Set.range (fiberOp sk x hgood)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℕ, ‖fiberOp sk x hgood a - A‖ < δ := by
  let P : (fiberSubspace sk x →L[ℂ] fiberSubspace sk x) → Prop := fun T ↦
    ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, ‖fiberOp sk x hgood a - T‖ < ε
  suffices hP : P A from hP δ hδ
  refine StarAlgebra.adjoin_induction (p := fun T _ ↦ P T) ?_ ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨a, rfl⟩ ε hε; exact ⟨a, by simpa using hε⟩
  · intro c ε hε
    obtain ⟨q, hq⟩ := complexRat_dense c hε
    refine ⟨sk.smulAIdx q sk.oneIdx, ?_⟩
    rw [fiberOp_smul hgood, fiberOp_one hgood]
    have hnorm1 : ‖(1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have hsub : (complexRat q • (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)) -
        algebraMap ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x) c =
        (complexRat q - c) • (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) := by
      rw [Algebra.algebraMap_eq_smul_one, sub_smul]
    rw [hsub, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hnorm1).trans_lt hq
  · intro S T _ _ hS hT ε hε
    obtain ⟨a, ha⟩ := hS (ε / 2) (by positivity)
    obtain ⟨b, hb⟩ := hT (ε / 2) (by positivity)
    refine ⟨sk.addAIdx a b, ?_⟩
    rw [fiberOp_add hgood]
    calc ‖(fiberOp sk x hgood a + fiberOp sk x hgood b) - (S + T)‖
        = ‖(fiberOp sk x hgood a - S) + (fiberOp sk x hgood b - T)‖ := by congr 1; abel
      _ ≤ ‖fiberOp sk x hgood a - S‖ + ‖fiberOp sk x hgood b - T‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ha hb
      _ = ε := add_halves ε
  · intro S T _ _ hS hT ε hε
    let B := max (‖S‖ + ‖T‖ + 1) 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨a, ha⟩ := hS (min (ε / (3 * B)) 1) (by positivity)
    obtain ⟨b, hb⟩ := hT (min (ε / (3 * B)) 1) (by positivity)
    refine ⟨sk.mulAIdx a b, ?_⟩
    rw [fiberOp_mul hgood]
    have ha_lt : ‖fiberOp sk x hgood a - S‖ < ε / (3 * B) := ha.trans_le (min_le_left _ _)
    have hb_lt : ‖fiberOp sk x hgood b - T‖ < ε / (3 * B) := hb.trans_le (min_le_left _ _)
    have ha_1 : ‖fiberOp sk x hgood a‖ ≤ ‖S‖ + 1 := by
      have h1 : ‖fiberOp sk x hgood a - S‖ ≤ 1 := ha.le.trans (min_le_right _ _)
      linarith [norm_le_norm_add_norm_sub' (fiberOp sk x hgood a) S]
    have hT_B : ‖T‖ ≤ B :=
      (by linarith [norm_nonneg S] : ‖T‖ ≤ ‖S‖ + ‖T‖ + 1).trans (le_max_left _ _)
    have haB : ‖fiberOp sk x hgood a‖ ≤ B := by
      calc ‖fiberOp sk x hgood a‖ ≤ ‖S‖ + 1 := ha_1
        _ ≤ ‖S‖ + ‖T‖ + 1 := by linarith [norm_nonneg T]
        _ ≤ B := le_max_left _ _
    have hsplit : fiberOp sk x hgood a * fiberOp sk x hgood b - S * T =
        fiberOp sk x hgood a * (fiberOp sk x hgood b - T) +
          (fiberOp sk x hgood a - S) * T := by rw [mul_sub, sub_mul]; abel
    rw [hsplit]
    have h1 : ‖fiberOp sk x hgood a * (fiberOp sk x hgood b - T)‖ < ε / 3 := by
      calc ‖fiberOp sk x hgood a * (fiberOp sk x hgood b - T)‖
          ≤ ‖fiberOp sk x hgood a‖ * ‖fiberOp sk x hgood b - T‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B * ‖fiberOp sk x hgood b - T‖ := mul_le_mul_of_nonneg_right haB (norm_nonneg _)
        _ < B * (ε / (3 * B)) := mul_lt_mul_of_pos_left hb_lt hB_pos
        _ = ε / 3 := by field_simp [hB_pos.ne']
    have h2 : ‖(fiberOp sk x hgood a - S) * T‖ < ε / 3 := by
      calc ‖(fiberOp sk x hgood a - S) * T‖
          ≤ ‖fiberOp sk x hgood a - S‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fiberOp sk x hgood a - S‖ * B := mul_le_mul_of_nonneg_left hT_B (norm_nonneg _)
        _ < (ε / (3 * B)) * B := mul_lt_mul_of_pos_right ha_lt hB_pos
        _ = ε / 3 := by field_simp [hB_pos.ne']
    calc ‖fiberOp sk x hgood a * (fiberOp sk x hgood b - T) +
            (fiberOp sk x hgood a - S) * T‖
        ≤ ‖fiberOp sk x hgood a * (fiberOp sk x hgood b - T)‖ +
            ‖(fiberOp sk x hgood a - S) * T‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 := add_lt_add h1 h2
      _ < ε := by linarith
  · intro S _ hS ε hε
    obtain ⟨a, ha⟩ := hS ε hε
    refine ⟨sk.starIdx a, ?_⟩
    rw [← fiberOp_adjoint hgood a]
    have hstar : star (fiberOp sk x hgood a) - star S = star (fiberOp sk x hgood a - S) := by
      rw [star_sub]
    rw [hstar, norm_star]
    exact ha

private lemma gramForm_matEntry_eq_inner {sk : CountableSkeleton H N} {x : CantorSpace}
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (c : ℕ → ℕ → ℂ)
    (hcMat : ∀ n r i j m l, matEntry c n r i j m l =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r then
        ⟪(sys n).e r i j (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ
      else 0)
    (n r i j : ℕ) (hr : r < (sys n).R) (hi : i < (sys n).d r) (hj : j < (sys n).d r)
    (f g : ℕ →₀ ℂ) :
    gramForm (matEntry c n r i j) f g =
      ⟪(sys n).e r i j (fiberSpanVec sk x f), fiberSpanVec sk x g⟫_ℂ := by
  rw [gramForm_def, fiberSpanVec_eq_sum f, fiberSpanVec_eq_sum g, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [inner_smul_right, hcMat]
  simp only [hr, hi, hj, and_self, ↓reduceIte, starRingEnd_apply]; ring

private lemma fiberTower_cond10 {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x)
    (F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x))
    (hmono : Monotone F)
    (hadj : adjoin (⋃ n, (F n : Set _)) = fiberAlg (sk := sk) x)
    (sys : ∀ n, FinMatrixUnits (F n)) (c : ℕ → ℕ → ℂ)
    (hcR : ∀ n, c 0 (codeR n) = ((sys n).R : ℂ))
    (hcD : ∀ n r, c 0 (codeD n r) = ((if r < (sys n).R then (sys n).d r else 1 : ℕ) : ℂ))
    (hcMat : ∀ n r i j m l, matEntry c n r i j m l =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r then
        ⟪(sys n).e r i j (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ
      else 0)
    (k M res : ℕ) :
    ∃ (n R : ℕ) (d : Fin R → ℕ) (q : ℕ →₀ ℚ × ℚ),
      c 0 (codeR n) = (R : ℂ) ∧
      (∀ r : Fin R, c 0 (codeD n r) = (d r : ℂ)) ∧
      (∀ f : ℕ →₀ ℚ × ℚ,
        (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
          star (complexRat (q (triCode r i j))) * complexRat (q (triCode r i j')) *
            gramForm (matEntry c n r j' j) (ratToComplexFinsupp f)
              (ratToComplexFinsupp f)).re ≤
          4 * (‖sk.a₀ k‖ + 1) ^ 2 *
            (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
              (ratToComplexFinsupp f)).re) ∧
      (∀ m < M,
        (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re -
          2 * (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r),
            star (complexRat (q (triCode r i j))) *
              matEntry c n r i j m (sk.actIdx k m)).re +
          (∑ r : Fin R, ∑ i : Fin (d r), ∑ j : Fin (d r), ∑ j' : Fin (d r),
            star (complexRat (q (triCode r i j))) *
              complexRat (q (triCode r i j')) *
              matEntry c n r j' j m m).re < (res + 1 : ℝ)⁻¹) := by
  let v : ℕ → fiberSubspace sk x := fun m ↦ fiberSpanVec sk x (Finsupp.single m 1)
  let ε := Real.sqrt (res + 1 : ℝ)⁻¹
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hmem_adj : fiberOp sk x hgood k ∈ adjoin (⋃ n, (F n : Set _)) := by
    rw [hadj, fiberAlg_def]; simp only [hgood, ↓reduceDIte]
    exact subset_adjoin _ ⟨k, rfl⟩
  let B : ℝ := ‖sk.a₀ k‖ + 1
  have hB_pos : 0 < B := by positivity
  obtain ⟨s, hs_adj, hs_norm, hs_approx⟩ := exists_starAlgebra_adjoin_sot_approx hmem_adj hB_pos
    ((norm_fiberOp_le hgood k).trans (by dsimp only [B]; linarith)) v M (half_pos hε_pos)
  have hs_ex : ∃ n : ℕ, s ∈ F n := by
    refine StarAlgebra.adjoin_induction ?_ ?_ ?_ ?_ ?_ hs_adj
    · rintro y hy; exact Set.mem_iUnion.mp hy
    · intro α; exact ⟨0, algebraMap_mem (F 0) α⟩
    · rintro a b _ _ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
      exact ⟨max n₁ n₂, add_mem (hmono (le_max_left _ _) hn₁) (hmono (le_max_right _ _) hn₂)⟩
    · rintro a b _ _ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
      exact ⟨max n₁ n₂, mul_mem (hmono (le_max_left _ _) hn₁) (hmono (le_max_right _ _) hn₂)⟩
    · rintro a _ ⟨n₁, hn₁⟩; exact ⟨n₁, star_mem hn₁⟩
  obtain ⟨n, hsn⟩ := hs_ex
  let Mv : ℝ := ∑ m ∈ Finset.range M, ‖v m‖ + 1
  have hMv_pos : 0 < Mv :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  let δ := min 1 ((ε / 2) / Mv)
  obtain ⟨q, hs'_diff⟩ := exists_ratMatrixUnitSum_approx (sys n) hsn (show 0 < δ by positivity)
  let s' := ratMatrixUnitSum (sys n) q
  have hs'_inner_span : ∀ f0 : ℕ →₀ ℂ,
      ⟪s' (fiberSpanVec sk x f0), s' (fiberSpanVec sk x f0)⟫_ℂ =
        ∑ r : Fin (sys n).R, ∑ i : Fin ((sys n).d r), ∑ j : Fin ((sys n).d r),
          ∑ j' : Fin ((sys n).d r),
          star (complexRat (q (triCode r.val i.val j.val))) *
            complexRat (q (triCode r.val i.val j'.val)) *
            gramForm (matEntry c n r.val j'.val j.val) f0 f0 := fun f0 ↦ by
    rw [inner_ratMatrixUnitSum_self]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [← gramForm_matEntry_eq_inner sys c hcMat n r.val j'.val j.val r.isLt j'.isLt j.isLt]
  refine ⟨n, (sys n).R, fun r ↦ (sys n).d r, q, hcR n, fun r ↦ by
    rw [hcD n r]; simp only [r.isLt, ↓reduceIte], fun f ↦ ?_, fun m hm ↦ ?_⟩
  · let w := fiberSpanVec sk x (ratToComplexFinsupp f)
    have hs'_norm : ‖s'‖ ≤ 2 * B := by
      have h1 : ‖s'‖ ≤ ‖s‖ + ‖s' - s‖ := norm_le_norm_add_norm_sub' _ _
      have h2 : ‖s' - s‖ ≤ 1 := hs'_diff.le.trans (min_le_left _ _)
      have hB1 : 1 ≤ B := by dsimp only [B]; linarith [norm_nonneg (sk.a₀ k)]
      linarith
    have hre : (∑ r : Fin (sys n).R, ∑ i : Fin ((sys n).d r), ∑ j : Fin ((sys n).d r),
        ∑ j' : Fin ((sys n).d r),
        star (complexRat (q (triCode r.val i.val j.val))) *
          complexRat (q (triCode r.val i.val j'.val)) *
          gramForm (matEntry c n r.val j'.val j.val) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re = ‖s' w‖ ^ 2 := by
      rw [← hs'_inner_span (ratToComplexFinsupp f)]
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (s' w)
    rw [hre]
    have hle : ‖s' w‖ ≤ (2 * B) * ‖w‖ :=
      (s'.le_opNorm w).trans (mul_le_mul_of_nonneg_right hs'_norm (norm_nonneg _))
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)
    have hwnorm : ‖w‖ ^ 2 = (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
        (ratToComplexFinsupp f)).re := by
      change ‖fiberSpanMap sk x (ratToComplexFinsupp f)‖ ^ 2 = _
      exact norm_sq_fiberSpanMap hgood _
    rw [hwnorm] at hsq
    simpa [B, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
  · have hsm : ‖fiberOp sk x hgood k (v m) - s' (v m)‖ < ε := by
      have h1 : ‖fiberOp sk x hgood k (v m) - s (v m)‖ < ε / 2 := by
        rw [norm_sub_rev]; exact hs_approx m hm
      have h2 : ‖s (v m) - s' (v m)‖ < ε / 2 := by
        rw [norm_sub_rev]
        have hv_lt : ‖v m‖ < Mv := by
          have hle : ‖v m‖ ≤ ∑ j ∈ Finset.range M, ‖v j‖ :=
            Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)
          dsimp only [Mv]; linarith
        have hs'_diff_mv : ‖s' - s‖ < (ε / 2) / Mv := hs'_diff.trans_le (min_le_right _ _)
        calc ‖s' (v m) - s (v m)‖ = ‖(s' - s) (v m)‖ := rfl
          _ ≤ ‖s' - s‖ * ‖v m‖ := (s' - s).le_opNorm (v m)
          _ ≤ ‖s' - s‖ * Mv := mul_le_mul_of_nonneg_left hv_lt.le (norm_nonneg _)
          _ < ((ε / 2) / Mv) * Mv := mul_lt_mul_of_pos_right hs'_diff_mv hMv_pos
          _ = ε / 2 := div_mul_cancel₀ _ hMv_pos.ne'
      calc ‖fiberOp sk x hgood k (v m) - s' (v m)‖
          = ‖(fiberOp sk x hgood k (v m) - s (v m)) + (s (v m) - s' (v m))‖ := by congr 1; abel
        _ ≤ ‖fiberOp sk x hgood k (v m) - s (v m)‖ + ‖s (v m) - s' (v m)‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    have hsq : ‖fiberOp sk x hgood k (v m) - s' (v m)‖ ^ 2 < (res + 1 : ℝ)⁻¹ := by
      have h1 := pow_lt_pow_left₀ hsm (norm_nonneg _) two_ne_zero
      have hε2 : ε ^ 2 = (res + 1 : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
      linarith
    have hid : ‖fiberOp sk x hgood k (v m) - s' (v m)‖ ^ 2 =
        (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re -
          2 * (∑ r : Fin (sys n).R, ∑ i : Fin ((sys n).d r), ∑ j : Fin ((sys n).d r),
            star (complexRat (q (triCode r.val i.val j.val))) *
              matEntry c n r.val i.val j.val m (sk.actIdx k m)).re +
          (∑ r : Fin (sys n).R, ∑ i : Fin ((sys n).d r), ∑ j : Fin ((sys n).d r),
            ∑ j' : Fin ((sys n).d r),
            star (complexRat (q (triCode r.val i.val j.val))) *
              complexRat (q (triCode r.val i.val j'.val)) *
              matEntry c n r.val j'.val j.val m m).re := by
      have heq_in :
          (‖fiberOp sk x hgood k (v m) - s' (v m)‖ ^ 2 : ℝ) =
            (⟪fiberOp sk x hgood k (v m) - s' (v m),
              fiberOp sk x hgood k (v m) - s' (v m)⟫_ℂ).re := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ)
          (fiberOp sk x hgood k (v m) - s' (v m))).symm
      rw [heq_in, inner_sub_left, inner_sub_right, inner_sub_right]
      have h11 : (⟪fiberOp sk x hgood k (v m), fiberOp sk x hgood k (v m)⟫_ℂ).re =
          (fiberKernel sk x (sk.actIdx k m) (sk.actIdx k m)).re := by
        dsimp only [v]; rw [fiberOp_apply_single hgood k m, inner_fiberSpanVec_eq_kernel hgood]
      have h21 : ⟪s' (v m), fiberOp sk x hgood k (v m)⟫_ℂ =
          ∑ r : Fin (sys n).R, ∑ i : Fin ((sys n).d r), ∑ j : Fin ((sys n).d r),
            star (complexRat (q (triCode r.val i.val j.val))) *
              matEntry c n r.val i.val j.val m (sk.actIdx k m) := by
        dsimp only [s', v]
        rw [inner_ratMatrixUnitSum_left]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        rw [fiberOp_apply_single hgood k m, hcMat]
        simp only [r.isLt, i.isLt, j.isLt, and_self, ↓reduceIte]
      have h12 : (⟪fiberOp sk x hgood k (v m), s' (v m)⟫_ℂ).re =
          (⟪s' (v m), fiberOp sk x hgood k (v m)⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have h22 : ⟪s' (v m), s' (v m)⟫_ℂ =
          ∑ r : Fin (sys n).R, ∑ i : Fin ((sys n).d r), ∑ j : Fin ((sys n).d r),
            ∑ j' : Fin ((sys n).d r),
            star (complexRat (q (triCode r.val i.val j.val))) *
              complexRat (q (triCode r.val i.val j'.val)) *
              matEntry c n r.val j'.val j.val m m := by
        dsimp only [v]
        rw [hs'_inner_span (Finsupp.single m 1)]
        simp only [gramForm_single]
      simp only [Complex.sub_re]
      rw [h11, h12, h21, h22]; ring
    rwa [← hid]

private noncomputable def towerMatrixCode (sk : CountableSkeleton H N) (x : CantorSpace)
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (incl : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℂ := fun row col ↦
  if row = 0 then
    if col % 4 = 0 then (((sys (col / 4)).R : ℕ) : ℂ)
    else if col % 4 = 1 then
      let nr := Nat.unpair (col / 4)
      (((if nr.2 < (sys nr.1).R then (sys nr.1).d nr.2 else 1 : ℕ)) : ℂ)
    else if col % 4 = 2 then
      let p := Nat.unpair (col / 4)
      let n := p.1
      let p2 := Nat.unpair p.2
      let q1 := Nat.unpair p2.1
      let r := q1.1
      let q2 := Nat.unpair q1.2
      let i := q2.1
      let j := q2.2
      let s1 := Nat.unpair p2.2
      let s := s1.1
      let s2 := Nat.unpair s1.2
      let a := s2.1
      let b := s2.2
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r ∧
          s < (sys (n + 1)).R ∧ a < (sys (n + 1)).d s ∧ b < (sys (n + 1)).d s then
        if incl n r i j s a b then 1 else 0
      else 0
    else 0
  else
    let p := Nat.unpair (row - 1)
    let n := p.1
    let q1 := Nat.unpair p.2
    let r := q1.1
    let q2 := Nat.unpair q1.2
    let i := q2.1
    let q3 := Nat.unpair q2.2
    let j := q3.1
    let m := q3.2
    if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r then
      ⟪(sys n).e r i j (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberSpanVec sk x (Finsupp.single col 1)⟫_ℂ
    else 0

private lemma towerMatrixCode_codeR (sk : CountableSkeleton H N) (x : CantorSpace)
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (incl : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n : ℕ) :
    towerMatrixCode sk x sys incl 0 (codeR n) = ((sys n).R : ℂ) := by
  dsimp only [towerMatrixCode]; rw [codeR_def]
  have hmod : (4 * n) % 4 = 0 := by omega
  have hdiv : (4 * n) / 4 = n := by omega
  simp only [↓reduceIte, hmod]
  rw [hdiv]

private lemma towerMatrixCode_codeD (sk : CountableSkeleton H N) (x : CantorSpace)
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (incl : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n r : ℕ) :
    towerMatrixCode sk x sys incl 0 (codeD n r) =
      ((if r < (sys n).R then (sys n).d r else 1 : ℕ) : ℂ) := by
  dsimp only [towerMatrixCode]; rw [codeD_def]
  have hmod : (4 * Nat.pair n r + 1) % 4 = 1 := by omega
  have hdiv : (4 * Nat.pair n r + 1) / 4 = Nat.pair n r := by omega
  simp only [↓reduceIte, hmod, Nat.reduceEqDiff]
  rw [hdiv, Nat.unpair_pair]

private lemma towerMatrixCode_codeIncl (sk : CountableSkeleton H N) (x : CantorSpace)
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (incl : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (n r i j s a b : ℕ) :
    towerMatrixCode sk x sys incl 0 (codeIncl n r i j s a b) =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r ∧
          s < (sys (n + 1)).R ∧ a < (sys (n + 1)).d s ∧ b < (sys (n + 1)).d s then
        (if incl n r i j s a b then 1 else 0)
      else 0 := by
  dsimp only [towerMatrixCode]; rw [codeIncl_def]
  have hmod : (4 * Nat.pair n (Nat.pair (Nat.pair r (Nat.pair i j))
      (Nat.pair s (Nat.pair a b))) + 2) % 4 = 2 := by omega
  have hdiv : (4 * Nat.pair n (Nat.pair (Nat.pair r (Nat.pair i j))
      (Nat.pair s (Nat.pair a b))) + 2) / 4 =
      Nat.pair n (Nat.pair (Nat.pair r (Nat.pair i j)) (Nat.pair s (Nat.pair a b))) := by omega
  simp only [↓reduceIte, hmod, Nat.reduceEqDiff]
  rw [hdiv, Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair,
    Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair]

private lemma matEntry_towerMatrixCode (sk : CountableSkeleton H N) (x : CantorSpace)
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (incl : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (n r i j m l : ℕ) :
    matEntry (towerMatrixCode sk x sys incl) n r i j m l =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r then
        ⟪(sys n).e r i j (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ
      else 0 := by
  have hne : rowMat n r i j m ≠ 0 := Nat.succ_ne_zero _
  have hsub : rowMat n r i j m - 1 =
      Nat.pair n (Nat.pair r (Nat.pair i (Nat.pair j m))) := Nat.add_sub_cancel _ 1
  rw [matEntry_def]; dsimp only [towerMatrixCode]
  simp only [hne, ↓reduceIte]
  rw [hsub, Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair]

private lemma fiberTower_cond4 {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x)
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (c : ℕ → ℕ → ℂ)
    (hcMat : ∀ n r i j m l, matEntry c n r i j m l =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r then
        ⟪(sys n).e r i j (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ
      else 0)
    (n r i j : ℕ) (f g : ℕ →₀ ℚ × ℚ) :
    ‖gramForm (matEntry c n r i j) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp f) (ratToComplexFinsupp f)).re *
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp g) (ratToComplexFinsupp g)).re := by
  by_cases hbd : r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r
  · rcases hbd with ⟨hr, hi, hj⟩
    rw [gramForm_matEntry_eq_inner sys c hcMat n r i j hr hi hj]
    have hcs : ‖⟪(sys n).e r i j (fiberSpanVec sk x (ratToComplexFinsupp f)),
          fiberSpanVec sk x (ratToComplexFinsupp g)⟫_ℂ‖ ≤
        ‖(sys n).e r i j (fiberSpanVec sk x (ratToComplexFinsupp f))‖ *
          ‖fiberSpanVec sk x (ratToComplexFinsupp g)‖ := norm_inner_le_norm _ _
    have hle : ‖(sys n).e r i j (fiberSpanVec sk x (ratToComplexFinsupp f))‖ *
          ‖fiberSpanVec sk x (ratToComplexFinsupp g)‖ ≤
        ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ *
          ‖fiberSpanVec sk x (ratToComplexFinsupp g)‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖(sys n).e r i j (fiberSpanVec sk x (ratToComplexFinsupp f))‖
          ≤ ‖(sys n).e r i j‖ * ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ :=
            mul_le_mul_of_nonneg_right (norm_matrixUnit_le_one (sys n) hr hi hj) (norm_nonneg _)
        _ = ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ := one_mul _
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) (hcs.trans hle) 2).trans_eq (mul_pow _ _ 2)
    have hf_norm : ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ ^ 2 =
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f) (ratToComplexFinsupp f)).re := by
      change ‖fiberSpanMap sk x (ratToComplexFinsupp f)‖ ^ 2 = _
      exact norm_sq_fiberSpanMap hgood _
    have hg_norm : ‖fiberSpanVec sk x (ratToComplexFinsupp g)‖ ^ 2 =
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g) (ratToComplexFinsupp g)).re := by
      change ‖fiberSpanMap sk x (ratToComplexFinsupp g)‖ ^ 2 = _
      exact norm_sq_fiberSpanMap hgood _
    rwa [hf_norm, hg_norm] at hsq
  · have h0 : gramForm (matEntry c n r i j) (ratToComplexFinsupp f)
        (ratToComplexFinsupp g) = 0 := by
      rw [gramForm_def]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      rw [hcMat]
      simp only [hbd, ↓reduceIte, mul_zero]
    rw [h0, norm_zero, sq, mul_zero]
    exact mul_nonneg (hgood.psd _) (hgood.psd _)

private lemma fiberTower_cond5 {sk : CountableSkeleton H N} {x : CantorSpace}
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (c : ℕ → ℕ → ℂ)
    (hcMat : ∀ n r i j m l, matEntry c n r i j m l =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r then
        ⟪(sys n).e r i j (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ
      else 0)
    (n r i j m l : ℕ) :
    matEntry c n r i j m l = star (matEntry c n r j i l m) := by
  let v : ℕ → fiberSubspace sk x := fun k ↦ fiberSpanVec sk x (Finsupp.single k 1)
  by_cases hbd : r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r
  · rcases hbd with ⟨hr, hi, hj⟩
    rw [hcMat, hcMat]
    simp only [hr, hi, hj, and_self, ↓reduceIte]
    have hadj : ⟪(sys n).e r i j (v m), v l⟫_ℂ = ⟪v m, (sys n).e r j i (v l)⟫_ℂ := by
      have h := (ContinuousLinearMap.adjoint_inner_right ((sys n).e r i j) (v m) (v l)).symm
      rwa [← ContinuousLinearMap.star_eq_adjoint, (sys n).hstar r i j hr hi hj] at h
    dsimp only [v] at hadj
    rw [hadj, ← inner_conj_symm]; rfl
  · have hbd' : ¬ (r < (sys n).R ∧ j < (sys n).d r ∧ i < (sys n).d r) := by tauto
    rw [hcMat, hcMat]
    simp only [hbd, hbd', ↓reduceIte, star_zero]

private lemma fiberTower_cond6 {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x)
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (c : ℕ → ℕ → ℂ)
    (hcR : ∀ n, c 0 (codeR n) = ((sys n).R : ℂ))
    (hcD : ∀ n r, c 0 (codeD n r) = ((if r < (sys n).R then (sys n).d r else 1 : ℕ) : ℂ))
    (hcMat : ∀ n r i j m l, matEntry c n r i j m l =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r then
        ⟪(sys n).e r i j (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ
      else 0)
    (n R : ℕ) (d : Fin R → ℕ) (hR : c 0 (codeR n) = (R : ℂ))
    (hd : ∀ r : Fin R, c 0 (codeD n r) = (d r : ℂ))
    (r₁ r₂ : Fin R) (i₁ j₁ : Fin (d r₁)) (i₂ j₂ : Fin (d r₂)) (m l res : ℕ) :
    ∃ K : ℕ, ∀ K' ≥ K,
      ‖(∑ k ∈ Finset.range K',
          gramForm (matEntry c n r₂ i₂ j₂) (Finsupp.single m 1)
            (gramBasis (fiberKernel sk x) k) *
          star (gramForm (matEntry c n r₁ j₁ i₁) (Finsupp.single l 1)
            (gramBasis (fiberKernel sk x) k))) -
        (if r₁.val = r₂.val ∧ j₁.val = i₂.val then matEntry c n r₁ i₁ j₂ m l else 0)‖ <
        (res + 1 : ℝ)⁻¹ := by
  let v : ℕ → fiberSubspace sk x := fun k ↦ fiberSpanVec sk x (Finsupp.single k 1)
  rw [hcR n] at hR
  obtain rfl : R = (sys n).R := by exact_mod_cast hR.symm
  have hd_eq : ∀ r : Fin (sys n).R, d r = (sys n).d r := fun r ↦ by
    have h := hd r; rw [hcD n r] at h
    simp only [r.isLt, ↓reduceIte] at h; exact_mod_cast h.symm
  have hi₁ : i₁.val < (sys n).d r₁ := by rw [← hd_eq r₁]; exact i₁.isLt
  have hj₁ : j₁.val < (sys n).d r₁ := by rw [← hd_eq r₁]; exact j₁.isLt
  have hi₂ : i₂.val < (sys n).d r₂ := by rw [← hd_eq r₂]; exact i₂.isLt
  have hj₂ : j₂.val < (sys n).d r₂ := by rw [← hd_eq r₂]; exact j₂.isLt
  have hp := parseval_fiberOrthoSeq hgood ((sys n).e r₂ i₂ j₂ (v m)) ((sys n).e r₁ j₁ i₁ (v l))
  have hlim : ⟪(sys n).e r₂ i₂ j₂ (v m), (sys n).e r₁ j₁ i₁ (v l)⟫_ℂ =
      if r₁.val = r₂.val ∧ j₁.val = i₂.val then matEntry c n r₁ i₁ j₂ m l else 0 := by
    have h1 : ⟪(sys n).e r₂ i₂ j₂ (v m), (sys n).e r₁ j₁ i₁ (v l)⟫_ℂ =
        ⟪((sys n).e r₁ i₁ j₁ * (sys n).e r₂ i₂ j₂) (v m), v l⟫_ℂ := by
      calc ⟪(sys n).e r₂ i₂ j₂ (v m), (sys n).e r₁ j₁ i₁ (v l)⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint ((sys n).e r₁ j₁ i₁)
              ((sys n).e r₂ i₂ j₂ (v m)), v l⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪(star ((sys n).e r₁ j₁ i₁) * (sys n).e r₂ i₂ j₂) (v m), v l⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint]; rfl
        _ = ⟪((sys n).e r₁ i₁ j₁ * (sys n).e r₂ i₂ j₂) (v m), v l⟫_ℂ := by
            rw [(sys n).hstar r₁ j₁ i₁ r₁.isLt hj₁ hi₁]
    rw [h1, (sys n).hmul r₁ r₂ i₁ j₁ i₂ j₂ r₁.isLt r₂.isLt hi₁ hj₁ hi₂ hj₂]
    split_ifs with h
    · obtain rfl : r₁ = r₂ := Fin.ext h.1
      rw [hcMat]; simp only [r₁.isLt, hi₁, hj₂, and_self, ↓reduceIte]; rfl
    · simp
  have hterm : ∀ k : ℕ,
      ⟪(sys n).e r₂ i₂ j₂ (v m), fiberOrthoSeq sk x k⟫_ℂ *
        ⟪fiberOrthoSeq sk x k, (sys n).e r₁ j₁ i₁ (v l)⟫_ℂ =
      gramForm (matEntry c n r₂ i₂ j₂) (Finsupp.single m 1)
          (gramBasis (fiberKernel sk x) k) *
        star (gramForm (matEntry c n r₁ j₁ i₁) (Finsupp.single l 1)
          (gramBasis (fiberKernel sk x) k)) := fun k ↦ by
    have hk1 : ⟪(sys n).e r₂ i₂ j₂ (v m), fiberOrthoSeq sk x k⟫_ℂ =
        gramForm (matEntry c n r₂ i₂ j₂) (Finsupp.single m 1)
          (gramBasis (fiberKernel sk x) k) := by
      rw [gramForm_matEntry_eq_inner sys c hcMat n r₂ i₂ j₂ r₂.isLt hi₂ hj₂]; rfl
    have hk2 : ⟪fiberOrthoSeq sk x k, (sys n).e r₁ j₁ i₁ (v l)⟫_ℂ =
        star (gramForm (matEntry c n r₁ j₁ i₁) (Finsupp.single l 1)
          (gramBasis (fiberKernel sk x) k)) := by
      rw [← inner_conj_symm,
        gramForm_matEntry_eq_inner sys c hcMat n r₁ j₁ i₁ r₁.isLt hj₁ hi₁]
      rfl
    rw [hk1, hk2]
  rw [hlim] at hp
  simp_rw [hterm] at hp
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hp (res + 1 : ℝ)⁻¹ (by positivity)
  exact ⟨K, fun K' hK' ↦ by simpa [dist_eq_norm] using hK K' hK'⟩

private lemma fiberTower_cond7 {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x)
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (c : ℕ → ℕ → ℂ)
    (hcR : ∀ n, c 0 (codeR n) = ((sys n).R : ℂ))
    (hcD : ∀ n r, c 0 (codeD n r) = ((if r < (sys n).R then (sys n).d r else 1 : ℕ) : ℂ))
    (hcMat : ∀ n r i j m l, matEntry c n r i j m l =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r then
        ⟪(sys n).e r i j (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ
      else 0)
    (n R : ℕ) (d : Fin R → ℕ) (hR : c 0 (codeR n) = (R : ℂ))
    (hd : ∀ r : Fin R, c 0 (codeD n r) = (d r : ℂ)) (m l : ℕ) :
    (∑ r : Fin R, ∑ i : Fin (d r), matEntry c n r i i m l) = fiberKernel sk x m l := by
  let v : ℕ → fiberSubspace sk x := fun k ↦ fiberSpanVec sk x (Finsupp.single k 1)
  rw [hcR n] at hR
  obtain rfl : R = (sys n).R := by exact_mod_cast hR.symm
  have hd_eq : ∀ r : Fin (sys n).R, d r = (sys n).d r := fun r ↦ by
    have h := hd r; rw [hcD n r] at h
    simp only [r.isLt, ↓reduceIte] at h; exact_mod_cast h.symm
  have hsum_op :
      (∑ r : Fin (sys n).R, ∑ i : Fin (d r), (sys n).e r i i) =
        (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) := by
    have hfin_r : (∑ r : Fin (sys n).R, ∑ i : Fin (d r), (sys n).e r i i) =
        ∑ r ∈ Finset.range (sys n).R, ∑ i ∈ Finset.range ((sys n).d r), (sys n).e r i i := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · rw [Finset.sum_fin_eq_sum_range, hd_eq ⟨r, hr⟩]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · rfl
        · exfalso; exact hi (Finset.mem_range.mp (by assumption))
      · exfalso; exact hr (Finset.mem_range.mp (by assumption))
    rw [hfin_r, (sys n).hone]
  have hsum_in : (∑ r : Fin (sys n).R, ∑ i : Fin (d r), matEntry c n r i i m l) =
      ⟪(∑ r : Fin (sys n).R, ∑ i : Fin (d r), (sys n).e r i i) (v m), v l⟫_ℂ := by
    rw [sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < (sys n).d r := by rw [← hd_eq r]; exact i.isLt
    rw [hcMat]; simp only [r.isLt, hi, and_self, ↓reduceIte]; rfl
  have h1v : (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x) (v m) = v m := rfl
  rw [hsum_in, hsum_op, h1v]
  exact inner_fiberSpanVec_eq_kernel hgood m l

private lemma fiberTower_cond8 {sk : CountableSkeleton H N} {x : CantorSpace}
    {F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x)}
    (sys : ∀ n, FinMatrixUnits (F n)) (incl : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hincl : ∀ n r i j, r < (sys n).R → i < (sys n).d r → j < (sys n).d r →
      (sys n).e r i j =
        ∑ s ∈ Finset.range (sys (n + 1)).R,
          ∑ a ∈ Finset.range ((sys (n + 1)).d s),
            ∑ b ∈ Finset.range ((sys (n + 1)).d s),
              if incl n r i j s a b then (sys (n + 1)).e s a b else 0)
    (c : ℕ → ℕ → ℂ)
    (hcR : ∀ n, c 0 (codeR n) = ((sys n).R : ℂ))
    (hcD : ∀ n r, c 0 (codeD n r) = ((if r < (sys n).R then (sys n).d r else 1 : ℕ) : ℂ))
    (hcIncl : ∀ n r i j s a b, c 0 (codeIncl n r i j s a b) =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r ∧
          s < (sys (n + 1)).R ∧ a < (sys (n + 1)).d s ∧ b < (sys (n + 1)).d s then
        (if incl n r i j s a b then 1 else 0)
      else 0)
    (hcMat : ∀ n r i j m l, matEntry c n r i j m l =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r then
        ⟪(sys n).e r i j (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ
      else 0)
    (n R₁ R₂ : ℕ) (d₁ : Fin R₁ → ℕ) (d₂ : Fin R₂ → ℕ)
    (hR₁ : c 0 (codeR n) = (R₁ : ℂ)) (hR₂ : c 0 (codeR (n + 1)) = (R₂ : ℂ))
    (hd₁ : ∀ r : Fin R₁, c 0 (codeD n r) = (d₁ r : ℂ))
    (hd₂ : ∀ s : Fin R₂, c 0 (codeD (n + 1) s) = (d₂ s : ℂ))
    (r : Fin R₁) (i j : Fin (d₁ r)) (m l : ℕ) :
    matEntry c n r i j m l =
      ∑ s : Fin R₂, ∑ a : Fin (d₂ s), ∑ b : Fin (d₂ s),
        c 0 (codeIncl n r i j s a b) * matEntry c (n + 1) s a b m l := by
  rw [hcR n] at hR₁; rw [hcR (n + 1)] at hR₂
  obtain rfl : R₁ = (sys n).R := by exact_mod_cast hR₁.symm
  obtain rfl : R₂ = (sys (n + 1)).R := by exact_mod_cast hR₂.symm
  have hd1_eq : ∀ r : Fin (sys n).R, d₁ r = (sys n).d r := fun r ↦ by
    have h := hd₁ r; rw [hcD n r] at h
    simp only [r.isLt, ↓reduceIte] at h; exact_mod_cast h.symm
  have hd2_eq : ∀ s : Fin (sys (n + 1)).R, d₂ s = (sys (n + 1)).d s := fun s ↦ by
    have h := hd₂ s; rw [hcD (n + 1) s] at h
    simp only [s.isLt, ↓reduceIte] at h; exact_mod_cast h.symm
  have hi : i.val < (sys n).d r := by rw [← hd1_eq r]; exact i.isLt
  have hj : j.val < (sys n).d r := by rw [← hd1_eq r]; exact j.isLt
  rw [hcMat]
  simp only [r.isLt, hi, hj, and_self, ↓reduceIte]
  rw [hincl n r i j r.isLt hi hj, sum_apply, sum_inner, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' : s < (sys (n + 1)).R := Finset.mem_range.mp hs
  simp only [hs', ↓reduceDIte]
  rw [sum_apply, sum_inner, Finset.sum_fin_eq_sum_range, hd2_eq ⟨s, hs'⟩]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' : a < (sys (n + 1)).d s := Finset.mem_range.mp ha
  simp only [ha', ↓reduceDIte]
  rw [sum_apply, sum_inner, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb' : b < (sys (n + 1)).d s := Finset.mem_range.mp hb
  simp only [hb', ↓reduceDIte]
  rw [hcIncl, hcMat]
  simp only [r.isLt, hi, hj, hs', ha', hb', and_self, ↓reduceIte]
  by_cases hinc : incl n r i j s a b <;> simp [hinc]

private lemma fiberTower_cond9 {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x)
    (F : ℕ → StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x))
    (hadj : adjoin (⋃ n, (F n : Set _)) = fiberAlg (sk := sk) x)
    (sys : ∀ n, FinMatrixUnits (F n)) (c : ℕ → ℕ → ℂ)
    (hcR : ∀ n, c 0 (codeR n) = ((sys n).R : ℂ))
    (hcD : ∀ n r, c 0 (codeD n r) = ((if r < (sys n).R then (sys n).d r else 1 : ℕ) : ℂ))
    (hcMat : ∀ n r i j m l, matEntry c n r i j m l =
      if r < (sys n).R ∧ i < (sys n).d r ∧ j < (sys n).d r then
        ⟪(sys n).e r i j (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single l 1)⟫_ℂ
      else 0)
    (n R : ℕ) (d : Fin R → ℕ) (hR : c 0 (codeR n) = (R : ℂ))
    (hd : ∀ r : Fin R, c 0 (codeD n r) = (d r : ℂ))
    (r : Fin R) (i j : Fin (d r)) (M res : ℕ) :
    ∃ a : ℕ,
      (∀ f : ℕ →₀ ℚ × ℚ,
        (gramForm (fiberKernel sk x)
          ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
          ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
          4 * (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re) ∧
      (∀ m < M,
        (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re -
          2 * (matEntry c n r i j m (sk.actIdx a m)).re +
          (matEntry c n r j j m m).re < (res + 1 : ℝ)⁻¹) := by
  let v : ℕ → fiberSubspace sk x := fun m ↦ fiberSpanVec sk x (Finsupp.single m 1)
  rw [hcR n] at hR
  obtain rfl : R = (sys n).R := by exact_mod_cast hR.symm
  have hd_eq : ∀ r : Fin (sys n).R, d r = (sys n).d r := fun r ↦ by
    have h := hd r; rw [hcD n r] at h
    simp only [r.isLt, ↓reduceIte] at h; exact_mod_cast h.symm
  have hi : i.val < (sys n).d r := by rw [← hd_eq r]; exact i.isLt
  have hj : j.val < (sys n).d r := by rw [← hd_eq r]; exact j.isLt
  let Q := (sys n).e r i j
  have hQ_norm : ‖Q‖ ≤ 1 := norm_matrixUnit_le_one (sys n) r.isLt hi hj
  have hQ_adj : Q ∈ adjoin (Set.range (fiberOp sk x hgood)) := by
    have hq' : Q ∈ fiberAlg (sk := sk) x := by
      rw [← hadj]
      exact subset_adjoin _ (Set.mem_iUnion.mpr ⟨n, (sys n).hmem r i j r.isLt hi hj⟩)
    rw [fiberAlg_def] at hq'
    simpa only [hgood, ↓reduceDIte] using hq'
  let D := Finset.sum (Finset.range M) (fun m ↦ ‖v m‖ ^ 2) + 1
  let η := Real.sqrt ((res + 1 : ℝ)⁻¹ / D)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨A, hAS, hAball, hAU⟩ :=
    exists_starAlgebra_adjoin_sot_approx hQ_adj zero_lt_one hQ_norm v M (half_pos hη_pos)
  let V : ℝ := ∑ m ∈ Finset.range M, ‖v m‖ + 1
  have hV_pos : 0 < V := by
    linarith [Finset.sum_nonneg (s := Finset.range M) (f := fun k ↦ ‖v k‖)
      fun _ _ ↦ norm_nonneg _]
  let δ := min 1 ((η / 2) / V)
  obtain ⟨a, ha⟩ := fiberOp_norm_approx_starSubalgebra' hgood hAS (show 0 < δ by positivity)
  refine ⟨a, fun f ↦ ?_, fun m hm ↦ ?_⟩
  · have ha_norm : ‖fiberOp sk x hgood a‖ ≤ 2 := by
      have h1 : ‖fiberOp sk x hgood a‖ ≤ ‖A‖ + ‖fiberOp sk x hgood a - A‖ :=
        norm_le_norm_add_norm_sub' _ _
      have h2 : ‖fiberOp sk x hgood a - A‖ ≤ 1 := ha.le.trans (min_le_left _ _)
      linarith
    have hact : (gramForm (fiberKernel sk x)
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re =
        ‖fiberOp sk x hgood a (fiberSpanVec sk x (ratToComplexFinsupp f))‖ ^ 2 := by
      rw [fiberOp_apply_spanVec hgood a]
      exact (norm_sq_fiberSpanMap hgood _).symm
    rw [hact]
    have hself : (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
        (ratToComplexFinsupp f)).re =
        ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ ^ 2 :=
      (norm_sq_fiberSpanMap hgood _).symm
    rw [hself]
    have hle := (fiberOp sk x hgood a).le_opNorm (fiberSpanVec sk x (ratToComplexFinsupp f))
    have hle2 : ‖fiberOp sk x hgood a (fiberSpanVec sk x (ratToComplexFinsupp f))‖ ≤
        2 * ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ :=
      hle.trans (mul_le_mul_of_nonneg_right ha_norm (norm_nonneg _))
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hle2 2).trans_eq (mul_pow _ _ 2)
    simpa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
  · have hA_m : ‖A (v m) - Q (v m)‖ < η / 2 := hAU m hm
    have ha_m : ‖fiberOp sk x hgood a (v m) - A (v m)‖ < η / 2 := by
      have hv_le : ‖v m‖ < V := by
        have h1 : ‖v m‖ ≤ ∑ k ∈ Finset.range M, ‖v k‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)
        dsimp only [V]; linarith
      have hd_lt : ‖fiberOp sk x hgood a - A‖ < (η / 2) / V := ha.trans_le (min_le_right _ _)
      calc ‖fiberOp sk x hgood a (v m) - A (v m)‖
          = ‖(fiberOp sk x hgood a - A) (v m)‖ := rfl
        _ ≤ ‖fiberOp sk x hgood a - A‖ * ‖v m‖ :=
            (fiberOp sk x hgood a - A).le_opNorm (v m)
        _ ≤ ‖fiberOp sk x hgood a - A‖ * V :=
            mul_le_mul_of_nonneg_left hv_le.le (norm_nonneg _)
        _ < ((η / 2) / V) * V := mul_lt_mul_of_pos_right hd_lt hV_pos
        _ = η / 2 := div_mul_cancel₀ _ hV_pos.ne'
    have hdist_m : ‖fiberOp sk x hgood a (v m) - Q (v m)‖ < η := by
      calc ‖fiberOp sk x hgood a (v m) - Q (v m)‖
          = ‖(fiberOp sk x hgood a (v m) - A (v m)) + (A (v m) - Q (v m))‖ := by congr 1; abel
        _ ≤ ‖fiberOp sk x hgood a (v m) - A (v m)‖ + ‖A (v m) - Q (v m)‖ := norm_add_le _ _
        _ < η / 2 + η / 2 := add_lt_add ha_m hA_m
        _ = η := add_halves η
    have hsq : ‖fiberOp sk x hgood a (v m) - Q (v m)‖ ^ 2 < (res + 1 : ℝ)⁻¹ := by
      have h1 : ‖fiberOp sk x hgood a (v m) - Q (v m)‖ ^ 2 < η ^ 2 :=
        pow_lt_pow_left₀ hdist_m (norm_nonneg _) two_ne_zero
      have hη2 : η ^ 2 = (res + 1 : ℝ)⁻¹ / D := Real.sq_sqrt (by positivity)
      have hD1 : 1 ≤ D := by
        dsimp only [D]
        linarith [Finset.sum_nonneg (s := Finset.range M)
          (f := fun k ↦ ‖v k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)]
      exact h1.trans_le (hη2.symm ▸ div_le_self (by positivity) hD1)
    have hnorm_id : ‖fiberOp sk x hgood a (v m) - Q (v m)‖ ^ 2 =
        (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re -
          2 * (matEntry c n r i j m (sk.actIdx a m)).re +
          (matEntry c n r j j m m).re := by
      have heq_in :
          (‖fiberOp sk x hgood a (v m) - Q (v m)‖ ^ 2 : ℝ) =
            (⟪fiberOp sk x hgood a (v m) - Q (v m),
              fiberOp sk x hgood a (v m) - Q (v m)⟫_ℂ).re := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ)
          (fiberOp sk x hgood a (v m) - Q (v m))).symm
      rw [heq_in, inner_sub_left, inner_sub_right, inner_sub_right]
      have h11 : (⟪fiberOp sk x hgood a (v m), fiberOp sk x hgood a (v m)⟫_ℂ).re =
          (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re := by
        dsimp only [v]
        rw [fiberOp_apply_single hgood a m, inner_fiberSpanVec_eq_kernel hgood]
      have h22 : (⟪Q (v m), Q (v m)⟫_ℂ).re = (matEntry c n r j j m m).re := by
        have hqq : ⟪Q (v m), Q (v m)⟫_ℂ = matEntry c n r j j m m := by
          calc ⟪Q (v m), Q (v m)⟫_ℂ
              = ⟪v m, (star Q * Q) (v m)⟫_ℂ := by
                rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
                  ContinuousLinearMap.adjoint_inner_right]
            _ = ⟪v m, (sys n).e r j j (v m)⟫_ℂ := by
                dsimp only [Q]
                rw [(sys n).hstar r i j r.isLt hi hj,
                  (sys n).hmul r r j i i j r.isLt r.isLt hj hi hi hj]
                simp
            _ = ⟪(sys n).e r j j (v m), v m⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_left,
                  ← ContinuousLinearMap.star_eq_adjoint, (sys n).hstar r j j r.isLt hj hj]
            _ = matEntry c n r j j m m := by
                dsimp only [v]; rw [hcMat]; simp only [r.isLt, hj, and_self, ↓reduceIte]
        rw [hqq]
      have h12 : (⟪fiberOp sk x hgood a (v m), Q (v m)⟫_ℂ).re =
          (matEntry c n r i j m (sk.actIdx a m)).re := by
        rw [← inner_conj_symm, Complex.conj_re]
        dsimp only [v, Q]
        rw [fiberOp_apply_single hgood a m, hcMat]
        simp only [r.isLt, hi, hj, and_self, ↓reduceIte]
      have h21 : (⟪Q (v m), fiberOp sk x hgood a (v m)⟫_ℂ).re =
          (matEntry c n r i j m (sk.actIdx a m)).re := by
        dsimp only [v, Q]
        rw [fiberOp_apply_single hgood a m, hcMat]
        simp only [r.isLt, hi, hj, and_self, ↓reduceIte]
      simp only [Complex.sub_re, h11, h12, h21, h22]; ring
    rwa [← hnorm_id]

/-- Every nontrivial AFD good fiber admits a Borel-coded adapted matrix-unit tower matrix. -/
lemma exists_isFiberAFDTowerMatrix (sk : CountableSkeleton H N) {x : CantorSpace}
    (hgood : GoodFiber sk x) [Nontrivial (fiberSubspace sk x)]
    (hafd : (fiberAlg (sk := sk) x).IsAFD) :
    ∃ c : ℕ → ℕ → ℂ, IsFiberAFDTowerMatrix sk x c := by
  obtain ⟨F, hmono, hfin, hadj⟩ := hafd
  obtain ⟨sys, incl, hincl⟩ := exists_adapted_matrixUnit_tower F hmono hfin
  have hcR := towerMatrixCode_codeR sk x sys incl
  have hcD := towerMatrixCode_codeD sk x sys incl
  have hcIncl := towerMatrixCode_codeIncl sk x sys incl
  have hcMat := matEntry_towerMatrixCode sk x sys incl
  refine ⟨towerMatrixCode sk x sys incl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; exact ⟨(sys n).R, (sys n).hR, hcR n⟩
  · intro n r; refine ⟨if r < (sys n).R then (sys n).d r else 1, ?_, hcD n r⟩
    split_ifs with hr
    · exact (sys n).hd r hr
    · exact le_rfl
  · intro n r i j s a b
    rw [hcIncl]
    split_ifs <;> simp
  · exact fiberTower_cond4 hgood sys _ hcMat
  · exact fiberTower_cond5 sys _ hcMat
  · exact fiberTower_cond6 hgood sys _ hcR hcD hcMat
  · exact fiberTower_cond7 hgood sys _ hcR hcD hcMat
  · exact fiberTower_cond8 sys incl hincl _ hcR hcD hcIncl hcMat
  · exact fiberTower_cond9 hgood F hadj sys _ hcR hcD hcMat
  · exact fiberTower_cond10 hgood F hmono hadj sys _ hcR hcD hcMat

end FiberTowerExist

end VonNeumannAlgebra
