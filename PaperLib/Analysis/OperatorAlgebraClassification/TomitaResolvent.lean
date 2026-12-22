module

public import PaperLib.Analysis.OperatorAlgebraClassification.TomitaSubspace

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Sakai Radon–Nikodym Theorem and Bounded Lyapunov Identity

This module implements Sakai's Radon–Nikodym theorem at $\lambda = 1$ and the bounded-operator
Lyapunov matching identity for a concrete von Neumann algebra `M : VonNeumannAlgebra H` with a
cyclic and separating vector `Ω : H`.

## Main declarations

- `VonNeumannAlgebra.sakai_radon_nikodym_unit`: for $0 \le x' \le 1$ in $M'$, existence of
  $0 \le a \le 1$ in $M$ satisfying $\langle\Omega, y x'\Omega\rangle = \frac{1}{2}(\langle\Omega,
  ay\Omega\rangle + \langle\Omega, ya\Omega\rangle)$ for all $y \in M$.
- `VonNeumannAlgebra.exists_sakai_element`, `VonNeumannAlgebra.sakaiMap`: canonical star-preserving
  map $\Phi : M' \to M$ with $\Phi(x')\Omega = R(x'\Omega)$ and its membership, evaluation,
  symmetric bilinear identity, and star-preservation API (`sakaiMap_mem`, `sakaiMap_apply_vec`,
  `sakaiMap_identity`, `sakaiMap_star`).
- `VonNeumannAlgebra.tomita_lyapunov_identity`: $(2 - R)\big(\tfrac{1}{2}\Phi(x')\big)R +
  R\big(\tfrac{1}{2}\Phi(x')\big)(2 - R) = |T|(J x'^* J)|T|$.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace InnerProduct Topology
open Filter Metric TauCeti

namespace VonNeumannAlgebra

section SakaiRadonNikodym

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isCompact_unitInterval_wot (M : VonNeumannAlgebra H) :
    IsCompact (ContinuousLinearMapWOT.ofCLM ''
      {a : H →L[ℂ] H | a ∈ M ∧ (0 : H →L[ℂ] H) ≤ a ∧ a ≤ 1}) := by
  have hsub : ContinuousLinearMapWOT.ofCLM ''
      {a : H →L[ℂ] H | a ∈ M ∧ (0 : H →L[ℂ] H) ≤ a ∧ a ≤ 1} ⊆
      ContinuousLinearMapWOT.ofCLM '' ((M : Set (H →L[ℂ] H)) ∩ closedBall 0 1) := by
    rintro _ ⟨a, ⟨haM, ha0, ha1⟩, rfl⟩
    refine ⟨a, ⟨haM, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg ha1 ha0).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp)
  have hclosed_nonneg :
      IsClosed (ContinuousLinearMapWOT.ofCLM '' {a : H →L[ℂ] H | 0 ≤ a}) := by
    have heq : ContinuousLinearMapWOT.ofCLM '' {a : H →L[ℂ] H | 0 ≤ a} =
        ⋂ x : H, {A : H →WOT[ℂ] H | 0 ≤ ⟪x, ContinuousLinearMapWOT.toCLM A x⟫_ℂ} := by
      ext A
      simp only [Set.mem_image, Set.mem_iInter]
      constructor
      · rintro ⟨a, ha, rfl⟩ x
        have h := ((ContinuousLinearMap.isPositive_iff_complex a).mp
          (ContinuousLinearMap.nonneg_iff_isPositive.mp ha)) x
        have hsym : ⟪x, a x⟫_ℂ = ⟪a x, x⟫_ℂ := by
          rw [← inner_conj_symm, ← h.1]; simp
        change 0 ≤ ⟪x, (ContinuousLinearMapWOT.ofCLM a).toCLM x⟫_ℂ
        rw [ContinuousLinearMapWOT.toCLM_ofCLM, hsym, Complex.nonneg_iff]
        exact ⟨h.2, by rw [← h.1]; simp⟩
      · intro h
        refine ⟨ContinuousLinearMapWOT.toCLM A, ?_, ContinuousLinearMapWOT.ofCLM_toCLM A⟩
        change (0 : H →L[ℂ] H) ≤ ContinuousLinearMapWOT.toCLM A
        rw [ContinuousLinearMap.nonneg_iff_isPositive,
          ContinuousLinearMap.isPositive_iff_complex]
        intro x
        have hx := Complex.nonneg_iff.mp (h x)
        have hre : (RCLike.re ⟪x, ContinuousLinearMapWOT.toCLM A x⟫_ℂ : ℂ) =
            ⟪x, ContinuousLinearMapWOT.toCLM A x⟫_ℂ :=
          Complex.ext (by simp) (by simp [hx.2])
        have hsym : ⟪ContinuousLinearMapWOT.toCLM A x, x⟫_ℂ =
            ⟪x, ContinuousLinearMapWOT.toCLM A x⟫_ℂ := by
          rw [← inner_conj_symm, ← hre]; simp
        rw [hsym]
        exact ⟨hre, hx.1⟩
    rw [heq]
    refine isClosed_iInter fun x ↦ ?_
    have hisClosed : IsClosed (Set.Ici (0 : ℂ)) := by
      have h0 : Set.Ici (0 : ℂ) = {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
        ext z; simp [Complex.nonneg_iff, eq_comm]
      rw [h0]
      exact (isClosed_Ici.preimage Complex.continuous_re).inter
        (isClosed_singleton.preimage Complex.continuous_im)
    exact hisClosed.preimage (ContinuousLinearMapWOT.continuous_inner_apply continuous_id x x)
  have hclosed_le1 : IsClosed (ContinuousLinearMapWOT.ofCLM '' {a : H →L[ℂ] H | a ≤ 1}) := by
    have heq : ContinuousLinearMapWOT.ofCLM '' {a : H →L[ℂ] H | a ≤ 1} =
        (fun A : H →WOT[ℂ] H ↦ ContinuousLinearMapWOT.ofCLM 1 - A) ⁻¹'
          (ContinuousLinearMapWOT.ofCLM '' {b : H →L[ℂ] H | 0 ≤ b}) := by
      ext A
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨1 - a, ?_, by simp [ContinuousLinearMapWOT.ofCLM_sub]⟩
        exact sub_nonneg.mpr (show a ≤ 1 from ha)
      · rintro ⟨b, hb, hEq⟩
        refine ⟨1 - b, ?_, ?_⟩
        · exact sub_le_self (1 : H →L[ℂ] H) hb
        rw [ContinuousLinearMapWOT.ofCLM_sub, hEq, sub_sub_cancel]
    rw [heq]
    exact hclosed_nonneg.preimage (continuous_const.sub continuous_id)
  have hclosed_all : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      {a : H →L[ℂ] H | a ∈ M ∧ (0 : H →L[ℂ] H) ≤ a ∧ a ≤ 1}) := by
    have heq : ContinuousLinearMapWOT.ofCLM ''
        {a : H →L[ℂ] H | a ∈ M ∧ (0 : H →L[ℂ] H) ≤ a ∧ a ≤ 1} =
        (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H))) ∩
          (ContinuousLinearMapWOT.ofCLM '' {a : H →L[ℂ] H | 0 ≤ a}) ∩
          (ContinuousLinearMapWOT.ofCLM '' {a : H →L[ℂ] H | a ≤ 1}) := by
      ext A
      simp only [Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨a, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨⟨⟨a, h1, rfl⟩, ⟨a, h2, rfl⟩⟩, ⟨a, h3, rfl⟩⟩
      · rintro ⟨⟨⟨a, h1, rfl⟩, ⟨b, h2, hba⟩⟩, ⟨c, h3, hca⟩⟩
        rw [ContinuousLinearMapWOT.ofCLM_injective hba] at h2
        rw [ContinuousLinearMapWOT.ofCLM_injective hca] at h3
        exact ⟨a, ⟨h1, h2, h3⟩, rfl⟩
    rw [heq]
    exact (M.isClosed_image_ofCLM.inter hclosed_nonneg).inter hclosed_le1
  exact (M.isCompact_image_ofCLM_inter_closedBall 0 1).of_isClosed_subset hclosed_all hsub

/-- **Sakai's Radon–Nikodym theorem at $\lambda = 1$:** for every $x' \in M'$ with
$0 \le x' \le 1$, there exists $a \in M$ with $0 \le a \le 1$ such that
$\langle \Omega, y x'\Omega\rangle = \frac{1}{2}(\langle \Omega, a y \Omega\rangle +
\langle \Omega, y a \Omega\rangle)$ for all $y \in M$. -/
theorem sakai_radon_nikodym_unit {M : VonNeumannAlgebra H} (Ω : H)
    {x' : H →L[ℂ] H} (hx'M : x' ∈ M.commutant) (hx'0 : 0 ≤ x') (hx'1 : x' ≤ 1) :
    ∃ a ∈ M, (0 : H →L[ℂ] H) ≤ a ∧ a ≤ 1 ∧
      ∀ y ∈ M, ⟪Ω, (y * x') Ω⟫_ℂ =
        (2⁻¹ : ℂ) * (⟪Ω, (a * y) Ω⟫_ℂ + ⟪Ω, (y * a) Ω⟫_ℂ) := by
  let C : Set (H →L[ℂ] H) :=
    {a : H →L[ℂ] H | a ∈ M ∧ (0 : H →L[ℂ] H) ≤ a ∧ a ≤ 1}
  let CWOT : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' C
  have hCWOT_comp : IsCompact CWOT := isCompact_unitInterval_wot M
  let Msa := {y : H →L[ℂ] H // y ∈ M ∧ IsSelfAdjoint y}
  have hC_convex : Convex ℝ C := by
    rintro a ⟨haM, ha0, ha1⟩ b ⟨hbM, hb0, hb1⟩ s t hs ht hst
    refine ⟨?_, ?_, ?_⟩
    · rw [← algebraMap_smul ℂ s, ← algebraMap_smul ℂ t]
      exact add_mem (SMulMemClass.smul_mem _ haM) (SMulMemClass.smul_mem _ hbM)
    · exact add_nonneg (smul_nonneg hs ha0) (smul_nonneg ht hb0)
    · calc s • a + t • b ≤ s • (1 : H →L[ℂ] H) + t • (1 : H →L[ℂ] H) :=
            add_le_add (smul_le_smul_of_nonneg_left ha1 hs)
              (smul_le_smul_of_nonneg_left hb1 ht)
        _ = (s + t) • (1 : H →L[ℂ] H) := (add_smul s t 1).symm
        _ = 1 := by rw [hst, one_smul]
  have hfin (F : Finset Msa) :
      (CWOT ∩ {A : H →WOT[ℂ] H | ∀ y ∈ F,
        (⟪Ω, (ContinuousLinearMapWOT.toCLM A * y.val) Ω⟫_ℂ).re =
          (⟪Ω, (y.val * x') Ω⟫_ℂ).re}).Nonempty := by
    let E := EuclideanSpace ℝ F
    let ψ : (H →WOT[ℂ] H) → E := fun A ↦
      WithLp.toLp 2 (fun y : F ↦ (⟪Ω, ContinuousLinearMapWOT.toCLM A (y.val.val Ω)⟫_ℂ).re)
    let v : E := WithLp.toLp 2 (fun y : F ↦ (⟪Ω, (y.val.val * x') Ω⟫_ℂ).re)
    have hψ_cont : Continuous ψ := by
      refine (PiLp.continuous_toLp 2 (fun _ : F ↦ ℝ)).comp (continuous_pi fun y ↦ ?_)
      exact Complex.continuous_re.comp
        (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (y.val.val Ω) Ω)
    have hK_comp : IsCompact (ψ '' CWOT) := hCWOT_comp.image hψ_cont
    have hK_conv : Convex ℝ (ψ '' CWOT) := by
      rintro _ ⟨_, ⟨a, haC, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hbC, rfl⟩, rfl⟩ s t hs ht hst
      refine ⟨ContinuousLinearMapWOT.ofCLM (s • a + t • b),
        ⟨s • a + t • b, hC_convex haC hbC hs ht hst, rfl⟩, ?_⟩
      ext y
      change (⟪Ω, (s • a + t • b) (y.val.val Ω)⟫_ℂ).re =
        s * (⟪Ω, a (y.val.val Ω)⟫_ℂ).re + t * (⟪Ω, b (y.val.val Ω)⟫_ℂ).re
      rw [add_apply, smul_apply, smul_apply, ← algebraMap_smul ℂ s, ← algebraMap_smul ℂ t,
        inner_add_right, inner_smul_right, inner_smul_right]
      simp
    by_contra hnot
    have hv_not : v ∉ ψ '' CWOT := by
      rintro ⟨A, hAC, hAv⟩
      refine hnot ⟨A, hAC, fun y hy ↦ ?_⟩
      have hcoord := congrArg (fun u : E ↦ u.ofLp ⟨y, hy⟩) hAv
      simpa [ψ, v, mul_apply_eq_comp] using hcoord
    obtain ⟨f, u, hlt_K, hlt_v⟩ :=
      geometric_hahn_banach_closed_point hK_conv hK_comp.isClosed hv_not
    let c : E := (InnerProductSpace.toDual ℝ E).symm f
    have hf_eq (w : E) : f w = ∑ y : F, c.ofLp y * w.ofLp y := by
      have h1 : f w = ⟪c, w⟫_ℝ := by
        simp [c]
      rw [h1, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [mul_comm]
    let Y : H →L[ℂ] H := ∑ y : F, (c.ofLp y : ℂ) • y.val.val
    have hYM : Y ∈ M := sum_mem fun y _ ↦ SMulMemClass.smul_mem _ y.val.property.1
    have hYsa : IsSelfAdjoint Y := by
      rw [IsSelfAdjoint, star_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [star_smul, RCLike.star_def, Complex.conj_ofReal, y.val.property.2.star_eq]
    have hstrict : ∀ a ∈ C, (⟪Ω, (a * Y) Ω⟫_ℂ).re < (⟪Ω, (Y * x') Ω⟫_ℂ).re := by
      intro a haC
      have h1 : f (ψ (ContinuousLinearMapWOT.ofCLM a)) < f v :=
        (hlt_K _ ⟨ContinuousLinearMapWOT.ofCLM a, ⟨a, haC, rfl⟩, rfl⟩).trans hlt_v
      rw [hf_eq, hf_eq] at h1
      have hL : (∑ y : F, c.ofLp y * (ψ (ContinuousLinearMapWOT.ofCLM a)).ofLp y) =
          (⟪Ω, (a * Y) Ω⟫_ℂ).re := by
        simp only [Y, Finset.mul_sum, mul_smul_comm, sum_apply, smul_apply, inner_sum,
          inner_smul_right, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rfl
      have hR : (∑ y : F, c.ofLp y * v.ofLp y) = (⟪Ω, (Y * x') Ω⟫_ℂ).re := by
        simp only [Y, Finset.sum_mul, smul_mul_assoc, sum_apply, smul_apply, inner_sum,
          inner_smul_right, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rfl
      rwa [hL, hR] at h1
    let Ypos : H →L[ℂ] H := cfc (fun r : ℝ ↦ max r 0) Y
    let Yneg : H →L[ℂ] H := cfc (fun r : ℝ ↦ max (-r) 0) Y
    have hYpos_M : Ypos ∈ M := M.cfc_mem _ hYM
    have hYneg_M : Yneg ∈ M := M.cfc_mem _ hYM
    have hYpos_nn : 0 ≤ Ypos := cfc_nonneg fun r _ ↦ le_max_right r 0
    have hYneg_nn : 0 ≤ Yneg := cfc_nonneg fun r _ ↦ le_max_right (-r) 0
    have hY_eq : Ypos - Yneg = Y := by
      rw [← cfc_sub (fun r : ℝ ↦ max r 0) (fun r : ℝ ↦ max (-r) 0) Y]
      have hfun : (fun r : ℝ ↦ max r 0 - max (-r) 0) = fun r : ℝ ↦ r := by
        ext r; rcases le_total 0 r with h | h <;> simp [h]
      rw [hfun, cfc_id' ℝ Y]
    have hYpos_Yneg : Ypos * Yneg = 0 := by
      rw [← cfc_mul (fun r : ℝ ↦ max r 0) (fun r : ℝ ↦ max (-r) 0) Y]
      have hfun : (fun r : ℝ ↦ max r 0 * max (-r) 0) = fun _ ↦ (0 : ℝ) := by
        ext r; rcases le_total 0 r with h | h <;> simp [h]
      rw [hfun, cfc_const (0 : ℝ) Y]; simp
    let e : H →L[ℂ] H := Ypos.range.topologicalClosure.starProjection
    have he_M : e ∈ M := M.starProjection_topologicalClosure_range_mem hYpos_M
    have he_nn : 0 ≤ e :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (isPositive_starProjection Ypos.range.topologicalClosure)
    have he_le1 : e ≤ 1 := by
      rw [← sub_nonneg]
      have hEq : (1 : H →L[ℂ] H) - e = (Ypos.range.topologicalClosure)ᗮ.starProjection := by
        ext w
        have h := Submodule.starProjection_add_starProjection_orthogonal
          (K := Ypos.range.topologicalClosure) w
        exact (eq_sub_of_add_eq' h).symm
      rw [hEq]
      exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (isPositive_starProjection (Ypos.range.topologicalClosure)ᗮ)
    have he_Ypos : e * Ypos = Ypos := by
      ext w
      exact Submodule.starProjection_eq_self_iff.mpr
        (Submodule.le_topologicalClosure _ ⟨w, rfl⟩)
    have he_Yneg : e * Yneg = 0 := by
      ext w
      rw [mul_apply_eq_comp, zero_apply]
      rw [Submodule.starProjection_apply_eq_zero_iff Ypos.range.topologicalClosure,
        Submodule.mem_orthogonal]
      intro z hz
      have hcl : (Ypos.range.topologicalClosure : Set H) ⊆ {u : H | ⟪u, Yneg w⟫_ℂ = 0} := by
        rw [Submodule.topologicalClosure_coe]
        refine closure_minimal ?_
          (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
        rintro _ ⟨u, rfl⟩
        have hYpos_sa : IsSelfAdjoint Ypos :=
          (ContinuousLinearMap.nonneg_iff_isPositive.mp hYpos_nn).isSelfAdjoint
        change ⟪Ypos u, Yneg w⟫_ℂ = 0
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          hYpos_sa.star_eq, ← mul_apply_eq_comp, hYpos_Yneg, zero_apply, inner_zero_right]
      exact hcl hz
    have heY : e * Y = Ypos := by rw [← hY_eq, mul_sub, he_Ypos, he_Yneg, sub_zero]
    have hmul_comm_nn : ∀ {A B : H →L[ℂ] H},
        A ∈ M → 0 ≤ A → B ∈ M.commutant → 0 ≤ B →
        0 ≤ (⟪Ω, (A * B) Ω⟫_ℂ).re := by
      intro A B hAM hA0 hBM' hB0
      have hAsa : IsSelfAdjoint A :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hA0).isSelfAdjoint
      let R := cfc Real.sqrt A
      have hRM : R ∈ M := M.cfc_mem Real.sqrt hAM
      have hRsa : IsSelfAdjoint R :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).isSelfAdjoint
      have hR2 : R * R = A := by
        rw [← cfc_mul Real.sqrt Real.sqrt A Real.continuous_sqrt.continuousOn
          Real.continuous_sqrt.continuousOn]
        have hEq : cfc (fun r : ℝ ↦ Real.sqrt r * Real.sqrt r) A = cfc (fun r : ℝ ↦ r) A :=
          cfc_congr fun r hr ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA0 hr)
        rw [hEq, cfc_id' ℝ A]
      have hcomm : R * B = B * R := mem_commutant_iff.mp hBM' R hRM
      have heq : ⟪Ω, (A * B) Ω⟫_ℂ = ⟪R Ω, B (R Ω)⟫_ℂ := by
        rw [← hR2, mul_assoc, hcomm, ← mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hRsa.star_eq]
      rw [heq]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hB0).re_inner_nonneg_right (R Ω)
    have h1 : 0 ≤ (⟪Ω, (Yneg * x') Ω⟫_ℂ).re := hmul_comm_nn hYneg_M hYneg_nn hx'M hx'0
    have h2 : 0 ≤ (⟪Ω, (Ypos * (1 - x')) Ω⟫_ℂ).re :=
      hmul_comm_nn hYpos_M hYpos_nn (sub_mem M.commutant.one_mem hx'M) (sub_nonneg.mpr hx'1)
    have hdiff : (⟪Ω, (e * Y) Ω⟫_ℂ).re - (⟪Ω, (Y * x') Ω⟫_ℂ).re =
        (⟪Ω, (Ypos * (1 - x')) Ω⟫_ℂ).re + (⟪Ω, (Yneg * x') Ω⟫_ℂ).re := by
      rw [heY, ← hY_eq, sub_mul, mul_sub, mul_one]
      simp only [sub_apply, inner_sub_right, Complex.sub_re]
      ring
    have hge : (⟪Ω, (Y * x') Ω⟫_ℂ).re ≤ (⟪Ω, (e * Y) Ω⟫_ℂ).re := by linarith
    exact not_lt.mpr hge (hstrict e ⟨he_M, he_nn, he_le1⟩)
  let Kset (F : Finset Msa) : Set (H →WOT[ℂ] H) :=
    CWOT ∩ {A : H →WOT[ℂ] H | ∀ y ∈ F,
      (⟪Ω, (ContinuousLinearMapWOT.toCLM A * y.val) Ω⟫_ℂ).re =
        (⟪Ω, (y.val * x') Ω⟫_ℂ).re}
  have hKset_closed (F : Finset Msa) : IsClosed (Kset F) := by
    refine hCWOT_comp.isClosed.inter ?_
    have heq : {A : H →WOT[ℂ] H | ∀ y ∈ F,
        (⟪Ω, (ContinuousLinearMapWOT.toCLM A * y.val) Ω⟫_ℂ).re =
          (⟪Ω, (y.val * x') Ω⟫_ℂ).re} =
        ⋂ y ∈ F, {A : H →WOT[ℂ] H |
          (⟪Ω, ContinuousLinearMapWOT.toCLM A (y.val Ω)⟫_ℂ).re =
            (⟪Ω, (y.val * x') Ω⟫_ℂ).re} := by
      ext A; simp [mul_apply_eq_comp]
    rw [heq]
    refine isClosed_biInter fun y _ ↦ isClosed_eq ?_ continuous_const
    exact Complex.continuous_re.comp
      (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (y.val Ω) Ω)
  have hKset_dir : Directed (· ⊇ ·) Kset := fun F₁ F₂ ↦ by
    classical
    refine ⟨F₁ ∪ F₂,
      fun A hA ↦ ⟨hA.1, fun y hy ↦ hA.2 y (Finset.mem_union_left F₂ hy)⟩,
      fun A hA ↦ ⟨hA.1, fun y hy ↦ hA.2 y (Finset.mem_union_right F₁ hy)⟩⟩
  obtain ⟨A, hA⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Kset hKset_dir hfin
    (fun F ↦ hCWOT_comp.of_isClosed_subset (hKset_closed F) Set.inter_subset_left)
    hKset_closed
  have hA_mem : A ∈ CWOT := (Set.mem_iInter.mp hA ∅).1
  obtain ⟨a, ⟨haM, ha0, ha1⟩, rfl⟩ := hA_mem
  refine ⟨a, haM, ha0, ha1, fun y hy ↦ ?_⟩
  have hsa_eq (z : H →L[ℂ] H) (hzM : z ∈ M) (hzsa : IsSelfAdjoint z) :
      ⟪Ω, (z * x') Ω⟫_ℂ =
        (2⁻¹ : ℂ) * (⟪Ω, (a * z) Ω⟫_ℂ + ⟪Ω, (z * a) Ω⟫_ℂ) := by
    have hre : (⟪Ω, (a * z) Ω⟫_ℂ).re = (⟪Ω, (z * x') Ω⟫_ℂ).re := by
      have hmem := (Set.mem_iInter.mp hA {⟨z, hzM, hzsa⟩}).2
        ⟨z, hzM, hzsa⟩ (Finset.mem_singleton_self _)
      simpa using hmem
    have hzx'_sa : IsSelfAdjoint (z * x') := by
      have hx'sa : IsSelfAdjoint x' :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hx'0).isSelfAdjoint
      rw [IsSelfAdjoint, star_mul, hzsa.star_eq, hx'sa.star_eq]
      exact (mem_commutant_iff.mp hx'M z hzM).symm
    have hzx'_im : (⟪Ω, (z * x') Ω⟫_ℂ).im = 0 := by
      have hconj : starRingEnd ℂ ⟪Ω, (z * x') Ω⟫_ℂ = ⟪Ω, (z * x') Ω⟫_ℂ := by
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hzx'_sa.star_eq]
      have := congrArg Complex.im hconj
      simp only [Complex.conj_im] at this
      linarith
    have haz_conj : starRingEnd ℂ ⟪Ω, (a * z) Ω⟫_ℂ = ⟪Ω, (z * a) Ω⟫_ℂ := by
      have hasa : IsSelfAdjoint a :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp ha0).isSelfAdjoint
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, star_mul, hasa.star_eq, hzsa.star_eq]
    have hadd : ⟪Ω, (a * z) Ω⟫_ℂ + ⟪Ω, (z * a) Ω⟫_ℂ =
        ((2 : ℂ) * ((⟪Ω, (a * z) Ω⟫_ℂ).re : ℂ)) := by
      rw [← haz_conj]; apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat] <;> ring
    rw [hadd, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul, hre]
    exact Complex.ext (by simp) (by simpa [mul_apply_eq_comp] using hzx'_im)
  obtain ⟨y1, y2, h1M, h1sa, h2M, h2sa, hy_eq, -⟩ := exists_sa_decomp hy
  rw [hy_eq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_apply, smul_apply,
    inner_add_right, inner_smul_right, hsa_eq y1 h1M h1sa, hsa_eq y2 h2M h2sa]
  ring

/-- Existence of the linear Sakai map $\Phi : M' \to M$ satisfying $\Phi(x')\Omega = R(x'\Omega)$
and the symmetric bilinear identity. -/
theorem exists_sakai_element {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    {x' : H →L[ℂ] H} (hx'M : x' ∈ M.commutant) :
    ∃ a ∈ M, a Ω = opR M Ω (x' Ω) ∧
      ∀ y ∈ M, ⟪Ω, (y * x') Ω⟫_ℂ =
        (2⁻¹ : ℂ) * (⟪Ω, (a * y) Ω⟫_ℂ + ⟪Ω, (y * a) Ω⟫_ℂ) := by
  have hunit : ∀ z' ∈ M.commutant, (0 : H →L[ℂ] H) ≤ z' → z' ≤ 1 →
      ∃ a ∈ M, a Ω = opR M Ω (z' Ω) ∧
        ∀ y ∈ M, ⟪Ω, (y * z') Ω⟫_ℂ =
          (2⁻¹ : ℂ) * (⟪Ω, (a * y) Ω⟫_ℂ + ⟪Ω, (y * a) Ω⟫_ℂ) := by
    intro z' hz'M hz'0 hz'1
    obtain ⟨a, haM, ha0, -, hid⟩ := sakai_radon_nikodym_unit Ω hz'M hz'0 hz'1
    have hasa : IsSelfAdjoint a :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp ha0).isSelfAdjoint
    have hz'sa : IsSelfAdjoint z' :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hz'0).isSelfAdjoint
    have hP : projP M Ω (toRealify (z' Ω)) = toRealify (a Ω) := by
      refine Submodule.eq_starProjection_of_mem_orthogonal
        (apply_mem_saSubspace haM hasa) ?_
      rw [mem_orthogonal_saSubspace_iff]
      intro y hy hysa
      have h1 := hid y hy
      have hconj : starRingEnd ℂ ⟪Ω, (a * y) Ω⟫_ℂ = ⟪Ω, (y * a) Ω⟫_ℂ := by
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, star_mul, hasa.star_eq, hysa.star_eq]
      have hre_ay : (⟪Ω, (y * z') Ω⟫_ℂ).re = (⟪Ω, (a * y) Ω⟫_ℂ).re := by
        rw [h1, ← hconj]
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re,
          Complex.conj_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat,
          Complex.im_ofNat, Complex.normSq_ofNat]
        ring
      have hL : (⟪y Ω, z' Ω⟫_ℂ).re = (⟪Ω, (y * z') Ω⟫_ℂ).re := by
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hysa.star_eq]
      have hR : (⟪y Ω, a Ω⟫_ℂ).re = (⟪Ω, (a * y) Ω⟫_ℂ).re := by
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, hasa.star_eq, ← inner_conj_symm,
          Complex.conj_re]
      change (⟪y Ω, z' Ω - a Ω⟫_ℂ).re = 0
      rw [inner_sub_right, Complex.sub_re, hL, hR, hre_ay, sub_self]
    have hQ : projQ M Ω (toRealify (z' Ω)) = 0 :=
      projQ_apply_eq_zero_of_commutant hcyc hz'M hz'sa
    have haΩ : a Ω = opR M Ω (z' Ω) := by
      change ofRealify (toRealify (a Ω)) =
        ofRealify (projP M Ω (toRealify (z' Ω)) + projQ M Ω (toRealify (z' Ω)))
      rw [hP, hQ, add_zero]
    exact ⟨a, haM, haΩ, hid⟩
  have hsa_ext : ∀ h' ∈ M.commutant, IsSelfAdjoint h' →
      ∃ a ∈ M, a Ω = opR M Ω (h' Ω) ∧
        ∀ y ∈ M, ⟪Ω, (y * h') Ω⟫_ℂ =
          (2⁻¹ : ℂ) * (⟪Ω, (a * y) Ω⟫_ℂ + ⟪Ω, (y * a) Ω⟫_ℂ) := by
    intro h' hh'M hh'sa
    let c : ℝ := ‖h'‖ + 1
    have hc_pos : 0 < c := by positivity
    let z' : H →L[ℂ] H := ((2 * c)⁻¹ : ℂ) • (h' + (c : ℂ) • 1)
    have hz'M : z' ∈ M.commutant :=
      SMulMemClass.smul_mem _ (add_mem hh'M (SMulMemClass.smul_mem _ M.commutant.one_mem))
    have hnorm_le : ∀ w : H, |((⟪w, h' w⟫_ℂ).re)| ≤ c * ‖w‖ ^ 2 := by
      intro w
      calc |(⟪w, h' w⟫_ℂ).re| ≤ ‖⟪w, h' w⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖w‖ * ‖h' w‖ := norm_inner_le_norm w (h' w)
        _ ≤ ‖w‖ * (‖h'‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (h'.le_opNorm w) (norm_nonneg w)
        _ = ‖h'‖ * ‖w‖ ^ 2 := by ring
        _ ≤ c * ‖w‖ ^ 2 := by gcongr; linarith
    have hz'sa : IsSelfAdjoint z' := by
      rw [IsSelfAdjoint, star_smul, star_add, star_smul, star_one, hh'sa.star_eq]
      simp only [RCLike.star_def, Complex.conj_ofReal, map_inv₀, map_mul, map_ofNat]
      rfl
    have hz'0 : 0 ≤ z' := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
      refine ⟨hz'sa, fun w ↦ ?_⟩
      rw [Complex.nonneg_iff]
      have h1 : -c * ‖w‖ ^ 2 ≤ (⟪w, h' w⟫_ℂ).re := by
        linarith [(abs_le.mp (hnorm_le w)).1]
      have hre : (⟪z' w, w⟫_ℂ).re =
          (2 * c)⁻¹ * ((⟪w, h' w⟫_ℂ).re + c * ‖w‖ ^ 2) := by
        have hsym : (⟪h' w, w⟫_ℂ).re = (⟪w, h' w⟫_ℂ).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        simp only [z', smul_apply, add_apply, one_apply_eq_self, inner_smul_left, inner_add_left,
          inner_self_eq_norm_sq_to_K]
        have h2 : (starRingEnd ℂ) ((2 * (c : ℂ))⁻¹) = ((2 * c)⁻¹ : ℝ) := by
          rw [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]; push_cast; rfl
        have h3 : (starRingEnd ℂ) (c : ℂ) = (c : ℝ) := Complex.conj_ofReal c
        rw [h2, h3, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, hsym]
        have hnw : (((‖w‖ : ℝ) : ℂ) ^ 2).re = ‖w‖ ^ 2 := by
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [show ((RCLike.ofReal ‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2 from hnw]
      refine ⟨?_, ?_⟩
      · rw [hre]; exact mul_nonneg (inv_nonneg.mpr (by positivity)) (by linarith)
      · have hconj : starRingEnd ℂ ⟪z' w, w⟫_ℂ = ⟪z' w, w⟫_ℂ := by
          rw [inner_conj_symm]
          exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hz'sa w w).symm
        have := congrArg Complex.im hconj
        simp only [Complex.conj_im] at this
        linarith
    have hz'1 : z' ≤ 1 := by
      rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
        ContinuousLinearMap.isPositive_iff']
      have h1sa : IsSelfAdjoint ((1 : H →L[ℂ] H) - z') :=
        (IsSelfAdjoint.one (H →L[ℂ] H)).sub hz'sa
      refine ⟨h1sa, fun w ↦ ?_⟩
      rw [Complex.nonneg_iff]
      have h1 : (⟪w, h' w⟫_ℂ).re ≤ c * ‖w‖ ^ 2 := (abs_le.mp (hnorm_le w)).2
      have hre : (⟪(1 - z') w, w⟫_ℂ).re =
          (2 * c)⁻¹ * (c * ‖w‖ ^ 2 - (⟪w, h' w⟫_ℂ).re) := by
        have hsym : (⟪h' w, w⟫_ℂ).re = (⟪w, h' w⟫_ℂ).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        simp only [z', sub_apply, one_apply_eq_self, smul_apply, add_apply, inner_sub_left,
          inner_smul_left, inner_add_left, inner_self_eq_norm_sq_to_K]
        have h2 : (starRingEnd ℂ) ((2 * (c : ℂ))⁻¹) = ((2 * c)⁻¹ : ℝ) := by
          rw [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]; push_cast; rfl
        have h3 : (starRingEnd ℂ) (c : ℂ) = (c : ℝ) := Complex.conj_ofReal c
        have hnw : (((‖w‖ : ℝ) : ℂ) ^ 2).re = ‖w‖ ^ 2 := by
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [h2, h3]
        simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re, hsym]
        rw [show ((RCLike.ofReal ‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2 from hnw]
        have hc0 : (2 * c : ℝ) ≠ 0 := by positivity
        field_simp [hc0]; ring
      refine ⟨?_, ?_⟩
      · rw [hre]; exact mul_nonneg (inv_nonneg.mpr (by positivity)) (by linarith)
      · have hconj : starRingEnd ℂ ⟪((1 : H →L[ℂ] H) - z') w, w⟫_ℂ =
            ⟪((1 : H →L[ℂ] H) - z') w, w⟫_ℂ := by
          rw [inner_conj_symm]
          exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h1sa w w).symm
        have := congrArg Complex.im hconj
        simp only [Complex.conj_im] at this
        linarith
    obtain ⟨b, hbM, hbΩ, hbid⟩ := hunit z' hz'M hz'0 hz'1
    let a : H →L[ℂ] H := ((2 * c) : ℂ) • b - (c : ℂ) • 1
    have haM : a ∈ M := sub_mem (SMulMemClass.smul_mem _ hbM) (SMulMemClass.smul_mem _ M.one_mem)
    have hRΩ : opR M Ω Ω = Ω := by
      have hP : projP M Ω (toRealify Ω) = toRealify Ω :=
        Submodule.starProjection_eq_self_iff.mpr (by
          simpa using apply_mem_saSubspace (M := M) (Ω := Ω) M.one_mem (IsSelfAdjoint.one _))
      have hQ : projQ M Ω (toRealify Ω) = 0 := by
        simpa using
          projQ_apply_eq_zero_of_commutant hcyc M.commutant.one_mem (IsSelfAdjoint.one _)
      change ofRealify (projP M Ω (toRealify Ω) + projQ M Ω (toRealify Ω)) = Ω
      rw [hP, hQ, add_zero]; rfl
    have hz'_eq : ((2 * c) : ℂ) • z' - (c : ℂ) • 1 = h' := by
      have hc0 : (2 * (c : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * c : ℝ) ≠ 0)
      simp only [z', smul_smul, mul_inv_cancel₀ hc0, one_smul, add_sub_cancel_right]
    refine ⟨a, haM, ?_, fun y hy ↦ ?_⟩
    · simp only [a, sub_apply, smul_apply, one_apply_eq_self, hbΩ]
      rw [show (c : ℂ) • Ω = opR M Ω ((c : ℂ) • Ω) by rw [map_smul, hRΩ],
        ← map_smul, ← map_sub]
      congr 1
      simpa [sub_apply, smul_apply, one_apply_eq_self] using
        congrArg (fun T : H →L[ℂ] H ↦ T Ω) hz'_eq
    · have h0 := hbid y hy
      have h1 := congrArg (fun u : ℂ ↦ ((2 * c) : ℂ) * u - (c : ℂ) * ⟪Ω, y Ω⟫_ℂ) h0
      have hL : ((2 * c) : ℂ) * ⟪Ω, (y * z') Ω⟫_ℂ - (c : ℂ) * ⟪Ω, y Ω⟫_ℂ =
          ⟪Ω, (y * h') Ω⟫_ℂ := by
        symm
        rw [← hz'_eq, mul_sub, mul_smul_comm ((2 * c) : ℂ) y z',
          mul_smul_comm (c : ℂ) y 1, mul_one]
        simp only [sub_apply, smul_apply, inner_sub_right, inner_smul_right]
      have hR : ((2 * c) : ℂ) *
              ((2⁻¹ : ℂ) * (⟪Ω, (b * y) Ω⟫_ℂ + ⟪Ω, (y * b) Ω⟫_ℂ)) -
            (c : ℂ) * ⟪Ω, y Ω⟫_ℂ =
          (2⁻¹ : ℂ) * (⟪Ω, (a * y) Ω⟫_ℂ + ⟪Ω, (y * a) Ω⟫_ℂ) := by
        simp only [a, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          sub_apply, smul_apply, inner_sub_right, inner_smul_right]
        ring
      rwa [hL, hR] at h1
  obtain ⟨x1, x2, h1M, h1sa, h2M, h2sa, hx'_eq, -⟩ := exists_sa_decomp hx'M
  obtain ⟨a1, ha1M, ha1Ω, hid1⟩ := hsa_ext x1 h1M h1sa
  obtain ⟨a2, ha2M, ha2Ω, hid2⟩ := hsa_ext x2 h2M h2sa
  refine ⟨a1 + Complex.I • a2,
    add_mem ha1M (SMulMemClass.smul_mem _ ha2M), ?_, fun y hy ↦ ?_⟩
  · rw [hx'_eq]
    simp only [add_apply, smul_apply, map_add, map_smul, ha1Ω, ha2Ω]
  · rw [hx'_eq]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, add_apply, smul_apply,
      inner_add_right, inner_smul_right, hid1 y hy, hid2 y hy]
    ring

/-- The canonical Sakai map $\Phi : M' \to M$ satisfying $\Phi(x')\Omega = R(x'\Omega)$ for every
$x' \in M'$. -/
def sakaiMap (M : VonNeumannAlgebra H) (Ω : H) (hcyc : M.IsCyclicVector Ω)
    (x' : H →L[ℂ] H) : H →L[ℂ] H :=
  by classical exact if h : x' ∈ M.commutant then (exists_sakai_element hcyc h).choose else 0

/-- The Sakai map sends every operator in the commutant `M'` into `M`. -/
theorem sakaiMap_mem {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    {x' : H →L[ℂ] H} (hx' : x' ∈ M.commutant) :
    sakaiMap M Ω hcyc x' ∈ M := by
  simp only [sakaiMap, hx', ↓reduceDIte]
  exact (exists_sakai_element hcyc hx').choose_spec.1

/-- On the cyclic vector `Ω`, the Sakai map satisfies $\Phi(x')\Omega = R(x'\Omega)$ for every
$x' \in M'$. -/
theorem sakaiMap_apply_vec {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    {x' : H →L[ℂ] H} (hx' : x' ∈ M.commutant) :
    sakaiMap M Ω hcyc x' Ω = opR M Ω (x' Ω) := by
  simp only [sakaiMap, hx', ↓reduceDIte]
  exact (exists_sakai_element hcyc hx').choose_spec.2.1

/-- Symmetric bilinear identity for `sakaiMap`: for all $x' \in M'$ and $y \in M$,
$\langle \Omega, y x'\Omega\rangle = \frac{1}{2}(\langle \Omega, \Phi(x') y \Omega\rangle +
\langle \Omega, y \Phi(x') \Omega\rangle)$. -/
theorem sakaiMap_identity {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    {x' : H →L[ℂ] H} (hx' : x' ∈ M.commutant) {y : H →L[ℂ] H} (hy : y ∈ M) :
    ⟪Ω, (y * x') Ω⟫_ℂ = (2⁻¹ : ℂ) *
      (⟪Ω, (sakaiMap M Ω hcyc x' * y) Ω⟫_ℂ +
        ⟪Ω, (y * sakaiMap M Ω hcyc x') Ω⟫_ℂ) := by
  simp only [sakaiMap, hx', ↓reduceDIte]
  exact (exists_sakai_element hcyc hx').choose_spec.2.2 y hy

/-- When `Ω` is cyclic and separating for `M`, the Sakai map is star-preserving on `M'`. -/
theorem sakaiMap_star {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    (hsep : M.IsSeparatingVector Ω) {x' : H →L[ℂ] H} (hx' : x' ∈ M.commutant) :
    sakaiMap M Ω hcyc (star x') = star (sakaiMap M Ω hcyc x') := by
  refine sub_eq_zero.mp (hsep (sub_mem (sakaiMap_mem hcyc (star_mem hx'))
    (star_mem (sakaiMap_mem hcyc hx'))) ?_)
  rw [sub_apply, sub_eq_zero, sakaiMap_apply_vec hcyc (star_mem hx')]
  have h1 : opT M Ω (toRealify (sakaiMap M Ω hcyc x' Ω)) =
      toRealify (((2 : H →L[ℂ] H) - opR M Ω) ((star (sakaiMap M Ω hcyc x')) Ω)) :=
    opT_apply_mem (sakaiMap_mem hcyc hx')
  rw [sakaiMap_apply_vec hcyc hx'] at h1
  have h2 : opT M Ω (toRealify (opR M Ω (x' Ω))) =
      toRealify (((2 : H →L[ℂ] H) - opR M Ω) (ofRealify (opT M Ω (toRealify (x' Ω))))) :=
    DFunLike.congr_fun (opT_comp_opR M Ω) (toRealify (x' Ω))
  have h3 : opT M Ω (toRealify (x' Ω)) = toRealify (opR M Ω ((star x') Ω)) :=
    opT_apply_mem_commutant hcyc hx'
  rw [h3] at h2
  have hEq : ((2 : H →L[ℂ] H) - opR M Ω) ((star (sakaiMap M Ω hcyc x')) Ω) =
      ((2 : H →L[ℂ] H) - opR M Ω) (opR M Ω ((star x') Ω)) :=
    congrArg ofRealify (h1.symm.trans h2)
  exact (two_sub_opR_injective hcyc hsep hEq).symm

/-- **Bounded-operator Lyapunov matching identity at $\lambda = 1$:** for every $x' \in M'$,
setting $x = \tfrac{1}{2}\Phi(x') \in M$, we have
$(2 - R) x R + R x (2 - R) = |T| (J x'^* J) |T|$. -/
theorem tomita_lyapunov_identity {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω)
    {x' : H →L[ℂ] H} (hx' : x' ∈ M.commutant) :
    ((2 : H →L[ℂ] H) - opR M Ω) * ((2⁻¹ : ℂ) • sakaiMap M Ω hcyc x') * opR M Ω +
      opR M Ω * ((2⁻¹ : ℂ) • sakaiMap M Ω hcyc x') * ((2 : H →L[ℂ] H) - opR M Ω) =
    modT M Ω *
      ((conjJ M Ω hcyc hsep).comp ((star x').comp (conjJ M Ω hcyc hsep)) : H →L[ℂ] H) *
      modT M Ω := by
  let R := opR M Ω
  let Φ := sakaiMap M Ω hcyc
  let J := conjJ M Ω hcyc hsep
  let x := (2⁻¹ : ℂ) • Φ x'
  have hxM : x ∈ M := SMulMemClass.smul_mem _ (sakaiMap_mem hcyc hx')
  have hcyc' : M.commutant.IsCyclicVector Ω :=
    M.isSeparatingVector_iff_isCyclicVector_commutant.mp hsep
  have hL_eq_R (y' z' : H →L[ℂ] H) (hy' : y' ∈ M.commutant) (hz' : z' ∈ M.commutant) :
      ⟪y' Ω, (((2 : H →L[ℂ] H) - R) * x * R +
          R * x * ((2 : H →L[ℂ] H) - R)) (z' Ω)⟫_ℂ =
      ⟪y' Ω, (modT M Ω *
          (J.comp ((star x').comp J) : H →L[ℂ] H) * modT M Ω) (z' Ω)⟫_ℂ := by
    have hR_sa : IsSelfAdjoint R := isSelfAdjoint_opR M Ω
    have h2R_sa : IsSelfAdjoint ((2 : H →L[ℂ] H) - R) :=
      (show IsSelfAdjoint (2 : H →L[ℂ] H) from by
        rw [show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
        exact (IsSelfAdjoint.one (H →L[ℂ] H)).add (IsSelfAdjoint.one (H →L[ℂ] H))).sub hR_sa
    have hmod_sa : IsSelfAdjoint (modT M Ω) :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (modT_nonneg M Ω)).isSelfAdjoint
    have hRHS :
        ⟪y' Ω, (modT M Ω *
            (J.comp ((star x').comp J) : H →L[ℂ] H) * modT M Ω) (z' Ω)⟫_ℂ =
        (2⁻¹ : ℂ) * (⟪Ω, (Φ x' * Φ z' * Φ (star y')) Ω⟫_ℂ +
          ⟪Ω, (Φ z' * Φ (star y') * Φ x') Ω⟫_ℂ) := by
      have h1 :
          ⟪y' Ω, (modT M Ω *
              (J.comp ((star x').comp J) : H →L[ℂ] H) * modT M Ω) (z' Ω)⟫_ℂ =
          ⟪modT M Ω (y' Ω), J ((star x') (J (modT M Ω (z' Ω))))⟫_ℂ := by
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hmod_sa.star_eq]
      rw [h1, conjJ_inner_symm, conjJ_modT_apply, conjJ_modT_apply,
        opT_apply_mem_commutant hcyc hy', opT_apply_mem_commutant hcyc hz',
        ofRealify_toRealify, ofRealify_toRealify,
        ← sakaiMap_apply_vec hcyc (star_mem hy'), ← sakaiMap_apply_vec hcyc (star_mem hz')]
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      have hstar_z : star (Φ (star z')) = Φ z' := by
        dsimp only [Φ]; rw [sakaiMap_star hcyc hsep hz', star_star]
      have hcomm : x' * Φ (star y') = Φ (star y') * x' :=
        (mem_commutant_iff.mp hx' (Φ (star y')) (sakaiMap_mem hcyc (star_mem hy'))).symm
      have h2 : ⟪Φ (star z') Ω, x' (Φ (star y') Ω)⟫_ℂ =
          ⟪Ω, ((Φ z' * Φ (star y')) * x') Ω⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          hstar_z, ← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc, hcomm, ← mul_assoc]
      rw [h2, sakaiMap_identity hcyc hx' (mul_mem (sakaiMap_mem hcyc hz')
        (sakaiMap_mem hcyc (star_mem hy')))]
      dsimp only [Φ]; simp only [mul_assoc]
    have hT1 :
        ⟪y' Ω, (((2 : H →L[ℂ] H) - R) * x * R) (z' Ω)⟫_ℂ =
        ⟪Ω, (x * Φ z' * Φ (star y')) Ω⟫_ℂ := by
      have h1 : ⟪y' Ω, (((2 : H →L[ℂ] H) - R) * x * R) (z' Ω)⟫_ℂ =
          ⟪((2 : H →L[ℂ] H) - R) (y' Ω), x (Φ z' Ω)⟫_ℂ := by
        simp only [mul_apply_eq_comp]
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          h2R_sa.star_eq, sakaiMap_apply_vec hcyc hz']
      rw [h1]
      have h2y : ((2 : H →L[ℂ] H) - R) (y' Ω) = (2 : ℂ) • (y' Ω) - Φ y' Ω := by
        dsimp only [R, Φ]
        rw [sub_apply, sakaiMap_apply_vec hcyc hy',
          show (2 : H →L[ℂ] H) = (2 : ℂ) • (1 : H →L[ℂ] H) from by ext; simp [two_smul]]
        simp
      rw [h2y, inner_sub_left, inner_smul_left]
      have h2c : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
      rw [h2c]
      have hA : ⟪y' Ω, x (Φ z' Ω)⟫_ℂ = ⟪Ω, ((x * Φ z') * star y') Ω⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc,
          mem_commutant_iff.mp (star_mem hy') (x * Φ z') (mul_mem hxM (sakaiMap_mem hcyc hz'))]
      have hB : ⟪Φ y' Ω, x (Φ z' Ω)⟫_ℂ =
          ⟪Ω, (Φ (star y') * (x * Φ z')) Ω⟫_ℂ := by
        dsimp only [Φ]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← sakaiMap_star hcyc hsep hy', ← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc]
      rw [hA, hB,
        sakaiMap_identity hcyc (star_mem hy') (mul_mem hxM (sakaiMap_mem hcyc hz'))]
      simp only [mul_assoc]
      ring
    have hT2 :
        ⟪y' Ω, (R * x * ((2 : H →L[ℂ] H) - R)) (z' Ω)⟫_ℂ =
        ⟪Ω, (Φ z' * Φ (star y') * x) Ω⟫_ℂ := by
      have h1 : ⟪y' Ω, (R * x * ((2 : H →L[ℂ] H) - R)) (z' Ω)⟫_ℂ =
          ⟪Φ y' Ω, x (((2 : H →L[ℂ] H) - R) (z' Ω))⟫_ℂ := by
        simp only [mul_apply_eq_comp]
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hR_sa.star_eq, sakaiMap_apply_vec hcyc hy']
      rw [h1]
      have h2z : ((2 : H →L[ℂ] H) - R) (z' Ω) = (2 : ℂ) • (z' Ω) - Φ z' Ω := by
        dsimp only [R, Φ]
        rw [sub_apply, sakaiMap_apply_vec hcyc hz',
          show (2 : H →L[ℂ] H) = (2 : ℂ) • (1 : H →L[ℂ] H) from by ext; simp [two_smul]]
        simp
      rw [h2z, map_sub, map_smul, inner_sub_right, inner_smul_right]
      have hA : ⟪Φ y' Ω, x (z' Ω)⟫_ℂ = ⟪Ω, ((Φ (star y') * x) * z') Ω⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← sakaiMap_star hcyc hsep hy', ← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc]
      have hB : ⟪Φ y' Ω, x (Φ z' Ω)⟫_ℂ =
          ⟪Ω, ((Φ (star y') * x) * Φ z') Ω⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← sakaiMap_star hcyc hsep hy', ← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc]
      rw [hA, hB, sakaiMap_identity hcyc hz' (mul_mem (sakaiMap_mem hcyc (star_mem hy')) hxM)]
      simp only [mul_assoc]
      ring
    rw [add_apply, inner_add_right, hT1, hT2, hRHS]
    simp only [x, smul_mul_assoc, mul_smul_comm, smul_apply, inner_smul_right]
    ring
  set LHS := ((2 : H →L[ℂ] H) - R) * x * R + R * x * ((2 : H →L[ℂ] H) - R)
  set RHS := modT M Ω * (J.comp ((star x').comp J) : H →L[ℂ] H) * modT M Ω
  have hdense :
      Dense ((fun b : H →L[ℂ] H ↦ b Ω) '' (M.commutant : Set (H →L[ℂ] H))) := by
    rw [dense_iff_closure_eq, ← M.commutant.coe_cyclicSubspace Ω, hcyc', Submodule.top_coe]
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  have hstep1 (z' : H →L[ℂ] H) (hz' : z' ∈ M.commutant) :
      ⟪u, LHS (z' Ω)⟫_ℂ = ⟪u, RHS (z' Ω)⟫_ℂ := by
    have hcl : IsClosed {w : H | ⟪w, LHS (z' Ω)⟫_ℂ = ⟪w, RHS (z' Ω)⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    have hsub : (fun b : H →L[ℂ] H ↦ b Ω) '' (M.commutant : Set (H →L[ℂ] H)) ⊆
        {w : H | ⟪w, LHS (z' Ω)⟫_ℂ = ⟪w, RHS (z' Ω)⟫_ℂ} := by
      rintro _ ⟨y', hy', rfl⟩; exact hL_eq_R y' z' hy' hz'
    exact (closure_minimal hsub hcl) (hdense u)
  have hcl2 : IsClosed {w : H | ⟪u, LHS w⟫_ℂ = ⟪u, RHS w⟫_ℂ} :=
    isClosed_eq (continuous_const.inner LHS.continuous) (continuous_const.inner RHS.continuous)
  have hsub2 : (fun b : H →L[ℂ] H ↦ b Ω) '' (M.commutant : Set (H →L[ℂ] H)) ⊆
      {w : H | ⟪u, LHS w⟫_ℂ = ⟪u, RHS w⟫_ℂ} := by
    rintro _ ⟨z', hz', rfl⟩; exact hstep1 z' hz'
  exact (closure_minimal hsub2 hcl2) (hdense v)

end SakaiRadonNikodym

end VonNeumannAlgebra

end
