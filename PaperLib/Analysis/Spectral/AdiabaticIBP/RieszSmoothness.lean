/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Analysis.Spectral.AdiabaticIBP.KatoTransport
public import PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent
public import PaperLib.Analysis.Spectral.RieszPerturbation
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Contour Reduced-Resolvent Commutator Inverse and Smoothness of Gapped Riesz Projectors

Banach- and Hilbert-space theory for contour arc length, the Riesz commutator inverse, gapped
projection partitions, Hilbert self-adjointness, `C^m`/`C^∞` smoothness, `C^0`/`C^1` bounds,
endpoint flatness, and `Fin 2` witnesses.

## Main declarations
* `TauCeti.Contour.Cycle`: `length`, `length_nonneg`, `norm_integral_le_length_mul`.
* `ContinuousLinearMap`: `rieszCommutatorInv`, `rieszCommutatorInv_eq_rosenblumInv`,
  `mul_rieszCommutatorInv_sub`, `mul_rieszCommutatorInv_doubleComm_sub`, `rieszProjection_comm`,
  `rieszCommutatorInv_eq_discreteCommutatorInv`, `rieszCommutatorInv_eq_of_isSpectralCycle`,
  `exists_isSpectralCycle_partition`, `isSelfAdjoint_rieszProjection`, `IsLocallyContourIsolated`,
  `isOpen_setOf_isIn_resolventSet`, `contDiffOn_rieszProjection_op`,
  `contDiffOn_rieszCommutatorInv_op`, `contDiffOn_rieszProjection_cycle`,
  `contDiffOn_rieszCommutatorInv_cycle`,
  `contDiffOn_of_isLocallyContourIsolated`, `isLocallyContourIsolated_of_uniformGap`,
  `norm_rieszCommutatorInv_le`, `norm_rieszProjection_sub_le`, `norm_rieszCommutatorInv_sub_le`,
  `hasFDerivAt_rieszProjection`, `hasDerivWithinAt_rieszProjection_comp`,
  `derivWithin_rieszProjection_comp`, `norm_derivWithin_rieszProjection_sub_le`,
  `iteratedDerivWithin_rieszProjection_eq_zero`, `iteratedDerivWithin_katoGenerator_eq_zero`,
  `iteratedDerivWithin_of_isLocallyContourIsolated_eq_zero`,
  `isLocallyContourIsolated_diagTwoOp_witness`, `not_isLocallyContourIsolated_crossing_witness`.

## References

* Arthur Braida, Elie Bermot, Simon Apers, *Log-concavity and tunneling: adiabatic quantum
  optimization for convex functions (with a spike)*, arXiv:2606.23614 (2026) (source licensed
  under CC BY 4.0).
-/
public section
noncomputable section
open Complex Filter MeasureTheory Metric Set Topology TauCeti.Contour
open scoped ContDiff Interval Real

namespace TauCeti.Contour.Cycle
/-- Total arc length `∑ γ ∈ support C, |coeff γ C| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖` of `C`. -/
def length (C : Cycle) : ℝ := ∑ γ ∈ FreeAddCommGroup.support C,
  |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖

theorem length_def (C : Cycle) : C.length = ∑ γ ∈ FreeAddCommGroup.support C,
    |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖ := by rfl

@[simp, grind =] theorem length_zero : (0 : Cycle).length = 0 := by simp [length_def]

@[simp, grind =] theorem length_neg (C : Cycle) : (-C).length = C.length := by simp [length_def]

/-- The total arc length of any contour cycle is nonnegative. -/
theorem length_nonneg (C : Cycle) : 0 ≤ C.length :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)

/-- **Arc-length norm bound:** `‖Cycle.integral f C‖ ≤ C.length * M` when `‖f‖ ≤ M` on `C.trace`. -/
theorem norm_integral_le_length_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {C : Cycle} {M : ℝ} (hM : ∀ z ∈ C.trace, ‖f z‖ ≤ M) :
    ‖Cycle.integral f C‖ ≤ C.length * M := by
  simpa only [length_def] using Cycle.norm_integral_le_of_norm_le_const hM
end TauCeti.Contour.Cycle

namespace ContinuousLinearMap
section BanachSpace
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
/-! ### Contour Reduced-Resolvent Commutator Inverse and Local Contour Isolation -/
private lemma two_pi_I_inv_smul_integral_resolvent' {T : Z →L[ℂ] Z} {C : Cycle}
    (hC : C.IsIn (resolventSet ℂ T)) : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (resolvent T) C = (T.toLinearMap.toPMap ⊤).rieszProjection C := by
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]; congr 1
  exact Cycle.integral_congr fun z hz ↦ by
    rw [one_smul, resolvent_toPMap_top T (Cycle.isIn_iff.mp hC hz)]

private lemma norm_mul_three_le {A B D : Z →L[ℂ] Z} {a d : ℝ} (ha : 0 ≤ a)
    (hA : ‖A‖ ≤ a) (hD : ‖D‖ ≤ d) : ‖A * B * D‖ ≤ a * ‖B‖ * d :=
  ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _)
    (norm_nonneg _))).trans (mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hD
    (norm_nonneg _) (mul_nonneg ha (norm_nonneg _)))

private lemma norm_two_pi_I_inv_smul_cycleIntegral_le {f : ℂ → Z →L[ℂ] Z} {C : Cycle} {B : ℝ}
    (hB : ∀ z ∈ C.trace, ‖f z‖ ≤ B) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral f C‖ ≤ C.length / (2 * Real.pi) * B := by
  have hn : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [norm_smul, hn]; exact (mul_le_mul_of_nonneg_left (Cycle.norm_integral_le_length_mul hB)
    (by positivity)).trans_eq (by ring)

/-- The **Riesz reduced-resolvent commutator inverse** along a contour cycle `C`. -/
def rieszCommutatorInv (G : Z →L[ℂ] Z) (C : Cycle) (B : Z →L[ℂ] Z) : Z →L[ℂ] Z :=
  -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (fun z ↦ resolvent G z * B * resolvent G z) C

theorem rieszCommutatorInv_def (G : Z →L[ℂ] Z) (C : Cycle) (B : Z →L[ℂ] Z) :
    rieszCommutatorInv G C B = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun z ↦ resolvent G z * B * resolvent G z) C := by rfl

@[simp] theorem rieszCommutatorInv_zero_cycle (G B : Z →L[ℂ] Z) :
    rieszCommutatorInv G 0 B = 0 := by simp [rieszCommutatorInv_def]

@[simp] theorem rieszCommutatorInv_zero_right (G : Z →L[ℂ] Z) (C : Cycle) :
    rieszCommutatorInv G C 0 = 0 := by
  rw [rieszCommutatorInv_def, Cycle.integral_congr (g := fun _ : ℂ ↦ (0 : ℂ) • (0 : Z →L[ℂ] Z))
    (fun _ _ ↦ by simp), Cycle.integral_smul, zero_smul, smul_zero]

/-- Scalar homogeneity of `ContinuousLinearMap.rieszCommutatorInv` in `B`. -/
theorem rieszCommutatorInv_smul (G : Z →L[ℂ] Z) (C : Cycle) (c : ℂ) (B : Z →L[ℂ] Z) :
    rieszCommutatorInv G C (c • B) = c • rieszCommutatorInv G C B := by
  rw [rieszCommutatorInv_def, rieszCommutatorInv_def, Cycle.integral_congr
    (g := fun z ↦ c • (resolvent G z * B * resolvent G z))
    (fun _ _ ↦ by rw [mul_smul_comm, smul_mul_assoc]), Cycle.integral_smul, smul_comm]

/-- Local contour isolation of a Riesz projection family `P` for `G` on `s ⊆ ℝ`. -/
def IsLocallyContourIsolated {ι : Type*} (G : ℝ → Z →L[ℂ] Z) (P : ι → ℝ → Z →L[ℂ] Z) (s : Set ℝ) :
    Prop := ∀ t₀ ∈ s, ∃ U ∈ 𝓝[s] t₀, ∃ C : ι → Cycle, ∀ t ∈ U, ∀ j,
      (C j).IsIn (resolventSet ℂ (G t)) ∧ P j t = ((G t).toLinearMap.toPMap ⊤).rieszProjection (C j)

@[simp, grind =] theorem isLocallyContourIsolated_iff {ι : Type*} {G : ℝ → Z →L[ℂ] Z}
    {P : ι → ℝ → Z →L[ℂ] Z} {s : Set ℝ} : IsLocallyContourIsolated G P s ↔ ∀ t₀ ∈ s,
      ∃ U ∈ 𝓝[s] t₀, ∃ C : ι → Cycle, ∀ t ∈ U, ∀ j, (C j).IsIn (resolventSet ℂ (G t)) ∧
        P j t = ((G t).toLinearMap.toPMap ⊤).rieszProjection (C j) := by rfl

theorem IsLocallyContourIsolated.def {ι : Type*} {G : ℝ → Z →L[ℂ] Z} {P : ι → ℝ → Z →L[ℂ] Z}
    {s : Set ℝ} : IsLocallyContourIsolated G P s ↔ ∀ t₀ ∈ s, ∃ U ∈ 𝓝[s] t₀, ∃ C : ι → Cycle,
      ∀ t ∈ U, ∀ j, (C j).IsIn (resolventSet ℂ (G t)) ∧
        P j t = ((G t).toLinearMap.toPMap ⊤).rieszProjection (C j) := isLocallyContourIsolated_iff

/-- **Norm bound:** `‖rieszCommutatorInv A C V‖ ≤ C.length / (2 * π) * M ^ 2 * ‖V‖`. -/
theorem norm_rieszCommutatorInv_le {A : Z →L[ℂ] Z} {C : Cycle} {M : ℝ} (hM : 0 ≤ M)
    (hMA : ∀ z ∈ C.trace, ‖resolvent A z‖ ≤ M) (V : Z →L[ℂ] Z) :
    ‖rieszCommutatorInv A C V‖ ≤ C.length / (2 * Real.pi) * M ^ 2 * ‖V‖ := by
  rw [rieszCommutatorInv_def, neg_smul, norm_neg]
  exact (norm_two_pi_I_inv_smul_cycleIntegral_le (B := M ^ 2 * ‖V‖) fun z hz ↦
    (norm_mul_three_le hM (hMA z hz) (hMA z hz)).trans_eq (by ring)).trans_eq (by ring)

variable [CompleteSpace Z]

private lemma continuousOn_resolvent_of_isIn {G : Z →L[ℂ] Z} {C : Cycle}
    (hC : C.IsIn (resolventSet ℂ G)) : ContinuousOn (resolvent G) (Cycle.trace C) :=
  ((G.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
    fun z hz ↦ (mem_continuousResolventSet_toPMap_top_iff G z).mpr (Cycle.isIn_iff.mp hC hz)).congr
    fun _ hz ↦ (resolvent_toPMap_top G (Cycle.isIn_iff.mp hC hz)).symm

/-- When `C` lies in `resolventSet ℂ G`, `rieszCommutatorInv G C B = rosenblumInv G G C B`. -/
theorem rieszCommutatorInv_eq_rosenblumInv {G : Z →L[ℂ] Z} {C : Cycle}
    (hC : C.IsIn (resolventSet ℂ G)) (B : Z →L[ℂ] Z) :
    rieszCommutatorInv G C B = rosenblumInv G G C B := (rosenblumInv_apply hC hC B).symm

/-- Additivity of `rieszCommutatorInv` in `B` when `C.IsIn (resolventSet ℂ G)`. -/
theorem rieszCommutatorInv_add {G : Z →L[ℂ] Z} {C : Cycle} (hC : C.IsIn (resolventSet ℂ G))
    (B₁ B₂ : Z →L[ℂ] Z) :
    rieszCommutatorInv G C (B₁ + B₂) = rieszCommutatorInv G C B₁ + rieszCommutatorInv G C B₂ := by
  simp only [rieszCommutatorInv_eq_rosenblumInv hC, map_add]

/-- **Contour Sylvester commutator identity:** `G * R - R * G = B * P - P * B` for `P = P_C(G)`. -/
theorem mul_rieszCommutatorInv_sub {G : Z →L[ℂ] Z} {C : Cycle}
    (hC : C.IsIn (resolventSet ℂ G)) (B : Z →L[ℂ] Z) :
    let P := (G.toLinearMap.toPMap ⊤).rieszProjection C
    G * rieszCommutatorInv G C B - rieszCommutatorInv G C B * G = B * P - P * B := by
  intro P; have hR := continuousOn_resolvent_of_isIn hC
  let ad := ContinuousLinearMap.mul ℂ (Z →L[ℂ] Z) G - (ContinuousLinearMap.mul ℂ _).flip G
  let cb := (ContinuousLinearMap.mul ℂ (Z →L[ℂ] Z)).flip B - ContinuousLinearMap.mul ℂ _ B
  have had (X) : ad X = G * X - X * G := rfl; have hcb (X) : cb X = X * B - B * X := rfl
  rw [← had, rieszCommutatorInv_def, ad.map_smul, ← Cycle.integral_comp_comm
    (f := fun z ↦ resolvent G z * B * resolvent G z)
    (fun _ ↦ Cycle.intervalIntegrable_of_mem_support ((hR.mul continuousOn_const).mul hR)) ad]
  have hcongr : Cycle.integral (fun z ↦ ad (resolvent G z * B * resolvent G z)) C =
      Cycle.integral (fun z ↦ cb (resolvent G z)) C := Cycle.integral_congr fun z hz ↦ by
    have hzG := Cycle.isIn_iff.mp hC hz
    have hmL : (algebraMap ℂ _ z - G) * resolvent G z = 1 :=
      spectrum.resolvent_eq hzG ▸ hzG.mul_val_inv
    have hmR : resolvent G z * (algebraMap ℂ _ z - G) = 1 :=
      spectrum.resolvent_eq hzG ▸ hzG.val_inv_mul
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hmL
    rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at hmR
    rw [had, hcb]; simp only [← mul_assoc G, mul_assoc _ _ G,
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hmL).symm,
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hmR).symm,
      sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
  rw [hcongr, Cycle.integral_comp_comm (f := resolvent G)
    (fun _ ↦ Cycle.intervalIntegrable_of_mem_support hR) cb, neg_smul, ← cb.map_smul,
    two_pi_I_inv_smul_integral_resolvent' hC, hcb]; abel

/-- **Double-commutator Sylvester identity** for `rieszCommutatorInv G C (B * P - P * B)`. -/
theorem mul_rieszCommutatorInv_doubleComm_sub {G : Z →L[ℂ] Z} {C : Cycle}
    (hC : C.IsIn (resolventSet ℂ G)) (B : Z →L[ℂ] Z) :
    let P := (G.toLinearMap.toPMap ⊤).rieszProjection C
    let R := rieszCommutatorInv G C (B * P - P * B)
    G * R - R * G = (B * P - P * B) * P - P * (B * P - P * B) :=
  mul_rieszCommutatorInv_sub hC (B * (G.toLinearMap.toPMap ⊤).rieszProjection C -
    (G.toLinearMap.toPMap ⊤).rieszProjection C * B)

/-- **Equality of contour and discrete commutator inverses** for `G = ∑ k, g k • P k`. -/
theorem rieszCommutatorInv_eq_discreteCommutatorInv {ι : Type*} [Fintype ι]
    {P : ι → Z →L[ℂ] Z} (hP : IsProjectionPartition P) {g : ι → ℂ} {j : ι}
    (hgap : ∀ k, k ≠ j → g k ≠ g j) {C : Cycle} (hC : C.IsIn (resolventSet ℂ (∑ k, g k • P k)))
    (hwind_j : P j ≠ 0 → Cycle.windingNumber (g j) C = 1)
    (hwind_other : ∀ k, k ≠ j → P k ≠ 0 → Cycle.windingNumber (g k) C = 0) (B : Z →L[ℂ] Z) :
    rieszCommutatorInv (∑ k, g k • P k) C B = discreteCommutatorInv P g j B := by
  classical
  set G := ∑ k, g k • P k; set R₁ := rieszCommutatorInv G C B
  set R₂ := discreteCommutatorInv P g j B; have hRcont := continuousOn_resolvent_of_isIn hC
  have hGP : ∀ k, G * P k = g k • P k ∧ P k * G = g k • P k := fun k ↦ ⟨by
    dsimp only [G]; rw [Finset.sum_mul, Finset.sum_eq_single k (fun m _ hmk ↦ by
      rw [smul_mul_assoc, hP.mul_eq_zero_of_ne hmk, smul_zero])
      (fun h ↦ (h (Finset.mem_univ k)).elim), smul_mul_assoc, hP.mul_self k], by
    dsimp only [G]; rw [Finset.mul_sum, Finset.sum_eq_single k (fun m _ hmk ↦ by
      rw [mul_smul_comm, hP.mul_eq_zero_of_ne hmk.symm, smul_zero])
      (fun h ↦ (h (Finset.mem_univ k)).elim), mul_smul_comm, hP.mul_self k]⟩
  let zG (z : ℂ) := algebraMap ℂ (Z →L[ℂ] Z) z - G
  have hsubP : ∀ k z, zG z * P k = (z - g k) • P k ∧ P k * zG z = (z - g k) • P k := fun k z ↦
    ⟨by rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, (hGP k).1,
          ← sub_smul],
     by rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, (hGP k).2,
          ← sub_smul]⟩
  have hnot_tr : ∀ k, P k ≠ 0 → g k ∉ Cycle.trace C := fun k hk htr ↦ by
    have hval := congrArg (· * P k) (Cycle.isIn_iff.mp hC htr).val_inv_mul
    rw [mul_assoc, (hsubP k (g k)).1, sub_self, zero_smul, mul_zero, one_mul] at hval
    exact hk hval.symm
  have hresP : ∀ k, P k ≠ 0 → ∀ z ∈ Cycle.trace C, P k * resolvent G z = (z - g k)⁻¹ • P k ∧
      resolvent G z * P k = (z - g k)⁻¹ • P k := fun k hk z hz ↦ by
    have hzG := Cycle.isIn_iff.mp hC hz
    have hne : z - g k ≠ 0 := sub_ne_zero.mpr fun h ↦ hnot_tr k hk (h ▸ hz)
    have hmL : zG z * resolvent G z = 1 := spectrum.resolvent_eq hzG ▸ hzG.mul_val_inv
    have hmR : resolvent G z * zG z = 1 := spectrum.resolvent_eq hzG ▸ hzG.val_inv_mul
    have hL := congrArg (· * resolvent G z) (hsubP k z).2
    have hR := congrArg (resolvent G z * ·) (hsubP k z).1
    rw [mul_assoc, hmL, mul_one, smul_mul_assoc] at hL
    rw [← mul_assoc, hmR, one_mul, mul_smul_comm] at hR
    exact ⟨(inv_smul_smul₀ hne _).symm.trans (congrArg _ hL.symm),
      (inv_smul_smul₀ hne _).symm.trans (congrArg _ hR.symm)⟩
  have hPC : (G.toLinearMap.toPMap ⊤).rieszProjection C = P j := by
    rw [← mul_one ((G.toLinearMap.toPMap ⊤).rieszProjection C), ← hP.sum_eq_one, Finset.mul_sum]
    have hterm : ∀ k, (G.toLinearMap.toPMap ⊤).rieszProjection C * P k = if k = j then P j else 0 :=
      fun k ↦ by by_cases hk : P k = 0
                 · rcases eq_or_ne k j with rfl | hkj <;> simp [*]
                 · let mPk := (ContinuousLinearMap.mul ℂ (Z →L[ℂ] Z)).flip (P k)
                   change mPk ((G.toLinearMap.toPMap ⊤).rieszProjection C) = _
                   rw [← two_pi_I_inv_smul_integral_resolvent' hC, mPk.map_smul,
                     ← Cycle.integral_comp_comm (f := resolvent G)
                       (fun _ ↦ Cycle.intervalIntegrable_of_mem_support hRcont) mPk,
                     Cycle.integral_congr (f := fun z ↦ mPk (resolvent G z))
                       (g := fun z ↦ (z - g k)⁻¹ • P k) (fun z hz ↦ (hresP k hk z hz).2),
                     Cycle.integral_smul_const, smul_smul,
                     ← Cycle.windingNumber_eq_integral_of_not_mem_trace C (hnot_tr k hk)]
                   rcases eq_or_ne k j with rfl | hkj
                   · rw [ite_eq_left rfl, hwind_j hk, one_smul]
                   · rw [ite_eq_right hkj, hwind_other k hkj hk, zero_smul]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcommD : G * (R₁ - R₂) - (R₁ - R₂) * G = 0 := by
    rw [mul_sub, sub_mul, sub_sub_sub_comm, mul_rieszCommutatorInv_sub hC B, hPC,
      mul_discreteCommutatorInv_sub hP hgap B, sub_self]
  refine sub_eq_zero.mp ?_; have hsumD : R₁ - R₂ = ∑ m, ∑ n, P m * (R₁ - R₂) * P n := by
    conv_lhs => rw [← one_mul (R₁ - R₂), ← hP.sum_eq_one, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by
      conv_lhs => rw [← mul_one (P m * (R₁ - R₂)), ← hP.sum_eq_one, Finset.mul_sum]
  rw [hsumD]; refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
  by_cases hm : P m = 0; · simp [hm]
  by_cases hn : P n = 0; · simp [hn]
  by_cases hgmgn : g m = g n
  · have hR₂ : P m * R₂ * P n = 0 := by
      dsimp only [R₂]; rw [discreteCommutatorInv_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun k hk ↦ ?_; have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have ha1 : P m * (P j * B * P k) * P n = (P m * P j) * B * (P k * P n) := by simp [mul_assoc]
      have ha2 : P m * (P k * B * P j) * P n = (P m * P k) * B * (P j * P n) := by simp [mul_assoc]
      rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ha1, ha2]
      rcases eq_or_ne m j with rfl | hmj
      · obtain rfl : n = m := by_contra fun hnm ↦ hgap n hnm hgmgn.symm
        simp [hP.mul_eq_zero_of_ne hkj, hP.mul_eq_zero_of_ne hkj.symm]
      · have hnj : n ≠ j := fun hnj ↦ hgap m hmj (hgmgn.trans (congrArg g hnj))
        simp [hP.mul_eq_zero_of_ne hmj, hP.mul_eq_zero_of_ne hnj.symm]
    have hR₁ : P m * R₁ * P n = 0 := by
      let sand := ((ContinuousLinearMap.mul ℂ (Z →L[ℂ] Z)).flip (P n)).comp
        (ContinuousLinearMap.mul ℂ (Z →L[ℂ] Z) (P m))
      change sand R₁ = 0; dsimp only [R₁]; rw [rieszCommutatorInv_def, sand.map_smul,
        ← Cycle.integral_comp_comm (f := fun z ↦ resolvent G z * B * resolvent G z)
          (fun _ ↦ Cycle.intervalIntegrable_of_mem_support
            ((hRcont.mul continuousOn_const).mul hRcont)) sand]
      have hc : Cycle.integral (fun z ↦ sand (resolvent G z * B * resolvent G z)) C =
          Cycle.integral (fun z : ℂ ↦ (1 : ℂ) / (z - g m) ^ 2) C • (P m * B * P n) := by
        rw [← Cycle.integral_smul_const]; refine Cycle.integral_congr fun z hz ↦ ?_
        rw [show sand (resolvent G z * B * resolvent G z) =
            (P m * resolvent G z) * B * (resolvent G z * P n) by simp [sand, mul_assoc],
          (hresP m hm z hz).1, (hresP n hn z hz).2, ← hgmgn, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul, mul_assoc, ← mul_inv, ← sq, one_div]
      rw [hc, Cycle.cauchyIntegralFormula_deriv_nullHomologous isOpen_univ
        (differentiableOn_const 1) (Cycle.isIn_iff.mpr (subset_univ _))
        (Cycle.isNullHomologous_univ C) (hnot_tr m hm)]; simp
    rw [mul_sub, sub_mul, hR₁, hR₂, sub_self]
  · have h0 : (g m - g n) • (P m * (R₁ - R₂) * P n) = 0 := by
      calc (g m - g n) • (P m * (R₁ - R₂) * P n)
          = (P m * G) * (R₁ - R₂) * P n - P m * (R₁ - R₂) * (G * P n) := by
              rw [(hGP m).2, (hGP n).1, sub_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
        _ = P m * (G * (R₁ - R₂) - (R₁ - R₂) * G) * P n := by
              simp only [mul_sub, sub_mul, mul_assoc]
        _ = 0 := by rw [hcommD, mul_zero, zero_mul]
    exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hgmgn)

/-- **Homology invariance of `rieszCommutatorInv`** across spectral cycles isolating `W`. -/
theorem rieszCommutatorInv_eq_of_isSpectralCycle {G : Z →L[ℂ] Z} {W : Set ℂ} {C₁ C₂ : Cycle}
    (h₁ : (G.toLinearMap.toPMap ⊤).IsSpectralCycle W C₁)
    (h₂ : (G.toLinearMap.toPMap ⊤).IsSpectralCycle W C₂) (B : Z →L[ℂ] Z) :
    rieszCommutatorInv G C₁ B = rieszCommutatorInv G C₂ B := by
  rw [rieszCommutatorInv_def, rieszCommutatorInv_def]; congr 1
  have hR : DifferentiableOn ℂ (resolvent G) (univ \ spectrum ℂ G) :=
    ((((G.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.differentiableOn).mono
      fun z hz ↦ (mem_continuousResolventSet_toPMap_top_iff G z).mpr hz).congr
      fun _ hz ↦ (resolvent_toPMap_top G hz).symm).mono fun _ hz ↦ spectrum.notMem_iff.mp hz.2
  have hin : ∀ {C}, (G.toLinearMap.toPMap ⊤).IsSpectralCycle W C → C.IsIn (univ \ spectrum ℂ G) :=
    fun h ↦ Cycle.isIn_iff.mpr fun z hz ↦ ⟨mem_univ z, spectrum.notMem_iff.mpr
      ((mem_continuousResolventSet_toPMap_top_iff G z).mp
        (Cycle.isIn_iff.mp h.isIn_resolventSet hz))⟩
  refine Cycle.integral_eq_of_windingNumber_eq isOpen_univ (spectrum.isClosed ℂ G)
    ((hR.mul_const B).mul hR) (hin h₁) (hin h₂) (Cycle.isNullHomologous_univ C₁)
    (Cycle.isNullHomologous_univ C₂) fun s hs ↦ ?_
  by_cases hsW : s ∈ W
  · rw [h₁.windingNumber_eq_one s hsW, h₂.windingNumber_eq_one s hsW]
  · have hs' : s ∈ (G.toLinearMap.toPMap ⊤).spectrum \ W := by
      rw [spectrum_toPMap_top]; exact ⟨hs, hsW⟩
    rw [h₁.windingNumber_eq_zero s hs', h₂.windingNumber_eq_zero s hs']

/-! ### Pointwise Gapped Projection Partitions, Smoothness, and Perturbation Bounds -/

/-- Every Riesz projection of `G` along a cycle in `resolventSet ℂ G` commutes with `G`. -/
theorem rieszProjection_comm {G : Z →L[ℂ] Z} {C : Cycle} (hC : C.IsIn (resolventSet ℂ G)) :
    G * (G.toLinearMap.toPMap ⊤).rieszProjection C =
      (G.toLinearMap.toPMap ⊤).rieszProjection C * G := by
  have hC' : C.IsIn (G.toLinearMap.toPMap ⊤).continuousResolventSet :=
    Cycle.isIn_iff.mpr fun z hz ↦
      (mem_continuousResolventSet_toPMap_top_iff G z).mpr (Cycle.isIn_iff.mp hC hz)
  ext x; exact ((G.toLinearMap.toPMap ⊤).rieszProjection_apply_comm hC' ⟨x, Submodule.mem_top⟩).symm

/-- **Pointwise gapped spectral-cycle partition** for `spectrum ℂ G = ⋃ j, σ j`. -/
theorem exists_isSpectralCycle_partition {ι : Type*} [Fintype ι] (G : Z →L[ℂ] Z)
    {σ : ι → Set ℂ} (hcomp : ∀ j, IsCompact (σ j))
    (hdisj : Pairwise fun j k ↦ Disjoint (σ j) (σ k)) (hspec : spectrum ℂ G = ⋃ j, σ j) :
    ∃ C : ι → Cycle, (∀ j, (G.toLinearMap.toPMap ⊤).IsSpectralCycle (σ j) (C j)) ∧
      (∀ j C', (G.toLinearMap.toPMap ⊤).IsSpectralCycle (σ j) C' →
        (G.toLinearMap.toPMap ⊤).rieszProjection (C j) =
          (G.toLinearMap.toPMap ⊤).rieszProjection C' ∧
        ∀ B, rieszCommutatorInv G (C j) B = rieszCommutatorInv G C' B) ∧
      (∀ j, G * (G.toLinearMap.toPMap ⊤).rieszProjection (C j) =
        (G.toLinearMap.toPMap ⊤).rieszProjection (C j) * G) ∧
      IsProjectionPartition (fun j ↦ (G.toLinearMap.toPMap ⊤).rieszProjection (C j)) := by
  classical
  let A := G.toLinearMap.toPMap ⊤
  have hex : ∀ j, ∃ Cj : Cycle, A.IsSpectralCycle (σ j) Cj := fun j ↦ by
    let rest : Set ℂ := ⋃ k ∈ Finset.univ.erase j, σ k
    have hrc : _root_.IsClosed rest := (Finset.isCompact_biUnion _ fun k _ ↦ hcomp k).isClosed
    have hsdiff : spectrum ℂ G \ σ j = rest := Set.ext fun z ↦ by
      simp only [Set.mem_sdiff, hspec, mem_iUnion, rest, Finset.mem_erase, Finset.mem_univ,
        and_true, exists_prop]
      exact ⟨fun ⟨⟨k, hk⟩, hzj⟩ ↦ ⟨k, fun hkj ↦ hzj (hkj ▸ hk), hk⟩,
        fun ⟨k, hkj, hk⟩ ↦ ⟨⟨k, hk⟩, disjoint_left.mp (hdisj hkj) hk⟩⟩
    obtain ⟨Cj, hin, hnull, hw1⟩ := (hcomp j).exists_cycle_windingNumber_eq_one
      hrc.isOpen_compl (fun z hz hzr ↦ (hsdiff.symm ▸ hzr).2 hz)
    exact ⟨Cj,
      { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
          (mem_continuousResolventSet_toPMap_top_iff G z).mpr
            (spectrum.notMem_iff.mp fun hzs ↦ (Cycle.isIn_iff.mp hin hz).1
              (hsdiff ▸ ⟨hzs, (Cycle.isIn_iff.mp hin hz).2⟩))
        subset_spectrum := by rw [spectrum_toPMap_top, hspec]; exact subset_iUnion σ j
        isCompact := hcomp j, isClosed_sdiff := by rw [spectrum_toPMap_top, hsdiff]; exact hrc
        windingNumber_eq_one := hw1
        windingNumber_eq_zero := fun z hz ↦ by
          rw [spectrum_toPMap_top, hsdiff] at hz
          exact Cycle.isNullHomologous_iff.mp hnull z (not_not.mpr hz) }⟩
  choose C hC using hex
  refine ⟨C, hC, fun j C' hC' ↦ ⟨LinearPMap.rieszProjection_eq_of_isSpectralCycle (hC j) hC',
      rieszCommutatorInv_eq_of_isSpectralCycle (hC j) hC'⟩,
    fun j ↦ rieszProjection_comm (Cycle.isIn_iff.mpr fun z hz ↦
      (mem_continuousResolventSet_toPMap_top_iff G z).mp
        (Cycle.isIn_iff.mp (hC j).isIn_resolventSet hz)),
    ⟨fun j ↦ LinearPMap.rieszProjection_mul_self (hC j),
      fun _ _ hjk ↦ LinearPMap.rieszProjection_mul_eq_zero (hC _) (hC _) (hdisj hjk), ?_⟩⟩
  have hsum_sc : ∀ T : Finset ι, A.IsSpectralCycle (⋃ j ∈ T, σ j) (∑ j ∈ T, C j) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simpa using LinearPMap.isSpectralCycle_empty_zero A
    | insert j T hjT ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hjT]
      exact (hC j).add ih (disjoint_iUnion₂_right.mpr fun k hkT ↦ hdisj fun hjk ↦ hjT (hjk ▸ hkT))
  rw [show ∑ j, A.rieszProjection (C j) = A.rieszProjection (∑ j, C j) from by
    simp only [LinearPMap.rieszProjection_def]
    exact (A.rieszIntegral_sum_cycle (fun _ ↦ 1) Finset.univ C).symm]
  exact rieszProjection_spectrum_eq_one (by simpa [← hspec] using hsum_sc .univ)

/-- **Openness of the cycle-resolvent domain `{T | C.IsIn (resolventSet ℂ T)}`.** -/
theorem isOpen_setOf_isIn_resolventSet (C : Cycle) :
    IsOpen {T : Z →L[ℂ] Z | C.IsIn (resolventSet ℂ T)} := by
  rw [Metric.isOpen_iff]; intro T₀ hT₀
  obtain ⟨B, hB⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn
    (continuousOn_resolvent_of_isIn hT₀)
  have hMpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  refine ⟨(max B 1)⁻¹, inv_pos.mpr hMpos, fun T hT ↦ Cycle.isIn_iff.mpr fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hT
  exact mem_resolventSet_of_norm_sub_mul_lt (Cycle.isIn_iff.mp hT₀ hz)
    ((hB z hz).trans (le_max_left B 1))
    ((mul_lt_mul_of_pos_right hT hMpos).trans_eq (inv_mul_cancel₀ hMpos.ne'))

private lemma contDiffOn_cycleIntegral_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {W : Set (E × ℂ)} (hW : IsOpen W) {Φ : E × ℂ → F} (hΦ : ContDiffOn ℝ ∞ Φ W)
    (C : Cycle) {U : Set E} (hUW : ∀ x ∈ U, ∀ z ∈ Cycle.trace C, (x, z) ∈ W) :
    ContDiffOn ℝ ∞ (fun x ↦ Cycle.integral (fun z ↦ Φ (x, z)) C) U := by
  simp_rw [Cycle.integral_eq_sum_support]; refine ContDiffOn.sum fun γ hγ ↦ ?_
  let K : Set ℝ := uIcc γ.a γ.b; have hKm : MeasurableSet K := isClosed_Icc.measurableSet
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_uIcc
  let μK : Measure K := Measure.comap Subtype.val (volume.restrict (Ι γ.a γ.b))
  let ι : K → ℂ := K.domRestrict γ; have hι : Continuous ι := γ.continuousOn.domRestrict
  have hUW' : ∀ x ∈ U, ∀ y : K, (x, ι y) ∈ W := fun x hx y ↦
    hUW x hx (γ y) (Cycle.mem_trace_iff.mpr ⟨γ, hγ, y.val, y.property, rfl⟩)
  have hmap : Integrable (fun t : ℝ ↦ deriv γ t) (Measure.map Subtype.val μK) := by
    rw [map_comap_subtypeVal hKm, Measure.restrict_restrict hKm,
      inter_eq_right.mpr uIoc_subset_uIcc]; exact γ.intervalIntegrable_deriv.def'
  have hInt_γ : Integrable (fun y : K ↦ deriv γ (y : ℝ)) μK :=
    (MeasurableEmbedding.subtypeVal hKm).integrable_map_iff.mp hmap
  have hg_re : Integrable (fun y : K ↦ (deriv γ (y : ℝ)).re) μK := reCLM.integrable_comp hInt_γ
  have hg_im : Integrable (fun y : K ↦ (deriv γ (y : ℝ)).im) μK := imCLM.integrable_comp hInt_γ
  let mulI : F →L[ℝ] F := (ContinuousLinearMap.lsmul ℂ ℂ (E := F) Complex.I).restrictScalars ℝ
  have hΦI : ContDiffOn ℝ ∞ (fun p ↦ mulI (Φ p)) W := mulI.contDiff.comp_contDiffOn hΦ
  have hI : ContDiffOn ℝ ∞ (fun x ↦ ∫ t in Ι γ.a γ.b, deriv γ t • Φ (x, γ t)) U := by
    refine ((TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := ⊤) hg_re hι hW hΦ hUW').add
      (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := ⊤) hg_im hι hW hΦI hUW')).congr
      fun x hx ↦ by symm
                    have hi1 := TauCeti.integrable_smul_of_continuousOn hg_re hι hΦ.continuousOn
                      (hUW' x hx)
                    have hi2 := TauCeti.integrable_smul_of_continuousOn hg_im hι hΦI.continuousOn
                      (hUW' x hx)
                    change (∫ y : K, (deriv γ (y : ℝ)).re • Φ (x, ι y) ∂μK) +
                      (∫ y : K, (deriv γ (y : ℝ)).im • mulI (Φ (x, ι y)) ∂μK) = _
                    rw [← integral_add hi1 hi2]
                    have hpt : ∀ y : K, (deriv γ (y : ℝ)).re • Φ (x, ι y) +
                        (deriv γ (y : ℝ)).im • mulI (Φ (x, ι y)) =
                          deriv γ (y : ℝ) • Φ (x, γ (y : ℝ)) := fun y ↦ by
                      set d := deriv γ (y : ℝ)
                      change d.re • Φ (x, γ (y : ℝ)) + d.im • (Complex.I • Φ (x, γ (y : ℝ))) =
                        d • Φ (x, γ (y : ℝ))
                      conv_rhs => rw [← Complex.re_add_im d]
                      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
                    simp_rw [hpt]; rw [integral_subtype_comap hKm fun t ↦ deriv γ t • Φ (x, γ t),
                      Measure.restrict_restrict hKm, inter_eq_right.mpr uIoc_subset_uIcc]
  have hdiff : ContDiffOn ℝ ∞ (fun x ↦ ∫ t in γ.a..γ.b, deriv γ t • Φ (x, γ t)) U := by
    rcases le_total γ.a γ.b with hab | hba
    · exact hI.congr fun _ _ ↦ by rw [intervalIntegral.integral_of_le hab, uIoc_of_le hab]
    · exact hI.neg.congr fun _ _ ↦ by
        rw [intervalIntegral.integral_of_ge hba, uIoc_comm, uIoc_of_le hba]
  let zsmulMap : F →L[ℝ] F := (FreeAddCommGroup.coeff γ C : ℝ) • ContinuousLinearMap.id ℝ F
  exact (zsmulMap.contDiff.comp_contDiffOn hdiff).congr fun _ _ ↦ by
    simp [zsmulMap, Int.cast_smul_eq_zsmul]

private lemma isOpen_and_contDiffOn_resolvent_uncurry :
    IsOpen {p : (Z →L[ℂ] Z) × ℂ | p.2 ∈ resolventSet ℂ p.1} ∧
      ContDiffOn ℝ ∞ (fun p : (Z →L[ℂ] Z) × ℂ ↦ resolvent p.1 p.2)
        {p : (Z →L[ℂ] Z) × ℂ | p.2 ∈ resolventSet ℂ p.1} := by
  let zMap : ℂ →L[ℝ] (Z →L[ℂ] Z) :=
    (ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ |>.smulRight (1 : Z →L[ℂ] Z)
  let subMap := zMap.comp (ContinuousLinearMap.snd ℝ (Z →L[ℂ] Z) ℂ) - .fst ℝ (Z →L[ℂ] Z) ℂ
  have hsub : ∀ p, subMap p = algebraMap ℂ (Z →L[ℂ] Z) p.2 - p.1 :=
    fun _ ↦ by simp [subMap, zMap, Algebra.algebraMap_eq_smul_one]
  have hset : {p : (Z →L[ℂ] Z) × ℂ | p.2 ∈ resolventSet ℂ p.1} = {p | IsUnit (subMap p)} := by
    ext p; change IsUnit (algebraMap ℂ (Z →L[ℂ] Z) p.2 - p.1) ↔ IsUnit (subMap p); rw [hsub]
  refine ⟨hset ▸ Units.isOpen.preimage subMap.continuous, fun p hp ↦ ?_⟩
  have hpu : IsUnit (subMap p) := by rw [hsub p]; exact hp
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (subMap p) := by
    simpa only [IsUnit.unit_spec] using contDiffAt_ringInverse (n := ∞) ℝ hpu.unit
  exact ((hinv.comp p subMap.contDiff.contDiffAt).congr_of_eventuallyEq <| .of_forall fun q ↦ by
    change resolvent q.1 q.2 = Ring.inverse (subMap q); rw [hsub]; rfl).contDiffWithinAt

/-- **`C^∞` smoothness of `T ↦ P_C(T)` on `{T | C.IsIn (resolventSet ℂ T)}`.** -/
theorem contDiffOn_rieszProjection_op (C : Cycle) :
    ContDiffOn ℝ ∞ (fun T : Z →L[ℂ] Z ↦ (T.toLinearMap.toPMap ⊤).rieszProjection C)
      {T : Z →L[ℂ] Z | C.IsIn (resolventSet ℂ T)} := by
  obtain ⟨hW, hR⟩ := isOpen_and_contDiffOn_resolvent_uncurry (Z := Z)
  have hint := contDiffOn_cycleIntegral_of_contDiffOn hW hR C
    (U := {T : Z →L[ℂ] Z | C.IsIn (resolventSet ℂ T)}) fun _ hT _ hz ↦ Cycle.isIn_iff.mp hT hz
  exact (((ContinuousLinearMap.lsmul ℂ ℂ (E := Z →L[ℂ] Z)
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹).restrictScalars ℝ).contDiff.comp_contDiffOn hint).congr
    fun _ hT ↦ (two_pi_I_inv_smul_integral_resolvent' hT).symm

/-- **Joint `C^∞` smoothness of `(T, B) ↦ rieszCommutatorInv T C B`.** -/
theorem contDiffOn_rieszCommutatorInv_op (C : Cycle) :
    ContDiffOn ℝ ∞ (fun p : (Z →L[ℂ] Z) × (Z →L[ℂ] Z) ↦ rieszCommutatorInv p.1 C p.2)
      ({T : Z →L[ℂ] Z | C.IsIn (resolventSet ℂ T)} ×ˢ univ) := by
  let E := Z →L[ℂ] Z; obtain ⟨hW₀, hR₀⟩ := isOpen_and_contDiffOn_resolvent_uncurry (Z := Z)
  let projTZ : (E × E) × ℂ →L[ℝ] E × ℂ :=
    ((ContinuousLinearMap.fst ℝ E E).comp (.fst ℝ (E × E) ℂ)).prod (.snd ℝ (E × E) ℂ)
  let projB : (E × E) × ℂ →L[ℝ] E := (ContinuousLinearMap.snd ℝ E E).comp (.fst ℝ (E × E) ℂ)
  have hR : ContDiffOn ℝ ∞ (fun q ↦ resolvent q.1.1 q.2)
      (projTZ ⁻¹' {q : E × ℂ | q.2 ∈ resolventSet ℂ q.1}) :=
    hR₀.comp projTZ.contDiff.contDiffOn fun _ hq ↦ hq
  have hint := contDiffOn_cycleIntegral_of_contDiffOn (hW₀.preimage projTZ.continuous)
    ((hR.mul projB.contDiff.contDiffOn).mul hR) C
    (U := {T : E | C.IsIn (resolventSet ℂ T)} ×ˢ univ) fun _ hp _ hz ↦ Cycle.isIn_iff.mp hp.1 hz
  exact ((ContinuousLinearMap.lsmul ℂ ℂ (E := E)
    (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹)).restrictScalars ℝ).contDiff.comp_contDiffOn hint

/-- **`C^m` smoothness of `t ↦ P_C(G(t))` along a fixed contour cycle.** -/
theorem contDiffOn_rieszProjection_cycle {G : ℝ → Z →L[ℂ] Z} {s : Set ℝ} {m : ℕ∞} {C : Cycle}
    (hG : ContDiffOn ℝ m G s) (hC : ∀ t ∈ s, C.IsIn (resolventSet ℂ (G t))) :
    ContDiffOn ℝ m (fun t ↦ ((G t).toLinearMap.toPMap ⊤).rieszProjection C) s :=
  (((contDiffOn_rieszProjection_op C).of_le (by exact_mod_cast le_top)).comp
    (g := fun T : Z →L[ℂ] Z ↦ (T.toLinearMap.toPMap ⊤).rieszProjection C) (f := G) hG hC).congr
    fun _ _ ↦ rfl

/-- **`C^m` smoothness of `t ↦ rieszCommutatorInv (G t) C (B t)` along a fixed contour cycle.** -/
theorem contDiffOn_rieszCommutatorInv_cycle {G B : ℝ → Z →L[ℂ] Z} {s : Set ℝ} {m : ℕ∞}
    {C : Cycle} (hG : ContDiffOn ℝ m G s) (hB : ContDiffOn ℝ m B s)
    (hC : ∀ t ∈ s, C.IsIn (resolventSet ℂ (G t))) :
    ContDiffOn ℝ m (fun t ↦ rieszCommutatorInv (G t) C (B t)) s :=
  (((contDiffOn_rieszCommutatorInv_op C).of_le (by exact_mod_cast le_top)).comp
    (g := fun p : (Z →L[ℂ] Z) × (Z →L[ℂ] Z) ↦ rieszCommutatorInv p.1 C p.2)
    (f := fun t ↦ (G t, B t)) (hG.prodMk hB) fun t ht ↦ ⟨hC t ht, mem_univ _⟩).congr fun _ _ ↦ rfl

/-- **`C^m` smoothness of locally contour-isolated Riesz projection families.** -/
theorem contDiffOn_of_isLocallyContourIsolated {ι : Type*} {G : ℝ → Z →L[ℂ] Z}
    {P : ι → ℝ → Z →L[ℂ] Z} {s : Set ℝ} {m : ℕ∞}
    (hiso : IsLocallyContourIsolated G P s) (hG : ContDiffOn ℝ m G s) (j : ι) :
    ContDiffOn ℝ m (P j) s := fun t₀ ht₀ ↦ by
  obtain ⟨U, hU, C, hUC⟩ := hiso t₀ ht₀; have ht₀U : t₀ ∈ U := mem_of_mem_nhdsWithin ht₀ hU
  have hop : ContDiffAt ℝ m (fun T : Z →L[ℂ] Z ↦ (T.toLinearMap.toPMap ⊤).rieszProjection (C j))
      (G t₀) := ((contDiffOn_rieszProjection_op (C j)).of_le (by exact_mod_cast le_top)).contDiffAt
    ((isOpen_setOf_isIn_resolventSet (C j)).mem_nhds (hUC t₀ ht₀U j).1)
  refine (hop.comp_contDiffWithinAt t₀ (hG t₀ ht₀)).congr_of_eventuallyEq ?_ (hUC t₀ ht₀U j).2
  filter_upwards [hU] with t ht using (hUC t ht j).2

/-- **Local contour isolation from a uniform spectral gap `Δ > 0`.** -/
theorem isLocallyContourIsolated_of_uniformGap {ι : Type*} [Finite ι] {G : ℝ → Z →L[ℂ] Z}
    {P : ι → ℝ → Z →L[ℂ] Z} {σ : ι → ℝ → Set ℂ} {s : Set ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hG_cont : ContinuousOn G s) (hspec : ∀ t ∈ s, spectrum ℂ (G t) = ⋃ j, σ j t)
    (hcomp : ∀ t ∈ s, ∀ j, IsCompact (σ j t))
    (hgap : ∀ t ∈ s, ∀ j k, j ≠ k → ∀ z ∈ σ j t, ∀ w ∈ σ k t, Δ ≤ dist z w)
    (hdrift : ∀ t₀ ∈ s, ∀ᶠ t in 𝓝[s] t₀, ∀ j, ∀ z ∈ σ j t, ∃ w ∈ σ j t₀, dist z w < Δ / 3)
    (hP : ∀ t ∈ s, ∀ j C, ((G t).toLinearMap.toPMap ⊤).IsSpectralCycle (σ j t) C →
      P j t = ((G t).toLinearMap.toPMap ⊤).rieszProjection C) :
    IsLocallyContourIsolated G P s := fun t₀ ht₀ ↦ by
  classical
  cases nonempty_fintype ι; let Ω : ι → Set ℂ := fun k ↦ ⋃ w ∈ σ k t₀, Metric.ball w (Δ / 3)
  have hΩ_open : ∀ k, IsOpen (Ω k) := fun _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hσ_Ω₀ : ∀ k, σ k t₀ ⊆ Ω k := fun _ z hz ↦
    mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (by positivity)⟩
  have hΩ_disj : Pairwise fun j k ↦ Disjoint (Ω j) (Ω k) := fun j k hjk ↦
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      obtain ⟨w₁, hw₁, hd₁⟩ := mem_iUnion₂.mp hz1; obtain ⟨w₂, hw₂, hd₂⟩ := mem_iUnion₂.mp hz2
      rw [Metric.mem_ball] at hd₁ hd₂
      linarith [hgap t₀ ht₀ j k hjk w₁ hw₁ w₂ hw₂, dist_triangle_left w₁ w₂ z]
  choose C hC_in hC_null hC_wind using fun j ↦
    (hcomp t₀ ht₀ j).exists_cycle_windingNumber_eq_one (hΩ_open j) (hσ_Ω₀ j)
  let V : ι → Set ℂ := fun k ↦ Ω k ∩ Subtype.val ''
    {z : {z : ℂ // z ∉ Cycle.trace (C k)} | Cycle.windingNumber z (C k) = 1}
  have hV_open : ∀ k, IsOpen (V k) := fun k ↦ (hΩ_open k).inter <|
    (Cycle.isCompact_trace (C k)).isClosed.isOpen_compl.isOpenMap_subtypeVal _
      ((Cycle.isLocallyConstant_windingNumber (C k)).isOpen_fiber 1)
  have hV_mem : ∀ k z, z ∈ V k ↔ z ∈ Ω k ∧ z ∉ Cycle.trace (C k) ∧
      Cycle.windingNumber z (C k) = 1 := fun _ _ ↦ by simp [V, and_comm, and_left_comm]
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_pos_forall_spectrum_subset_of_isOpen (isOpen_iUnion hV_open)
    (by rw [hspec t₀ ht₀]; exact iUnion_subset fun k z hz ↦ mem_iUnion.mpr ⟨k, (hV_mem k z).mpr
      ⟨hσ_Ω₀ k hz, fun htr ↦ (Cycle.isIn_iff.mp (hC_in k) htr).2 hz, hC_wind k z hz⟩⟩)
  have hU_close : ∀ᶠ t in 𝓝[s] t₀, ‖G t - G t₀‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (hG_cont t₀ ht₀).eventually (Metric.ball_mem_nhds (G t₀) hδ)
  refine ⟨{t ∈ s | ‖G t - G t₀‖ < δ ∧ ∀ k, σ k t ⊆ Ω k}, ?_, C, fun t ⟨hts, hclose, hσ_Ω⟩ j ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hU_close, hdrift t₀ ht₀] with t hts hclose hdr
    exact ⟨hts, hclose, fun k z hz ↦ by
      obtain ⟨w, hw, hzw⟩ := hdr k z hz; exact mem_iUnion₂.mpr ⟨w, hw, hzw⟩⟩
  · have hspec_V : spectrum ℂ (G t) ⊆ ⋃ k, V k := hδ_spec (G t) hclose
    have hCj_res : (C j).IsIn (resolventSet ℂ (G t)) := Cycle.isIn_iff.mpr fun z hz ↦
      spectrum.notMem_iff.mp fun hzs ↦ by
        obtain ⟨k, hzk⟩ := mem_iUnion.mp (hspec_V hzs)
        obtain ⟨hzkΩ, hzk_tr, -⟩ := (hV_mem k z).mp hzk
        obtain rfl : j = k := by_contra fun hjk ↦
          disjoint_left.mp (hΩ_disj hjk) ((Cycle.isIn_iff.mp (hC_in j) hz).1) hzkΩ
        exact hzk_tr hz
    have hsdiff_eq : spectrum ℂ (G t) \ σ j t = ⋃ k ∈ Finset.univ.erase j, σ k t :=
      Set.ext fun z ↦ by
        simp only [Set.mem_sdiff, hspec t hts, mem_iUnion, Finset.mem_erase, Finset.mem_univ,
          and_true, exists_prop]
        exact ⟨fun ⟨⟨k, hk⟩, hzj⟩ ↦ ⟨k, fun hkj ↦ hzj (hkj ▸ hk), hk⟩, fun ⟨k, hkj, hk⟩ ↦
          ⟨⟨k, hk⟩, fun hzj ↦ disjoint_left.mp (hΩ_disj hkj) (hσ_Ω k hk) (hσ_Ω j hzj)⟩⟩
    refine ⟨hCj_res, hP t hts j (C j)
      { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
          (mem_continuousResolventSet_toPMap_top_iff (G t) z).mpr (Cycle.isIn_iff.mp hCj_res hz)
        subset_spectrum := by rw [spectrum_toPMap_top, hspec t hts]; exact subset_iUnion (σ · t) j
        isCompact := hcomp t hts j
        isClosed_sdiff := by
          rw [spectrum_toPMap_top, hsdiff_eq]
          exact (Finset.isCompact_biUnion _ fun k _ ↦ hcomp t hts k).isClosed
        windingNumber_eq_one := fun z hz ↦ by
          have hzs : z ∈ spectrum ℂ (G t) := by rw [hspec t hts]; exact mem_iUnion.mpr ⟨j, hz⟩
          obtain ⟨k, hzk⟩ := mem_iUnion.mp (hspec_V hzs)
          obtain ⟨hzkΩ, -, hzw⟩ := (hV_mem k z).mp hzk
          obtain rfl : j = k := by_contra fun hjk ↦ disjoint_left.mp (hΩ_disj hjk) (hσ_Ω j hz) hzkΩ
          exact hzw
        windingNumber_eq_zero := fun z hz ↦ by
          rw [spectrum_toPMap_top, hsdiff_eq] at hz; obtain ⟨k, hkj_mem, hzk⟩ := mem_iUnion₂.mp hz
          exact Cycle.isNullHomologous_iff.mp (hC_null j) z
            (disjoint_right.mp (hΩ_disj (Finset.mem_erase.mp hkj_mem).1.symm) (hσ_Ω k hzk)) }⟩

/-- **Second-resolvent `C^0` Riesz-projector perturbation bound.** -/
theorem norm_rieszProjection_sub_le {A B : Z →L[ℂ] Z} {C : Cycle}
    (hCA : C.IsIn (resolventSet ℂ A)) (hCB : C.IsIn (resolventSet ℂ B)) {M : ℝ} (hM : 0 ≤ M)
    (hMA : ∀ z ∈ C.trace, ‖resolvent A z‖ ≤ M) (hMB : ∀ z ∈ C.trace, ‖resolvent B z‖ ≤ M) :
    ‖(A.toLinearMap.toPMap ⊤).rieszProjection C - (B.toLinearMap.toPMap ⊤).rieszProjection C‖ ≤
      C.length / (2 * Real.pi) * M ^ 2 * ‖A - B‖ := by
  rw [← two_pi_I_inv_smul_integral_resolvent' hCA, ← two_pi_I_inv_smul_integral_resolvent' hCB,
    ← smul_sub, ← Cycle.integral_sub (continuousOn_resolvent_of_isIn hCA)
      (continuousOn_resolvent_of_isIn hCB)]
  refine (norm_two_pi_I_inv_smul_cycleIntegral_le (B := M ^ 2 * ‖A - B‖) fun z hz ↦ ?_).trans_eq
    (by ring)
  rw [spectrum.resolvent_sub_resolvent (Cycle.isIn_iff.mp hCA hz) (Cycle.isIn_iff.mp hCB hz)]
  exact (norm_mul_three_le hM (hMA z hz) (hMB z hz)).trans_eq (by ring)

/-- **Second-resolvent perturbation bound for `rieszCommutatorInv`.** -/
theorem norm_rieszCommutatorInv_sub_le {A B : Z →L[ℂ] Z} {C : Cycle}
    (hCA : C.IsIn (resolventSet ℂ A)) (hCB : C.IsIn (resolventSet ℂ B)) {M : ℝ} (hM : 0 ≤ M)
    (hMA : ∀ z ∈ C.trace, ‖resolvent A z‖ ≤ M) (hMB : ∀ z ∈ C.trace, ‖resolvent B z‖ ≤ M)
    (V W : Z →L[ℂ] Z) : ‖rieszCommutatorInv A C V - rieszCommutatorInv B C W‖ ≤
      C.length / (2 * Real.pi) * (2 * M ^ 3 * ‖V‖ * ‖A - B‖ + M ^ 2 * ‖V - W‖) := by
  have hRA := continuousOn_resolvent_of_isIn hCA; have hRB := continuousOn_resolvent_of_isIn hCB
  rw [rieszCommutatorInv_def, rieszCommutatorInv_def, ← smul_sub,
    ← Cycle.integral_sub (f := fun z ↦ resolvent A z * V * resolvent A z)
      (g := fun z ↦ resolvent B z * W * resolvent B z)
      ((hRA.mul continuousOn_const).mul hRA) ((hRB.mul continuousOn_const).mul hRB),
    neg_smul, norm_neg]
  refine norm_two_pi_I_inv_smul_cycleIntegral_le fun z hz ↦ ?_
  have hdR : ‖resolvent A z - resolvent B z‖ ≤ M ^ 2 * ‖A - B‖ := by
    rw [spectrum.resolvent_sub_resolvent (Cycle.isIn_iff.mp hCA hz) (Cycle.isIn_iff.mp hCB hz)]
    exact (norm_mul_three_le hM (hMA z hz) (hMB z hz)).trans_eq (by ring)
  have h1 := (norm_mul_three_le (by positivity) hdR (hMA z hz) (B := V)).trans_eq
    (by ring : M ^ 2 * ‖A - B‖ * ‖V‖ * M = M ^ 3 * ‖V‖ * ‖A - B‖)
  have h2 := (norm_mul_three_le hM (hMB z hz) hdR (B := V)).trans_eq
    (by ring : M * ‖V‖ * (M ^ 2 * ‖A - B‖) = M ^ 3 * ‖V‖ * ‖A - B‖)
  have h3 := (norm_mul_three_le hM (hMB z hz) (hMB z hz) (B := V - W)).trans_eq
    (by ring : M * ‖V - W‖ * M = M ^ 2 * ‖V - W‖)
  rw [show resolvent A z * V * resolvent A z - resolvent B z * W * resolvent B z =
      (resolvent A z - resolvent B z) * V * resolvent A z +
        resolvent B z * V * (resolvent A z - resolvent B z) +
        resolvent B z * (V - W) * resolvent B z by simp only [sub_mul, mul_sub]; abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- **Complex Fréchet derivative of `T ↦ P_C(T)`:** `-rosenblumInv T₀ T₀ C`. -/
theorem hasFDerivAt_rieszProjection {T₀ : Z →L[ℂ] Z} {C : Cycle}
    (hC : C.IsIn (resolventSet ℂ T₀)) :
    HasFDerivAt (fun T : Z →L[ℂ] Z ↦ (T.toLinearMap.toPMap ⊤).rieszProjection C)
      (-rosenblumInv T₀ T₀ C) T₀ := by
  obtain ⟨B₀, hB₀⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn
    (continuousOn_resolvent_of_isIn hC)
  set M₀ : ℝ := max B₀ 1; have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hMT₀ : ∀ z ∈ C.trace, ‖resolvent T₀ z‖ ≤ M₀ := fun z hz ↦ (hB₀ z hz).trans (le_max_left _ _)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  set K_bd : ℝ := C.length / (2 * Real.pi) * (2 * M₀ ^ 3) + 1
  have hK_pos : 0 < K_bd := by have := C.length_nonneg; positivity
  filter_upwards [Metric.ball_mem_nhds T₀
    (lt_min (by positivity : (0 : ℝ) < (2 * M₀)⁻¹) (div_pos hc hK_pos))] with T hT
  rw [Metric.mem_ball, dist_eq_norm] at hT
  have hmul : ‖T - T₀‖ * M₀ < 1 / 2 := (mul_lt_mul_of_pos_right (hT.trans_le (min_le_left _ _))
    hM₀).trans_eq (by field_simp [hM₀.ne'])
  have hCT : C.IsIn (resolventSet ℂ T) := Cycle.isIn_iff.mpr fun z hz ↦
    mem_resolventSet_of_norm_sub_mul_lt (Cycle.isIn_iff.mp hC hz) (hMT₀ z hz)
      (hmul.trans (by norm_num))
  have hMT : ∀ z ∈ C.trace, ‖resolvent T z‖ ≤ 2 * M₀ := fun z hz ↦ by
    have hden : (1 : ℝ) / 2 ≤ 1 - ‖T - T₀‖ * M₀ := by linarith
    exact (norm_resolvent_le_of_norm_sub_mul_lt (Cycle.isIn_iff.mp hC hz) (hMT₀ z hz)
      (hmul.trans (by norm_num))).trans ((by gcongr : M₀ / (1 - ‖T - T₀‖ * M₀) ≤ M₀ / (1 / 2))
      |>.trans_eq (by ring))
  have hRT := continuousOn_resolvent_of_isIn hCT; have hRT₀ := continuousOn_resolvent_of_isIn hC
  have hlin : (-rosenblumInv T₀ T₀ C) (T - T₀) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun z ↦ resolvent T₀ z * (T - T₀) * resolvent T₀ z) C := by
    rw [neg_apply, rosenblumInv_apply hC hC (T - T₀), neg_smul, neg_neg]; rfl
  rw [← two_pi_I_inv_smul_integral_resolvent' hCT, ← two_pi_I_inv_smul_integral_resolvent' hC,
    hlin, ← smul_sub, ← smul_sub, ← Cycle.integral_sub hRT hRT₀, ← Cycle.integral_sub
      (f := fun z ↦ resolvent T z - resolvent T₀ z) (hRT.sub hRT₀)
      (g := fun z ↦ resolvent T₀ z * (T - T₀) * resolvent T₀ z)
      ((hRT₀.mul continuousOn_const).mul hRT₀)]
  have hbd : ∀ z ∈ C.trace, ‖resolvent T z - resolvent T₀ z -
      resolvent T₀ z * (T - T₀) * resolvent T₀ z‖ ≤ 2 * M₀ ^ 3 * ‖T - T₀‖ ^ 2 := fun z hz ↦ by
    have hzT := Cycle.isIn_iff.mp hCT hz; have hzT₀ := Cycle.isIn_iff.mp hC hz
    rw [show resolvent T z - resolvent T₀ z - resolvent T₀ z * (T - T₀) * resolvent T₀ z =
        (resolvent T z * (T - T₀) * resolvent T₀ z) * (T - T₀) * resolvent T₀ z by
      rw [spectrum.resolvent_sub_resolvent hzT hzT₀, ← sub_mul, ← sub_mul,
        spectrum.resolvent_sub_resolvent hzT hzT₀] ]
    have h1 := norm_mul_three_le (by positivity) (hMT z hz) (hMT₀ z hz) (B := T - T₀)
    exact (norm_mul_three_le (by positivity) h1 (hMT₀ z hz) (B := T - T₀)).trans_eq (by ring)
  have hle2 : (K_bd - 1) * ‖T - T₀‖ * ‖T - T₀‖ ≤ K_bd * (c / K_bd) * ‖T - T₀‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (hT.trans_le (min_le_right _ _)).le
      (norm_nonneg _) hK_pos.le) (norm_nonneg _)
  exact ((norm_two_pi_I_inv_smul_cycleIntegral_le hbd).trans_eq
    (by simp only [K_bd]; ring)).trans (hle2.trans_eq (by rw [mul_div_cancel₀ c hK_pos.ne']))

/-- **Chain rule for `t ↦ P_C(A(t))` within `s ⊆ ℝ`.** -/
theorem hasDerivWithinAt_rieszProjection_comp {A : ℝ → Z →L[ℂ] Z} {A' : Z →L[ℂ] Z}
    {s : Set ℝ} {t : ℝ} {C : Cycle} (hA : HasDerivWithinAt A A' s t)
    (hC : C.IsIn (resolventSet ℂ (A t))) :
    HasDerivWithinAt (fun r ↦ ((A r).toLinearMap.toPMap ⊤).rieszProjection C)
      (-rieszCommutatorInv (A t) C A') s t := by
  refine (((hasFDerivAt_rieszProjection hC).restrictScalars ℝ).comp_hasDerivWithinAt t hA
    |>.congr_deriv ?_)
  change (-rosenblumInv (A t) (A t) C) A' = -rieszCommutatorInv (A t) C A'
  rw [neg_apply, rieszCommutatorInv_eq_rosenblumInv hC]

/-- **Explicit formula for `derivWithin` of `t ↦ P_C(A(t))`.** -/
theorem derivWithin_rieszProjection_comp {A : ℝ → Z →L[ℂ] Z} {s : Set ℝ} {t : ℝ} {C : Cycle}
    (hu : UniqueDiffWithinAt ℝ s t) (hA : DifferentiableWithinAt ℝ A s t)
    (hC : C.IsIn (resolventSet ℂ (A t))) :
    derivWithin (fun r ↦ ((A r).toLinearMap.toPMap ⊤).rieszProjection C) s t =
      -rieszCommutatorInv (A t) C (derivWithin A s t) :=
  (hasDerivWithinAt_rieszProjection_comp hA.hasDerivWithinAt hC).derivWithin hu

/-- **Second-resolvent `C^1` Riesz-projector difference bound.** -/
theorem norm_derivWithin_rieszProjection_sub_le {A B : ℝ → Z →L[ℂ] Z} {s : Set ℝ} {t : ℝ}
    {C : Cycle} (hu : UniqueDiffWithinAt ℝ s t) (hA : DifferentiableWithinAt ℝ A s t)
    (hB : DifferentiableWithinAt ℝ B s t) (hCA : C.IsIn (resolventSet ℂ (A t)))
    (hCB : C.IsIn (resolventSet ℂ (B t))) {M : ℝ} (hM : 0 ≤ M)
    (hMA : ∀ z ∈ C.trace, ‖resolvent (A t) z‖ ≤ M) (hMB : ∀ z ∈ C.trace, ‖resolvent (B t) z‖ ≤ M) :
    ‖derivWithin (fun r ↦ ((A r).toLinearMap.toPMap ⊤).rieszProjection C) s t -
        derivWithin (fun r ↦ ((B r).toLinearMap.toPMap ⊤).rieszProjection C) s t‖ ≤
      C.length / (2 * Real.pi) * (2 * M ^ 3 * ‖derivWithin A s t‖ * ‖A t - B t‖ +
        M ^ 2 * ‖derivWithin A s t - derivWithin B s t‖) := by
  rw [derivWithin_rieszProjection_comp hu hA hCA, derivWithin_rieszProjection_comp hu hB hCB,
    show -rieszCommutatorInv (A t) C (derivWithin A s t) -
        -rieszCommutatorInv (B t) C (derivWithin B s t) =
      -(rieszCommutatorInv (A t) C (derivWithin A s t) -
        rieszCommutatorInv (B t) C (derivWithin B s t)) by abel, norm_neg]
  exact norm_rieszCommutatorInv_sub_le hCA hCB hM hMA hMB (derivWithin A s t) (derivWithin B s t)

/-! ### Infinite-Order Endpoint Flatness -/

private lemma iteratedDerivWithin_Icc_left_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a c b : ℝ} (hcb : c ≤ b) (f : ℝ → F) (k : ℕ) {x : ℝ} (hx : x < c) :
    iteratedDerivWithin k f (Icc a c) x = iteratedDerivWithin k f (Icc a b) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hset : Icc a c =ᶠ[𝓝 x] Icc a b := by
      filter_upwards [Iio_mem_nhds hx] with y (hy : y < c)
      exact ⟨fun h ↦ ⟨h.1, h.2.trans hcb⟩, fun h ↦ ⟨h.1, hy.le⟩⟩
    have hfun : iteratedDerivWithin k f (Icc a c) =ᶠ[𝓝 x] iteratedDerivWithin k f (Icc a b) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using ih hy
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    exact hfun.derivWithin_eq_of_nhds.trans (derivWithin_congr_set hset)

/-- **Infinite-order endpoint flatness of `t ↦ P_C(G(t))`** on `[a, b]` (`a < b`). -/
theorem iteratedDerivWithin_rieszProjection_eq_zero {G : ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a < b)
    (hG : ContDiffOn ℝ ∞ G (Icc a b)) {C : Cycle} (hCa : C.IsIn (resolventSet ℂ (G a)))
    (hflat : ∀ k ≥ 1, iteratedDerivWithin k G (Icc a b) a = 0) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDerivWithin k (fun t ↦ ((G t).toLinearMap.toPMap ⊤).rieszProjection C)
      (Icc a b) a = 0 := by
  let U_C : Set (Z →L[ℂ] Z) := {T | C.IsIn (resolventSet ℂ T)}
  have hUC_open : IsOpen U_C := isOpen_setOf_isIn_resolventSet C
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hG.continuousOn a (left_mem_Icc.mpr hab.le)).eventually (hUC_open.mem_nhds hCa))
  set δ : ℝ := min (ε / 2) (b - a); have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr hab)
  have had_le : a + δ ≤ b := by linarith [min_le_right (ε / 2) (b - a)]
  let s₀ : Set ℝ := Icc a (a + δ); have hs₀_sub : s₀ ⊆ Icc a b := Icc_subset_Icc_right had_le
  have ha_s₀ : a ∈ s₀ := left_mem_Icc.mpr (by linarith)
  have hmaps : MapsTo G s₀ U_C := fun t ht ↦ hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2, min_le_left (ε / 2) (b - a)], hs₀_sub ht⟩
  let P_op : (Z →L[ℂ] Z) → Z →L[ℂ] Z := fun T ↦ (T.toLinearMap.toPMap ⊤).rieszProjection C
  change iteratedDerivWithin k (P_op ∘ G) (Icc a b) a = 0
  rw [← iteratedDerivWithin_Icc_left_eq had_le (P_op ∘ G) k (by linarith : a < a + δ),
    iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition
      ((contDiffOn_rieszProjection_op C) (G a) hCa) ((hG.mono hs₀_sub) a ha_s₀)
      hUC_open.uniqueDiffOn (uniqueDiffOn_Icc (by linarith)) ha_s₀ hmaps
      (by exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; let j₀ : Fin p.length := p.index ⟨0, hk⟩
  refine ContinuousMultilinearMap.map_coord_zero _ j₀ ?_
  rw [iteratedDerivWithin_Icc_left_eq had_le G (p.partSize j₀) (by linarith)]
  exact hflat (p.partSize j₀) (p.partSize_pos j₀)

/-- **Infinite-order endpoint flatness of locally contour-isolated Riesz projection families.** -/
theorem iteratedDerivWithin_of_isLocallyContourIsolated_eq_zero {ι : Type*}
    {G : ℝ → Z →L[ℂ] Z} {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a < b)
    (hiso : IsLocallyContourIsolated G P (Icc a b)) (hG : ContDiffOn ℝ ∞ G (Icc a b))
    (hflat : ∀ k ≥ 1, iteratedDerivWithin k G (Icc a b) a = 0) (j : ι) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDerivWithin k (P j) (Icc a b) a = 0 := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le; obtain ⟨U, hU, C, hUC⟩ := hiso a ha
  have haU : a ∈ U := mem_of_mem_nhdsWithin ha hU
  have heq : P j =ᶠ[𝓝[Icc a b] a] fun t ↦ ((G t).toLinearMap.toPMap ⊤).rieszProjection (C j) := by
    filter_upwards [hU] with t ht using (hUC t ht j).2
  rw [heq.iteratedDerivWithin_eq (hUC a haU j).2]
  exact iteratedDerivWithin_rieszProjection_eq_zero hab hG (hUC a haU j).1 hflat hk

/-- **Infinite-order endpoint vanishing of `katoGenerator P a b`** (for all `k : ℕ`). -/
theorem iteratedDerivWithin_katoGenerator_eq_zero {ι : Type*} [Fintype ι]
    {G : ℝ → Z →L[ℂ] Z} {P : ι → ℝ → Z →L[ℂ] Z} {a b : ℝ} (hab : a < b)
    (hiso : IsLocallyContourIsolated G P (Icc a b)) (hG : ContDiffOn ℝ ∞ G (Icc a b))
    (hflat : ∀ k ≥ 1, iteratedDerivWithin k G (Icc a b) a = 0) (k : ℕ) :
    iteratedDerivWithin k (katoGenerator P a b) (Icc a b) a = 0 := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le; have hu := uniqueDiffOn_Icc hab
  have hP_reg := contDiffOn_of_isLocallyContourIsolated hiso hG
  have hPk : ∀ j, ContDiffWithinAt ℝ k (P j) (Icc a b) a := fun j ↦
    ((hP_reg j).of_le (by exact_mod_cast le_top)) a ha
  have hdPk : ∀ j, ContDiffWithinAt ℝ k (derivWithin (P j) (Icc a b)) (Icc a b) a := fun j ↦
    ((hP_reg j).derivWithin hu (m := k) (by exact_mod_cast le_top)) a ha
  rw [show katoGenerator P a b = fun t ↦ ∑ j ∈ Finset.univ, derivWithin (P j) (Icc a b) t * P j t
      from funext (katoGenerator_def P a b),
    iteratedDerivWithin_fun_sum ha hu fun j _ ↦ (hdPk j).mul (hPk j)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change iteratedDerivWithin k (derivWithin (P j) (Icc a b) * P j) (Icc a b) a = 0
  rw [iteratedDerivWithin_mul ha hu (hdPk j) (hPk j)]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← iteratedDerivWithin_succ',
    iteratedDerivWithin_of_isLocallyContourIsolated_eq_zero hab hiso hG hflat j (Nat.succ_pos i),
    mul_zero, zero_mul]
end BanachSpace
/-! ### Hilbert-Space Self-Adjointness and `EuclideanSpace ℂ (Fin 2)` Witnesses -/
/-- **Hilbert-space self-adjointness of Riesz projections** of a self-adjoint operator `G`. -/
theorem isSelfAdjoint_rieszProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : H →L[ℂ] H} (hG : IsSelfAdjoint G) {W : Set ℂ} {C : Cycle}
    (hC : (G.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    IsSelfAdjoint ((G.toLinearMap.toPMap ⊤).rieszProjection C) := by
  set P := (G.toLinearMap.toPMap ⊤).rieszProjection C
  set M := LinearMap.range P.toLinearMap; set N := LinearMap.ker P.toLinearMap
  have : CompleteSpace M := (LinearPMap.isClosed_range_rieszProjection hC).completeSpace_coe
  have : CompleteSpace N := (LinearPMap.isClosed_ker_rieszProjection _ C).completeSpace_coe
  let G_M : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC
  have hinv := LinearPMap.isInvariant_ker_rieszProjection hC.isIn_resolventSet
  let G_N : N →L[ℂ] N := (G.comp N.subtypeL).codRestrict N fun y ↦
    hinv.apply_mem ⟨(y : H), Submodule.mem_top⟩ y.property
  have hGN_eq : G_N.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
    refine LinearPMap.ext (by
      ext u; change u ∈ (⊤ : Submodule ℂ N) ↔ _
      rw [LinearPMap.mem_spectralPartOnKer_domain]; exact ⟨fun _ ↦ ⟨⟩, fun _ ↦ ⟨⟩⟩)
      fun x _ hy ↦ Subtype.ext <| by
        change (G_N x : H) = ((LinearPMap.spectralPartOnKer hC.isIn_resolventSet ⟨x, hy⟩ : N) : H)
        rw [LinearPMap.coe_spectralPartOnKer_apply]; rfl
  have hdisj : Disjoint (spectrum ℂ G_N) (spectrum ℂ G_M) := by
    rw [← spectrum_toPMap_top G_N, hGN_eq, LinearPMap.spectrum_spectralPartOnKer hC,
      LinearPMap.spectrum_spectralPartOnRange hC]
    exact Set.disjoint_left.mpr fun _ hz1 hz2 ↦ hz1.2 hz2
  have hG_symm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hG
  let S : M →L[ℂ] N := N.subtypeL.adjoint ∘L M.subtypeL
  have hS_in : ∀ (x : M) (y : N), inner ℂ (S x) y = inner ℂ (x : H) (y : H) := fun x y ↦
    ContinuousLinearMap.adjoint_inner_left N.subtypeL y (x : H)
  have hsylv : G_N.sylvester G_M S = 0 := by
    ext x; refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_; set y : N := (G_N.sylvester G_M S) x
    change inner ℂ ((G_N.sylvester G_M S) x) y = 0; rw [sylvester_apply, sub_apply, inner_sub_left]
    have h1 : inner ℂ (G_N (S x)) y = inner ℂ (G (x : H)) (y : H) :=
      (hG_symm _ _).trans ((hS_in x (G_N y)).trans (hG_symm _ _).symm)
    have h2 : inner ℂ (S (G_M x)) y = inner ℂ (G (x : H)) (y : H) := by
      rw [hS_in (G_M x) y, LinearPMap.coe_spectralPartOnRange_apply]; rfl
    change inner ℂ (G_N (S x)) y - inner ℂ (S (G_M x)) y = 0; rw [h1, h2, sub_self]
  obtain ⟨u, hu⟩ := isUnit_sylvester_of_disjoint_spectrum hdisj
  have hS0 : S = 0 := by
    have hinv_u : u.inv (u.val S) = S := DFunLike.congr_fun u.inv_val S
    rw [← hinv_u, show u.val S = 0 from hu.symm ▸ hsylv, map_zero]
  have horth : ∀ (x : M) (y : N), inner ℂ (x : H) (y : H) = 0 := fun x y ↦ by
    rw [← hS_in x y, hS0, zero_apply, inner_zero_left]
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  have hmN : ∀ w, w - P w ∈ N := fun w ↦ by
    change P (w - P w) = 0; rw [P.map_sub, LinearPMap.rieszProjection_apply_idem hC, sub_self]
  have h1 : inner ℂ (P u) (v - P v) = 0 := horth ⟨P u, ⟨u, rfl⟩⟩ ⟨v - P v, hmN v⟩
  have h2 : inner ℂ (u - P u) (P v) = 0 := by
    rw [← inner_conj_symm, horth ⟨P v, ⟨v, rfl⟩⟩ ⟨u - P u, hmN u⟩, map_zero]
  rw [inner_sub_right] at h1; rw [inner_sub_left] at h2
  exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm

private lemma diagTwoOp_eq_smul_coordProjFinTwo (c₀ c₁ : ℂ) :
    LinearPMap.diagTwoOp c₀ c₁ = c₀ • coordProjFinTwo 0 + c₁ • coordProjFinTwo 1 := by
  ext v m; fin_cases m <;> simp

private lemma rieszProjection_diagTwoOp_pair {c₀ c₁ : ℂ} (hne : c₀ ≠ c₁) :
    let D := (LinearPMap.diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤
    (∀ C, D.IsSpectralCycle {c₀} C → D.rieszProjection C = coordProjFinTwo 0) ∧
      (∀ C, D.IsSpectralCycle {c₁} C → D.rieszProjection C = coordProjFinTwo 1) := by
  intro A; have hsp₀ := LinearPMap.isSimpleSpectralPole_diagTwoOp_left hne
  have hleft : ∀ C, A.IsSpectralCycle {c₀} C → A.rieszProjection C = coordProjFinTwo 0 :=
    fun C hC ↦ by
      rw [← LinearPMap.pointRieszProjection_eq_rieszProjection hsp₀.isIsolated hC,
        LinearPMap.pointRieszProjection_diagTwoOp_left hne]
      simpa using diagTwoOp_eq_smul_coordProjFinTwo 1 0
  refine ⟨hleft, fun C₁ hC₁ ↦ ?_⟩; obtain ⟨C₀, hC₀⟩ := hsp₀.isIsolated.exists_isSpectralCycle
  have hu : {c₀} ∪ {c₁} = spectrum ℂ (LinearPMap.diagTwoOp c₀ c₁) := by
    rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp, union_singleton, pair_comm]
  have hsum : A.rieszProjection C₀ + A.rieszProjection C₁ = 1 := by
    rw [← A.rieszProjection_add_cycle C₀ C₁]
    exact rieszProjection_spectrum_eq_one (hu ▸ hC₀.add hC₁ (Set.disjoint_singleton.mpr hne))
  rw [show A.rieszProjection C₁ = 1 - coordProjFinTwo 0 from
    hleft C₀ hC₀ ▸ eq_sub_of_add_eq' hsum]; ext v m; fin_cases m <;> simp

/-- **Positive witness for `IsLocallyContourIsolated` on `EuclideanSpace ℂ (Fin 2)`.** -/
theorem isLocallyContourIsolated_diagTwoOp_witness :
    IsLocallyContourIsolated (fun t : ℝ ↦ LinearPMap.diagTwoOp (-((1 + t : ℝ) : ℂ) * Complex.I)
        (((1 + t : ℝ) : ℂ) * Complex.I)) (fun i _ ↦ coordProjFinTwo i) (Icc 0 1) ∧
      coordProjFinTwo 0 ≠ 0 ∧ coordProjFinTwo 1 ≠ 0 := by
  let g : Fin 2 → ℝ → ℂ :=
    ![fun t ↦ -((1 + t : ℝ) : ℂ) * Complex.I, fun t ↦ ((1 + t : ℝ) : ℂ) * Complex.I]
  let G := fun t ↦ LinearPMap.diagTwoOp (g 0 t) (g 1 t)
  have hg_cont : ∀ j, Continuous (g j) := fun j ↦ by fin_cases j <;> dsimp [g] <;> fun_prop
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    rw [show G = fun t ↦ g 0 t • coordProjFinTwo 0 + g 1 t • coordProjFinTwo 1 from
      funext fun t ↦ diagTwoOp_eq_smul_coordProjFinTwo (g 0 t) (g 1 t)]; fun_prop
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, 2 ≤ dist (g 0 t) (g 1 t) := fun t ht ↦ by
    rw [dist_eq_norm, show g 0 t - g 1 t = -((2 * (1 + t) : ℝ) : ℂ) * Complex.I by simp [g]; ring,
      norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
  refine ⟨isLocallyContourIsolated_of_uniformGap (σ := fun j t ↦ {g j t}) (Δ := 2)
    (by norm_num) hG_cont ?_ (fun _ _ _ ↦ isCompact_singleton) ?_ ?_ ?_,
    coordProjFinTwo_ne_zero 0, coordProjFinTwo_ne_zero 1⟩
  · intro t _; rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
    ext z; simp only [mem_insert_iff, mem_singleton_iff, mem_iUnion, Fin.exists_fin_two]
    dsimp [g]; tauto
  · intro t ht j k hjk z hz w hw; rw [mem_singleton_iff.mp hz, mem_singleton_iff.mp hw]
    fin_cases j <;> fin_cases k <;>
      first | exact (hjk rfl).elim | exact hdist t ht | (rw [dist_comm]; exact hdist t ht)
  · intro t₀ _; refine Filter.eventually_all.mpr fun j ↦ ?_
    filter_upwards [((hg_cont j).continuousAt.continuousWithinAt).eventually
      (Metric.ball_mem_nhds (g j t₀) (by norm_num : (0 : ℝ) < 2 / 3))] with t ht z hz
    exact ⟨g j t₀, mem_singleton _, mem_singleton_iff.mp hz ▸ ht⟩
  · intro t ht j C hC
    have hne : g 0 t ≠ g 1 t := dist_pos.mp (lt_of_lt_of_le (by norm_num) (hdist t ht))
    fin_cases j
    · exact ((rieszProjection_diagTwoOp_pair hne).1 C hC).symm
    · exact ((rieszProjection_diagTwoOp_pair hne).2 C hC).symm

/-- **Negative crossing witness on `EuclideanSpace ℂ (Fin 2)`.** -/
theorem not_isLocallyContourIsolated_crossing_witness :
    let G_cross : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun t ↦ LinearPMap.diagTwoOp (-(t : ℂ) * Complex.I) ((t : ℂ) * Complex.I)
    (∀ t ∈ Ioc (0 : ℝ) 1, ∃ C₀ C₁ : Cycle,
        ((G_cross t).toLinearMap.toPMap ⊤).IsSpectralCycle {-(t : ℂ) * Complex.I} C₀ ∧
          ((G_cross t).toLinearMap.toPMap ⊤).IsSpectralCycle {(t : ℂ) * Complex.I} C₁ ∧
          ((G_cross t).toLinearMap.toPMap ⊤).rieszProjection C₀ = coordProjFinTwo 0 ∧
          ((G_cross t).toLinearMap.toPMap ⊤).rieszProjection C₁ = coordProjFinTwo 1) ∧
      ¬ IsLocallyContourIsolated G_cross (fun i _ ↦ coordProjFinTwo i) (Icc 0 1) := by
  intro G_cross; refine ⟨fun t ht ↦ ?_, fun hiso ↦ ?_⟩
  · have hne : -(t : ℂ) * Complex.I ≠ (t : ℂ) * Complex.I := fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith [ht.1]
    have hsp : spectrum ℂ (G_cross t) = {-(t : ℂ) * Complex.I, (t : ℂ) * Complex.I} := by
      rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
    obtain ⟨C₀, hC₀⟩ := exists_isSpectralCycle_of_subset_spectrum (G_cross t)
      (Λ := {-(t : ℂ) * Complex.I}) (by rw [hsp]; simp)
    obtain ⟨C₁, hC₁⟩ := exists_isSpectralCycle_of_subset_spectrum (G_cross t)
      (Λ := {(t : ℂ) * Complex.I}) (by rw [hsp]; simp)
    exact ⟨C₀, C₁, hC₀, hC₁, (rieszProjection_diagTwoOp_pair hne).1 C₀ hC₀,
      (rieszProjection_diagTwoOp_pair hne).2 C₁ hC₁⟩
  · have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    obtain ⟨U, hU, C, hUC⟩ := hiso 0 h0_mem
    obtain ⟨hC0_in, hP0_eq⟩ := hUC 0 (mem_of_mem_nhdsWithin h0_mem hU) 0
    rw [show G_cross 0 = LinearPMap.diagTwoOp 0 0 by simp [G_cross] ] at hC0_in hP0_eq
    let idOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    have hcongr : Cycle.integral
        (fun s ↦ (1 : ℂ) • ((LinearPMap.diagTwoOp 0 0).toLinearMap.toPMap ⊤).resolvent s) (C 0) =
        Cycle.integral (fun z : ℂ ↦ z⁻¹) (C 0) • idOp := by
      rw [← Cycle.integral_smul_const]; refine Cycle.integral_congr fun z hz ↦ ?_
      have hz0 : z ≠ 0 := fun h ↦ by
        subst h
        have hm := (mem_continuousResolventSet_toPMap_top_iff _ 0).mpr (Cycle.isIn_iff.mp hC0_in hz)
        exact (LinearPMap.mem_spectrum_iff _ 0).mp (by rw [LinearPMap.spectrum_diagTwoOp]; simp) hm
      rw [one_smul, LinearPMap.resolvent_diagTwoOp hz0 hz0]; ext v m; fin_cases m <;> simp [idOp]
    rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def, hcongr, smul_smul] at hP0_eq
    generalize (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral (fun z : ℂ ↦ z⁻¹) (C 0) = c
      at hP0_eq
    have he0 := congrArg (fun T ↦ T (EuclideanSpace.single 0 1) 0) hP0_eq
    have he1 := congrArg (fun T ↦ T (EuclideanSpace.single 1 1) 1) hP0_eq
    simp [idOp, EuclideanSpace.single] at he0 he1; exact one_ne_zero (he0.trans he1.symm)
end ContinuousLinearMap
end
