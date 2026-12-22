module

public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Order-`ν` Semismoothness, Dependent Block-Diagonal Calculus, and Local Inexact SSN Bounds

Multifunction-relative order-`ν` semismoothness (`ν > 0`) on real normed and inner product spaces
(Qi & Sun 1993; Ulbrich 2011), bridging `o(‖h‖)` semismoothness and `O(‖h‖ ^ 2)` strong
semismoothness (`ν = 1`), together with linear and affine-composition closure, heterogeneous finite
`PiLp 2` block-diagonal operators, local Q-superlinear and fractional-order inexact Semismooth
Newton step bounds, and `C¹` rectified-power sharpness witnesses.

## Main declarations

- **Order-`ν` semismoothness & hierarchy**: `Optimization.IsOrderSemismoothWrtAt`,
  `Optimization.isOrderSemismoothWrtAt_def`, `Optimization.isOrderSemismoothWrtAt_iff`,
  `Optimization.IsOrderSemismoothWrtAt.pos`,
  `Optimization.IsOrderSemismoothWrtAt.isSemismoothWrtAt`,
  `Optimization.IsOrderSemismoothWrtAt.mono`, `Optimization.isOrderSemismoothWrtAt_one_iff`.
- **Linear & affine composition calculus**: `Optimization.isSemismoothWrtAt_affine`,
  `Optimization.isOrderSemismoothWrtAt_affine`, `Optimization.IsSemismoothWrtAt.add`,
  `Optimization.IsSemismoothWrtAt.smul`, `Optimization.IsSemismoothWrtAt.sub`,
  `Optimization.IsSemismoothWrtAt.id_sub`, `Optimization.IsSemismoothWrtAt.comp_affine`,
  `Optimization.IsOrderSemismoothWrtAt.add`, `Optimization.IsOrderSemismoothWrtAt.smul`,
  `Optimization.IsOrderSemismoothWrtAt.sub`, `Optimization.IsOrderSemismoothWrtAt.id_sub`,
  `Optimization.IsOrderSemismoothWrtAt.comp_affine`.
- **Dependent `PiLp 2` block-diagonal operators**: `Optimization.depBlockDiagCLM`,
  `Optimization.depBlockDiagCLM_def`, `Optimization.depBlockDiagCLM_apply`,
  `Optimization.norm_depBlockDiagCLM_le`, `Optimization.continuous_depBlockDiagCLM`,
  `Optimization.depBlockDiagSet`, `Optimization.depBlockDiagSet_def`,
  `Optimization.mem_depBlockDiagSet_iff`, `Optimization.isCompactUSCAt_depBlockDiagSet`,
  `Optimization.isSemismoothWrtAt_depBlockDiag`,
  `Optimization.isOrderSemismoothWrtAt_depBlockDiag`.
- **Local inexact SSN step bounds**: `Optimization.ssn_local_step_littleO`,
  `Optimization.ssn_local_step_order_bound`, `Optimization.ssn_local_step_order`.
- **Non-vacuity & sharpness witnesses**: `Optimization.hasStrictFDerivAt_max_zero_rpow`,
  `Optimization.clarkeJacobian_max_zero_rpow`, `Optimization.isOrderSemismoothWrtAt_max_zero_rpow`,
  `Optimization.isOrderSemismoothWrtAt_clarkeJacobian_max_zero_rpow`,
  `Optimization.not_isOrderSemismoothWrtAt_max_zero_rpow_of_gt`,
  `Optimization.exists_orderSemismooth_not_stronglySemismooth_fin2`.

## Formalization Notes

None.

## References

* Andre Milzarek, Fabian Schaipp, Michael Ulbrich, *A Semismooth Newton Stochastic Proximal
  Point Algorithm with Variance Reduction*, arXiv:2204.00406 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Optimization

/-! ### Private Real-Power and Multifunction Helpers -/

private lemma rpow_one_add_mul {t ν : ℝ} (ht : 0 ≤ t) (h1ν : 0 < 1 + ν) :
    t ^ (1 + ν) = t ^ ν * t := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [Real.zero_rpow h1ν.ne', mul_zero]
  · rw [add_comm, Real.rpow_add htpos, Real.rpow_one]

private lemma rpow_le_rpow_of_le_one {t α β : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hα : 0 < α) (hαβ : α ≤ β) : t ^ β ≤ t ^ α := by
  rcases ht0.eq_or_lt with rfl | htpos
  · rw [Real.zero_rpow (hα.trans_le hαβ).ne', Real.zero_rpow hα.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge htpos ht1 hαβ

private lemma tendsto_const_mul_norm_rpow_zero {E : Type*} [SeminormedAddCommGroup E]
    (C : ℝ) {ν : ℝ} (hν : 0 < ν) : Tendsto (fun h : E ↦ C * ‖h‖ ^ ν) (𝓝 0) (𝓝 0) := by
  have h0 : Tendsto (fun h : E ↦ ‖h‖) (𝓝 (0 : E)) (𝓝 0) := by
    simpa using continuous_norm.tendsto (0 : E)
  have h1 := h0.rpow_const (Or.inr hν.le)
  rw [Real.zero_rpow hν.ne'] at h1
  simpa using h1.const_mul C

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set S : ℝ := ∑ i ∈ s, a i
  rcases (Finset.sum_nonneg ha).eq_or_lt with hS0 | hS_pos
  · have hall0 := (Finset.sum_eq_zero_iff_of_nonneg ha).1 hS0.symm
    change ∑ i ∈ s, a i ^ p ≤ S ^ p
    rw [show S = 0 from hS0.symm, Real.zero_rpow hp0.ne', Finset.sum_eq_zero fun i hi ↦ by
      rw [hall0 i hi, Real.zero_rpow hp0.ne']]
  · have hdiv : ∑ i ∈ s, (a i / S) ^ p ≤ 1 :=
      (Finset.sum_le_sum fun i hi ↦ by
        simpa using rpow_le_rpow_of_le_one (div_nonneg (ha i hi) hS_pos.le)
          ((div_le_one hS_pos).2 (Finset.single_le_sum ha hi)) zero_lt_one hp).trans_eq
        ((Finset.sum_div s a S).symm.trans (div_self hS_pos.ne'))
    have hSp : 0 < S ^ p := Real.rpow_pos_of_pos hS_pos p
    have hmul := mul_le_mul_of_nonneg_right hdiv hSp.le
    rw [one_mul, Finset.sum_mul] at hmul
    exact (Finset.sum_le_sum fun i hi ↦ by
      rw [Real.div_rpow (ha i hi) hS_pos.le p, div_mul_cancel₀ _ hSp.ne']).trans hmul

private lemma singleton_id_sub_image_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝓜 : E → Set (E →L[ℝ] E)) :
    (fun y : E ↦ {ContinuousLinearMap.id ℝ E} + ((-1 : ℝ) • ·) '' 𝓜 y) =
      fun y ↦ (fun M ↦ ContinuousLinearMap.id ℝ E - M) '' 𝓜 y := by
  ext y M; constructor
  · rintro ⟨A, hA, _, ⟨N, hN, rfl⟩, rfl⟩
    exact ⟨N, hN, by rw [mem_singleton_iff.1 hA]; simp [sub_eq_add_neg]⟩
  · rintro ⟨N, hN, rfl⟩
    exact ⟨ContinuousLinearMap.id ℝ E, mem_singleton _, (-1 : ℝ) • N, ⟨N, hN, rfl⟩, by
      simp [sub_eq_add_neg]⟩

private lemma isCompactUSCAt_comp_affine {E F E' F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {𝓜 : E → Set (E →L[ℝ] F)} (B : F →L[ℝ] F') (A : E' →L[ℝ] E) (c : E) {x : E'}
    (hu : IsCompactUSCAt 𝓜 (A x + c)) :
    IsCompactUSCAt (fun y ↦ (fun M ↦ B.comp (M.comp A)) '' 𝓜 (A y + c)) x := by
  have hAff : Continuous (fun y : E' ↦ A y + c) := A.continuous.add continuous_const
  have hL : Continuous (fun M : E →L[ℝ] F ↦ B.comp (M.comp A)) :=
    (ContinuousLinearMap.compL ℝ E' F F' B).continuous.comp
      ((ContinuousLinearMap.compL ℝ E' E F).flip A).continuous
  refine ⟨hu.isCompact.image hL, fun ε hε ↦ ?_⟩
  let den : ℝ := ‖B‖ * ‖A‖ + 1
  filter_upwards [hAff.continuousAt.preimage_mem_nhds
    (hu.2 (ε / den) (div_pos hε (by positivity)))] with y hy
  refine ⟨hy.1.image _, ?_⟩
  rintro M ⟨N, hN, rfl⟩
  obtain ⟨N₀, hN₀, hdN⟩ := hy.2 N hN
  refine ⟨B.comp (N₀.comp A), mem_image_of_mem _ hN₀, ?_⟩
  have hcomp : B.comp (N.comp A) - B.comp (N₀.comp A) = B.comp ((N - N₀).comp A) := by ext v; simp
  have hle : ‖B.comp ((N - N₀).comp A)‖ ≤ ‖B‖ * ‖A‖ * (ε / den) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg B)).trans <|
        by simpa [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hdN.le (mul_nonneg (norm_nonneg B) (norm_nonneg A))
  rw [hcomp]
  exact hle.trans_lt <| by
    rw [mul_div_assoc']
    exact (div_lt_iff₀ (by positivity)).2
      (by nlinarith [mul_nonneg (norm_nonneg B) (norm_nonneg A)])

private lemma lipschitz_and_dir_comp_affine {E F E' F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G : E → F} (B : F →L[ℝ] F') (A : E' →L[ℝ] E) (c : E) {x : E'}
    (hlip : ∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 (A x + c) ∧ LipschitzOnWith K G U)
    (hdir : ∃ D, HasRightDirDerivAt G D (A x + c)) :
    (∃ (K' : ℝ≥0) (U' : Set E'), U' ∈ 𝓝 x ∧ LipschitzOnWith K' (fun y ↦ B (G (A y + c))) U') ∧
      ∃ D', HasRightDirDerivAt (fun y ↦ B (G (A y + c))) D' x := by
  obtain ⟨K, U, hU, hl⟩ := hlip; obtain ⟨D, hd⟩ := hdir
  refine ⟨⟨‖B‖₊ * K * ‖A‖₊, (fun y ↦ A y + c) ⁻¹' U,
      (A.continuous.add continuous_const).continuousAt.preimage_mem_nhds hU, ?_⟩,
    ⟨fun v ↦ B (D (A v)), fun v ↦
      ((B.continuous.tendsto (D (A v))).comp (hd (A v))).congr fun t ↦ by
        simp [map_add, map_sub, map_smul, add_assoc, add_comm c]⟩⟩
  refine lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_
  have h2 := (lipschitzOnWith_iff_dist_le_mul.1 hl) _ hy _ hz
  simp only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
    show A y + c - (A z + c) = A (y - z) by rw [map_sub]; abel] at h2 ⊢
  calc ‖B (G (A y + c)) - B (G (A z + c))‖
      = ‖B (G (A y + c) - G (A z + c))‖ := by rw [map_sub]
    _ ≤ ‖B‖ * ‖G (A y + c) - G (A z + c)‖ := B.le_opNorm _
    _ ≤ ‖B‖ * (K * (‖A‖ * ‖y - z‖)) := mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left (A.le_opNorm _) K.coe_nonneg)) (norm_nonneg B)
    _ = ‖B‖ * K * ‖A‖ * ‖y - z‖ := by ring

/-! ### Section 1: Order-`ν` Semismoothness and Hierarchy -/

section OrderSemismoothCore

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Order-`ν` semismoothness (`ν > 0`) of `G : E → F` at `x` with respect to a generalized-Jacobian
multifunction `𝓜`: `0 < ν`, local Lipschitz continuity of `G` at `x`, compact-USC `𝓜` at `x`,
right directional differentiability of `G` at `x`, and `O(‖h‖ ^ (1 + ν))` Taylor approximation
near `0`. -/
def IsOrderSemismoothWrtAt (ν : ℝ) (G : E → F) (𝓜 : E → Set (E →L[ℝ] F)) (x : E) : Prop :=
  0 < ν ∧ (∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K G U) ∧
    IsCompactUSCAt 𝓜 x ∧ (∃ D, HasRightDirDerivAt G D x) ∧
    ∃ C ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ∀ M ∈ 𝓜 (x + h), ‖G (x + h) - G x - M h‖ ≤ C * ‖h‖ ^ (1 + ν)

/-- Definitional unfolding of `IsOrderSemismoothWrtAt`. -/
theorem isOrderSemismoothWrtAt_def (ν : ℝ) (G : E → F) (𝓜 : E → Set (E →L[ℝ] F)) (x : E) :
    IsOrderSemismoothWrtAt ν G 𝓜 x =
      (0 < ν ∧ (∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K G U) ∧
        IsCompactUSCAt 𝓜 x ∧ (∃ D, HasRightDirDerivAt G D x) ∧
        ∃ C ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ∀ M ∈ 𝓜 (x + h),
          ‖G (x + h) - G x - M h‖ ≤ C * ‖h‖ ^ (1 + ν)) := rfl

@[simp, grind =]
theorem isOrderSemismoothWrtAt_iff {ν : ℝ} {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {x : E} :
    IsOrderSemismoothWrtAt ν G 𝓜 x ↔
      0 < ν ∧ (∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K G U) ∧
        IsCompactUSCAt 𝓜 x ∧ (∃ D, HasRightDirDerivAt G D x) ∧
        ∃ C ≥ 0, ∀ᶠ h in 𝓝 (0 : E), ∀ M ∈ 𝓜 (x + h),
          ‖G (x + h) - G x - M h‖ ≤ C * ‖h‖ ^ (1 + ν) := Iff.rfl

/-- Strict positivity `0 < ν` of the semismoothness order `ν`. -/
theorem IsOrderSemismoothWrtAt.pos {ν : ℝ} {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {x : E}
    (h : IsOrderSemismoothWrtAt ν G 𝓜 x) : 0 < ν := h.1

/-- Order-`ν` semismoothness implies semismoothness with respect to the same multifunction. -/
theorem IsOrderSemismoothWrtAt.isSemismoothWrtAt {ν : ℝ} {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)}
    {x : E} (h : IsOrderSemismoothWrtAt ν G 𝓜 x) : IsSemismoothWrtAt G 𝓜 x := by
  obtain ⟨hν, hlip, husc, hdir, C, _, hord⟩ := h
  refine ⟨hlip, husc, hdir, fun ε hε ↦ ?_⟩
  filter_upwards [hord, (tendsto_const_mul_norm_rpow_zero C hν).eventually (Iic_mem_nhds hε)]
    with h hh hle M hM
  calc ‖G (x + h) - G x - M h‖ ≤ C * ‖h‖ ^ (1 + ν) := hh M hM
    _ = (C * ‖h‖ ^ ν) * ‖h‖ := by rw [rpow_one_add_mul (norm_nonneg h) (by linarith), mul_assoc]
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg h)

/-- Monotonicity of `IsOrderSemismoothWrtAt` in the exponent: if `0 < ν₁ ≤ ν₂`, order-`ν₂`
semismoothness implies order-`ν₁` semismoothness with respect to the same multifunction. -/
theorem IsOrderSemismoothWrtAt.mono {ν₁ ν₂ : ℝ} {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {x : E}
    (hν₁ : 0 < ν₁) (hle : ν₁ ≤ ν₂) (h : IsOrderSemismoothWrtAt ν₂ G 𝓜 x) :
    IsOrderSemismoothWrtAt ν₁ G 𝓜 x := by
  obtain ⟨_, hlip, husc, hdir, C, hC, hord⟩ := h
  have hn0 : Tendsto (fun h : E ↦ ‖h‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0 : E)
  refine ⟨hν₁, hlip, husc, hdir, C, hC, ?_⟩
  filter_upwards [hord, hn0.eventually (Iic_mem_nhds zero_lt_one)] with h hh hh1 M hM
  exact (hh M hM).trans <| mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_le_one (norm_nonneg h) hh1 (by linarith) (by linarith)) hC

/-- Order-`1` semismoothness is equivalent to strong semismoothness. -/
theorem isOrderSemismoothWrtAt_one_iff {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {x : E} :
    IsOrderSemismoothWrtAt 1 G 𝓜 x ↔ IsStronglySemismoothWrtAt G 𝓜 x := by
  simp only [isOrderSemismoothWrtAt_iff, isStronglySemismoothWrtAt_iff, zero_lt_one, true_and,
    show ∀ h : E, ‖h‖ ^ ((1 : ℝ) + 1) = ‖h‖ ^ 2 from fun h ↦ by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]]

end OrderSemismoothCore

/-! ### Section 2: Linear and Affine-Composition Calculus -/

section SemismoothClosure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every continuous affine map `y ↦ A y + b` is semismooth at `x` wrt `{A}`. -/
theorem isSemismoothWrtAt_affine (A : E →L[ℝ] F) (b : F) (x : E) :
    IsSemismoothWrtAt (fun y ↦ A y + b) (fun _ ↦ {A}) x :=
  (isStronglySemismoothWrtAt_affine A b x).isSemismoothWrtAt

/-- Every continuous affine map `y ↦ A y + b` is order-`ν` semismooth at `x` wrt `{A}` for every
`ν > 0`. -/
theorem isOrderSemismoothWrtAt_affine {ν : ℝ} (hν : 0 < ν) (A : E →L[ℝ] F) (b : F) (x : E) :
    IsOrderSemismoothWrtAt ν (fun y ↦ A y + b) (fun _ ↦ {A}) x := by
  have haff := isStronglySemismoothWrtAt_affine A b x
  exact ⟨hν, haff.1, haff.2.1, haff.2.2.1, 0, le_rfl, .of_forall fun _ _ hM ↦ by
    simp [mem_singleton_iff.1 hM, map_add]⟩

/-- Closure of `IsSemismoothWrtAt` under pointwise addition. -/
theorem IsSemismoothWrtAt.add {G₁ G₂ : E → F} {𝓜₁ 𝓜₂ : E → Set (E →L[ℝ] F)} {x : E}
    (h₁ : IsSemismoothWrtAt G₁ 𝓜₁ x) (h₂ : IsSemismoothWrtAt G₂ 𝓜₂ x) :
    IsSemismoothWrtAt (fun y ↦ G₁ y + G₂ y) (fun y ↦ 𝓜₁ y + 𝓜₂ y) x := by
  obtain ⟨⟨K₁, U₁, hU₁, hl₁⟩, hu₁, ⟨D₁, hd₁⟩, ho₁⟩ := h₁
  obtain ⟨⟨K₂, U₂, hU₂, hl₂⟩, hu₂, ⟨D₂, hd₂⟩, ho₂⟩ := h₂
  refine ⟨⟨K₁ + K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
      (hl₁.mono inter_subset_left).add (hl₂.mono inter_subset_right)⟩, hu₁.add hu₂,
    ⟨fun v ↦ D₁ v + D₂ v, fun v ↦ by simpa [add_sub_add_comm, smul_add] using (hd₁ v).add (hd₂ v)⟩,
    fun ε hε ↦ ?_⟩
  filter_upwards [ho₁ (ε / 2) (half_pos hε), ho₂ (ε / 2) (half_pos hε)] with h hh₁ hh₂ M hM
  obtain ⟨M₁, hM₁, M₂, hM₂, rfl⟩ := Set.mem_add.1 hM
  calc ‖G₁ (x + h) + G₂ (x + h) - (G₁ x + G₂ x) - (M₁ + M₂) h‖
      ≤ ‖G₁ (x + h) - G₁ x - M₁ h‖ + ‖G₂ (x + h) - G₂ x - M₂ h‖ := by
          simpa [add_apply, show G₁ (x + h) + G₂ (x + h) - (G₁ x + G₂ x) - (M₁ h + M₂ h) =
            (G₁ (x + h) - G₁ x - M₁ h) + (G₂ (x + h) - G₂ x - M₂ h) by abel] using
            norm_add_le (G₁ (x + h) - G₁ x - M₁ h) (G₂ (x + h) - G₂ x - M₂ h)
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := add_le_add (hh₁ M₁ hM₁) (hh₂ M₂ hM₂)
    _ = ε * ‖h‖ := by ring

/-- Closure of `IsSemismoothWrtAt` under scalar multiplication. -/
theorem IsSemismoothWrtAt.smul {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {x : E} (c : ℝ)
    (h : IsSemismoothWrtAt G 𝓜 x) :
    IsSemismoothWrtAt (fun y ↦ c • G y) (fun y ↦ (c • ·) '' 𝓜 y) x := by
  obtain ⟨⟨K, U, hU, hl⟩, hu, ⟨D, hd⟩, ho⟩ := h
  refine ⟨⟨‖c‖₊ * K, U, hU, lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩, hu.smul c,
    ⟨fun v ↦ c • D v, fun v ↦ by simpa [← smul_sub, smul_comm _ c] using (hd v).const_smul c⟩,
    fun ε hε ↦ ?_⟩
  · rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      ((lipschitzOnWith_iff_dist_le_mul.1 hl) _ hy _ hz) (norm_nonneg c)
  · have hc1 : 0 < |c| + 1 := by positivity
    filter_upwards [ho (ε / (|c| + 1)) (div_pos hε hc1)] with h hh
    rintro M ⟨A, hA, rfl⟩
    have hle : |c| * (ε / (|c| + 1)) ≤ ε := by
      rw [mul_div_assoc']; exact (div_le_iff₀ hc1).2 (by nlinarith [abs_nonneg c])
    calc ‖c • G (x + h) - c • G x - (c • A) h‖
        = |c| * ‖G (x + h) - G x - A h‖ := by
            simp only [smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
      _ ≤ (|c| * (ε / (|c| + 1))) * ‖h‖ := by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hh A hA) (abs_nonneg c)
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg h)

/-- Closure of `IsSemismoothWrtAt` under subtraction `G₁ - G₂`. -/
theorem IsSemismoothWrtAt.sub {G₁ G₂ : E → F} {𝓜₁ 𝓜₂ : E → Set (E →L[ℝ] F)} {x : E}
    (h₁ : IsSemismoothWrtAt G₁ 𝓜₁ x) (h₂ : IsSemismoothWrtAt G₂ 𝓜₂ x) :
    IsSemismoothWrtAt (fun y ↦ G₁ y - G₂ y) (fun y ↦ 𝓜₁ y + ((-1 : ℝ) • ·) '' 𝓜₂ y) x := by
  simpa [sub_eq_add_neg] using h₁.add (h₂.smul (-1))

/-- Closure of `IsSemismoothWrtAt` under `id - G` on an endomorphism `G : E → E`. -/
theorem IsSemismoothWrtAt.id_sub {G : E → E} {𝓜 : E → Set (E →L[ℝ] E)} {x : E}
    (h : IsSemismoothWrtAt G 𝓜 x) :
    IsSemismoothWrtAt (fun y ↦ y - G y)
      (fun y ↦ (fun M ↦ ContinuousLinearMap.id ℝ E - M) '' 𝓜 y) x := by
  have hsub := (isSemismoothWrtAt_affine (ContinuousLinearMap.id ℝ E) 0 x).sub h
  simp only [ContinuousLinearMap.id_apply, add_zero] at hsub
  rwa [← singleton_id_sub_image_eq 𝓜]

/-- Closure of `IsSemismoothWrtAt` under continuous linear and affine pre- and post-composition
`y ↦ B (G (A y + c))`. -/
theorem IsSemismoothWrtAt.comp_affine {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} (B : F →L[ℝ] F') (A : E' →L[ℝ] E) (c : E) {x : E'}
    (h : IsSemismoothWrtAt G 𝓜 (A x + c)) :
    IsSemismoothWrtAt (fun y ↦ B (G (A y + c)))
      (fun y ↦ (fun M ↦ B.comp (M.comp A)) '' 𝓜 (A y + c)) x := by
  obtain ⟨hlip, hu, hdir, ho⟩ := h
  obtain ⟨hlip', hdir'⟩ := lipschitz_and_dir_comp_affine B A c hlip hdir
  refine ⟨hlip', isCompactUSCAt_comp_affine B A c hu, hdir', fun ε hε ↦ ?_⟩
  let den : ℝ := ‖B‖ * ‖A‖ + 1
  have hden : 0 < den := by positivity
  have hA0 : Tendsto A (𝓝 (0 : E')) (𝓝 (0 : E)) := by simpa using A.continuous.tendsto (0 : E')
  filter_upwards [hA0.eventually (ho (ε / den) (div_pos hε hden))] with h hh
  rintro M ⟨N, hN, rfl⟩
  have heq : A (x + h) + c = (A x + c) + A h := by rw [map_add]; abel
  rw [heq] at hN ⊢
  have hcoef : ‖B‖ * ‖A‖ * (ε / den) ≤ ε := by
    rw [mul_div_assoc']
    exact (div_le_iff₀ hden).2 (by nlinarith [mul_nonneg (norm_nonneg B) (norm_nonneg A)])
  calc ‖B (G (A x + c + A h)) - B (G (A x + c)) - B.comp (N.comp A) h‖
      ≤ ‖B‖ * ‖G (A x + c + A h) - G (A x + c) - N (A h)‖ := by
          simpa [map_sub] using B.le_opNorm (G (A x + c + A h) - G (A x + c) - N (A h))
    _ ≤ ‖B‖ * ((ε / den) * (‖A‖ * ‖h‖)) := mul_le_mul_of_nonneg_left
        ((hh N hN).trans (mul_le_mul_of_nonneg_left (A.le_opNorm h)
          (div_nonneg hε.le hden.le))) (norm_nonneg B)
    _ = (‖B‖ * ‖A‖ * (ε / den)) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg h)

/-- Closure of `IsOrderSemismoothWrtAt` under pointwise addition. -/
theorem IsOrderSemismoothWrtAt.add {ν : ℝ} {G₁ G₂ : E → F} {𝓜₁ 𝓜₂ : E → Set (E →L[ℝ] F)}
    {x : E} (h₁ : IsOrderSemismoothWrtAt ν G₁ 𝓜₁ x) (h₂ : IsOrderSemismoothWrtAt ν G₂ 𝓜₂ x) :
    IsOrderSemismoothWrtAt ν (fun y ↦ G₁ y + G₂ y) (fun y ↦ 𝓜₁ y + 𝓜₂ y) x := by
  have hss := h₁.isSemismoothWrtAt.add h₂.isSemismoothWrtAt
  obtain ⟨hν, _, _, _, C₁, hC₁, ho₁⟩ := h₁; obtain ⟨_, _, _, _, C₂, hC₂, ho₂⟩ := h₂
  refine ⟨hν, hss.1, hss.2.1, hss.2.2.1, C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [ho₁, ho₂] with h hh₁ hh₂ M hM
  obtain ⟨M₁, hM₁, M₂, hM₂, rfl⟩ := Set.mem_add.1 hM
  calc ‖G₁ (x + h) + G₂ (x + h) - (G₁ x + G₂ x) - (M₁ + M₂) h‖
      ≤ ‖G₁ (x + h) - G₁ x - M₁ h‖ + ‖G₂ (x + h) - G₂ x - M₂ h‖ := by
          simpa [add_apply, show G₁ (x + h) + G₂ (x + h) - (G₁ x + G₂ x) - (M₁ h + M₂ h) =
            (G₁ (x + h) - G₁ x - M₁ h) + (G₂ (x + h) - G₂ x - M₂ h) by abel] using
            norm_add_le (G₁ (x + h) - G₁ x - M₁ h) (G₂ (x + h) - G₂ x - M₂ h)
    _ ≤ C₁ * ‖h‖ ^ (1 + ν) + C₂ * ‖h‖ ^ (1 + ν) := add_le_add (hh₁ M₁ hM₁) (hh₂ M₂ hM₂)
    _ = (C₁ + C₂) * ‖h‖ ^ (1 + ν) := by ring

/-- Closure of `IsOrderSemismoothWrtAt` under scalar multiplication. -/
theorem IsOrderSemismoothWrtAt.smul {ν : ℝ} {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} {x : E}
    (c : ℝ) (h : IsOrderSemismoothWrtAt ν G 𝓜 x) :
    IsOrderSemismoothWrtAt ν (fun y ↦ c • G y) (fun y ↦ (c • ·) '' 𝓜 y) x := by
  have hss := h.isSemismoothWrtAt.smul c
  obtain ⟨hν, _, _, _, C, hC, ho⟩ := h
  refine ⟨hν, hss.1, hss.2.1, hss.2.2.1, |c| * C, mul_nonneg (abs_nonneg c) hC, ?_⟩
  filter_upwards [ho] with h hh
  rintro M ⟨A, hA, rfl⟩
  calc ‖c • G (x + h) - c • G x - (c • A) h‖
      = |c| * ‖G (x + h) - G x - A h‖ := by
          simp only [smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
    _ ≤ |c| * C * ‖h‖ ^ (1 + ν) := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hh A hA) (abs_nonneg c)

/-- Closure of `IsOrderSemismoothWrtAt` under subtraction `G₁ - G₂`. -/
theorem IsOrderSemismoothWrtAt.sub {ν : ℝ} {G₁ G₂ : E → F} {𝓜₁ 𝓜₂ : E → Set (E →L[ℝ] F)}
    {x : E} (h₁ : IsOrderSemismoothWrtAt ν G₁ 𝓜₁ x) (h₂ : IsOrderSemismoothWrtAt ν G₂ 𝓜₂ x) :
    IsOrderSemismoothWrtAt ν (fun y ↦ G₁ y - G₂ y)
      (fun y ↦ 𝓜₁ y + ((-1 : ℝ) • ·) '' 𝓜₂ y) x := by
  simpa [sub_eq_add_neg] using h₁.add (h₂.smul (-1))

/-- Closure of `IsOrderSemismoothWrtAt` under `id - G` on an endomorphism `G : E → E`. -/
theorem IsOrderSemismoothWrtAt.id_sub {ν : ℝ} {G : E → E} {𝓜 : E → Set (E →L[ℝ] E)} {x : E}
    (h : IsOrderSemismoothWrtAt ν G 𝓜 x) :
    IsOrderSemismoothWrtAt ν (fun y ↦ y - G y)
      (fun y ↦ (fun M ↦ ContinuousLinearMap.id ℝ E - M) '' 𝓜 y) x := by
  have hsub := (isOrderSemismoothWrtAt_affine h.pos (ContinuousLinearMap.id ℝ E) 0 x).sub h
  simp only [ContinuousLinearMap.id_apply, add_zero] at hsub
  rwa [← singleton_id_sub_image_eq 𝓜]

/-- Closure of `IsOrderSemismoothWrtAt` under continuous linear and affine pre- and post-composition
`y ↦ B (G (A y + c))`. -/
theorem IsOrderSemismoothWrtAt.comp_affine {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {ν : ℝ} {G : E → F} {𝓜 : E → Set (E →L[ℝ] F)} (B : F →L[ℝ] F') (A : E' →L[ℝ] E) (c : E)
    {x : E'} (h : IsOrderSemismoothWrtAt ν G 𝓜 (A x + c)) :
    IsOrderSemismoothWrtAt ν (fun y ↦ B (G (A y + c)))
      (fun y ↦ (fun M ↦ B.comp (M.comp A)) '' 𝓜 (A y + c)) x := by
  obtain ⟨hν, hlip, hu, hdir, C, hC, ho⟩ := h
  obtain ⟨hlip', hdir'⟩ := lipschitz_and_dir_comp_affine B A c hlip hdir
  have hA_nn : 0 ≤ ‖A‖ ^ (1 + ν) := Real.rpow_nonneg (norm_nonneg A) _
  refine ⟨hν, hlip', isCompactUSCAt_comp_affine B A c hu, hdir',
    ‖B‖ * C * ‖A‖ ^ (1 + ν), by positivity, ?_⟩
  have hA0 : Tendsto A (𝓝 (0 : E')) (𝓝 (0 : E)) := by simpa using A.continuous.tendsto (0 : E')
  filter_upwards [hA0.eventually ho] with h hh
  rintro M ⟨N, hN, rfl⟩
  have heq : A (x + h) + c = (A x + c) + A h := by rw [map_add]; abel
  rw [heq] at hN ⊢
  have hpow : ‖A h‖ ^ (1 + ν) ≤ ‖A‖ ^ (1 + ν) * ‖h‖ ^ (1 + ν) :=
    (Real.rpow_le_rpow (norm_nonneg _) (A.le_opNorm h) (by linarith)).trans_eq
      (Real.mul_rpow (norm_nonneg A) (norm_nonneg h))
  calc ‖B (G (A x + c + A h)) - B (G (A x + c)) - B.comp (N.comp A) h‖
      ≤ ‖B‖ * ‖G (A x + c + A h) - G (A x + c) - N (A h)‖ := by
          simpa [map_sub] using B.le_opNorm (G (A x + c + A h) - G (A x + c) - N (A h))
    _ ≤ ‖B‖ * (C * (‖A‖ ^ (1 + ν) * ‖h‖ ^ (1 + ν))) := mul_le_mul_of_nonneg_left
        ((hh N hN).trans (mul_le_mul_of_nonneg_left hpow hC)) (norm_nonneg B)
    _ = ‖B‖ * C * ‖A‖ ^ (1 + ν) * ‖h‖ ^ (1 + ν) := by ring

end SemismoothClosure

/-! ### Section 3: Dependent Block-Diagonal Operators on `PiLp 2` -/

section DepBlockDiagonal

variable {ι : Type*} [Fintype ι] {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

private lemma norm_toLp_apply_le (M : ∀ i, E i →L[ℝ] F i) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i, ‖M i‖ ≤ B) (x : PiLp 2 E) :
    ‖WithLp.toLp 2 (fun i ↦ M i (x i))‖ ≤ B * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hB (norm_nonneg x))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := (M i).le_opNorm (x i) |>.trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Dependent block-diagonal continuous linear operator on `PiLp 2 E →L[ℝ] PiLp 2 F` acting
coordinatewise by `M i : E i →L[ℝ] F i` on each block `i : ι`. -/
noncomputable def depBlockDiagCLM (M : ∀ i, E i →L[ℝ] F i) : PiLp 2 E →L[ℝ] PiLp 2 F :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ M i (x i))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    ((Finset.univ.sup fun i ↦ ‖M i‖₊ : ℝ≥0) : ℝ)
    (by
      intro x
      refine le_of_sq_le_sq ?_ (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg x))
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hMi : ‖M i‖ ≤ ((Finset.univ.sup fun j ↦ ‖M j‖₊ : ℝ≥0) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun j ↦ ‖M j‖₊) (Finset.mem_univ i)
      have h1 := (M i).le_opNorm (x i) |>.trans (mul_le_mul_of_nonneg_right hMi (norm_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2)

/-- Definitional unfolding of `depBlockDiagCLM`. -/
theorem depBlockDiagCLM_def (M : ∀ i, E i →L[ℝ] F i) (x : PiLp 2 E) :
    depBlockDiagCLM M x = WithLp.toLp 2 (fun i ↦ M i (x i)) := rfl

@[simp, grind =]
theorem depBlockDiagCLM_apply (M : ∀ i, E i →L[ℝ] F i) (x : PiLp 2 E) (i : ι) :
    depBlockDiagCLM M x i = M i (x i) := rfl

/-- Uniform operator-norm bound `‖depBlockDiagCLM M‖ ≤ B` whenever `‖M i‖ ≤ B` (`0 ≤ B`) for all
`i : ι`. -/
theorem norm_depBlockDiagCLM_le (M : ∀ i, E i →L[ℝ] F i) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i, ‖M i‖ ≤ B) : ‖depBlockDiagCLM M‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB (norm_toLp_apply_le M hB hM)

/-- Continuity of `depBlockDiagCLM` with respect to the product topology on
`∀ i, E i →L[ℝ] F i`. -/
theorem continuous_depBlockDiagCLM : Continuous (depBlockDiagCLM (ι := ι) (E := E) (F := F)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun M₁ M₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm,
    show depBlockDiagCLM M₁ - depBlockDiagCLM M₂ = depBlockDiagCLM (fun i ↦ M₁ i - M₂ i) by
      ext x i; simp]
  exact norm_depBlockDiagCLM_le _ dist_nonneg fun i ↦ by
    simpa [dist_eq_norm] using dist_le_pi_dist M₁ M₂ i

/-- Dependent block-diagonal product multifunction
`x ↦ {depBlockDiagCLM M | ∀ i, M i ∈ 𝓜 i (x i)}`. -/
noncomputable def depBlockDiagSet (𝓜 : ∀ i, E i → Set (E i →L[ℝ] F i)) (x : PiLp 2 E) :
    Set (PiLp 2 E →L[ℝ] PiLp 2 F) :=
  depBlockDiagCLM '' Set.pi Set.univ (fun i ↦ 𝓜 i (x i))

/-- Definitional unfolding of `depBlockDiagSet`. -/
theorem depBlockDiagSet_def (𝓜 : ∀ i, E i → Set (E i →L[ℝ] F i)) (x : PiLp 2 E) :
    depBlockDiagSet 𝓜 x = depBlockDiagCLM '' Set.pi Set.univ (fun i ↦ 𝓜 i (x i)) := rfl

@[simp, grind =]
theorem mem_depBlockDiagSet_iff {𝓜 : ∀ i, E i → Set (E i →L[ℝ] F i)} {x : PiLp 2 E}
    {T : PiLp 2 E →L[ℝ] PiLp 2 F} :
    T ∈ depBlockDiagSet 𝓜 x ↔
      ∃ M : ∀ i, E i →L[ℝ] F i, (∀ i, M i ∈ 𝓜 i (x i)) ∧ depBlockDiagCLM M = T := by
  simp [depBlockDiagSet]

/-- Compact upper semicontinuity is preserved by finite `PiLp 2` dependent block-diagonal
multifunction products. -/
theorem isCompactUSCAt_depBlockDiagSet {𝓜 : ∀ i, E i → Set (E i →L[ℝ] F i)} {x : PiLp 2 E}
    (h : ∀ i, IsCompactUSCAt (𝓜 i) (x i)) :
    IsCompactUSCAt (depBlockDiagSet 𝓜) x := by
  classical
  refine ⟨(isCompact_univ_pi fun i ↦ (h i).isCompact).image continuous_depBlockDiagCLM,
    fun ε hε ↦ (Filter.eventually_all.2 fun i ↦
      (PiLp.continuous_apply 2 E i).continuousAt.preimage_mem_nhds ((h i).2 ε hε)).mono
      fun y hy ↦ ⟨?_, fun T hT ↦ ?_⟩⟩
  · choose M hM using fun i ↦ (hy i).1
    exact ⟨depBlockDiagCLM M, mem_depBlockDiagSet_iff.2 ⟨M, hM, rfl⟩⟩
  · obtain ⟨M, hM, rfl⟩ := mem_depBlockDiagSet_iff.1 hT
    choose M₀ hM₀ hlt using fun i ↦ (hy i).2 (M i) (hM i)
    refine ⟨depBlockDiagCLM M₀, mem_depBlockDiagSet_iff.2 ⟨M₀, hM₀, rfl⟩, ?_⟩
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · let δ : ℝ := Finset.univ.sup' hne fun i ↦ ‖M i - M₀ i‖
      have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans
        (Finset.le_sup' (f := fun i ↦ ‖M i - M₀ i‖) (Finset.mem_univ hne.choose))
      rw [show depBlockDiagCLM M - depBlockDiagCLM M₀ =
        depBlockDiagCLM (fun i ↦ M i - M₀ i) by ext z i; simp]
      exact (norm_depBlockDiagCLM_le _ hδ_nn fun i ↦
        Finset.le_sup' (f := fun j ↦ ‖M j - M₀ j‖) (Finset.mem_univ i)).trans_lt
        ((Finset.sup'_lt_iff hne).2 fun i _ ↦ hlt i)
    · have hemp : IsEmpty ι := Finset.univ_eq_empty_iff.1 (Finset.not_nonempty_iff_eq_empty.1 hne)
      simpa [show depBlockDiagCLM M - depBlockDiagCLM M₀ = 0 by ext z i; exact hemp.elim i] using hε

/-- Semismoothness is preserved by finite `PiLp 2` dependent block-diagonal products. -/
theorem isSemismoothWrtAt_depBlockDiag {G : ∀ i, E i → F i}
    {𝓜 : ∀ i, E i → Set (E i →L[ℝ] F i)} {x : PiLp 2 E}
    (h : ∀ i, IsSemismoothWrtAt (G i) (𝓜 i) (x i)) :
    IsSemismoothWrtAt (fun y : PiLp 2 E ↦ WithLp.toLp 2 (fun i ↦ G i (y i)))
      (depBlockDiagSet 𝓜) x := by
  classical
  choose K U hU hl using fun i ↦ (h i).1
  choose D hd using fun i ↦ (h i).2.2.1
  let Kmax : ℝ≥0 := Finset.univ.sup K
  refine ⟨⟨Kmax, ⋂ i, (fun y : PiLp 2 E ↦ y i) ⁻¹' U i,
      Filter.iInter_mem.2 fun i ↦ (PiLp.continuous_apply 2 E i).continuousAt.preimage_mem_nhds
        (hU i), lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩,
    isCompactUSCAt_depBlockDiagSet (fun i ↦ (h i).2.1),
    ⟨fun v ↦ WithLp.toLp 2 (fun i ↦ D i (v i)), fun v ↦
      ((PiLp.continuous_toLp 2 F).tendsto _).comp (tendsto_pi_nhds.2 fun i ↦ hd i (v i))⟩,
    fun ε hε ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (mul_nonneg Kmax.coe_nonneg (norm_nonneg _))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlip := (lipschitzOnWith_iff_dist_le_mul.1 (hl i)) _ ((mem_iInter.1 hy) i) _
      ((mem_iInter.1 hz) i)
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hKi : (K i : ℝ) ≤ (Kmax : ℝ) := by
      exact_mod_cast Finset.le_sup (f := K) (Finset.mem_univ i)
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (hlip.trans (mul_le_mul_of_nonneg_right hKi (norm_nonneg _))) 2
  · refine (Filter.eventually_all.2 fun i ↦
      ((by simpa using (PiLp.continuous_apply 2 E i).tendsto (0 : PiLp 2 E) :
        Tendsto (fun y : PiLp 2 E ↦ y i) (𝓝 0) (𝓝 0)).eventually ((h i).2.2.2 ε hε))).mono
      fun u hu T hT ↦ ?_
    obtain ⟨M, hM, rfl⟩ := mem_depBlockDiagSet_iff.1 hT
    refine le_of_sq_le_sq ?_ (mul_nonneg hε.le (norm_nonneg u))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hu i (M i) (hM i)) 2

/-- Order-`ν` semismoothness (`ν > 0`) is preserved by finite `PiLp 2` dependent block-diagonal
products. -/
theorem isOrderSemismoothWrtAt_depBlockDiag {ν : ℝ} (hν : 0 < ν) {G : ∀ i, E i → F i}
    {𝓜 : ∀ i, E i → Set (E i →L[ℝ] F i)} {x : PiLp 2 E}
    (h : ∀ i, IsOrderSemismoothWrtAt ν (G i) (𝓜 i) (x i)) :
    IsOrderSemismoothWrtAt ν (fun y : PiLp 2 E ↦ WithLp.toLp 2 (fun i ↦ G i (y i)))
      (depBlockDiagSet 𝓜) x := by
  classical
  have hss := isSemismoothWrtAt_depBlockDiag (fun i ↦ (h i).isSemismoothWrtAt)
  choose C hC hord using fun i ↦ (h i).2.2.2.2
  let Cmax : ℝ := ((Finset.univ.sup fun i ↦ Real.toNNReal (C i) : ℝ≥0) : ℝ)
  have hC_le (i : ι) : C i ≤ Cmax := by
    have h1 : ((Real.toNNReal (C i) : ℝ≥0) : ℝ) ≤ Cmax := by
      exact_mod_cast Finset.le_sup (f := fun j ↦ Real.toNNReal (C j)) (Finset.mem_univ i)
    rwa [Real.coe_toNNReal (C i) (hC i)] at h1
  refine ⟨hν, hss.1, hss.2.1, hss.2.2.1, Cmax, NNReal.coe_nonneg _, ?_⟩
  refine (Filter.eventually_all.2 fun i ↦
    ((by simpa using (PiLp.continuous_apply 2 E i).tendsto (0 : PiLp 2 E) :
      Tendsto (fun y : PiLp 2 E ↦ y i) (𝓝 0) (𝓝 0)).eventually (hord i))).mono fun u hu T hT ↦ ?_
  obtain ⟨M, hM, rfl⟩ := mem_depBlockDiagSet_iff.1 hT
  refine le_of_sq_le_sq ?_ (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg (norm_nonneg u) _))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow]
  have hsum : ∑ i : ι, ‖G i (x i + u i) - G i (x i) - M i (u i)‖ ^ 2 ≤
      Cmax ^ 2 * ∑ i : ι, (‖u i‖ ^ 2) ^ (1 + ν) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := (hu i (M i) (hM i)).trans
      (mul_le_mul_of_nonneg_right (hC_le i) (Real.rpow_nonneg (norm_nonneg _) _))
    have hsq : (‖u i‖ ^ (1 + ν)) ^ 2 = (‖u i‖ ^ 2) ^ (1 + ν) := by
      rw [← Real.rpow_two (‖u i‖ ^ (1 + ν)), ← Real.rpow_mul (norm_nonneg _), mul_comm,
        Real.rpow_mul (norm_nonneg _), Real.rpow_two]
    simpa [mul_pow, hsq] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hlp := sum_rpow_le_rpow_sum Finset.univ (a := fun i : ι ↦ ‖u i‖ ^ 2)
    (fun i _ ↦ sq_nonneg ‖u i‖) (p := 1 + ν) (by linarith)
  have hrhs : (∑ i : ι, ‖u i‖ ^ 2) ^ (1 + ν) = (‖u‖ ^ (1 + ν)) ^ 2 := by
    rw [← PiLp.norm_sq_eq_of_L2, ← Real.rpow_two ‖u‖, ← Real.rpow_mul (norm_nonneg u),
      mul_comm, Real.rpow_mul (norm_nonneg u), Real.rpow_two]
  have hrhs' : Cmax ^ 2 * ∑ i : ι, (‖u i‖ ^ 2) ^ (1 + ν) ≤ Cmax ^ 2 * (‖u‖ ^ (1 + ν)) ^ 2 :=
    mul_le_mul_of_nonneg_left (hlp.trans_eq hrhs) (sq_nonneg Cmax)
  simpa [depBlockDiagCLM_apply] using hsum.trans hrhs'

end DepBlockDiagonal

/-! ### Section 4: Local Inexact Semismooth Newton Step Bounds -/

section LocalSSNStepBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_ssn_step_le {H : E →L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (hcoerc : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) {g : E → E} {xBar y d : E} (hg0 : g xBar = 0) :
    ‖y + d - xBar‖ ≤
      m⁻¹ * (‖H d + g y‖ + ‖g (xBar + (y - xBar)) - g xBar - H (y - xBar)‖) := by
  have hmul : m * ‖y + d - xBar‖ ≤ ‖H (y + d - xBar)‖ := by
    rcases eq_or_ne (y + d - xBar) 0 with h0 | hv
    · simp [h0]
    · have hvpos : 0 < ‖y + d - xBar‖ := norm_pos_iff.2 hv
      have hcs := (hcoerc (y + d - xBar)).trans (real_inner_le_norm (H (y + d - xBar)) _)
      nlinarith
  have hid : H (y + d - xBar) =
      (H d + g y) - (g (xBar + (y - xBar)) - g xBar - H (y - xBar)) := by
    rw [show y + d - xBar = (y - xBar) + d by abel, map_add, add_sub_cancel, hg0]; abel
  calc ‖y + d - xBar‖ = m⁻¹ * (m * ‖y + d - xBar‖) := by field_simp [hm.ne']
    _ ≤ m⁻¹ * ‖H (y + d - xBar)‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hm.le)
    _ ≤ m⁻¹ * (‖H d + g y‖ + ‖g (xBar + (y - xBar)) - g xBar - H (y - xBar)‖) := by
        rw [hid]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 hm.le)

/-- **Local Q-superlinear inexact Semismooth Newton step bound:**
requiring only local Lipschitz continuity and `o(‖h‖)` semismoothness of `g` wrt `𝓜` at a root
`xBar` (`g xBar = 0`), uniform `m`-coercivity (`m > 0`) of `H j ∈ 𝓜 (x j)`, and inexact residual
`‖H j (d j) + g (x j)‖ ≤ ‖g (x j)‖ ^ (1 + τ)` (`τ > 0`) along `x j → xBar`, the Newton step error
satisfies `x j + d j - xBar =o[atTop] x j - xBar`. -/
theorem ssn_local_step_littleO {m τ : ℝ} {g : E → E} {𝓜 : E → Set (E →L[ℝ] E)}
    {xBar : E} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E}
    (hg0 : g xBar = 0) (hss : IsSemismoothWrtAt g 𝓜 xBar) (hm : 0 < m) (hτ : 0 < τ)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hH_mem : ∀ᶠ j in atTop, H j ∈ 𝓜 (x j))
    (hH_coerc : ∀ᶠ j in atTop, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H j v, v⟫_ℝ)
    (hres : ∀ᶠ j in atTop, ‖H j (d j) + g (x j)‖ ≤ ‖g (x j)‖ ^ (1 + τ)) :
    (fun j ↦ x j + d j - xBar) =o[atTop] (fun j ↦ x j - xBar) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ‖x j + d j - xBar‖ ≤ ε * ‖x j - xBar‖ := by
  obtain ⟨⟨K, U, hU, hglip⟩, _, _, ho⟩ := hss
  have hxBarU : xBar ∈ U := mem_of_mem_nhds hU
  have he_tend : Tendsto (fun j ↦ x j - xBar) atTop (𝓝 (0 : E)) := by
    simpa [sub_self] using hx.sub (tendsto_const_nhds (x := xBar))
  have hsuper : ∀ ε > 0, ∀ᶠ j in atTop, ‖x j + d j - xBar‖ ≤ ε * ‖x j - xBar‖ := fun ε hε ↦ by
    let δ : ℝ := m * ε / 2
    have hδ : 0 < δ := by positivity
    have hpow0 := (tendsto_const_mul_norm_rpow_zero ((K : ℝ) ^ (1 + τ)) hτ).comp he_tend
    filter_upwards [hx.eventually hU, hH_mem, hH_coerc, hres, he_tend.eventually (ho δ hδ),
      hpow0.eventually (Iic_mem_nhds hδ)] with j hxjU hHj hcoerc hresj hoj hpowj
    set e := x j - xBar
    have hgl : ‖g (x j)‖ ≤ (K : ℝ) * ‖e‖ := by
      simpa [dist_eq_norm, hg0, e] using (lipschitzOnWith_iff_dist_le_mul.1 hglip) _ hxjU _ hxBarU
    have hr : ‖H j (d j) + g (x j)‖ ≤ δ * ‖e‖ :=
      hresj.trans <| (Real.rpow_le_rpow (norm_nonneg _) hgl (by linarith)).trans <| by
        rw [Real.mul_rpow K.coe_nonneg (norm_nonneg e),
          rpow_one_add_mul (norm_nonneg e) (by linarith), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpowj (norm_nonneg e)
    have hstep := norm_ssn_step_le hm hcoerc (y := x j) (d := d j) hg0
    calc ‖x j + d j - xBar‖
        ≤ m⁻¹ * (δ * ‖e‖ + δ * ‖e‖) := hstep.trans <| mul_le_mul_of_nonneg_left
            (add_le_add hr (hoj (H j) (by simpa [e] using hHj))) (inv_nonneg.2 hm.le)
      _ = ε * ‖e‖ := by simp only [δ]; field_simp [hm.ne']; ring
  exact ⟨Asymptotics.isLittleO_iff.2 hsuper, hsuper⟩

/-- Explicit constant local step bound `‖x j + d j - xBar‖ ≤ C * ‖x j - xBar‖ ^ (1 + min τ ν)` under
order-`ν` semismoothness of `g` at a root `xBar` (`g xBar = 0`), requiring only local Lipschitz
continuity. -/
theorem ssn_local_step_order_bound {ν m τ : ℝ} {g : E → E} {𝓜 : E → Set (E →L[ℝ] E)}
    {xBar : E} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E}
    (hg0 : g xBar = 0) (hss : IsOrderSemismoothWrtAt ν g 𝓜 xBar) (hm : 0 < m) (hτ : 0 < τ)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hH_mem : ∀ᶠ j in atTop, H j ∈ 𝓜 (x j))
    (hH_coerc : ∀ᶠ j in atTop, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H j v, v⟫_ℝ)
    (hres : ∀ᶠ j in atTop, ‖H j (d j) + g (x j)‖ ≤ ‖g (x j)‖ ^ (1 + τ)) :
    ∃ C ≥ 0, ∀ᶠ j in atTop, ‖x j + d j - xBar‖ ≤ C * ‖x j - xBar‖ ^ (1 + min τ ν) := by
  obtain ⟨hν, ⟨K, U, hU, hglip⟩, _, _, Css, hCss, hord⟩ := hss
  have hxBarU : xBar ∈ U := mem_of_mem_nhds hU
  have he_tend : Tendsto (fun j ↦ x j - xBar) atTop (𝓝 (0 : E)) := by
    simpa [sub_self] using hx.sub (tendsto_const_nhds (x := xBar))
  have h1min : 0 < 1 + min τ ν := by linarith [lt_min hτ hν]
  refine ⟨m⁻¹ * ((K : ℝ) ^ (1 + τ) + Css),
    mul_nonneg (inv_nonneg.2 hm.le) (add_nonneg (Real.rpow_nonneg K.coe_nonneg _) hCss), ?_⟩
  filter_upwards [hx.eventually hU, hH_mem, hH_coerc, hres, he_tend.eventually hord,
    (tendsto_iff_norm_sub_tendsto_zero.1 hx).eventually (Iic_mem_nhds zero_lt_one)]
    with j hxjU hHj hcoerc hresj hordj he1
  set e := x j - xBar
  have hgl : ‖g (x j)‖ ≤ (K : ℝ) * ‖e‖ := by
    simpa [dist_eq_norm, hg0, e] using (lipschitzOnWith_iff_dist_le_mul.1 hglip) _ hxjU _ hxBarU
  have hr : ‖H j (d j) + g (x j)‖ ≤ (K : ℝ) ^ (1 + τ) * ‖e‖ ^ (1 + min τ ν) :=
    hresj.trans <| (Real.rpow_le_rpow (norm_nonneg _) hgl (by linarith)).trans <| by
      rw [Real.mul_rpow K.coe_nonneg (norm_nonneg e)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_one (norm_nonneg e) he1 h1min
        (by linarith [min_le_left τ ν])) (Real.rpow_nonneg K.coe_nonneg _)
  have hq : ‖g (xBar + e) - g xBar - H j e‖ ≤ Css * ‖e‖ ^ (1 + min τ ν) :=
    (hordj (H j) (by simpa [e] using hHj)).trans <| mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_le_one (norm_nonneg e) he1 h1min (by linarith [min_le_right τ ν])) hCss
  exact (norm_ssn_step_le hm hcoerc (y := x j) (d := d j) hg0).trans <|
    (mul_le_mul_of_nonneg_left (add_le_add hr hq) (inv_nonneg.2 hm.le)).trans_eq (by ring)

/-- **Local order-`(1 + min τ ν)` inexact Semismooth Newton step bound:**
under order-`ν` semismoothness of `g` wrt `𝓜` at a root `xBar` (`g xBar = 0`), uniform
`m`-coercivity (`m > 0`) of `H j ∈ 𝓜 (x j)`, and inexact residual
`‖H j (d j) + g (x j)‖ ≤ ‖g (x j)‖ ^ (1 + τ)` (`τ > 0`) along `x j → xBar`,
`‖x j + d j - xBar‖ = O(‖x j - xBar‖ ^ (1 + min τ ν))` as `j → ∞`. -/
theorem ssn_local_step_order {ν m τ : ℝ} {g : E → E} {𝓜 : E → Set (E →L[ℝ] E)}
    {xBar : E} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E}
    (hg0 : g xBar = 0) (hss : IsOrderSemismoothWrtAt ν g 𝓜 xBar) (hm : 0 < m) (hτ : 0 < τ)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hH_mem : ∀ᶠ j in atTop, H j ∈ 𝓜 (x j))
    (hH_coerc : ∀ᶠ j in atTop, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H j v, v⟫_ℝ)
    (hres : ∀ᶠ j in atTop, ‖H j (d j) + g (x j)‖ ≤ ‖g (x j)‖ ^ (1 + τ)) :
    (fun j ↦ ‖x j + d j - xBar‖) =O[atTop] (fun j ↦ ‖x j - xBar‖ ^ (1 + min τ ν)) := by
  obtain ⟨C, _, hbd⟩ := ssn_local_step_order_bound hg0 hss hm hτ hx hH_mem hH_coerc hres
  exact Asymptotics.isBigO_iff.2 ⟨C, hbd.mono fun j hj ↦ by
    rwa [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]⟩

end LocalSSNStepBounds

/-! ### Section 5: Concrete Rectified-Power Non-Vacuity and Sharpness Witnesses -/

section OrderSemismoothWitnesses

private lemma hasFDerivAt_max_zero_rpow {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    HasFDerivAt (fun s : ℝ ↦ max 0 s ^ (1 + ν))
      (((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ) t := by
  have h1ν : 0 < 1 + ν := by linarith
  suffices hd : HasDerivAt (fun s : ℝ ↦ max 0 s ^ (1 + ν)) ((1 + ν) * max 0 t ^ ν) t from
    hd.hasFDerivAt.congr_fderiv (by ext; simp [mul_comm])
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le, Real.zero_rpow hν.ne', mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.Eventually.mono (isOpen_Iio.mem_nhds ht) fun s (hs : s < 0) ↦ by
        dsimp only; rw [max_eq_left hs.le, Real.zero_rpow h1ν.ne']
  · rw [max_self, Real.zero_rpow hν.ne', mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    filter_upwards [(tendsto_const_mul_norm_rpow_zero (E := ℝ) 1 hν).eventually
      (Iic_mem_nhds hε)] with h hh
    simp only [one_mul, Real.norm_eq_abs] at hh
    simp only [zero_add, max_self, Real.zero_rpow h1ν.ne', sub_zero, smul_zero, Real.norm_eq_abs]
    rcases le_or_gt h 0 with hle | hgt
    · rw [max_eq_left hle, Real.zero_rpow h1ν.ne', abs_zero]; positivity
    · rw [max_eq_right hgt.le, abs_of_nonneg (Real.rpow_nonneg hgt.le _),
        rpow_one_add_mul hgt.le h1ν, ← abs_of_pos hgt]
      simpa using mul_le_mul_of_nonneg_right hh (abs_nonneg h)
  · rw [max_eq_right ht.le]
    have hd_pos : HasDerivAt (fun s : ℝ ↦ s ^ (1 + ν)) ((1 + ν) * t ^ ν) t := by
      simpa [show 1 + ν - 1 = ν by ring] using
        (Real.hasDerivAt_rpow_const (p := 1 + ν) (Or.inl ht.ne'))
    exact hd_pos.congr_of_eventuallyEq <|
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun s (hs : 0 < s) ↦ by
        dsimp only; rw [max_eq_right hs.le]

private lemma continuous_max_zero_rpow_clm {ν : ℝ} (hν : 0 < ν) :
    Continuous (fun t : ℝ ↦ ((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ) :=
  (continuous_const.mul
    ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr hν.le)).smul continuous_const

private lemma contDiff_max_zero_rpow {ν : ℝ} (hν : 0 < ν) :
    ContDiff ℝ 1 (fun s : ℝ ↦ max 0 s ^ (1 + ν)) :=
  contDiff_one_iff_fderiv.2 ⟨fun t ↦ (hasFDerivAt_max_zero_rpow hν t).differentiableAt, by
    rw [funext fun t ↦ (hasFDerivAt_max_zero_rpow hν t).fderiv]
    exact continuous_max_zero_rpow_clm hν⟩

/-- At every `t : ℝ`, the rectified power map `s ↦ max 0 s ^ (1 + ν)` (`ν > 0`) is strictly Fréchet
differentiable with derivative `((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ`. -/
theorem hasStrictFDerivAt_max_zero_rpow {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    HasStrictFDerivAt (fun s : ℝ ↦ max 0 s ^ (1 + ν))
      (((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ) t :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (.of_forall fun s ↦ hasFDerivAt_max_zero_rpow hν s)
    (continuous_max_zero_rpow_clm hν).continuousAt

/-- For `ν > 0`, the Clarke generalized Jacobian of `s ↦ max 0 s ^ (1 + ν)` at `t : ℝ` is the
singleton `{((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ}`. -/
theorem clarkeJacobian_max_zero_rpow {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    VariationalAnalysis.clarkeJacobian (fun s : ℝ ↦ max 0 s ^ (1 + ν)) t =
      {((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ} :=
  (hasStrictFDerivAt_max_zero_rpow hν t).clarkeJacobian_eq_singleton

/-- For every `ν > 0`, the `C¹` rectified power map `t ↦ max 0 t ^ (1 + ν)` is order-`ν` semismooth
at `0` with respect to its singleton Fréchet-derivative multifunction
`t ↦ {((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ}`. -/
theorem isOrderSemismoothWrtAt_max_zero_rpow {ν : ℝ} (hν : 0 < ν) :
    IsOrderSemismoothWrtAt ν (fun t : ℝ ↦ max 0 t ^ (1 + ν))
      (fun t ↦ {((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ}) 0 := by
  have h1ν : 0 < 1 + ν := by linarith
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.1 ((hasStrictFDerivAt_max_zero_rpow hν 0).isLittleO.bound zero_lt_one)
  have hlip : LipschitzOnWith 1 (fun t : ℝ ↦ max 0 t ^ (1 + ν)) (Metric.ball 0 (r / 2)) :=
    lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ by
      have hpair : dist (y, z) (0, 0) < r :=
        Prod.dist_eq.trans_lt <| max_lt
          ((Metric.mem_ball.1 hy).trans (half_lt_self hr))
          ((Metric.mem_ball.1 hz).trans (half_lt_self hr))
      have hb := hball hpair
      rw [max_self, Real.zero_rpow hν.ne', mul_zero, zero_smul] at hb
      simpa [dist_eq_norm] using hb
  have husc : IsCompactUSCAt
      (fun t : ℝ ↦ {((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ}) 0 :=
    ⟨isCompact_singleton, fun ε hε ↦
      ((continuous_max_zero_rpow_clm hν).continuousAt.eventually
        (Metric.ball_mem_nhds _ hε)).mono fun y hy ↦
        ⟨singleton_nonempty _, fun M hM ↦ ⟨_, mem_singleton _, by
          rw [mem_singleton_iff.1 hM]; simpa [Metric.mem_ball, dist_eq_norm] using hy⟩⟩⟩
  refine ⟨hν, ⟨1, Metric.ball 0 (r / 2), Metric.ball_mem_nhds 0 (half_pos hr), hlip⟩, husc,
    ⟨_, (hasFDerivAt_max_zero_rpow hν 0).hasRightDirDerivAt⟩, ν, hν.le,
    .of_forall fun h M hM ↦ ?_⟩
  rw [mem_singleton_iff.1 hM]
  simp only [zero_add, max_self, Real.zero_rpow h1ν.ne', sub_zero, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs]
  rcases le_or_gt h 0 with hle | hgt
  · rw [max_eq_left hle, Real.zero_rpow h1ν.ne', Real.zero_rpow hν.ne']
    simpa using mul_nonneg hν.le (Real.rpow_nonneg (abs_nonneg h) _)
  · rw [max_eq_right hgt.le, mul_assoc, ← rpow_one_add_mul hgt.le h1ν,
      show h ^ (1 + ν) - (1 + ν) * h ^ (1 + ν) = -(ν * h ^ (1 + ν)) by ring, abs_neg,
      abs_mul, abs_of_pos hν, abs_of_nonneg (Real.rpow_nonneg hgt.le _), abs_of_pos hgt]

/-- For every `ν > 0`, `t ↦ max 0 t ^ (1 + ν)` is order-`ν` semismooth at `0` with respect to its
Clarke generalized Jacobian. -/
theorem isOrderSemismoothWrtAt_clarkeJacobian_max_zero_rpow {ν : ℝ} (hν : 0 < ν) :
    IsOrderSemismoothWrtAt ν (fun t : ℝ ↦ max 0 t ^ (1 + ν))
      (VariationalAnalysis.clarkeJacobian (fun t : ℝ ↦ max 0 t ^ (1 + ν))) 0 := by
  rw [funext (clarkeJacobian_max_zero_rpow hν)]
  exact isOrderSemismoothWrtAt_max_zero_rpow hν

/-- **Sharpness of the semismoothness exponent:** for `0 < ν < ν'`, the `C¹` map
`t ↦ max 0 t ^ (1 + ν)` is NOT order-`ν'` semismooth at `0` wrt
`t ↦ {((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ}`. -/
theorem not_isOrderSemismoothWrtAt_max_zero_rpow_of_gt {ν ν' : ℝ} (hν : 0 < ν) (hgt : ν < ν') :
    ¬ IsOrderSemismoothWrtAt ν' (fun t : ℝ ↦ max 0 t ^ (1 + ν))
        (fun t ↦ {((1 + ν) * max 0 t ^ ν) • ContinuousLinearMap.id ℝ ℝ}) 0 := by
  rintro ⟨_, _, _, _, C, _, hev⟩
  have h1ν : 0 < 1 + ν := by linarith
  have hdiff : 0 < ν' - ν := sub_pos.2 hgt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hlim : Tendsto (fun h : ℝ ↦ C * h ^ (ν' - ν)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    have h0 := hid.rpow_const (Or.inr hdiff.le)
    rw [Real.zero_rpow hdiff.ne'] at h0
    simpa using h0.const_mul C
  refine hν.not_ge (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT hr] with h hh
  have hmem : h ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hh.1.le]; exact hh.2
  have hb := hball hmem _ (mem_singleton _)
  simp only [zero_add, max_self, Real.zero_rpow h1ν.ne', sub_zero, max_eq_right hh.1.le,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hh.1] at hb
  rw [mul_assoc, ← rpow_one_add_mul hh.1.le h1ν,
    show h ^ (1 + ν) - (1 + ν) * h ^ (1 + ν) = -(ν * h ^ (1 + ν)) by ring, abs_neg,
    abs_mul, abs_of_pos hν, abs_of_nonneg (Real.rpow_nonneg hh.1.le _)] at hb
  have hrhs : C * h ^ (1 + ν') = C * h ^ (ν' - ν) * h ^ (1 + ν) := by
    rw [show 1 + ν' = (ν' - ν) + (1 + ν) by ring, Real.rpow_add hh.1, mul_assoc]
  rw [hrhs] at hb
  exact le_of_mul_le_mul_right hb (Real.rpow_pos_of_pos hh.1 _)

/-- **Strict separation on `EuclideanSpace ℝ (Fin 2)`:** for every `0 < ν < 1`, there exists a `C¹`
mapping `G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` that is order-`ν` semismooth at
`0` wrt its Clarke generalized Jacobian, is not order-`ν'` semismooth at `0` for any `ν' > ν`, and
in particular is not strongly semismooth at `0`. -/
theorem exists_orderSemismooth_not_stronglySemismooth_fin2 {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∃ G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 1 G ∧
      IsOrderSemismoothWrtAt ν G (VariationalAnalysis.clarkeJacobian G) 0 ∧
      (∀ ν' > ν, ¬ IsOrderSemismoothWrtAt ν' G (VariationalAnalysis.clarkeJacobian G) 0) ∧
      ¬ IsStronglySemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) 0 := by
  let eLp := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ
  let pr (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp eLp.toContinuousLinearMap
  let Gf : Fin 2 → ℝ → ℝ := ![fun s ↦ max 0 s ^ (1 + ν), fun s ↦ s]
  let 𝓜f : Fin 2 → ℝ → Set (ℝ →L[ℝ] ℝ) :=
    ![fun s ↦ {((1 + ν) * max 0 s ^ ν) • ContinuousLinearMap.id ℝ ℝ},
      fun _ ↦ {ContinuousLinearMap.id ℝ ℝ}]
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ Gf i (x i))
  have hG_cd : ContDiff ℝ 1 G :=
    eLp.symm.contDiff.comp (contDiff_pi.2 fun i ↦ by
      fin_cases i
      · exact (contDiff_max_zero_rpow hν0).comp (pr 0).contDiff
      · exact (pr 1).contDiff)
  have hG_fd (y : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt G (depBlockDiagCLM
        ![((1 + ν) * max 0 (y 0) ^ ν) • ContinuousLinearMap.id ℝ ℝ,
          ContinuousLinearMap.id ℝ ℝ]) y := by
    have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦ Gf i (z i))
        (ContinuousLinearMap.pi ![((1 + ν) * max 0 (y 0) ^ ν) • pr 0, pr 1]) y :=
      hasFDerivAt_pi.2 fun i ↦ by
        fin_cases i
        · exact (hasFDerivAt_max_zero_rpow hν0 (y 0)).comp y (pr 0).hasFDerivAt
        · exact (hasFDerivAt_id (y 1)).comp y (pr 1).hasFDerivAt
    exact (eLp.symm.hasFDerivAt.comp y hpi).congr_fderiv (by
      ext v i; fin_cases i <;> simp [eLp, pr, depBlockDiagCLM_apply])
  have hclarke : VariationalAnalysis.clarkeJacobian G = depBlockDiagSet 𝓜f := by
    ext y T
    rw [(hG_cd.contDiffAt (x := y)).clarkeJacobian_eq_singleton, (hG_fd y).fderiv,
      mem_singleton_iff, mem_depBlockDiagSet_iff]
    refine ⟨fun h ↦ ⟨_, fun i ↦ by fin_cases i <;> simp [𝓜f], h.symm⟩, ?_⟩
    rintro ⟨M, hM, rfl⟩; ext v i
    fin_cases i
    · simp [mem_singleton_iff.1 (hM 0)]
    · simp [mem_singleton_iff.1 (hM 1)]
  have hord : IsOrderSemismoothWrtAt ν G (VariationalAnalysis.clarkeJacobian G) 0 := by
    rw [hclarke]; refine isOrderSemismoothWrtAt_depBlockDiag hν0 fun i ↦ ?_
    fin_cases i
    · exact isOrderSemismoothWrtAt_max_zero_rpow hν0
    · simpa [Gf, 𝓜f] using isOrderSemismoothWrtAt_affine hν0 (ContinuousLinearMap.id ℝ ℝ) 0 0
  have hnot : ∀ ν' > ν, ¬ IsOrderSemismoothWrtAt ν' G (VariationalAnalysis.clarkeJacobian G) 0 := by
    intro ν' hgt hord'
    let ι0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      eLp.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ, 0])
    have h0eq : ι0 0 + 0 = (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext i; fin_cases i <;> simp [ι0, eLp]
    have hpull := (h0eq.symm ▸ hord' :
      IsOrderSemismoothWrtAt ν' G (VariationalAnalysis.clarkeJacobian G) (ι0 0 + 0)).comp_affine
      (pr 0) ι0 0
    rw [hclarke] at hpull
    have hfun : (fun s : ℝ ↦ pr 0 (G (ι0 s + 0))) = fun s ↦ max 0 s ^ (1 + ν) := by
      ext s; simp [G, Gf, pr, ι0, eLp]
    have hset : (fun s : ℝ ↦ (fun M ↦ (pr 0).comp (M.comp ι0)) '' depBlockDiagSet 𝓜f (ι0 s + 0)) =
        fun s : ℝ ↦ {((1 + ν) * max 0 s ^ ν) • ContinuousLinearMap.id ℝ ℝ} := by
      ext s L; simp only [mem_image, mem_depBlockDiagSet_iff, add_zero, mem_singleton_iff]
      refine ⟨?_, fun h ↦ ⟨depBlockDiagCLM ![L, ContinuousLinearMap.id ℝ ℝ], ?_, by
          ext; simp [pr, ι0, eLp]⟩⟩
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        have h0 : M 0 = ((1 + ν) * max 0 s ^ ν) • ContinuousLinearMap.id ℝ ℝ := by
          simpa [𝓜f, ι0, eLp] using hM 0
        ext; simp [pr, ι0, eLp, h0]
      · refine ⟨![L, ContinuousLinearMap.id ℝ ℝ], fun i ↦ ?_, rfl⟩
        fin_cases i
        · simp [𝓜f, ι0, eLp, h]
        · simp [𝓜f]
    rw [hfun, hset] at hpull
    exact not_isOrderSemismoothWrtAt_max_zero_rpow_of_gt hν0 hgt hpull
  exact ⟨G, hG_cd, hord, hnot, fun hs ↦ hnot 1 hν1 (isOrderSemismoothWrtAt_one_iff.2 hs)⟩

end OrderSemismoothWitnesses

end Optimization
