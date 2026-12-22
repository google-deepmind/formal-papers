/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.TaylorSpectrum

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import PaperLib.Order.Filter.BoundedUltralimit
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Müller–Sołtysiak Joint Approximate Spectral Radius Formula

The Euclidean joint approximate spectral radius
$r_{ap}(T) = \sup\{\|\mu\|_2 : \mu \in \sigma_{ap}(T)\}$ of a commuting tuple $T$ of bounded linear
operators on a complex Hilbert space $H$, and the **Müller–Sołtysiak formula**
(V. Müller and A. Sołtysiak, *Studia Math.* **103** (1992), 329–333, Theorem 1)
$$\lim_{k \to \infty} \bigl\|\Phi_T^k(I)\bigr\|^{1/(2k)} = r_{ap}(T), \qquad
  \Phi_T(X) = \sum_{j=1}^d T_j^* X T_j,$$
proved under standard Lean axioms via weighted Berberian ultrapower spaces and Bunce's theorem:

* `ContinuousLinearMap.jointApproxSpectralRadius`,
  `ContinuousLinearMap.jointApproxSpectralRadius_def`,
  `ContinuousLinearMap.jointApproxSpectralRadius_nonneg`,
  `ContinuousLinearMap.norm_le_jointApproxSpectralRadius_of_mem`,
  `ContinuousLinearMap.jointApproxSpectralRadius_le_jointSpectralRadius`: definition and comparison
  $r_{ap}(T) \le r(T)$ with Taylor's Euclidean joint spectral radius.
* `ContinuousLinearMap.tendsto_opNorm_cpSum_pow_jointApprox`,
  `ContinuousLinearMap.tendsto_opNorm_cpSum_pow_jointApprox_sq`: Müller–Sołtysiak's root and
  squared-root operator-norm limit formulas for $r_{ap}(T)$.
* `ContinuousLinearMap.jointApproxSpectralRadius_smul_one`: exact evaluation on scalar operator
  tuples $(c_1 I, \dots, c_d I)$.

## References

* Sameer Chavan, Md. Ramiz Reza, Shanola S. Sequeira, *Sum of self-commutators of commuting
  operators*, arXiv:2609.19287 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Submodule Topology
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace ContinuousLinearMap

section FinsetTopologyHelpers

private lemma continuous_sum_finset {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {l : Filter α} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end FinsetTopologyHelpers

section WeightedUltrapower

universe u

private def weightedSub (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (ℕ → H) where
  carrier := {x | Bornology.IsBounded (Set.range x)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx
    obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp hy
    refine isBounded_iff_forall_norm_le.mpr ⟨Cx + Cy, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    exact (norm_add_le _ _).trans (add_le_add (hCx _ ⟨n, rfl⟩) (hCy _ ⟨n, rfl⟩))
  smul_mem' c {x} hx := by
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx
    refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ * Cx, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    simpa only [Pi.smul_apply, norm_smul] using
      mul_le_mul_of_nonneg_left (hCx _ ⟨n, rfl⟩) (norm_nonneg c)

private structure WeightSeq (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Type u where
  op : ℕ → H →L[ℂ] H
  adjoint_eq : ∀ n, (op n).adjoint = op n
  re_inner_nonneg : ∀ n (x : H), 0 ≤ (⟪op n x, x⟫_ℂ).re
  norm_eq_one : ∀ n, ‖op n‖ = 1

@[ext]
private structure WeightedPre {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : Type u where
  val : weightedSub H

private abbrev WeightedPre.seq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {W : WeightSeq H} (x : WeightedPre W) : ℕ → H := x.val.val

private lemma WeightedPre.isBounded {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {W : WeightSeq H} (x : WeightedPre W) :
    Bornology.IsBounded (Set.range x.seq) := x.val.property

private lemma WeightedPre.val_injective {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {W : WeightSeq H} :
    Function.Injective (@WeightedPre.val H _ _ _ W) := fun _ _ h ↦ WeightedPre.ext h

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : Zero (WeightedPre W) := ⟨⟨0⟩⟩

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : Add (WeightedPre W) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : Neg (WeightedPre W) := ⟨fun x ↦ ⟨-x.val⟩⟩

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : Sub (WeightedPre W) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : SMul ℕ (WeightedPre W) := ⟨fun k x ↦ ⟨k • x.val⟩⟩

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : SMul ℤ (WeightedPre W) := ⟨fun k x ↦ ⟨k • x.val⟩⟩

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : SMul ℂ (WeightedPre W) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : AddCommGroup (WeightedPre W) :=
  WeightedPre.val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : Module ℂ (WeightedPre W) :=
  WeightedPre.val_injective.module ℂ ⟨⟨WeightedPre.val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

private lemma weighted_isBounded_inner {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {W : WeightSeq H} (x y : WeightedPre W) :
    Bornology.IsBounded (Set.range fun n ↦ ⟪W.op n (x.seq n), y.seq n⟫_ℂ) := by
  obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp x.isBounded
  obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp y.isBounded
  have hCx0 : 0 ≤ Cx := (norm_nonneg (x.seq 0)).trans (hCx _ ⟨0, rfl⟩)
  refine isBounded_iff_forall_norm_le.mpr ⟨Cx * Cy, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
  calc ‖⟪W.op n (x.seq n), y.seq n⟫_ℂ‖
      ≤ ‖W.op n (x.seq n)‖ * ‖y.seq n‖ := norm_inner_le_norm _ _
    _ ≤ (‖W.op n‖ * ‖x.seq n‖) * ‖y.seq n‖ :=
        mul_le_mul_of_nonneg_right ((W.op n).le_opNorm _) (norm_nonneg _)
    _ = ‖x.seq n‖ * ‖y.seq n‖ := by rw [W.norm_eq_one n, one_mul]
    _ ≤ Cx * Cy := mul_le_mul (hCx _ ⟨n, rfl⟩) (hCy _ ⟨n, rfl⟩) (norm_nonneg _) hCx0

private noncomputable def weightedU : Ultrafilter ℕ := Filter.hyperfilter ℕ

private lemma isFree_weightedU : weightedU.IsFree := Ultrafilter.isFree_hyperfilter (α := ℕ)

@[instance_reducible]
private noncomputable def weightedPreCore {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (W : WeightSeq H) :
    PreInnerProductSpace.Core ℂ (WeightedPre W) where
  inner x y := (weightedU : Filter ℕ).limUnder (fun n ↦ ⟪W.op n (x.seq n), y.seq n⟫_ℂ)
  conj_inner_symm x y := by
    have hyx := (weighted_isBounded_inner y x).tendsto_limUnder_ultrafilter weightedU
    have hxy := (weighted_isBounded_inner x y).tendsto_limUnder_ultrafilter weightedU
    refine tendsto_nhds_unique (((continuous_star.tendsto _).comp hyx).congr fun n ↦ ?_) hxy
    change starRingEnd ℂ ⟪W.op n (y.seq n), x.seq n⟫_ℂ = ⟪W.op n (x.seq n), y.seq n⟫_ℂ
    rw [inner_conj_symm, ← adjoint_inner_left, W.adjoint_eq n]
  re_inner_nonneg x := by
    have hxx := (weighted_isBounded_inner x x).tendsto_limUnder_ultrafilter weightedU
    exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hxx)
      (Eventually.of_forall fun n ↦ W.re_inner_nonneg n (x.seq n))
  add_left x y z := by
    have hxz := (weighted_isBounded_inner x z).tendsto_limUnder_ultrafilter weightedU
    have hyz := (weighted_isBounded_inner y z).tendsto_limUnder_ultrafilter weightedU
    have hsum := (weighted_isBounded_inner (x + y) z).tendsto_limUnder_ultrafilter weightedU
    refine tendsto_nhds_unique hsum ((hxz.add hyz).congr fun n ↦ ?_)
    change ⟪W.op n (x.seq n), z.seq n⟫_ℂ + ⟪W.op n (y.seq n), z.seq n⟫_ℂ =
      ⟪W.op n (x.seq n + y.seq n), z.seq n⟫_ℂ
    rw [map_add, inner_add_left]
  smul_left x y r := by
    have hxy := (weighted_isBounded_inner x y).tendsto_limUnder_ultrafilter weightedU
    have hsm := (weighted_isBounded_inner (r • x) y).tendsto_limUnder_ultrafilter weightedU
    refine tendsto_nhds_unique hsm ((hxy.const_mul (starRingEnd ℂ r)).congr fun n ↦ ?_)
    change starRingEnd ℂ r * ⟪W.op n (x.seq n), y.seq n⟫_ℂ =
      ⟪W.op n (r • x.seq n), y.seq n⟫_ℂ
    rw [map_smul, inner_smul_left]

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : SeminormedAddCommGroup (WeightedPre W) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (WeightedPre W) _ _ _ (weightedPreCore W)

private noncomputable instance {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : InnerProductSpace ℂ (WeightedPre W) :=
  InnerProductSpace.ofCore (weightedPreCore W)

private lemma weighted_isBounded_form {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {W : WeightSeq H} (x : WeightedPre W) :
    Bornology.IsBounded (Set.range fun n ↦ (⟪W.op n (x.seq n), x.seq n⟫_ℂ).re) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (weighted_isBounded_inner x x)
  refine isBounded_iff_forall_norm_le.mpr ⟨C, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
  rw [Real.norm_of_nonneg (W.re_inner_nonneg n (x.seq n))]
  exact (Complex.re_le_norm _).trans (hC _ ⟨n, rfl⟩)

private lemma weightedPre_norm_sq_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {W : WeightSeq H} (x : WeightedPre W) :
    ‖x‖ ^ 2 = (weightedU : Filter ℕ).limUnder (fun n ↦ (⟪W.op n (x.seq n), x.seq n⟫_ℂ).re) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hxx := (weighted_isBounded_inner x x).tendsto_limUnder_ultrafilter weightedU
  have hre : Tendsto (fun n ↦ (⟪W.op n (x.seq n), x.seq n⟫_ℂ).re) (weightedU : Filter ℕ)
      (𝓝 ((⟪x, x⟫_ℂ).re)) := (Complex.continuous_re.tendsto _).comp hxx
  change (⟪x, x⟫_ℂ).re =
    (weightedU : Filter ℕ).limUnder (fun n ↦ (⟪W.op n (x.seq n), x.seq n⟫_ℂ).re)
  exact tendsto_nhds_unique hre
    ((weighted_isBounded_form x).tendsto_limUnder_ultrafilter weightedU)

private abbrev WeightedSpace {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) : Type u := UniformSpace.Completion (WeightedPre W)

private noncomputable def weightedPreRaw {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (W : WeightSeq H) (A : H →L[ℂ] H)
    (x : WeightedPre W) : WeightedPre W :=
  ⟨⟨fun n ↦ A (x.seq n), by
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp x.isBounded
    refine isBounded_iff_forall_norm_le.mpr ⟨‖A‖ * Cx, fun _ ⟨n, hn⟩ ↦ hn ▸ ?_⟩
    exact (A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hCx _ ⟨n, rfl⟩) (norm_nonneg A))⟩⟩

private noncomputable def weightedPreMap {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (W : WeightSeq H) (A : H →L[ℂ] H)
    (hA : ∀ n (ξ : H), (⟪W.op n (A ξ), A ξ⟫_ℂ).re ≤ 2 * (⟪W.op n ξ, ξ⟫_ℂ).re) :
    WeightedPre W →L[ℂ] WeightedPre W :=
  LinearMap.mkContinuous
    { toFun := weightedPreRaw W A
      map_add' := fun x y ↦ WeightedPre.ext (Subtype.ext (funext fun n ↦
        map_add A (x.seq n) (y.seq n)))
      map_smul' := fun c x ↦ WeightedPre.ext (Subtype.ext (funext fun n ↦
        map_smul A c (x.seq n))) }
    √2
    (fun x ↦ by
      let y := weightedPreRaw W A x
      change ‖y‖ ≤ √2 * ‖x‖
      have hsq : ‖y‖ ^ 2 ≤ (√2 * ‖x‖) ^ 2 := by
        rw [weightedPre_norm_sq_eq y, mul_pow, Real.sq_sqrt zero_le_two, weightedPre_norm_sq_eq x]
        have hc := ((weighted_isBounded_form x).tendsto_limUnder_ultrafilter weightedU).const_mul 2
        rw [← hc.limUnder_eq]
        obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp (weighted_isBounded_form x)
        refine Ultrafilter.limUnder_mono weightedU (weighted_isBounded_form y)
          (isBounded_iff_forall_norm_le.mpr ⟨2 * Cx, fun _ ⟨m, hm⟩ ↦ hm ▸ by
            rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (W.re_inner_nonneg m _))]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_of_nonneg (W.re_inner_nonneg m _)] using hCx _ ⟨m, rfl⟩)
              zero_le_two⟩)
          fun n ↦ hA n (x.seq n)
      nlinarith [norm_nonneg y, mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)])

private noncomputable def weightedOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : WeightSeq H) (A : H →L[ℂ] H)
    (hA : ∀ n (ξ : H), (⟪W.op n (A ξ), A ξ⟫_ℂ).re ≤ 2 * (⟪W.op n ξ, ξ⟫_ℂ).re) :
    WeightedSpace W →L[ℂ] WeightedSpace W :=
  (weightedPreMap W A hA).completion

private lemma nontrivial_weightedSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (W : WeightSeq H) :
    Nontrivial (WeightedSpace W) := by
  have hex : ∀ n : ℕ, ∃ u : H, ‖u‖ = 1 ∧ (1 / 2 : ℝ) < (⟪W.op n u, u⟫_ℂ).re := fun n ↦ by
    by_contra hno
    push Not at hno
    have hsa : IsSelfAdjoint (W.op n) :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mpr (W.adjoint_eq n)
    have hpos : 0 ≤ W.op n := ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_def'.mpr ⟨hsa, fun x ↦ by
        rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex]
        exact W.re_inner_nonneg n x⟩)
    have hbound : W.op n ≤ (1 / 2 : ℝ) • (1 : H →L[ℂ] H) := by
      rw [ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn hsa,
        ContinuousLinearMap.upperFormBoundOn_iff]
      intro x _
      rw [RCLike.re_to_complex]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
        have hu1 : ‖u‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le),
            inv_mul_cancel₀ hxp.ne']
        have hle := hno u hu1
        have hsc : (⟪W.op n u, u⟫_ℂ).re = (‖x‖ ^ 2)⁻¹ * (⟪W.op n x, x⟫_ℂ).re := by
          simp only [u, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
          congr 1; rw [sq, mul_inv]
        rw [hsc] at hle
        exact (inv_mul_le_iff₀' (sq_pos_of_pos hxp)).mp hle
    have hn : ‖W.op n‖ ≤ 1 / 2 :=
      (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hpos (by norm_num)).mpr hbound
    linarith [W.norm_eq_one n]
  choose u hu1 hu_gt using hex
  let x₀ : WeightedPre W := ⟨⟨u, isBounded_iff_forall_norm_le.mpr ⟨1, fun _ ⟨n, hn⟩ ↦ by
    rw [← hn, hu1 n]⟩⟩⟩
  refine ⟨⟨(x₀ : WeightedSpace W), 0, fun h0 ↦ ?_⟩⟩
  have hsq0 : ‖(x₀ : WeightedSpace W)‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
  rw [UniformSpace.Completion.norm_coe, weightedPre_norm_sq_eq x₀] at hsq0
  have hge : (1 / 2 : ℝ) ≤
      (weightedU : Filter ℕ).limUnder (fun n ↦ (⟪W.op n (u n), u n⟫_ℂ).re) :=
    ge_of_tendsto ((weighted_isBounded_form x₀).tendsto_limUnder_ultrafilter weightedU)
      (Eventually.of_forall fun n ↦ (hu_gt n).le)
  linarith

end WeightedUltrapower

section MullerSoltysiak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **Euclidean joint approximate spectral radius**
$r_{ap}(T) = \sup\{\|\mu\|_2 : \mu \in \sigma_{ap}(T)\}$ of a $d$-tuple of bounded operators $T$ on
a complex Hilbert space $H$. -/
noncomputable def jointApproxSpectralRadius {d : ℕ} (T : Fin d → H →L[ℂ] H) : ℝ :=
  sSup ((fun μ : Fin d → ℂ ↦ ‖WithLp.toLp 2 μ‖) '' jointApproxPointSpectrum ℂ T)

omit [CompleteSpace H] in
/-- Definition unfolding for `jointApproxSpectralRadius`. -/
theorem jointApproxSpectralRadius_def {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    jointApproxSpectralRadius T =
      sSup ((fun μ : Fin d → ℂ ↦ ‖WithLp.toLp 2 μ‖) '' jointApproxPointSpectrum ℂ T) := by
  rfl

omit [CompleteSpace H] in
theorem jointApproxSpectralRadius_nonneg {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    0 ≤ jointApproxSpectralRadius T :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

omit [CompleteSpace H] in
theorem norm_le_jointApproxSpectralRadius_of_mem {d : ℕ} {T : Fin d → H →L[ℂ] H} {μ : Fin d → ℂ}
    (hμ : μ ∈ jointApproxPointSpectrum ℂ T) :
    ‖WithLp.toLp 2 μ‖ ≤ jointApproxSpectralRadius T := by
  refine le_csSup ?_ ⟨μ, hμ, rfl⟩
  have hcp : IsCompact ((fun ν : Fin d → ℂ ↦ ‖WithLp.toLp 2 ν‖) '' jointApproxPointSpectrum ℂ T) :=
    (isCompact_jointApproxPointSpectrum T).image
      (continuous_norm.comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm.continuous)
  exact hcp.bddAbove

/-- For every commuting operator tuple $T$ on a complex Hilbert space, $r_{ap}(T) \le r(T)$. -/
theorem jointApproxSpectralRadius_le_jointSpectralRadius {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    jointApproxSpectralRadius T ≤ jointSpectralRadius T := by
  refine Real.sSup_le ?_ (jointSpectralRadius_nonneg T)
  rintro _ ⟨μ, hμ, rfl⟩
  exact norm_le_jointSpectralRadius_of_mem_taylorSpectrum hT
    (jointApproxPointSpectrum_subset_taylorSpectrum hT hμ)

private noncomputable def cpSum {d : ℕ} (T : Fin d → H →L[ℂ] H) (X : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ j : Fin d, (T j).adjoint * X * T j

private lemma cpSum_inner {d : ℕ} (T : Fin d → H →L[ℂ] H) (X : H →L[ℂ] H) (ξ η : H) :
    ⟪cpSum T X ξ, η⟫_ℂ = ∑ j : Fin d, ⟪X (T j ξ), T j η⟫_ℂ := by
  simp only [cpSum, sum_apply, mul_apply_eq_comp, sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ adjoint_inner_left _ _ _

private lemma cpSum_smul_real {d : ℕ} (T : Fin d → H →L[ℂ] H) (c : ℝ) (X : H →L[ℂ] H) :
    cpSum T (c • X) = c • cpSum T X := by
  simp only [cpSum, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]

private lemma cpSum_nonneg {d : ℕ} (T : Fin d → H →L[ℂ] H) {X : H →L[ℂ] H} (hX : 0 ≤ X) :
    0 ≤ cpSum T X := by
  have hp := ContinuousLinearMap.isPositive_def'.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hX)
  have hX_star : star X = X := hp.1.star_eq
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_, fun ξ ↦ ?_⟩
  · rw [← ContinuousLinearMap.star_eq_adjoint]
    simp only [cpSum, ← ContinuousLinearMap.star_eq_adjoint, star_sum, star_mul, star_star,
      hX_star, mul_assoc]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, cpSum_inner,
      Complex.re_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hp.2 (T j ξ)

private lemma cpSum_iterate_nonneg {d : ℕ} (T : Fin d → H →L[ℂ] H) (k : ℕ) {X : H →L[ℂ] H}
    (hX : 0 ≤ X) : 0 ≤ (cpSum T)^[k] X := by
  induction k with
  | zero => exact hX
  | succ k ih => rw [Function.iterate_succ_apply']; exact cpSum_nonneg T ih

private lemma cpSum_iterate_mono {d : ℕ} (T : Fin d → H →L[ℂ] H) (k : ℕ) {X Y : H →L[ℂ] H}
    (hXY : X ≤ Y) : (cpSum T)^[k] X ≤ (cpSum T)^[k] Y := by
  have hlin : ∀ m : ℕ, ∀ A B : H →L[ℂ] H,
      (cpSum T)^[m] (B - A) = (cpSum T)^[m] B - (cpSum T)^[m] A := fun m ↦ by
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro A B
      simp only [Function.iterate_succ_apply', ih, cpSum, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [← sub_nonneg, ← hlin k X Y]
  exact cpSum_iterate_nonneg T k (sub_nonneg.mpr hXY)

private lemma cpSum_iterate_smul_real {d : ℕ} (T : Fin d → H →L[ℂ] H) (k : ℕ) (c : ℝ)
    (X : H →L[ℂ] H) : (cpSum T)^[k] (c • X) = c • (cpSum T)^[k] X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, cpSum_smul_real, Function.iterate_succ_apply']

omit [CompleteSpace H] in
private lemma re_inner_real_smul_left (c : ℝ) (x y : H) :
    (⟪c • x, y⟫_ℂ).re = c * (⟪x, y⟫_ℂ).re := by
  have hcs : c • x = (c : ℂ) • x := RCLike.real_smul_eq_coe_smul c x
  rw [hcs, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

private lemma norm_cpSum_le_aux {d : ℕ} (T : Fin d → H →L[ℂ] H) (X : H →L[ℂ] H) :
    ‖cpSum T X‖ ≤ ‖cpSum T 1‖ * ‖X‖ := by
  have hsum_sq : ∀ ξ : H, ∑ j : Fin d, ‖T j ξ‖ ^ 2 ≤ ‖cpSum T 1‖ * ‖ξ‖ ^ 2 := fun ξ ↦ by
    have hre : ∑ j : Fin d, ‖T j ξ‖ ^ 2 = (⟪cpSum T 1 ξ, ξ⟫_ℂ).re := by
      rw [cpSum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (1 : H →L[ℂ] H) (T j ξ) = T j ξ from rfl, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [hre]
    calc (⟪cpSum T 1 ξ, ξ⟫_ℂ).re ≤ ‖⟪cpSum T 1 ξ, ξ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖cpSum T 1 ξ‖ * ‖ξ‖ := norm_inner_le_norm _ _
      _ ≤ (‖cpSum T 1‖ * ‖ξ‖) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right ((cpSum T 1).le_opNorm ξ) (norm_nonneg _)
      _ = ‖cpSum T 1‖ * ‖ξ‖ ^ 2 := by ring
  have hsqrt_le : ∀ ξ : H, √(∑ j : Fin d, ‖T j ξ‖ ^ 2) ≤ √‖cpSum T 1‖ * ‖ξ‖ := fun ξ ↦ by
    calc √(∑ j : Fin d, ‖T j ξ‖ ^ 2) ≤ √(‖cpSum T 1‖ * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (hsum_sq ξ)
      _ = √‖cpSum T 1‖ * ‖ξ‖ := by rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hbilin : ∀ ξ η : H, ‖⟪cpSum T X ξ, η⟫_ℂ‖ ≤ ‖cpSum T 1‖ * ‖X‖ * ‖ξ‖ * ‖η‖ := fun ξ η ↦ by
    rw [cpSum_inner]
    calc ‖∑ j : Fin d, ⟪X (T j ξ), T j η⟫_ℂ‖
        ≤ ∑ j : Fin d, ‖X (T j ξ)‖ * ‖T j η‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_inner_le_norm _ _)
      _ ≤ ‖X‖ * ∑ j : Fin d, ‖T j ξ‖ * ‖T j η‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦ by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right (X.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖X‖ * (√(∑ j : Fin d, ‖T j ξ‖ ^ 2) * √(∑ j : Fin d, ‖T j η‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _) (norm_nonneg _)
      _ ≤ ‖X‖ * ((√‖cpSum T 1‖ * ‖ξ‖) * (√‖cpSum T 1‖ * ‖η‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hsqrt_le ξ) (hsqrt_le η) (Real.sqrt_nonneg _) (by positivity))
            (norm_nonneg _)
      _ = ‖cpSum T 1‖ * ‖X‖ * ‖ξ‖ * ‖η‖ := by
          calc ‖X‖ * ((√‖cpSum T 1‖ * ‖ξ‖) * (√‖cpSum T 1‖ * ‖η‖))
              = (√‖cpSum T 1‖ * √‖cpSum T 1‖) * ‖X‖ * ‖ξ‖ * ‖η‖ := by ring
            _ = ‖cpSum T 1‖ * ‖X‖ * ‖ξ‖ * ‖η‖ := by rw [Real.mul_self_sqrt (norm_nonneg _)]
  refine opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun ξ ↦ ?_
  by_cases hξ0 : cpSum T X ξ = 0
  · rw [hξ0, norm_zero]; positivity
  · have hpos : 0 < ‖cpSum T X ξ‖ := norm_pos_iff.mpr hξ0
    have hsq := hbilin ξ (cpSum T X ξ)
    rw [inner_self_eq_norm_sq_to_K] at hsq
    have hsq' : ‖cpSum T X ξ‖ ^ 2 ≤ ‖cpSum T 1‖ * ‖X‖ * ‖ξ‖ * ‖cpSum T X ξ‖ := by
      simpa [sq] using hsq
    rw [sq] at hsq'
    exact le_of_mul_le_mul_right hsq' hpos

private lemma norm_cpSum_iterate_add_le {d : ℕ} (T : Fin d → H →L[ℂ] H) (m n : ℕ) :
    ‖(cpSum T)^[m + n] 1‖ ≤ ‖(cpSum T)^[m] 1‖ * ‖(cpSum T)^[n] 1‖ := by
  have hn0 : 0 ≤ (cpSum T)^[n] 1 := cpSum_iterate_nonneg T n zero_le_one
  have hmn0 : 0 ≤ (cpSum T)^[m + n] 1 := cpSum_iterate_nonneg T (m + n) zero_le_one
  have hle : (cpSum T)^[n] 1 ≤ ‖(cpSum T)^[n] 1‖ • (1 : H →L[ℂ] H) :=
    (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hn0 (norm_nonneg _)).mp le_rfl
  have hle2 : (cpSum T)^[m + n] 1 ≤ (‖(cpSum T)^[m] 1‖ * ‖(cpSum T)^[n] 1‖) • 1 := by
    rw [Function.iterate_add_apply]
    calc (cpSum T)^[m] ((cpSum T)^[n] 1)
        ≤ (cpSum T)^[m] (‖(cpSum T)^[n] 1‖ • 1) := cpSum_iterate_mono T m hle
      _ = ‖(cpSum T)^[n] 1‖ • (cpSum T)^[m] 1 := cpSum_iterate_smul_real T m _ 1
      _ ≤ ‖(cpSum T)^[n] 1‖ • (‖(cpSum T)^[m] 1‖ • 1) :=
          smul_le_smul_of_nonneg_left
            ((ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg
              (cpSum_iterate_nonneg T m zero_le_one) (norm_nonneg _)).mp le_rfl)
            (norm_nonneg _)
      _ = (‖(cpSum T)^[m] 1‖ * ‖(cpSum T)^[n] 1‖) • 1 := by rw [smul_smul, mul_comm]
  exact (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hmn0
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle2

private lemma tendsto_submult_rpow {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (hsub : ∀ m n, a (m + n) ≤ a m * a n) :
    let ρ := ⨅ m : ℕ, a (m + 1) ^ (1 / ((m + 1 : ℕ) : ℝ))
    0 ≤ ρ ∧ (∀ k : ℕ, 1 ≤ k → ρ ≤ a k ^ (1 / (k : ℝ))) ∧
      Tendsto (fun k : ℕ ↦ a k ^ (1 / (k : ℝ))) atTop (𝓝 ρ) := by
  let f : ℕ → ℝ := fun m ↦ a (m + 1) ^ (1 / ((m + 1 : ℕ) : ℝ))
  let ρ : ℝ := ⨅ m : ℕ, f m
  have hbdd : BddBelow (Set.range f) := ⟨0, fun _ ⟨m, hm⟩ ↦ hm ▸ Real.rpow_nonneg (ha0 _) _⟩
  have hρ0 : 0 ≤ ρ := Real.iInf_nonneg fun m ↦ Real.rpow_nonneg (ha0 _) _
  have hle_ρ : ∀ k : ℕ, 1 ≤ k → ρ ≤ a k ^ (1 / (k : ℝ)) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact ciInf_le hbdd m
  refine ⟨hρ0, hle_ρ, tendsto_order.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact hx.trans_le (hle_ρ k hk)
  · set ε : ℝ := y - ρ with hε_def
    have hε : 0 < ε := sub_pos.mpr hy
    obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right ρ (half_pos hε))
    let k : ℕ := m + 1
    have hk_pos : 0 < k := Nat.succ_pos m
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    set c : ℝ := ρ + ε / 2 with hc_def
    have hc : 0 < c := add_pos_of_nonneg_of_pos hρ0 (half_pos hε)
    have hak : a k ≤ c ^ k := by
      have hlt : a k ^ (1 / (k : ℝ)) ≤ c := hm.le
      calc a k = (a k ^ (1 / (k : ℝ))) ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (ha0 k), one_div_mul_cancel hkR.ne',
              Real.rpow_one]
        _ ≤ c ^ k := pow_le_pow_left₀ (Real.rpow_nonneg (ha0 k) _) hlt k
    have hqr : ∀ q r : ℕ, a (k * q + r) ≤ a k ^ q * a r := fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        have hkqr : k * (q + 1) + r = k + (k * q + r) := by ring
        rw [hkqr, pow_succ']
        exact (hsub k (k * q + r)).trans
          ((mul_le_mul_of_nonneg_left ih (ha0 k)).trans_eq (mul_assoc _ _ _).symm)
    set M : ℝ := 1 + ∑ r ∈ Finset.range k, a r
    set C : ℝ := (1 + ∑ r ∈ Finset.range k, (c⁻¹) ^ r) * M
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ ha0 r))
    have hC_pos : 0 < C := mul_pos
      (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hc.le) _))) hM_pos
    have han : ∀ n : ℕ, a n ≤ c ^ n * C := fun n ↦ by
      have hdiv := Nat.div_add_mod n k
      have hrmem : n % k ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt n hk_pos)
      have har : a (n % k) ≤ M := by
        have h1 := Finset.single_le_sum (f := a) (fun r _ ↦ ha0 r) hrmem
        linarith
      have hcinv : (c⁻¹) ^ (n % k) ≤ 1 + ∑ r ∈ Finset.range k, (c⁻¹) ^ r := by
        have h1 := Finset.single_le_sum (f := fun r : ℕ ↦ (c⁻¹) ^ r)
          (fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hc.le) _) hrmem
        linarith
      have hc_eq : c ^ (k * (n / k)) = c ^ n * (c⁻¹) ^ (n % k) := by
        calc c ^ (k * (n / k))
            = c ^ (k * (n / k)) * (c ^ (n % k) * (c⁻¹) ^ (n % k)) := by
              rw [← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, mul_one]
          _ = (c ^ (k * (n / k)) * c ^ (n % k)) * (c⁻¹) ^ (n % k) := by ring
          _ = c ^ n * (c⁻¹) ^ (n % k) := by rw [← pow_add, hdiv]
      calc a n = a (k * (n / k) + n % k) := by rw [hdiv]
        _ ≤ a k ^ (n / k) * a (n % k) := hqr (n / k) (n % k)
        _ ≤ (c ^ k) ^ (n / k) * M :=
            mul_le_mul (pow_le_pow_left₀ (ha0 k) hak _) har (ha0 _) (by positivity)
        _ = c ^ n * ((c⁻¹) ^ (n % k) * M) := by rw [← pow_mul, hc_eq, mul_assoc]
        _ ≤ c ^ n * C := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcinv hM_pos.le) (by positivity)
    have htC : Tendsto (fun n : ℕ ↦ c * C ^ (1 / (n : ℝ))) atTop (𝓝 c) := by
      have h1 : Tendsto (fun n : ℕ ↦ C ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.rpow_zero] using
          (Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using h1.const_mul c
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp htC).2 y (by linarith)] with n hn hlt
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    refine lt_of_le_of_lt ?_ hlt
    calc a n ^ (1 / (n : ℝ)) ≤ (c ^ n * C) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (ha0 n) (han n) (by positivity)
      _ = (c ^ n) ^ (1 / (n : ℝ)) * C ^ (1 / (n : ℝ)) :=
          Real.mul_rpow (by positivity) hC_pos.le
      _ = c * C ^ (1 / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_one_div_cancel hnR.ne',
            Real.rpow_one]

private lemma approx_lower_bound {d : ℕ} (T : Fin d → H →L[ℂ] H) {k : ℕ} (hk : 1 ≤ k) :
    jointApproxSpectralRadius T ≤ ‖(cpSum T)^[k] 1‖ ^ (1 / (2 * (k : ℝ))) := by
  refine Real.sSup_le ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨u, hu1, hu_tend⟩ := mem_jointApproxPointSpectrum_iff_forall_tendsto.mp hμ
  have hiter_lim : ∀ n : ℕ,
      Tendsto (fun m ↦ (⟪(cpSum T)^[n] 1 (u m), u m⟫_ℂ).re) atTop
        (𝓝 ((‖WithLp.toLp 2 μ‖ ^ 2) ^ n)) := fun n ↦ by
    induction n with
    | zero =>
      refine tendsto_const_nhds.congr fun m ↦ ?_
      rw [pow_zero, Function.iterate_zero_apply, show (1 : H →L[ℂ] H) (u m) = u m from rfl,
        ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ) (u m), hu1 m, one_pow]
    | succ n ih =>
      let A : H →L[ℂ] H := (cpSum T)^[n] 1
      have hterm : ∀ j : Fin d,
          Tendsto (fun m ↦ (⟪A (T j (u m)), T j (u m)⟫_ℂ).re -
              ‖μ j‖ ^ 2 * (⟪A (u m), u m⟫_ℂ).re) atTop (𝓝 0) := fun j ↦ by
        let e : ℕ → H := fun m ↦ (T j - μ j • 1) (u m)
        have he0 : Tendsto (fun m ↦ ‖e m‖) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp (hu_tend j)
        refine squeeze_zero_norm (fun m ↦ ?_)
          (((he0.const_mul (2 * ‖A‖ * ‖μ j‖)).add ((he0.pow 2).const_mul ‖A‖)).trans (by simp))
        have hTj : T j (u m) = μ j • u m + e m := by simp [e, sub_apply, smul_apply]
        have hexp : ⟪A (T j (u m)), T j (u m)⟫_ℂ -
            ((‖μ j‖ ^ 2 : ℝ) : ℂ) * ⟪A (u m), u m⟫_ℂ =
            starRingEnd ℂ (μ j) * ⟪A (u m), e m⟫_ℂ +
              μ j * ⟪A (e m), u m⟫_ℂ + ⟪A (e m), e m⟫_ℂ := by
          rw [hTj, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
          have hconj : starRingEnd ℂ (μ j) * (μ j * ⟪A (u m), u m⟫_ℂ) =
              ((‖μ j‖ ^ 2 : ℝ) : ℂ) * ⟪A (u m), u m⟫_ℂ := by
            rw [← mul_assoc, RCLike.conj_mul]; push_cast; rfl
          rw [hconj]; ring
        have hre_eq : (⟪A (T j (u m)), T j (u m)⟫_ℂ).re - ‖μ j‖ ^ 2 * (⟪A (u m), u m⟫_ℂ).re =
            (starRingEnd ℂ (μ j) * ⟪A (u m), e m⟫_ℂ +
              μ j * ⟪A (e m), u m⟫_ℂ + ⟪A (e m), e m⟫_ℂ).re := by
          rw [← Complex.re_ofReal_mul, ← Complex.sub_re, hexp]
        rw [hre_eq, Real.norm_eq_abs]
        refine (Complex.abs_re_le_norm _).trans ?_
        have h1 : ‖starRingEnd ℂ (μ j) * ⟪A (u m), e m⟫_ℂ‖ ≤ ‖A‖ * ‖μ j‖ * ‖e m‖ := by
          rw [norm_mul, RCLike.norm_conj]
          calc ‖μ j‖ * ‖⟪A (u m), e m⟫_ℂ‖ ≤ ‖μ j‖ * (‖A (u m)‖ * ‖e m‖) :=
                mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
            _ ≤ ‖μ j‖ * ((‖A‖ * 1) * ‖e m‖) := by
                have hau : ‖A (u m)‖ ≤ ‖A‖ * 1 := by simpa [hu1 m] using A.le_opNorm (u m)
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hau (norm_nonneg _)) (norm_nonneg _)
            _ = ‖A‖ * ‖μ j‖ * ‖e m‖ := by ring
        have h2 : ‖μ j * ⟪A (e m), u m⟫_ℂ‖ ≤ ‖A‖ * ‖μ j‖ * ‖e m‖ := by
          rw [norm_mul]
          calc ‖μ j‖ * ‖⟪A (e m), u m⟫_ℂ‖ ≤ ‖μ j‖ * (‖A (e m)‖ * ‖u m‖) :=
                mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
            _ ≤ ‖μ j‖ * ((‖A‖ * ‖e m‖) * 1) := by
                rw [hu1 m]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (A.le_opNorm _) zero_le_one) (norm_nonneg _)
            _ = ‖A‖ * ‖μ j‖ * ‖e m‖ := by ring
        have h3 : ‖⟪A (e m), e m⟫_ℂ‖ ≤ ‖A‖ * ‖e m‖ ^ 2 := by
          calc ‖⟪A (e m), e m⟫_ℂ‖ ≤ ‖A (e m)‖ * ‖e m‖ := norm_inner_le_norm _ _
            _ ≤ (‖A‖ * ‖e m‖) * ‖e m‖ :=
                mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
            _ = ‖A‖ * ‖e m‖ ^ 2 := by ring
        calc ‖starRingEnd ℂ (μ j) * ⟪A (u m), e m⟫_ℂ + μ j * ⟪A (e m), u m⟫_ℂ + ⟪A (e m), e m⟫_ℂ‖
            ≤ ‖starRingEnd ℂ (μ j) * ⟪A (u m), e m⟫_ℂ‖ + ‖μ j * ⟪A (e m), u m⟫_ℂ‖ +
                ‖⟪A (e m), e m⟫_ℂ‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ 2 * ‖A‖ * ‖μ j‖ * ‖e m‖ + ‖A‖ * ‖e m‖ ^ 2 := by linarith
      have hj_lim : ∀ j : Fin d,
          Tendsto (fun m ↦ (⟪A (T j (u m)), T j (u m)⟫_ℂ).re) atTop
            (𝓝 (‖μ j‖ ^ 2 * (‖WithLp.toLp 2 μ‖ ^ 2) ^ n)) := fun j ↦ by
        have hmul : Tendsto (fun m ↦ ‖μ j‖ ^ 2 * (⟪A (u m), u m⟫_ℂ).re) atTop
            (𝓝 (‖μ j‖ ^ 2 * (‖WithLp.toLp 2 μ‖ ^ 2) ^ n)) := ih.const_mul (‖μ j‖ ^ 2)
        have hadd := ((hterm j).add hmul).congr fun m ↦ sub_add_cancel _ _
        rwa [zero_add] at hadd
      have hsum_j := tendsto_sum_finset Finset.univ fun j _ ↦ hj_lim j
      have hrhs : (∑ j : Fin d, ‖μ j‖ ^ 2 * (‖WithLp.toLp 2 μ‖ ^ 2) ^ n) =
          (‖WithLp.toLp 2 μ‖ ^ 2) ^ (n + 1) := by
        rw [← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2]
        exact (pow_succ' (‖WithLp.toLp 2 μ‖ ^ 2) n).symm
      rw [hrhs] at hsum_j
      refine hsum_j.congr fun m ↦ ?_
      rw [Function.iterate_succ_apply', cpSum_inner, Complex.re_sum]
  have hle_pow : (‖WithLp.toLp 2 μ‖ ^ 2) ^ k ≤ ‖(cpSum T)^[k] 1‖ :=
    le_of_tendsto (hiter_lim k) (Eventually.of_forall fun m ↦ by
      calc (⟪(cpSum T)^[k] 1 (u m), u m⟫_ℂ).re
          ≤ ‖⟪(cpSum T)^[k] 1 (u m), u m⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖(cpSum T)^[k] 1 (u m)‖ * ‖u m‖ := norm_inner_le_norm _ _
        _ ≤ (‖(cpSum T)^[k] 1‖ * ‖u m‖) * ‖u m‖ :=
            mul_le_mul_of_nonneg_right (((cpSum T)^[k] 1).le_opNorm _) (norm_nonneg _)
        _ = ‖(cpSum T)^[k] 1‖ := by rw [hu1 m, mul_one, mul_one])
  have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hpow2k : ‖WithLp.toLp 2 μ‖ ^ (2 * k) ≤ ‖(cpSum T)^[k] 1‖ := by rwa [pow_mul]
  calc ‖WithLp.toLp 2 μ‖
      = (‖WithLp.toLp 2 μ‖ ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) := by
        rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hk_ne, Real.rpow_one]
    _ ≤ ‖(cpSum T)^[k] 1‖ ^ (1 / (2 * (k : ℝ))) :=
        Real.rpow_le_rpow (by positivity) hpow2k (by positivity)

private lemma muller_soltysiak_unit [Nontrivial H] {d : ℕ} {S : Fin d → H →L[ℂ] H}
    (hS : ∀ j k, Commute (S j) (S k))
    (hb_ge : ∀ k : ℕ, 1 ≤ ‖(cpSum S)^[k] 1‖)
    (hb_lim : Tendsto (fun k : ℕ ↦ ‖(cpSum S)^[k] 1‖ ^ (1 / (k : ℝ))) atTop (𝓝 1)) :
    ∃ ν ∈ jointApproxPointSpectrum ℂ S, ‖WithLp.toLp 2 ν‖ = 1 := by
  have hsum : ∀ {r : ℝ}, 0 < r → r < 1 →
      Summable (fun k : ℕ ↦ (r ^ k) • (cpSum S)^[k] (1 : H →L[ℂ] H)) := by
    intro r hr0 hr1
    set q : ℝ := (r + 1) / 2
    have hq0 : 0 < q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hqr : 1 < q / r := (one_lt_div hr0).mpr (by dsimp [q]; linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hb_lim).2 (q / r) hqr)
    let f : ℕ → H →L[ℂ] H := fun k ↦ (r ^ k) • (cpSum S)^[k] 1
    set K : ℝ := 1 + ∑ i ∈ Finset.range N, ‖f i‖ / q ^ i
    have hK1 : 1 ≤ K := le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hq0.le _))
    refine (((summable_geometric_of_lt_one hq0.le hq1).mul_left K).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
    by_cases hkN : N ≤ k
    · by_cases hk0 : k = 0
      · subst hk0
        change ‖(r ^ 0) • (cpSum S)^[0] (1 : H →L[ℂ] H)‖ ≤ K * q ^ 0
        rw [pow_zero, pow_zero, Function.iterate_zero_apply, one_smul, norm_one, mul_one]
        exact hK1
      · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hbk : ‖(cpSum S)^[k] 1‖ ≤ (q / r) ^ k := by
          calc ‖(cpSum S)^[k] 1‖ = (‖(cpSum S)^[k] 1‖ ^ (1 / (k : ℝ))) ^ k := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
                  one_div_mul_cancel hkR.ne', Real.rpow_one]
            _ ≤ (q / r) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _)
                (hN k hkN).le k
        calc ‖f k‖ = r ^ k * ‖(cpSum S)^[k] 1‖ := by
              rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le k)]
          _ ≤ r ^ k * (q / r) ^ k := mul_le_mul_of_nonneg_left hbk (pow_nonneg hr0.le k)
          _ = 1 * q ^ k := by rw [← mul_pow, mul_div_cancel₀ _ hr0.ne', one_mul]
          _ ≤ K * q ^ k := mul_le_mul_of_nonneg_right hK1 (pow_nonneg hq0.le k)
    · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hkN)
      have hdiv : ‖f k‖ / q ^ k ≤ K := by
        have h1 := Finset.single_le_sum (f := fun i ↦ ‖f i‖ / q ^ i)
          (fun _ _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hq0.le _)) hmem
        linarith
      exact (div_le_iff₀ (pow_pos hq0 k)).mp hdiv
  let srOp : ℝ → H →L[ℂ] H := fun r ↦ ∑' k : ℕ, (r ^ k) • (cpSum S)^[k] 1
  have hsr_prop : ∀ {r : ℝ}, 0 < r → r < 1 →
      0 ≤ srOp r ∧ 1 + r • cpSum S (srOp r) = srOp r := by
    intro r hr0 hr1
    have hsm := hsum hr0 hr1
    let s : ℕ → H →L[ℂ] H := fun M ↦ ∑ k ∈ Finset.range M, (r ^ k) • (cpSum S)^[k] 1
    have hts : Tendsto s atTop (𝓝 (srOp r)) := hsm.hasSum.tendsto_sum_nat
    have hs_pos : ∀ M, 0 ≤ s M := fun M ↦
      Finset.sum_nonneg fun k _ ↦ smul_nonneg (pow_nonneg hr0.le k)
        (cpSum_iterate_nonneg S k zero_le_one)
    have hcont_cp : Continuous (cpSum S) :=
      continuous_sum_finset Finset.univ fun j _ ↦
        (continuous_const.mul continuous_id).mul continuous_const
    have hrec : ∀ M, s (M + 1) = 1 + r • cpSum S (s M) := fun M ↦ by
      dsimp only [s]
      rw [Finset.sum_range_succ', pow_zero, Function.iterate_zero_apply, one_smul, add_comm,
        cpSum, Finset.smul_sum]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', Function.iterate_succ_apply', cpSum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_smul r (r ^ k) _
    have heq : 1 + r • cpSum S (srOp r) = srOp r :=
      tendsto_nhds_unique
        ((tendsto_const_nhds.add (((hcont_cp.tendsto (srOp r)).comp hts).const_smul r)).congr
          fun M ↦ (hrec M).symm)
        (hts.comp (tendsto_add_atTop_nat 1))
    have hsa : IsSelfAdjoint (srOp r) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint]
      exact tendsto_nhds_unique ((continuous_star.tendsto _).comp hts)
        (hts.congr fun M ↦ (IsSelfAdjoint.of_nonneg (hs_pos M)).star_eq.symm)
    have hpos : 0 ≤ srOp r := ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_def'.mpr ⟨hsa, fun ξ ↦ by
        rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex]
        have hlim : Tendsto (fun M ↦ (⟪s M ξ, ξ⟫_ℂ).re) atTop (𝓝 ((⟪srOp r ξ, ξ⟫_ℂ).re)) :=
          (Complex.continuous_re.tendsto _).comp
            (((Continuous.inner ((ContinuousLinearMap.apply ℂ H ξ).continuous) continuous_const
              |>.tendsto _)).comp hts)
        exact ge_of_tendsto hlim (Eventually.of_forall fun M ↦ by
          have hp := (ContinuousLinearMap.isPositive_def'.mp
            (ContinuousLinearMap.nonneg_iff_isPositive.mp (hs_pos M))).2 ξ
          rwa [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] at hp)⟩)
    exact ⟨hpos, heq⟩
  have hunb : ∀ n : ℕ, ∃ r : ℝ, 1 - 1 / ((n : ℝ) + 2) ≤ r ∧ r < 1 ∧ (n : ℝ) + 1 < ‖srOp r‖ := by
    intro n
    by_contra hno
    push Not at hno
    set M : ℝ := (n : ℝ) + 2
    have hM2 : 2 ≤ M := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [M]; linarith
    have hM_pos : 0 < M := by linarith
    set r₀ : ℝ := 1 - 1 / (2 * M)
    have hr₀_lo : 1 - 1 / M ≤ r₀ := by
      have hdiv : 1 / (2 * M) ≤ 1 / M := one_div_le_one_div_of_le hM_pos (by linarith)
      dsimp [r₀]; linarith
    have hr₀_0 : 0 < r₀ := by
      have : 1 / (2 * M) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      dsimp [r₀]; linarith
    have hr₀_1 : r₀ < 1 := by
      have : 0 < 1 / (2 * M) := by positivity
      dsimp [r₀]; linarith
    obtain ⟨hsr0, hsr_eq⟩ := hsr_prop hr₀_0 hr₀_1
    have hnorm_le : ‖srOp r₀‖ ≤ M := (hno r₀ hr₀_lo hr₀_1).trans (by dsimp [M]; linarith)
    have hsr_ub : srOp r₀ ≤ M • 1 :=
      (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hsr0 hM_pos.le).mp hnorm_le
    have h1_ge : M⁻¹ • srOp r₀ ≤ 1 := by
      simpa [smul_smul, inv_mul_cancel₀ hM_pos.ne'] using
        smul_le_smul_of_nonneg_left hsr_ub (inv_nonneg.mpr hM_pos.le)
    have hstep : r₀ • cpSum S (srOp r₀) ≤ (1 - M⁻¹) • srOp r₀ := by
      have hsub_eq : r₀ • cpSum S (srOp r₀) = srOp r₀ - 1 := eq_sub_of_add_eq' hsr_eq
      rw [hsub_eq, sub_smul, one_smul]
      exact sub_le_sub_left h1_ge _
    have h1_le_sr : (1 : H →L[ℂ] H) ≤ srOp r₀ := by
      rw [← hsr_eq]
      exact le_add_of_nonneg_right (smul_nonneg hr₀_0.le (cpSum_nonneg S hsr0))
    have h1M_pos : 0 < 1 - M⁻¹ := by
      have hinv : M⁻¹ ≤ 2⁻¹ := inv_anti₀ zero_lt_two hM2
      norm_num at hinv; linarith
    have hiter : ∀ k : ℕ, (r₀ ^ k) • (cpSum S)^[k] 1 ≤ (1 - M⁻¹) ^ k • srOp r₀ := fun k ↦ by
      induction k with
      | zero => simpa using h1_le_sr
      | succ k ih =>
        rw [pow_succ', Function.iterate_succ_apply', mul_smul]
        calc r₀ • (r₀ ^ k • cpSum S ((cpSum S)^[k] 1))
            = r₀ • cpSum S ((r₀ ^ k) • (cpSum S)^[k] 1) := by rw [cpSum_smul_real]
          _ ≤ r₀ • cpSum S ((1 - M⁻¹) ^ k • srOp r₀) :=
              smul_le_smul_of_nonneg_left (cpSum_iterate_mono S 1 ih) hr₀_0.le
          _ = (1 - M⁻¹) ^ k • (r₀ • cpSum S (srOp r₀)) := by rw [cpSum_smul_real, smul_comm]
          _ ≤ (1 - M⁻¹) ^ k • ((1 - M⁻¹) • srOp r₀) :=
              smul_le_smul_of_nonneg_left hstep (pow_nonneg h1M_pos.le k)
          _ = (1 - M⁻¹) ^ (k + 1) • srOp r₀ := by rw [smul_smul, pow_succ]
    have hrat_gt : 1 < r₀ / (1 - M⁻¹) := (one_lt_div h1M_pos).mpr (by
      have hdiv : 1 / (2 * M) < M⁻¹ := by
        rw [one_div, inv_lt_inv₀ (by linarith) hM_pos]; linarith
      dsimp [r₀]; linarith)
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hrat_gt).eventually_gt_atTop M)
    have hle_k : (r₀ ^ k) • (cpSum S)^[k] 1 ≤ ((1 - M⁻¹) ^ k * M) • 1 :=
      (hiter k).trans (by
        rw [← smul_smul]
        exact smul_le_smul_of_nonneg_left hsr_ub (pow_nonneg h1M_pos.le k))
    have hn_le : r₀ ^ k * ‖(cpSum S)^[k] 1‖ ≤ (1 - M⁻¹) ^ k * M := by
      simpa [norm_smul, Real.norm_of_nonneg (pow_nonneg hr₀_0.le k)] using
        (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg
          (smul_nonneg (pow_nonneg hr₀_0.le k) (cpSum_iterate_nonneg S k zero_le_one))
          (by positivity)).mpr hle_k
    have hrk_le : r₀ ^ k ≤ (1 - M⁻¹) ^ k * M :=
      (le_mul_of_one_le_right (pow_nonneg hr₀_0.le k) (hb_ge k)).trans hn_le
    have hdiv_le : (r₀ / (1 - M⁻¹)) ^ k ≤ M := by
      rw [div_pow, div_le_iff₀ (pow_pos h1M_pos k)]
      simpa [mul_comm] using hrk_le
    linarith [hk k le_rfl]
  choose r hr_lo hr_lt1 hr_norm using hunb
  have hr_pos : ∀ n, 1 / 2 ≤ r n := fun n ↦ by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two (by linarith)
    linarith [hr_lo n]
  have hsr_n_pos : ∀ n, 0 < ‖srOp (r n)‖ := fun n ↦ lt_trans (by positivity) (hr_norm n)
  let B : ℕ → H →L[ℂ] H := fun n ↦ ‖srOp (r n)‖⁻¹ • srOp (r n)
  have hB_pos : ∀ n, 0 ≤ B n := fun n ↦
    smul_nonneg (inv_nonneg.mpr (hsr_n_pos n).le) (hsr_prop (by linarith [hr_pos n]) (hr_lt1 n)).1
  let W : WeightSeq H :=
    { op := B
      adjoint_eq := fun n ↦ ContinuousLinearMap.isSelfAdjoint_iff'.mp
        (IsSelfAdjoint.of_nonneg (hB_pos n))
      re_inner_nonneg := fun n ξ ↦ by
        have hp := (ContinuousLinearMap.isPositive_def'.mp
          (ContinuousLinearMap.nonneg_iff_isPositive.mp (hB_pos n))).2 ξ
        rwa [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] at hp
      norm_eq_one := fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hsr_n_pos n).le),
          inv_mul_cancel₀ (hsr_n_pos n).ne'] }
  have hB_eq : ∀ n, ‖srOp (r n)‖⁻¹ • (1 : H →L[ℂ] H) + r n • cpSum S (B n) = B n := fun n ↦ by
    calc ‖srOp (r n)‖⁻¹ • (1 : H →L[ℂ] H) + r n • cpSum S (B n)
        = ‖srOp (r n)‖⁻¹ • (1 + r n • cpSum S (srOp (r n))) := by
          rw [smul_add, cpSum_smul_real, smul_comm (r n)]
      _ = B n := by rw [(hsr_prop (by linarith [hr_pos n]) (hr_lt1 n)).2]
  have hSj_le : ∀ (j : Fin d) (n : ℕ) (ξ : H),
      (⟪W.op n (S j ξ), S j ξ⟫_ℂ).re ≤ 2 * (⟪W.op n ξ, ξ⟫_ℂ).re := fun j n ξ ↦ by
    have hsum_le : r n * (⟪cpSum S (B n) ξ, ξ⟫_ℂ).re ≤ (⟪B n ξ, ξ⟫_ℂ).re := by
      have h1 := congrArg (fun A : H →L[ℂ] H ↦ (⟪A ξ, ξ⟫_ℂ).re) (hB_eq n)
      simp only [add_apply, smul_apply, inner_add_left, Complex.add_re,
        re_inner_real_smul_left] at h1
      rw [show (1 : H →L[ℂ] H) ξ = ξ from rfl] at h1
      have hnn : 0 ≤ ‖srOp (r n)‖⁻¹ * (⟪ξ, ξ⟫_ℂ).re :=
        mul_nonneg (inv_nonneg.mpr (hsr_n_pos n).le) (inner_self_nonneg (𝕜 := ℂ))
      linarith
    have hj_le : (⟪B n (S j ξ), S j ξ⟫_ℂ).re ≤ (⟪cpSum S (B n) ξ, ξ⟫_ℂ).re := by
      rw [cpSum_inner, Complex.re_sum]
      exact Finset.single_le_sum (fun l _ ↦ W.re_inner_nonneg n (S l ξ)) (Finset.mem_univ j)
    have hcp_nn : 0 ≤ (⟪cpSum S (B n) ξ, ξ⟫_ℂ).re := by
      rw [cpSum_inner, Complex.re_sum]
      exact Finset.sum_nonneg fun l _ ↦ W.re_inner_nonneg n _
    have hr2 : (1 / 2 : ℝ) * (⟪cpSum S (B n) ξ, ξ⟫_ℂ).re ≤ r n * (⟪cpSum S (B n) ξ, ξ⟫_ℂ).re :=
      mul_le_mul_of_nonneg_right (hr_pos n) hcp_nn
    change (⟪B n (S j ξ), S j ξ⟫_ℂ).re ≤ 2 * (⟪B n ξ, ξ⟫_ℂ).re
    linarith
  let Sh : Fin d → WeightedSpace W →L[ℂ] WeightedSpace W := fun j ↦ weightedOp W (S j) (hSj_le j)
  have : Nontrivial (WeightedSpace W) := nontrivial_weightedSpace W
  have hSh_comm : IsCommutingTuple Sh := (isCommutingTuple_iff Sh).mpr fun j k ↦ by
    rw [commute_iff_eq]
    ext z
    refine UniformSpace.Completion.induction_on z
      (isClosed_eq (Sh j * Sh k).continuous (Sh k * Sh j).continuous) fun x ↦ ?_
    change Sh j (Sh k (x : WeightedSpace W)) = Sh k (Sh j (x : WeightedSpace W))
    simp only [Sh, weightedOp, completion_apply_coe]
    refine congrArg ((↑) : WeightedPre W → WeightedSpace W)
      (WeightedPre.ext (Subtype.ext (funext fun n ↦ ?_)))
    change (S j * S k) (x.seq n) = (S k * S j) (x.seq n)
    exact DFunLike.congr_fun (hS j k).eq (x.seq n)
  have hdiff_tend : Tendsto (fun n ↦ ‖cpSum S (B n) - B n‖) atTop (𝓝 0) := by
    have hdiv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlo1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0
    have hr_tend : Tendsto r atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlo1 tendsto_const_nhds hr_lo fun n ↦ (hr_lt1 n).le
    have hdiv1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv_tend : Tendsto (fun n ↦ ‖srOp (r n)‖⁻¹) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv1
        (fun n ↦ inv_nonneg.mpr (hsr_n_pos n).le)
        fun n ↦ by rw [one_div]; exact inv_anti₀ (by positivity) (hr_norm n).le
    have hmaj_tend : Tendsto (fun n ↦ ‖srOp (r n)‖⁻¹ + ‖1 - r n‖ * ‖cpSum S 1‖) atTop (𝓝 0) := by
      have hsub0 : Tendsto (fun n ↦ 1 - r n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_tend
      simpa using hinv_tend.add (hsub0.norm.mul_const ‖cpSum S 1‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj_tend
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hrew : cpSum S (B n) - B n =
        -(‖srOp (r n)‖⁻¹ • 1) + (1 - r n) • cpSum S (B n) := by
      have h := hB_eq n
      ext ξ; simp only [sub_apply, add_apply, neg_apply, smul_apply]
      have hξ := DFunLike.congr_fun h ξ
      simp only [add_apply, smul_apply] at hξ
      rw [← hξ, sub_smul, one_smul]; abel
    rw [hrew]
    calc ‖-(‖srOp (r n)‖⁻¹ • (1 : H →L[ℂ] H)) + (1 - r n) • cpSum S (B n)‖
        ≤ ‖-(‖srOp (r n)‖⁻¹ • (1 : H →L[ℂ] H))‖ + ‖(1 - r n) • cpSum S (B n)‖ := norm_add_le _ _
      _ ≤ ‖srOp (r n)‖⁻¹ + ‖1 - r n‖ * ‖cpSum S 1‖ := by
          rw [norm_neg, norm_smul, norm_one, mul_one,
            Real.norm_of_nonneg (inv_nonneg.mpr (hsr_n_pos n).le), norm_smul]
          gcongr
          have hBn1 : ‖B n‖ = 1 := W.norm_eq_one n
          simpa [hBn1] using norm_cpSum_le_aux S (B n)
  have hsph : ∀ z : WeightedSpace W, ∑ j : Fin d, ‖Sh j z‖ ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
    refine UniformSpace.Completion.induction_on z
      (isClosed_eq (continuous_sum_finset Finset.univ fun j _ ↦ ((Sh j).continuous.norm).pow 2)
        (continuous_norm.pow 2)) fun x ↦ ?_
    simp only [Sh, weightedOp, completion_apply_coe, UniformSpace.Completion.norm_coe,
      weightedPre_norm_sq_eq]
    have h1 := tendsto_sum_finset Finset.univ fun j _ ↦
      (weighted_isBounded_form (weightedPreMap W (S j) (hSj_le j) x)).tendsto_limUnder_ultrafilter
        weightedU
    have h2 := (weighted_isBounded_form x).tendsto_limUnder_ultrafilter weightedU
    have hdiff0 : Tendsto (fun n ↦ (⟪(cpSum S (B n) - B n) (x.seq n), x.seq n⟫_ℂ).re)
        atTop (𝓝 0) := by
      obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp x.isBounded
      refine squeeze_zero_norm (fun n ↦ ?_) ((hdiff_tend.mul_const (Cx ^ 2)).trans (by simp))
      have hCx0 : 0 ≤ Cx := (norm_nonneg (x.seq 0)).trans (hCx _ ⟨0, rfl⟩)
      calc ‖(⟪(cpSum S (B n) - B n) (x.seq n), x.seq n⟫_ℂ).re‖
          ≤ ‖⟪(cpSum S (B n) - B n) (x.seq n), x.seq n⟫_ℂ‖ := by
            rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
        _ ≤ ‖cpSum S (B n) - B n‖ * ‖x.seq n‖ * ‖x.seq n‖ := by
            refine (norm_inner_le_norm _ _).trans ?_
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right
              ((cpSum S (B n) - B n).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖cpSum S (B n) - B n‖ * Cx ^ 2 := by
            rw [sq, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hCx _ ⟨n, rfl⟩) (hCx _ ⟨n, rfl⟩) (norm_nonneg _) hCx0) (norm_nonneg _)
    have heq_n : ∀ n, (∑ j : Fin d, (⟪B n (S j (x.seq n)), S j (x.seq n)⟫_ℂ).re) -
        (⟪B n (x.seq n), x.seq n⟫_ℂ).re =
        (⟪(cpSum S (B n) - B n) (x.seq n), x.seq n⟫_ℂ).re := fun n ↦ by
      rw [sub_apply, inner_sub_left, Complex.sub_re, cpSum_inner, Complex.re_sum]
    exact sub_eq_zero.mp (tendsto_nhds_unique ((h1.sub h2).congr fun n ↦ heq_n n)
      (hdiff0.mono_left isFree_weightedU.le_atTop))
  obtain ⟨ν, hν_sh⟩ := nonempty_jointApproxPointSpectrum hSh_comm
  have hν_norm : ‖WithLp.toLp 2 ν‖ = 1 := by
    obtain ⟨w, hw1, hw_tend⟩ := mem_jointApproxPointSpectrum_iff_forall_tendsto.mp hν_sh
    have hj_norm : ∀ j : Fin d, Tendsto (fun m ↦ ‖Sh j (w m)‖ ^ 2) atTop (𝓝 (‖ν j‖ ^ 2)) :=
      fun j ↦ by
        have htr : Tendsto (fun m ↦ ‖Sh j (w m)‖ - ‖ν j • w m‖) atTop (𝓝 0) :=
          squeeze_zero_norm (fun m ↦ by
            rw [Real.norm_eq_abs]
            simpa [sub_apply, smul_apply] using abs_norm_sub_norm_le (Sh j (w m)) (ν j • w m))
            (tendsto_zero_iff_norm_tendsto_zero.mp (hw_tend j))
        have hn : Tendsto (fun m ↦ ‖Sh j (w m)‖) atTop (𝓝 ‖ν j‖) := by
          simpa [norm_smul, hw1] using htr.add_const ‖ν j‖
        exact hn.pow 2
    have hsum_lim : Tendsto (fun m ↦ ∑ j : Fin d, ‖Sh j (w m)‖ ^ 2) atTop
        (𝓝 (∑ j : Fin d, ‖ν j‖ ^ 2)) := tendsto_sum_finset Finset.univ fun j _ ↦ hj_norm j
    have hsum1 : ∑ j : Fin d, ‖ν j‖ ^ 2 = 1 :=
      tendsto_nhds_unique hsum_lim (tendsto_const_nhds.congr fun m ↦ by
        rw [hsph (w m), hw1 m, one_pow])
    rw [PiLp.norm_eq_of_L2, hsum1, Real.sqrt_one]
  refine ⟨ν, ?_, hν_norm⟩
  by_contra hν_not
  obtain ⟨c, hc_pos, hc_le⟩ := notMem_jointApproxPointSpectrum_iff.mp hν_not
  let D : Fin d → H →L[ℂ] H := fun j ↦ S j - ν j • 1
  have hcomm_SD : ∀ l j : Fin d, Commute (S l) (D j) := fun l j ↦
    (hS l j).sub_right ((Commute.one_right _).smul_right _)
  have hiter_D : ∀ (k : ℕ) (ξ : H),
      c * (⟪(cpSum S)^[k] 1 ξ, ξ⟫_ℂ).re ≤
        ∑ j : Fin d, (⟪(cpSum S)^[k] 1 (D j ξ), D j ξ⟫_ℂ).re := fun k ↦ by
    induction k with
    | zero =>
      intro ξ
      change c * (⟪ξ, ξ⟫_ℂ).re ≤ ∑ j : Fin d, (⟪D j ξ, D j ξ⟫_ℂ).re
      have h0 := hc_le ξ
      rwa [norm_sq_eq_re_inner (𝕜 := ℂ) ξ, RCLike.re_to_complex,
        show (∑ j : Fin d, ‖(S j - ν j • 1) ξ‖ ^ 2) =
          ∑ j : Fin d, (⟪D j ξ, D j ξ⟫_ℂ).re from Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]] at h0
    | succ k ih =>
      intro ξ
      rw [Function.iterate_succ_apply', cpSum_inner, Complex.re_sum, Finset.mul_sum]
      calc ∑ l : Fin d, c * (⟪(cpSum S)^[k] 1 (S l ξ), S l ξ⟫_ℂ).re
          ≤ ∑ l : Fin d, ∑ j : Fin d, (⟪(cpSum S)^[k] 1 (D j (S l ξ)), D j (S l ξ)⟫_ℂ).re :=
            Finset.sum_le_sum fun l _ ↦ ih (S l ξ)
        _ = ∑ j : Fin d, (⟪cpSum S ((cpSum S)^[k] 1) (D j ξ), D j ξ⟫_ℂ).re := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [cpSum_inner, Complex.re_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hcomm_eq : D j (S l ξ) = S l (D j ξ) :=
              DFunLike.congr_fun (hcomm_SD l j).symm.eq ξ
            rw [hcomm_eq]
  have hB_D : ∀ (n : ℕ) (ξ : H),
      c * (⟪B n ξ, ξ⟫_ℂ).re ≤ ∑ j : Fin d, (⟪B n (D j ξ), D j ξ⟫_ℂ).re := fun n ξ ↦ by
    have hsm := hsum (by linarith [hr_pos n]) (hr_lt1 n)
    have hts := hsm.hasSum.tendsto_sum_nat
    let s : ℕ → H →L[ℂ] H := fun M ↦ ∑ k ∈ Finset.range M, ((r n) ^ k) • (cpSum S)^[k] 1
    have hM : ∀ M, c * (⟪s M ξ, ξ⟫_ℂ).re ≤ ∑ j : Fin d, (⟪s M (D j ξ), D j ξ⟫_ℂ).re := fun M ↦ by
      simp only [s, sum_apply, smul_apply, sum_inner, Complex.re_sum, re_inner_real_smul_left,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hrk : 0 ≤ (r n) ^ k := pow_nonneg (by linarith [hr_pos n]) k
      simpa [Finset.mul_sum, mul_left_comm] using
        mul_le_mul_of_nonneg_left (hiter_D k ξ) hrk
    have hlim_L : Tendsto (fun M ↦ c * (⟪s M ξ, ξ⟫_ℂ).re) atTop
        (𝓝 (c * (⟪srOp (r n) ξ, ξ⟫_ℂ).re)) :=
      ((Complex.continuous_re.tendsto _).comp
        (((Continuous.inner ((ContinuousLinearMap.apply ℂ H ξ).continuous) continuous_const
          |>.tendsto _)).comp hts)).const_mul c
    have hlim_R : Tendsto (fun M ↦ ∑ j : Fin d, (⟪s M (D j ξ), D j ξ⟫_ℂ).re) atTop
        (𝓝 (∑ j : Fin d, (⟪srOp (r n) (D j ξ), D j ξ⟫_ℂ).re)) :=
      tendsto_sum_finset Finset.univ fun j _ ↦ (Complex.continuous_re.tendsto _).comp
        (((Continuous.inner ((ContinuousLinearMap.apply ℂ H (D j ξ)).continuous) continuous_const
          |>.tendsto _)).comp hts)
    have hsr_le := le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall hM)
    have hsc := mul_le_mul_of_nonneg_left hsr_le (inv_nonneg.mpr (hsr_n_pos n).le)
    simpa only [B, smul_apply, re_inner_real_smul_left, Finset.mul_sum, mul_left_comm] using hsc
  refine notMem_jointApproxPointSpectrum_iff.mpr ⟨c, hc_pos, fun z ↦ ?_⟩ hν_sh
  refine UniformSpace.Completion.induction_on z
    (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (continuous_sum_finset Finset.univ fun j _ ↦ (((Sh j - ν j • 1).continuous.norm).pow 2)))
    fun x ↦ ?_
  have hDj_eq : ∀ j : Fin d,
      (Sh j - ν j • 1) (x : WeightedSpace W) =
        ((weightedPreMap W (S j) (hSj_le j) x - ν j • x : WeightedPre W) : WeightedSpace W) :=
    fun j ↦ by
      change Sh j (x : WeightedSpace W) - ν j • (x : WeightedSpace W) = _
      rw [UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_smul]
      simp only [Sh, weightedOp, completion_apply_coe]
  simp_rw [hDj_eq, UniformSpace.Completion.norm_coe, weightedPre_norm_sq_eq]
  have hL := ((weighted_isBounded_form x).tendsto_limUnder_ultrafilter weightedU).const_mul c
  have hR := tendsto_sum_finset Finset.univ fun j _ ↦
    (weighted_isBounded_form (weightedPreMap W (S j) (hSj_le j) x - ν j • x)
      |>.tendsto_limUnder_ultrafilter weightedU)
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ hB_D n (x.seq n))

/-- **Müller–Sołtysiak Joint Approximate Spectral Radius Formula** (V. Müller and A. Sołtysiak,
*Studia Math.* **103** (1992), 329–333, Theorem 1): for every commuting $d$-tuple $T$ of bounded
linear operators on a complex Hilbert space $H$,
$$\lim_{k \to \infty} \bigl\|\Phi_T^k(I)\bigr\|^{1/(2k)} = r_{ap}(T), \qquad
  \Phi_T(X) = \sum_{j=1}^d T_j^* X T_j.$$
Proved under standard Lean axioms. -/
theorem tendsto_opNorm_cpSum_pow_jointApprox {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    Tendsto (fun k : ℕ ↦
      ‖(fun X : H →L[ℂ] H ↦ ∑ j : Fin d, (T j).adjoint * X * T j)^[k] 1‖ ^
        (1 / (2 * (k : ℝ)))) atTop (𝓝 (jointApproxSpectralRadius T)) := by
  change Tendsto (fun k : ℕ ↦ ‖(cpSum T)^[k] 1‖ ^ (1 / (2 * (k : ℝ)))) atTop
    (𝓝 (jointApproxSpectralRadius T))
  obtain ⟨hρ0, hρ_le, hρ_lim⟩ :=
    tendsto_submult_rpow (fun k ↦ norm_nonneg ((cpSum T)^[k] 1)) (norm_cpSum_iterate_add_le T)
  set ρ := ⨅ m : ℕ, ‖(cpSum T)^[m + 1] 1‖ ^ (1 / ((m + 1 : ℕ) : ℝ))
  have hsqrt_lim : Tendsto (fun k : ℕ ↦ ‖(cpSum T)^[k] 1‖ ^ (1 / (2 * (k : ℝ)))) atTop
      (𝓝 √ρ) := by
    refine ((Real.continuous_sqrt.tendsto ρ).comp hρ_lim).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_def]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; field_simp [hk0]
  have hap_le : jointApproxSpectralRadius T ≤ √ρ :=
    ge_of_tendsto hsqrt_lim (eventually_ge_atTop 1 |>.mono fun k hk ↦ approx_lower_bound T hk)
  suffices heq : √ρ = jointApproxSpectralRadius T by rwa [← heq]
  refine le_antisymm ?_ hap_le
  by_cases hρ_pos : 0 < ρ
  · have : Nontrivial H := by
      by_contra hsub
      have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hsub
      have h1 : ‖(cpSum T)^[1] 1‖ = 0 := by rw [Subsingleton.elim ((cpSum T)^[1] 1) 0, norm_zero]
      have hle0 : ρ ≤ 0 := by simpa [h1] using hρ_le 1 le_rfl
      linarith
    have hsqrt_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ_pos
    let S : Fin d → H →L[ℂ] H := fun j ↦ (((√ρ)⁻¹ : ℝ) : ℂ) • T j
    have hS_comm : ∀ j k, Commute (S j) (S k) := fun j k ↦
      ((hT j k).smul_left _).smul_right _
    have hcp_S : ∀ k : ℕ, (cpSum S)^[k] 1 = ((ρ⁻¹) ^ k) • (cpSum T)^[k] 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, cpSum_smul_real S ((ρ⁻¹) ^ k)]
        have h1 : ∀ X : H →L[ℂ] H, cpSum S X = ρ⁻¹ • cpSum T X := fun X ↦ by
          simp only [cpSum, S, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
            Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
            smul_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hρ0]; rfl
        rw [h1, smul_smul, pow_succ, mul_comm ((ρ⁻¹) ^ k), Function.iterate_succ_apply']
    have hb_eq : ∀ k : ℕ, ‖(cpSum S)^[k] 1‖ = (ρ⁻¹) ^ k * ‖(cpSum T)^[k] 1‖ := fun k ↦ by
      rw [hcp_S k, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ0) k)]
    have hb_ge : ∀ k : ℕ, 1 ≤ ‖(cpSum S)^[k] 1‖ := fun k ↦ by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hpow : ρ ^ k ≤ ‖(cpSum T)^[k] 1‖ := by
          calc ρ ^ k ≤ (‖(cpSum T)^[k] 1‖ ^ (1 / (k : ℝ))) ^ k :=
                pow_le_pow_left₀ hρ0 (hρ_le k hk1) k
            _ = ‖(cpSum T)^[k] 1‖ := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
                  one_div_mul_cancel hkR.ne', Real.rpow_one]
        rw [hb_eq k, inv_pow]
        exact (one_le_inv_mul₀ (pow_pos hρ_pos k)).mpr hpow
    have hb_lim : Tendsto (fun k : ℕ ↦ ‖(cpSum S)^[k] 1‖ ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
      have hm := hρ_lim.const_mul ρ⁻¹
      rw [inv_mul_cancel₀ hρ_pos.ne'] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      rw [hb_eq k, Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hρ0) k) (norm_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hρ0), mul_one_div_cancel hkR.ne',
        Real.rpow_one]
    obtain ⟨ν, hν_ap, hν_norm⟩ := muller_soltysiak_unit hS_comm hb_ge hb_lim
    let μ : Fin d → ℂ := fun j ↦ (√ρ : ℂ) * ν j
    have hμ_ap : μ ∈ jointApproxPointSpectrum ℂ T := by
      obtain ⟨u, hu1, hu_tend⟩ := mem_jointApproxPointSpectrum_iff.mp hν_ap
      refine mem_jointApproxPointSpectrum_iff.mpr ⟨u, hu1, ?_⟩
      have heq : ∀ n, (∑ j : Fin d, ‖(T j - μ j • 1) (u n)‖ ^ 2) =
          ρ * ∑ j : Fin d, ‖(S j - ν j • 1) (u n)‖ ^ 2 := fun n ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hTj : (T j - μ j • 1) (u n) = (√ρ : ℂ) • ((S j - ν j • 1) (u n)) := by
          simp only [S, μ, sub_apply, smul_apply, smul_sub, smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hsqrt_pos.ne', Complex.ofReal_one, one_smul]
        rw [hTj, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, mul_pow,
          Real.sq_sqrt hρ0]
      simp only [sub_apply, smul_apply, one_apply_eq_self] at heq
      simpa [heq] using hu_tend.const_mul ρ
    have hμ_norm : ‖WithLp.toLp 2 μ‖ = √ρ := by
      have hsc : WithLp.toLp 2 μ = (√ρ : ℂ) • WithLp.toLp 2 ν := rfl
      rw [hsc, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, hν_norm, mul_one]
    exact hμ_norm ▸ norm_le_jointApproxSpectralRadius_of_mem hμ_ap
  · have hρ_eq : ρ = 0 := le_antisymm (not_lt.mp hρ_pos) hρ0
    rw [hρ_eq, Real.sqrt_zero]
    exact jointApproxSpectralRadius_nonneg T

/-- Squared form of Müller–Sołtysiak's joint approximate spectral radius formula:
$\lim_{k \to \infty} \|\Phi_T^k(I)\|^{1/k} = r_{ap}(T)^2$. -/
theorem tendsto_opNorm_cpSum_pow_jointApprox_sq {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    Tendsto (fun k : ℕ ↦
      ‖(fun X : H →L[ℂ] H ↦ ∑ j : Fin d, (T j).adjoint * X * T j)^[k] 1‖ ^
        (1 / (k : ℝ))) atTop (𝓝 (jointApproxSpectralRadius T ^ 2)) := by
  refine ((tendsto_opNorm_cpSum_pow_jointApprox hT).pow 2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; field_simp [hk0]

/-- Non-vacuity witness: on any nontrivial complex Hilbert space $H$, the joint approximate
spectral radius of the scalar operator tuple $(c_1 I, \dots, c_d I)$ equals $\|c\|_2$. -/
theorem jointApproxSpectralRadius_smul_one {d : ℕ} [Nontrivial H] (c : Fin d → ℂ) :
    jointApproxSpectralRadius (fun j ↦ c j • (1 : H →L[ℂ] H)) = ‖WithLp.toLp 2 c‖ := by
  have hc_mem : c ∈ jointApproxPointSpectrum ℂ (fun j ↦ c j • (1 : H →L[ℂ] H)) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    refine jointPointSpectrum_subset_jointApproxPointSpectrum _ ?_
    exact mem_jointPointSpectrum_iff_exists_ne_zero.mpr ⟨v, hv, fun _ ↦ rfl⟩
  refine le_antisymm ?_ (norm_le_jointApproxSpectralRadius_of_mem hc_mem)
  have hcomm : ∀ j k : Fin d, Commute (c j • (1 : H →L[ℂ] H)) (c k • 1) := fun j k ↦
    ((Commute.refl (1 : H →L[ℂ] H)).smul_left (c j)).smul_right (c k)
  exact (jointApproxSpectralRadius_le_jointSpectralRadius hcomm).trans_eq
    (jointSpectralRadius_smul_one c)

end MullerSoltysiak

end ContinuousLinearMap
