/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Basic

import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Hitt's Extremal Vector, Contraction, and Quotient Map on $H^2(\mathbb{T})$

Construction of the one-dimensional defect $M \ominus (M \cap \mathrm{ran}\,S) = \mathbb{C} u$
for any nontrivial closed nearly $S^\dagger$-invariant subspace $M \subseteq H^2(\mathbb{T})$,
the Hitt contraction $W f = S^\dagger(f - \langle u, f \rangle u)$ on $M$, the contractive
quotient map $J : M \to H^2(\mathbb{T})$ satisfying $F_f(z) = F_u(z) F_{J f}(z)$, and the
reproducing-kernel defect identity on $M$,

## Main declarations

* `Hardy.inf_range_hardyShift_ne_self`: $M \cap \mathrm{ran}\,S$ is a proper subspace of any
  nontrivial nearly $S^\dagger$-invariant subspace $M \subseteq H^2(\mathbb{T})$.
* `Hardy.existsUnique_hitt_extremal`: existence and uniqueness of the extremal unit vector
  $u \in M \ominus (M \cap \mathrm{ran}\,S)$ with $F_u(0) > 0$.
* `Hardy.orthogonal_inf_range_hardyShift_eq_span`: $M \cap M_0^\perp = \mathbb{C} u$ and
  $\mathrm{finrank}_\mathbb{C}(M \cap M_0^\perp) = 1$.
* `Hardy.hittW`, `Hardy.hittQuotient`, `Hardy.hittKernel`: the Hitt contraction, contractive
  quotient map, and projected Szegő kernel on $M$, together with `Hardy.inner_adjoint_hittW` and
  `Hardy.hitt_kernel_identity`.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

open OperatorTheory TauCeti

namespace Hardy

/-! ### Private Hardy helpers -/

private lemma inner_hardyShift_hardyShift (x y : HardySpace) :
    ⟪hardyShift x, hardyShift y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ({ toLinearMap := (hardyShift : HardySpace →ₗ[ℂ] HardySpace)
     norm_map' := norm_hardyShift_apply } : HardySpace →ₗᵢ[ℂ] HardySpace).inner_map_map x y

private lemma diskFunction_sub_apply (x y : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, HardySpace.diskFunction_add _ _ hw,
    HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg]

private lemma diskFunction_sum_apply {ι : Type*} (s : Finset ι) (f : ι → HardySpace)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (∑ i ∈ s, f i).diskFunction w = ∑ i ∈ s, (f i).diskFunction w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HardySpace.diskFunction_add _ _ hw, ih]

private lemma isClosed_range_hardyShift :
    IsClosed
      ((LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace) : Submodule ℂ HardySpace) :
        Set HardySpace) := by
  rw [hardyShift_def]
  exact isClosed_range_toeplitz_of_isInnerMultiplier (isInnerMultiplier_fourierLp_natCast 1)

/-! ### The one-dimensional defect $M \ominus M_0 = \mathbb{C} u$ -/

section HittExtremal

private lemma exists_diskFunction_zero_ne_zero {M : Submodule ℂ HardySpace}
    (hM_ne : M ≠ ⊥) (hM_inv : IsNearlyBackwardShiftInvariant M) :
    ∃ f ∈ M, f.diskFunction 0 ≠ 0 := by
  obtain ⟨g, hgM, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
  have hex : ∃ n : ℕ, hardyBasis.repr g n ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg0
    apply hardyBasis.repr.injective
    ext n
    simp [hall n]
  let n₀ := Nat.find hex
  have hmin : ∀ k < n₀, hardyBasis.repr g k = 0 := fun k hk ↦ not_not.mp (Nat.find_min hex hk)
  have hgen : ∀ r s : ℕ, hardyBasis.repr
      (((ContinuousLinearMap.adjoint hardyShift) ^ r) g) s = hardyBasis.repr g (s + r) := by
    intro r
    induction r with
    | zero => intro s; simp
    | succ r' ihr =>
      intro s
      rw [pow_succ', mul_apply_eq_comp, hardyBasis_repr_adjoint_hardyShift, ihr (s + 1)]
      exact congrArg (hardyBasis.repr g) (by omega)
  have hiter : ∀ k ≤ n₀, ((ContinuousLinearMap.adjoint hardyShift) ^ k) g ∈ M := by
    intro k
    induction k with
    | zero => intro _; simpa using hgM
    | succ j ih =>
      intro hj
      have hjM : ((ContinuousLinearMap.adjoint hardyShift) ^ j) g ∈ M := ih (Nat.le_of_succ_le hj)
      have hj0 : (((ContinuousLinearMap.adjoint hardyShift) ^ j) g).diskFunction 0 = 0 := by
        rw [HardySpace.diskFunction_apply_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
          ← hardyBasis_repr, hgen j 0, zero_add]
        exact hmin j (Nat.lt_of_succ_le hj)
      rw [pow_succ', mul_apply_eq_comp]
      exact (isNearlyBackwardShiftInvariant_iff.mp hM_inv) _ hjM hj0
  refine ⟨((ContinuousLinearMap.adjoint hardyShift) ^ n₀) g, hiter n₀ le_rfl, ?_⟩
  rw [HardySpace.diskFunction_apply_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    ← hardyBasis_repr, hgen n₀ 0, zero_add]
  exact Nat.find_spec hex

/-- For a nontrivial nearly $S^\dagger$-invariant subspace $M \subseteq H^2(\mathbb{T})$, the
subspace $M_0 = M \cap \mathrm{ran}\,S$ is a proper subspace of $M$. -/
theorem inf_range_hardyShift_ne_self {M : Submodule ℂ HardySpace}
    (hM_ne : M ≠ ⊥) (hM_inv : IsNearlyBackwardShiftInvariant M) :
    M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace) ≠ M := by
  intro heq
  obtain ⟨f, hfM, hf0⟩ := exists_diskFunction_zero_ne_zero hM_ne hM_inv
  have hfm : f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace) := heq.symm ▸ hfM
  exact hf0 ((mem_range_hardyShift_iff f).mp hfm.2)

/-- For a nontrivial closed nearly $S^\dagger$-invariant subspace $M \subseteq H^2(\mathbb{T})$
with $M_0 = M \cap \mathrm{ran}\,S$, there exists a unique unit vector $u \in M$ orthogonal to
$M_0$ whose disk value $F_u(0)$ is real and strictly positive. -/
theorem existsUnique_hitt_extremal {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace)) (hM_ne : M ≠ ⊥)
    (hM_inv : IsNearlyBackwardShiftInvariant M) :
    ∃! u : HardySpace, u ∈ M ∧ ‖u‖ = 1 ∧ 0 < (u.diskFunction 0).re ∧ (u.diskFunction 0).im = 0 ∧
      ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0 := by
  let M₀ : Submodule ℂ HardySpace := M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace)
  have hM₀_closed : IsClosed (M₀ : Set HardySpace) := hM_closed.inter isClosed_range_hardyShift
  have : CompleteSpace M₀ := hM₀_closed.completeSpace_coe
  have hM₀_ne : M₀ ≠ M := inf_range_hardyShift_ne_self hM_ne hM_inv
  have hD_ne : M ⊓ M₀ᗮ ≠ ⊥ := by
    intro hbot
    apply hM₀_ne
    refine le_antisymm inf_le_left fun x hx ↦ ?_
    have hs := Submodule.starProjection_add_starProjection_orthogonal (K := M₀) x
    have hq : M₀ᗮ.starProjection x ∈ M ⊓ M₀ᗮ := by
      refine ⟨?_, Submodule.starProjection_apply_mem M₀ᗮ x⟩
      have hsub : M₀ᗮ.starProjection x = x - M₀.starProjection x := by
        rw [eq_sub_iff_add_eq, add_comm]; exact hs
      rw [hsub]
      exact M.sub_mem hx (Submodule.starProjection_apply_mem M₀ x).1
    rw [hbot, Submodule.mem_bot] at hq
    rw [hq, add_zero] at hs
    exact hs ▸ Submodule.starProjection_apply_mem M₀ x
  have hD_eval_ne : ∀ v ∈ M ⊓ M₀ᗮ, v ≠ 0 → v.diskFunction 0 ≠ 0 := by
    intro v hv hv0 hv_eval
    have hvM₀ : v ∈ M₀ := ⟨hv.1, (mem_range_hardyShift_iff v).mpr hv_eval⟩
    exact hv0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal M₀ v).mp hv.2 v hvM₀))
  have hD_prop : ∀ v₁ ∈ M ⊓ M₀ᗮ, ∀ v₂ ∈ M ⊓ M₀ᗮ, v₁ ≠ 0 →
      v₂ = (v₂.diskFunction 0 / v₁.diskFunction 0) • v₁ := by
    intro v₁ hv₁ v₂ hv₂ hv₁0
    have h1ne : v₁.diskFunction 0 ≠ 0 := hD_eval_ne v₁ hv₁ hv₁0
    set c : ℂ := v₂.diskFunction 0 / v₁.diskFunction 0
    have hdiff : v₂ - c • v₁ ∈ M ⊓ M₀ᗮ := Submodule.sub_mem _ hv₂ (Submodule.smul_mem _ c hv₁)
    have hdiff0 : (v₂ - c • v₁).diskFunction 0 = 0 := by
      rw [diskFunction_sub_apply _ _ (by norm_num), HardySpace.diskFunction_smul,
        div_mul_cancel₀ _ h1ne, sub_self]
    by_contra hne
    exact hD_eval_ne (v₂ - c • v₁) hdiff (sub_ne_zero.mpr hne) hdiff0
  obtain ⟨v, hvD, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD_ne
  have hv_eval : v.diskFunction 0 ≠ 0 := hD_eval_ne v hvD hv0
  let c : ℂ := (‖v‖⁻¹ : ℝ) • (starRingEnd ℂ (v.diskFunction 0) / (‖v.diskFunction 0‖ : ℂ))
  have hc_norm : ‖c‖ = ‖v‖⁻¹ := by
    dsimp only [c]
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
      (norm_nonneg v)), norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hv_eval), mul_one]
  let u : HardySpace := c • v
  have huD : u ∈ M ⊓ M₀ᗮ := Submodule.smul_mem _ c hvD
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, hc_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hu_val : u.diskFunction 0 = ((‖v‖⁻¹ * ‖v.diskFunction 0‖ : ℝ) : ℂ) := by
    dsimp only [u, c]
    rw [HardySpace.diskFunction_smul, Complex.real_smul, mul_assoc, div_mul_eq_mul_div,
      Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul, mul_div_assoc,
      div_self (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv_eval)), mul_one,
      Complex.ofReal_mul]
  have hu_re : 0 < (u.diskFunction 0).re := by
    rw [hu_val, Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)) (norm_pos_iff.mpr hv_eval)
  have hu_im : (u.diskFunction 0).im = 0 := by rw [hu_val, Complex.ofReal_im]
  have hu_orth : ∀ f ∈ M₀, ⟪u, f⟫_ℂ = 0 := fun f hf ↦
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal M₀ u).mp huD.2 f hf)
  refine ⟨u, ⟨huD.1, hu_norm, hu_re, hu_im, hu_orth⟩, ?_⟩
  rintro w ⟨hwM, hw_norm, hw_re, hw_im, hw_orth⟩
  have hwD : w ∈ M ⊓ M₀ᗮ := ⟨hwM, (Submodule.mem_orthogonal M₀ w).mpr fun f hf ↦
    inner_eq_zero_symm.mp (hw_orth f hf)⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hwu := hD_prop u huD w hwD hu_ne
  set α : ℂ := w.diskFunction 0 / u.diskFunction 0
  have hα_norm : ‖α‖ = 1 := by
    have h1 := congrArg norm hwu
    rw [hw_norm, norm_smul, hu_norm, mul_one] at h1
    exact h1.symm
  have hα_real : α = (((w.diskFunction 0).re / (u.diskFunction 0).re : ℝ) : ℂ) := by
    have hw_eq : w.diskFunction 0 = ((w.diskFunction 0).re : ℂ) :=
      Complex.ext rfl (by simpa using hw_im)
    have hu_eq : u.diskFunction 0 = ((u.diskFunction 0).re : ℂ) :=
      Complex.ext rfl (by simpa using hu_im)
    dsimp only [α]
    rw [Complex.ofReal_div]
    exact congrArg₂ (· / ·) hw_eq hu_eq
  have hα_pos : 0 < (w.diskFunction 0).re / (u.diskFunction 0).re := div_pos hw_re hu_re
  have hα_one : α = 1 := by
    rw [hα_real] at hα_norm ⊢
    rw [Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hα_norm
    rw [hα_norm, Complex.ofReal_one]
  rwa [hα_one, one_smul] at hwu

/-- For any subspace $M \subseteq H^2(\mathbb{T})$ and unit vector $u \in M$ orthogonal to
$M_0 = M \cap \mathrm{ran}\,S$, the defect subspace $M \cap M_0^\perp$ equals $\mathbb{C} u$ and
has complex dimension $1$. -/
theorem orthogonal_inf_range_hardyShift_eq_span {M : Submodule ℂ HardySpace} {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0) :
    M ⊓ (M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace))ᗮ =
        Submodule.span ℂ {u} ∧
      Module.finrank ℂ
        (M ⊓ (M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace))ᗮ :
          Submodule ℂ HardySpace) = 1 := by
  let M₀ : Submodule ℂ HardySpace := M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace)
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have huD : u ∈ M ⊓ M₀ᗮ := ⟨huM, (Submodule.mem_orthogonal M₀ u).mpr fun f hf ↦
    inner_eq_zero_symm.mp (hu_orth f hf)⟩
  have hu0 : u.diskFunction 0 ≠ 0 := fun h0 ↦
    hu_ne (inner_self_eq_zero.mp (hu_orth u ⟨huM, (mem_range_hardyShift_iff u).mpr h0⟩))
  have hspan : M ⊓ M₀ᗮ = Submodule.span ℂ {u} := by
    refine le_antisymm ?_ (Submodule.span_singleton_le_iff_mem _ _ |>.mpr huD)
    intro v hv
    set c : ℂ := v.diskFunction 0 / u.diskFunction 0
    have hdiff_M : v - c • u ∈ M := M.sub_mem hv.1 (M.smul_mem c huM)
    have hdiff_0 : (v - c • u).diskFunction 0 = 0 := by
      rw [diskFunction_sub_apply _ _ (by norm_num), HardySpace.diskFunction_smul,
        div_mul_cancel₀ _ hu0, sub_self]
    have hdiff_M₀ : v - c • u ∈ M₀ := ⟨hdiff_M, (mem_range_hardyShift_iff _).mpr hdiff_0⟩
    have hdiff_orth : v - c • u ∈ M₀ᗮ := M₀ᗮ.sub_mem hv.2 (M₀ᗮ.smul_mem c huD.2)
    have hdiff_zero : v - c • u = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal M₀ _).mp hdiff_orth _ hdiff_M₀)
    rw [sub_eq_zero.mp hdiff_zero]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u))
  exact ⟨hspan, by rw [hspan, finrank_span_singleton hu_ne]⟩

end HittExtremal

/-! ### The Hitt contraction $W$, quotient map $J$, and reproducing-kernel defect identity -/

section HittOperator

/-- One-step Hitt reduction: for $f \in M$, $f - \langle u, f \rangle u$ vanishes at $0$ and
$S^\dagger(f - \langle u, f \rangle u) \in M$. -/
theorem hittStep_mem {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    {f : HardySpace} (hfM : f ∈ M) :
    (f - ⟪u, f⟫_ℂ • u).diskFunction 0 = 0 ∧
      ContinuousLinearMap.adjoint hardyShift (f - ⟪u, f⟫_ℂ • u) ∈ M := by
  let M₀ : Submodule ℂ HardySpace := M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace)
  have hM₀_closed : IsClosed (M₀ : Set HardySpace) := hM_closed.inter isClosed_range_hardyShift
  have : CompleteSpace M₀ := hM₀_closed.completeSpace_coe
  have hD := (orthogonal_inf_range_hardyShift_eq_span huM hu_norm hu_orth).1
  have hs := Submodule.starProjection_add_starProjection_orthogonal (K := M₀) f
  have hq : M₀ᗮ.starProjection f ∈ M ⊓ M₀ᗮ := by
    refine ⟨?_, Submodule.starProjection_apply_mem M₀ᗮ f⟩
    have hsub : M₀ᗮ.starProjection f = f - M₀.starProjection f := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hs
    rw [hsub]
    exact M.sub_mem hfM (Submodule.starProjection_apply_mem M₀ f).1
  rw [hD, Submodule.mem_span_singleton] at hq
  rcases hq with ⟨c, hc⟩
  have hproj : c = ⟪u, f⟫_ℂ := by
    have h1 : ⟪u, f⟫_ℂ = ⟪u, M₀.starProjection f⟫_ℂ + ⟪u, M₀ᗮ.starProjection f⟫_ℂ := by
      rw [← inner_add_right, hs]
    rw [hu_orth _ (Submodule.starProjection_apply_mem M₀ f), zero_add, ← hc,
      inner_smul_right, inner_self_eq_one_of_norm_eq_one hu_norm, mul_one] at h1
    exact h1.symm
  have hf_sub_M₀ : f - ⟪u, f⟫_ℂ • u ∈ M₀ := by
    have hsub : f - ⟪u, f⟫_ℂ • u = M₀.starProjection f := by
      rw [← hproj, hc]
      exact sub_eq_of_eq_add hs.symm
    rw [hsub]
    exact Submodule.starProjection_apply_mem M₀ f
  have h0 : (f - ⟪u, f⟫_ℂ • u).diskFunction 0 = 0 := (mem_range_hardyShift_iff _).mp hf_sub_M₀.2
  exact ⟨h0, (isNearlyBackwardShiftInvariant_iff.mp hM_inv) _ hf_sub_M₀.1 h0⟩

/-- Orthogonal one-step Hitt decomposition $f = \langle u, f \rangle u + S(W f)$ with Pythagorean
norm identity $\|f\|^2 = |\langle u, f \rangle|^2 + \|W f\|^2$. -/
theorem hittStep_decomp {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    {f : HardySpace} (hfM : f ∈ M) :
    (f - ⟪u, f⟫_ℂ • u).diskFunction 0 = 0 ∧
      ContinuousLinearMap.adjoint hardyShift (f - ⟪u, f⟫_ℂ • u) ∈ M ∧
      f = ⟪u, f⟫_ℂ • u +
        hardyShift (ContinuousLinearMap.adjoint hardyShift (f - ⟪u, f⟫_ℂ • u)) ∧
      ‖f‖ ^ 2 = ‖⟪u, f⟫_ℂ‖ ^ 2 +
        ‖ContinuousLinearMap.adjoint hardyShift (f - ⟪u, f⟫_ℂ • u)‖ ^ 2 := by
  have hstep := hittStep_mem hM_closed hM_inv huM hu_norm hu_orth hfM
  set g := ContinuousLinearMap.adjoint hardyShift (f - ⟪u, f⟫_ℂ • u)
  have hSg : hardyShift g = f - ⟪u, f⟫_ℂ • u := by
    have h := eq_smul_add_hardyShift (f - ⟪u, f⟫_ℂ • u)
    rw [hstep.1, zero_smul, zero_add] at h
    exact h.symm
  have hdecomp : f = ⟪u, f⟫_ℂ • u + hardyShift g := by
    rw [hSg, add_sub_cancel]
  have horth : ⟪⟪u, f⟫_ℂ • u, hardyShift g⟫_ℂ = 0 := by
    rw [inner_smul_left, hSg]
    have hM₀ : f - ⟪u, f⟫_ℂ • u ∈
        M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace) :=
      ⟨M.sub_mem hfM (M.smul_mem _ huM), (mem_range_hardyShift_iff _).mpr hstep.1⟩
    rw [hu_orth _ hM₀, mul_zero]
  have hpyth : ‖f‖ ^ 2 = ‖⟪u, f⟫_ℂ‖ ^ 2 + ‖g‖ ^ 2 := by
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (⟪u, f⟫_ℂ • u) (hardyShift g) horth
    rw [← hdecomp, norm_smul, hu_norm, mul_one, norm_hardyShift_apply] at h1
    simpa only [sq] using h1
  exact ⟨hstep.1, hstep.2, hdecomp, hpyth⟩

private lemma hittW_norm_le {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) :
    ‖(⟨ContinuousLinearMap.adjoint hardyShift (f.val - ⟪u, f.val⟫_ℂ • u),
        (hittStep_mem hM_closed hM_inv huM hu_norm hu_orth f.property).2⟩ : M)‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, ← Submodule.norm_coe, ← Submodule.norm_coe f]
  have hpyth := (hittStep_decomp hM_closed hM_inv huM hu_norm hu_orth f.property).2.2.2
  have hsq : ‖ContinuousLinearMap.adjoint hardyShift (f.val - ⟪u, f.val⟫_ℂ • u)‖ ^ 2 ≤
      ‖f.val‖ ^ 2 := by
    linarith [sq_nonneg ‖⟪u, f.val⟫_ℂ‖]
  nlinarith [norm_nonneg (ContinuousLinearMap.adjoint hardyShift (f.val - ⟪u, f.val⟫_ℂ • u)),
    norm_nonneg f.val]

/-- The Hitt contraction $W : M \to M$, $W f = S^\dagger(f - \langle u, f \rangle u)$. -/
def hittW {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0) :
    M →L[ℂ] M :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨ContinuousLinearMap.adjoint hardyShift (f.val - ⟪u, f.val⟫_ℂ • u),
        (hittStep_mem hM_closed hM_inv huM hu_norm hu_orth f.property).2⟩
       map_add' := fun f g ↦ Subtype.ext <| by
        change ContinuousLinearMap.adjoint hardyShift
            ((f.val + g.val) - ⟪u, f.val + g.val⟫_ℂ • u) =
          ContinuousLinearMap.adjoint hardyShift (f.val - ⟪u, f.val⟫_ℂ • u) +
            ContinuousLinearMap.adjoint hardyShift (g.val - ⟪u, g.val⟫_ℂ • u)
        rw [inner_add_right, add_smul, add_sub_add_comm, map_add]
       map_smul' := fun c f ↦ Subtype.ext <| by
        change ContinuousLinearMap.adjoint hardyShift
            ((c • f.val) - ⟪u, c • f.val⟫_ℂ • u) =
          c • ContinuousLinearMap.adjoint hardyShift (f.val - ⟪u, f.val⟫_ℂ • u)
        rw [inner_smul_right, mul_smul, ← smul_sub, map_smul] } : M →ₗ[ℂ] M)
    1 (hittW_norm_le hM_closed hM_inv huM hu_norm hu_orth)

/-- Explicit definitional formula for `Hardy.hittW` on vectors. -/
theorem hittW_def {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) :
    hittW hM_closed hM_inv huM hu_norm hu_orth f =
      ⟨ContinuousLinearMap.adjoint hardyShift ((f : HardySpace) - ⟪u, (f : HardySpace)⟫_ℂ • u),
        (hittStep_mem hM_closed hM_inv huM hu_norm hu_orth f.property).2⟩ := by
  ext
  simp [hittW]

/-- Evaluation formula for `Hardy.hittW`. -/
@[simp, grind =]
theorem coe_hittW_apply {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) :
    (hittW hM_closed hM_inv huM hu_norm hu_orth f : HardySpace) =
      ContinuousLinearMap.adjoint hardyShift ((f : HardySpace) - ⟪u, (f : HardySpace)⟫_ℂ • u) := by
  simp [hittW]

/-- Inner-product defect identity for `Hardy.hittW`:
$\langle W x, W y \rangle = \langle x, y \rangle -
  \overline{\langle u, x \rangle} \langle u, y \rangle$. -/
theorem hittW_inner {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (x y : M) :
    ⟪hittW hM_closed hM_inv huM hu_norm hu_orth x,
      hittW hM_closed hM_inv huM hu_norm hu_orth y⟫_ℂ =
      ⟪x, y⟫_ℂ - starRingEnd ℂ ⟪u, (x : HardySpace)⟫_ℂ * ⟪u, (y : HardySpace)⟫_ℂ := by
  have hx := hittStep_decomp hM_closed hM_inv huM hu_norm hu_orth x.property
  have hy := hittStep_decomp hM_closed hM_inv huM hu_norm hu_orth y.property
  have hSx : hardyShift (hittW hM_closed hM_inv huM hu_norm hu_orth x : HardySpace) =
      (x : HardySpace) - ⟪u, (x : HardySpace)⟫_ℂ • u := by
    rw [coe_hittW_apply]
    exact eq_sub_of_add_eq' hx.2.2.1.symm
  have hSy : hardyShift (hittW hM_closed hM_inv huM hu_norm hu_orth y : HardySpace) =
      (y : HardySpace) - ⟪u, (y : HardySpace)⟫_ℂ • u := by
    rw [coe_hittW_apply]
    exact eq_sub_of_add_eq' hy.2.2.1.symm
  change ⟪(hittW hM_closed hM_inv huM hu_norm hu_orth x : HardySpace),
    (hittW hM_closed hM_inv huM hu_norm hu_orth y : HardySpace)⟫_ℂ =
    ⟪(x : HardySpace), (y : HardySpace)⟫_ℂ -
      starRingEnd ℂ ⟪u, (x : HardySpace)⟫_ℂ * ⟪u, (y : HardySpace)⟫_ℂ
  rw [← inner_hardyShift_hardyShift, hSx, hSy, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hu_norm, mul_one, ← inner_conj_symm (x : HardySpace) u]
  ring

/-- The Hitt contraction annihilates the extremal unit vector $u$. -/
theorem hittW_apply_u {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0) :
    hittW hM_closed hM_inv huM hu_norm hu_orth ⟨u, huM⟩ = 0 := Subtype.ext <| by
  rw [coe_hittW_apply, Submodule.coe_zero, inner_self_eq_one_of_norm_eq_one hu_norm, one_smul,
    sub_self, map_zero]

/-- Iterated Hitt decomposition:
$f = \sum_{j=0}^{n-1} \langle u, W^j f \rangle S^j u + S^n (W^n f)$ and
$\|f\|^2 = \sum_{j=0}^{n-1} |\langle u, W^j f \rangle|^2 + \|W^n f\|^2$. -/
theorem hittW_iter_decomp {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) (n : ℕ) :
    (f : HardySpace) =
        (∑ j ∈ Finset.range n,
          ⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) f : HardySpace)⟫_ℂ •
            (hardyShift ^ j) u) +
          (hardyShift ^ n)
            ((((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ n) f : HardySpace)) ∧
      ‖(f : HardySpace)‖ ^ 2 =
        (∑ j ∈ Finset.range n,
          ‖⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) f : HardySpace)⟫_ℂ‖ ^ 2) +
          ‖(((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ n) f : HardySpace)‖ ^ 2 := by
  let W := hittW hM_closed hM_inv huM hu_norm hu_orth
  change (f : HardySpace) =
      (∑ j ∈ Finset.range n, ⟪u, ((W ^ j) f : HardySpace)⟫_ℂ • (hardyShift ^ j) u) +
        (hardyShift ^ n) (((W ^ n) f : HardySpace)) ∧
    ‖(f : HardySpace)‖ ^ 2 =
      (∑ j ∈ Finset.range n, ‖⟪u, ((W ^ j) f : HardySpace)⟫_ℂ‖ ^ 2) +
        ‖((W ^ n) f : HardySpace)‖ ^ 2
  induction n with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hsum, hnorm⟩
    have hstep := hittStep_decomp hM_closed hM_inv huM hu_norm hu_orth ((W ^ k) f).property
    have hWk1 : (((W ^ (k + 1)) f : M) : HardySpace) =
        ContinuousLinearMap.adjoint hardyShift
          (((W ^ k) f : HardySpace) - ⟪u, ((W ^ k) f : HardySpace)⟫_ℂ • u) := by
      rw [pow_succ', mul_apply_eq_comp, coe_hittW_apply]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ, add_assoc, hsum]
      congr 1
      conv_lhs => rw [hstep.2.2.1]
      rw [map_add, map_smul, ← hWk1, pow_succ hardyShift k, mul_apply_eq_comp]
    · rw [Finset.sum_range_succ, add_assoc, hnorm, hWk1]
      congr 1
      exact hstep.2.2.2

private lemma hittQuotient_memLp {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) :
    Memℓp (fun j : ℕ ↦
      ⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) f : HardySpace)⟫_ℂ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine summable_of_sum_range_le (c := ‖(f : HardySpace)‖ ^ 2) (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  have hn := (hittW_iter_decomp hM_closed hM_inv huM hu_norm hu_orth f n).2
  linarith [sq_nonneg ‖(((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ n) f : HardySpace)‖]

private def hittQuotientSeq {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun j ↦ ⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) f : HardySpace)⟫_ℂ,
    hittQuotient_memLp hM_closed hM_inv huM hu_norm hu_orth f⟩

private lemma hittQuotient_norm_le {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) :
    ‖hardyBasis.repr.symm (hittQuotientSeq hM_closed hM_inv huM hu_norm hu_orth f)‖ ≤
      1 * ‖f‖ := by
  set s := hittQuotientSeq hM_closed hM_inv huM hu_norm hu_orth f
  rw [one_mul, LinearIsometryEquiv.norm_map]
  have hsq : ‖s‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hl := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) s
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hl
    rw [hl]
    have hsum : Summable fun j : ℕ ↦ ‖s j‖ ^ 2 := by
      have := s.memℓp.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      simpa [Real.rpow_two] using this
    refine hsum.tsum_le_of_sum_range_le fun n ↦ ?_
    have hn := (hittW_iter_decomp hM_closed hM_inv huM hu_norm hu_orth f n).2
    have hfn : ‖(f : HardySpace)‖ = ‖f‖ := Submodule.norm_coe f
    rw [hfn] at hn
    change ∑ j ∈ Finset.range n,
      ‖⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) f : HardySpace)⟫_ℂ‖ ^ 2 ≤ ‖f‖ ^ 2
    linarith [sq_nonneg ‖(((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ n) f : HardySpace)‖]
  nlinarith [norm_nonneg s, norm_nonneg f]

/-- The contractive Hitt quotient map $J : M \to H^2(\mathbb{T})$ with Hardy coordinates
$\widehat{J f}(j) = \langle u, W^j f \rangle$. -/
def hittQuotient {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0) :
    M →L[ℂ] HardySpace :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦
        hardyBasis.repr.symm (hittQuotientSeq hM_closed hM_inv huM hu_norm hu_orth f)
       map_add' := fun f g ↦ by
        rw [← map_add]; congr 1; ext j
        change ⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) (f + g) : HardySpace)⟫_ℂ =
          ⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) f : HardySpace)⟫_ℂ +
            ⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) g : HardySpace)⟫_ℂ
        rw [map_add, Submodule.coe_add, inner_add_right]
       map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext j
        change ⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) (c • f) : HardySpace)⟫_ℂ =
          c * ⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) f : HardySpace)⟫_ℂ
        rw [map_smul, SetLike.val_smul, inner_smul_right] } : M →ₗ[ℂ] HardySpace)
    1 (hittQuotient_norm_le hM_closed hM_inv huM hu_norm hu_orth)

/-- Explicit coordinate formula for `Hardy.hittQuotient`. -/
theorem hittQuotient_def {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) :
    hittQuotient hM_closed hM_inv huM hu_norm hu_orth f =
      hardyBasis.repr.symm
        ⟨fun j ↦ ⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) f : HardySpace)⟫_ℂ,
          by
            have h := hittQuotient_memLp hM_closed hM_inv huM hu_norm hu_orth f
            exact h⟩ := by
  simp [hittQuotient, hittQuotientSeq]

/-- The $j$-th Hardy coordinate of `Hardy.hittQuotient` is $\langle u, W^j f \rangle$. -/
@[simp, grind =]
theorem hittQuotient_repr {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) (j : ℕ) :
    hardyBasis.repr (hittQuotient hM_closed hM_inv huM hu_norm hu_orth f) j =
      ⟪u, (((hittW hM_closed hM_inv huM hu_norm hu_orth) ^ j) f : HardySpace)⟫_ℂ := by
  simp [hittQuotient, hittQuotientSeq]

/-- Pointwise factorization $F_f(z) = F_u(z) F_{J f}(z)$ on $B(0, 1)$. -/
theorem hittQuotient_diskFunction_mul {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (f : HardySpace).diskFunction z =
      u.diskFunction z * (hittQuotient hM_closed hM_inv huM hu_norm hu_orth f).diskFunction z := by
  let W := hittW hM_closed hM_inv huM hu_norm hu_orth
  let J := hittQuotient hM_closed hM_inv huM hu_norm hu_orth
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < √(1 - ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z])
  have hlim_rem : Tendsto (fun n : ℕ ↦ ((hardyShift ^ n) (((W ^ n) f : HardySpace))).diskFunction z)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz1).mul_const
        (‖(f : HardySpace)‖ / √(1 - ‖z‖ ^ 2))).trans (by simp))
    rw [diskFunction_hardyShift_pow n _ hz1, norm_mul, norm_pow]
    have hWn : ‖((W ^ n) f : HardySpace)‖ ≤ ‖(f : HardySpace)‖ := by
      have hn := (hittW_iter_decomp hM_closed hM_inv huM hu_norm hu_orth f n).2
      have hle : ‖((W ^ n) f : HardySpace)‖ ^ 2 ≤ ‖(f : HardySpace)‖ ^ 2 := by
        linarith [Finset.sum_nonneg (s := Finset.range n) (f := fun j ↦
          ‖⟪u, ((W ^ j) f : HardySpace)⟫_ℂ‖ ^ 2) fun _ _ ↦ sq_nonneg _]
      nlinarith [norm_nonneg ((W ^ n) f : HardySpace), norm_nonneg (f : HardySpace)]
    exact mul_le_mul_of_nonneg_left
      ((((W ^ n) f : HardySpace).norm_diskFunction_le hz1).trans
        (div_le_div_of_nonneg_right hWn h1z.le)) (pow_nonneg (norm_nonneg z) n)
  have hlim_sum : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
        ⟪u, ((W ^ j) f : HardySpace)⟫_ℂ * z ^ j * u.diskFunction z)
      atTop (𝓝 ((J f).diskFunction z * u.diskFunction z)) := by
    refine ((J f).hasSum_diskFunction hz1).tendsto_sum_nat.mul_const (u.diskFunction z)
      |>.congr fun n ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hardyBasis_repr, hittQuotient_repr]
  have heq_n : ∀ n : ℕ, (f : HardySpace).diskFunction z =
      (∑ j ∈ Finset.range n, ⟪u, ((W ^ j) f : HardySpace)⟫_ℂ * z ^ j * u.diskFunction z) +
        ((hardyShift ^ n) (((W ^ n) f : HardySpace))).diskFunction z := fun n ↦ by
    have hd := (hittW_iter_decomp hM_closed hM_inv huM hu_norm hu_orth f n).1
    conv_lhs => rw [hd]
    rw [HardySpace.diskFunction_add _ _ hz1, diskFunction_sum_apply _ _ hz1]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HardySpace.diskFunction_smul, diskFunction_hardyShift_pow j u hz1]
    ring
  have hlim_tot : Tendsto (fun _ : ℕ ↦ (f : HardySpace).diskFunction z)
      atTop (𝓝 ((J f).diskFunction z * u.diskFunction z + 0)) :=
    (hlim_sum.add hlim_rem).congr fun n ↦ (heq_n n).symm
  rw [add_zero, mul_comm] at hlim_tot
  exact tendsto_nhds_unique tendsto_const_nhds hlim_tot

/-- Intertwining relation $J(W f) = S^\dagger(J f)$. -/
theorem hittQuotient_intertwine {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) :
    hittQuotient hM_closed hM_inv huM hu_norm hu_orth
        (hittW hM_closed hM_inv huM hu_norm hu_orth f) =
      ContinuousLinearMap.adjoint hardyShift
        (hittQuotient hM_closed hM_inv huM hu_norm hu_orth f) := by
  apply hardyBasis.repr.injective
  ext j
  rw [hardyBasis_repr_adjoint_hardyShift, hittQuotient_repr, hittQuotient_repr,
    pow_succ, mul_apply_eq_comp]

/-- The Hitt quotient map sends the extremal vector $u$ to the constant vector $e_0$. -/
theorem hittQuotient_apply_u {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0) :
    hittQuotient hM_closed hM_inv huM hu_norm hu_orth ⟨u, huM⟩ = hardyBasis 0 := by
  have hWu := hittW_apply_u hM_closed hM_inv huM hu_norm hu_orth
  apply hardyBasis.repr.injective
  ext j
  rw [hittQuotient_repr, HilbertBasis.repr_self, lp.single_apply]
  cases j with
  | zero =>
    rw [Pi.single_eq_same, pow_zero, one_apply_eq_self]
    exact inner_self_eq_one_of_norm_eq_one hu_norm
  | succ k =>
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero k), pow_succ, mul_apply_eq_comp, hWu,
      map_zero, Submodule.coe_zero, inner_zero_right]

private lemma inner_adjoint_of_rank_one_defect {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (W : E →L[ℂ] E) (v₀ : E) (hv₀ : ‖v₀‖ = 1) (hWv₀ : W v₀ = 0)
    (hW_inner : ∀ x y : E, ⟪W x, W y⟫_ℂ = ⟪x, y⟫_ℂ - starRingEnd ℂ ⟪v₀, x⟫_ℂ * ⟪v₀, y⟫_ℂ)
    (x y : E) :
    have : CompleteSpace (ContinuousLinearMap.adjoint W).ker :=
      (ContinuousLinearMap.adjoint W).isClosed_ker.completeSpace_coe
    ⟪ContinuousLinearMap.adjoint W x, ContinuousLinearMap.adjoint W y⟫_ℂ =
      ⟪x, y⟫_ℂ -
        ⟪(ContinuousLinearMap.adjoint W).ker.starProjection x,
          (ContinuousLinearMap.adjoint W).ker.starProjection y⟫_ℂ := by
  let K : Submodule ℂ E := (ContinuousLinearMap.adjoint W).ker
  have : CompleteSpace K := (ContinuousLinearMap.adjoint W).isClosed_ker.completeSpace_coe
  let R : Submodule ℂ E := LinearMap.range (W : E →ₗ[ℂ] E)
  have hR_closed : IsClosed (R : Set E) := by
    let U : Submodule ℂ E := (Submodule.span ℂ ({v₀} : Set E))ᗮ
    have hU_closed : IsClosed (U : Set E) := Submodule.isClosed_orthogonal _
    have hW_iso : Isometry fun z : U ↦ W z.val := AddMonoidHomClass.isometry_of_norm
      (W.toLinearMap.comp U.subtype) fun z ↦ by
        have hz0 : ⟪v₀, z.val⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ z.val).mp z.property v₀ (Submodule.subset_span
              (Set.mem_singleton _))
        have hsq : ‖W z.val‖ ^ 2 = ‖z.val‖ ^ 2 := by
          have h := congrArg Complex.re (hW_inner z.val z.val)
          rw [hz0, map_zero, zero_mul, sub_zero, inner_self_eq_norm_sq_to_K,
            inner_self_eq_norm_sq_to_K] at h
          exact_mod_cast h
        change ‖W z.val‖ = ‖z‖
        rw [← Submodule.norm_coe z]
        nlinarith [norm_nonneg (W z.val), norm_nonneg z.val]
    have hR_eq : (R : Set E) = Set.range (fun z : U ↦ W z.val) := by
      ext v
      constructor
      · intro hv
        rcases LinearMap.mem_range.mp hv with ⟨w, rfl⟩
        have hwU : w - ⟪v₀, w⟫_ℂ • v₀ ∈ U := by
          rw [Submodule.mem_orthogonal]
          intro z hz
          rw [Submodule.mem_span_singleton] at hz
          rcases hz with ⟨c, rfl⟩
          rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
            inner_self_eq_one_of_norm_eq_one hv₀, mul_one, sub_self]
        refine ⟨⟨w - ⟪v₀, w⟫_ℂ • v₀, hwU⟩, ?_⟩
        dsimp only
        rw [ContinuousLinearMap.coe_coe, map_sub, map_smul, hWv₀, smul_zero, sub_zero]
      · rintro ⟨⟨w, _⟩, rfl⟩
        exact ⟨w, rfl⟩
    have : CompleteSpace U := hU_closed.completeSpace_coe
    rw [hR_eq]
    exact hW_iso.isClosedEmbedding.isClosed_range
  have : CompleteSpace R := hR_closed.completeSpace_coe
  have hK_eq : K = Rᗮ := by
    ext v
    simp only [K, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal,
      R, LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro hv w
      rw [← ContinuousLinearMap.adjoint_inner_right, hv, inner_zero_right]
    · intro hv
      exact ext_inner_left ℂ fun w ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, hv w, inner_zero_right]
  have hKperp_le_R : Kᗮ ≤ R := by rw [hK_eq, R.orthogonal_orthogonal]
  have hWWadj_on_R : ∀ v ∈ R, W (ContinuousLinearMap.adjoint W v) = v := by
    rintro v ⟨w, rfl⟩
    let w₀ : E := w - ⟪v₀, w⟫_ℂ • v₀
    have hw₀_orth : ⟪v₀, w₀⟫_ℂ = 0 := by
      dsimp only [w₀]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one hv₀, mul_one,
        sub_self]
    have hWw₀ : W w₀ = W w := by
      dsimp only [w₀]
      rw [map_sub, map_smul, hWv₀, smul_zero, sub_zero]
    have hadj : ContinuousLinearMap.adjoint W (W w) = w₀ := ext_inner_right ℂ fun z ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, ← hWw₀, hW_inner w₀ z, hw₀_orth, map_zero,
        zero_mul, sub_zero]
    rw [ContinuousLinearMap.coe_coe, hadj, hWw₀]
  have hWWadj : ∀ v : E, W (ContinuousLinearMap.adjoint W v) = v - K.starProjection v := by
    intro v
    have hs := Submodule.starProjection_add_starProjection_orthogonal (K := K) v
    have hW_ker : ContinuousLinearMap.adjoint W (K.starProjection v) = 0 :=
      Submodule.starProjection_apply_mem K v
    have h1 : W (ContinuousLinearMap.adjoint W v) =
        W (ContinuousLinearMap.adjoint W (Kᗮ.starProjection v)) := by
      conv_lhs => rw [← hs]
      rw [map_add, map_add, hW_ker, map_zero, zero_add]
    rw [h1, hWWadj_on_R _ (hKperp_le_R (Submodule.starProjection_apply_mem Kᗮ v))]
    exact eq_sub_of_add_eq' hs
  change ⟪ContinuousLinearMap.adjoint W x, ContinuousLinearMap.adjoint W y⟫_ℂ =
    ⟪x, y⟫_ℂ - ⟪K.starProjection x, K.starProjection y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_adjoint,
    hWWadj x, inner_sub_left]
  congr 1
  have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := K) y
  conv_lhs => rw [← hsplit]
  rw [inner_add_right]
  have horth0 : ⟪K.starProjection x, Kᗮ.starProjection y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal K _).mp (Submodule.starProjection_apply_mem Kᗮ y) _
      (Submodule.starProjection_apply_mem K x)
  rw [horth0, add_zero]

/-- Partial-isometry identity for $W^\dagger$:
$\langle W^\dagger x, W^\dagger y \rangle = \langle x, y \rangle -
\langle P_{\ker W^\dagger} x, P_{\ker W^\dagger} y \rangle$. -/
theorem inner_adjoint_hittW {M : Submodule ℂ HardySpace} [CompleteSpace M]
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (x y : M) :
    have : CompleteSpace (ContinuousLinearMap.adjoint
        (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker :=
      (ContinuousLinearMap.adjoint
        (hittW hM_closed hM_inv huM hu_norm hu_orth)).isClosed_ker.completeSpace_coe
    ⟪ContinuousLinearMap.adjoint (hittW hM_closed hM_inv huM hu_norm hu_orth) x,
      ContinuousLinearMap.adjoint (hittW hM_closed hM_inv huM hu_norm hu_orth) y⟫_ℂ =
      ⟪x, y⟫_ℂ -
        ⟪(ContinuousLinearMap.adjoint
            (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker.starProjection x,
          (ContinuousLinearMap.adjoint
            (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker.starProjection y⟫_ℂ :=
  inner_adjoint_of_rank_one_defect
    (hittW hM_closed hM_inv huM hu_norm hu_orth) ⟨u, huM⟩
    (by rw [← Submodule.norm_coe]; exact hu_norm)
    (hittW_apply_u hM_closed hM_inv huM hu_norm hu_orth)
    (hittW_inner hM_closed hM_inv huM hu_norm hu_orth) x y

/-- The orthogonal projection onto $M$ of the Szegő kernel at $w \in B(0, 1)$, viewed in $M$. -/
def hittKernel {M : Submodule ℂ HardySpace} [CompleteSpace M]
    (w : Metric.ball (0 : ℂ) 1) : M :=
  ⟨M.starProjection (HardySpace.reproducingKernel w), Submodule.starProjection_apply_mem M _⟩

/-- Explicit definitional equation for `Hardy.hittKernel`. -/
theorem hittKernel_def {M : Submodule ℂ HardySpace} [CompleteSpace M]
    (w : Metric.ball (0 : ℂ) 1) :
    (hittKernel w : M) =
      ⟨M.starProjection (HardySpace.reproducingKernel w),
        Submodule.starProjection_apply_mem M _⟩ :=
  (rfl)

/-- Reproducing property of `Hardy.hittKernel`. -/
@[grind =]
theorem inner_hittKernel {M : Submodule ℂ HardySpace} [CompleteSpace M]
    (w : Metric.ball (0 : ℂ) 1) (f : M) :
    ⟪hittKernel w, f⟫_ℂ = (f : HardySpace).diskFunction w := by
  change ⟪M.starProjection (HardySpace.reproducingKernel w), (f : HardySpace)⟫_ℂ = _
  have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := M)
    (HardySpace.reproducingKernel w)
  have h1 := HardySpace.inner_reproducingKernel w (f : HardySpace)
  rw [← hsplit, inner_add_left] at h1
  have horth0 : ⟪Mᗮ.starProjection (HardySpace.reproducingKernel w), (f : HardySpace)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal M _).mp
      (Submodule.starProjection_apply_mem Mᗮ _) _ f.property)
  rwa [horth0, add_zero] at h1

private lemma kernel_identity_of_rank_one_defect {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (W : E →L[ℂ] E) (v₀ : E) (hv₀ : ‖v₀‖ = 1) (hWv₀ : W v₀ = 0)
    (hW_inner : ∀ x y : E, ⟪W x, W y⟫_ℂ = ⟪x, y⟫_ℂ - starRingEnd ℂ ⟪v₀, x⟫_ℂ * ⟪v₀, y⟫_ℂ)
    {k₁ k₂ : E} {w₁ w₂ u₁ u₂ : ℂ}
    (hk₁ : k₁ = starRingEnd ℂ u₁ • v₀ + starRingEnd ℂ w₁ • ContinuousLinearMap.adjoint W k₁)
    (hk₂ : k₂ = starRingEnd ℂ u₂ • v₀ + starRingEnd ℂ w₂ • ContinuousLinearMap.adjoint W k₂) :
    have : CompleteSpace (ContinuousLinearMap.adjoint W).ker :=
      (ContinuousLinearMap.adjoint W).isClosed_ker.completeSpace_coe
    ((1 : ℂ) - w₁ * starRingEnd ℂ w₂) * ⟪k₁, k₂⟫_ℂ =
      u₁ * starRingEnd ℂ u₂ -
        w₁ * starRingEnd ℂ w₂ *
          ⟪(ContinuousLinearMap.adjoint W).ker.starProjection k₁,
            (ContinuousLinearMap.adjoint W).ker.starProjection k₂⟫_ℂ := by
  have : CompleteSpace (ContinuousLinearMap.adjoint W).ker :=
    (ContinuousLinearMap.adjoint W).isClosed_ker.completeSpace_coe
  have horth_v₀ : ∀ x : E, ⟪v₀, ContinuousLinearMap.adjoint W x⟫_ℂ = 0 := fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, hWv₀, inner_zero_left]
  have hinner : ⟪k₁, k₂⟫_ℂ =
      u₁ * starRingEnd ℂ u₂ +
        w₁ * starRingEnd ℂ w₂ *
          ⟪ContinuousLinearMap.adjoint W k₁, ContinuousLinearMap.adjoint W k₂⟫_ℂ := by
    conv_lhs => rw [hk₁, hk₂]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, horth_v₀, inner_eq_zero_symm.mpr (horth_v₀ _),
      inner_self_eq_one_of_norm_eq_one hv₀]
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_one,
      mul_zero, zero_add, add_zero]
    ring
  rw [inner_adjoint_of_rank_one_defect W v₀ hv₀ hWv₀ hW_inner k₁ k₂] at hinner
  linear_combination (1 : ℂ) * hinner

/-- Reproducing-kernel defect identity on $M$:
$(1 - w_1 \overline{w_2}) \langle k_{w_1}^M, k_{w_2}^M \rangle =
F_u(w_1) \overline{F_u(w_2)} - w_1 \overline{w_2} \langle P_K k_{w_1}^M, P_K k_{w_2}^M \rangle$. -/
theorem hitt_kernel_identity {M : Submodule ℂ HardySpace} [CompleteSpace M]
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (w₁ w₂ : Metric.ball (0 : ℂ) 1) :
    have : CompleteSpace (ContinuousLinearMap.adjoint
        (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker :=
      (ContinuousLinearMap.adjoint
        (hittW hM_closed hM_inv huM hu_norm hu_orth)).isClosed_ker.completeSpace_coe
    ((1 : ℂ) - (w₁ : ℂ) * starRingEnd ℂ (w₂ : ℂ)) *
        ⟪(hittKernel w₁ : M), (hittKernel w₂ : M)⟫_ℂ =
      u.diskFunction w₁ * starRingEnd ℂ (u.diskFunction w₂) -
        (w₁ : ℂ) * starRingEnd ℂ (w₂ : ℂ) *
          ⟪(ContinuousLinearMap.adjoint
              (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker.starProjection (hittKernel w₁),
            (ContinuousLinearMap.adjoint
              (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker.starProjection
              (hittKernel w₂)⟫_ℂ := by
  have hkM_eq : ∀ w : Metric.ball (0 : ℂ) 1,
      (hittKernel w : M) = starRingEnd ℂ (u.diskFunction w) • ⟨u, huM⟩ +
        starRingEnd ℂ (w : ℂ) •
          ContinuousLinearMap.adjoint (hittW hM_closed hM_inv huM hu_norm hu_orth)
            (hittKernel w) := fun w ↦ by
    apply ext_inner_right ℂ
    intro f
    rw [inner_hittKernel w f, inner_add_left, inner_smul_left, inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, inner_hittKernel w _]
    have hstep := (hittStep_decomp hM_closed hM_inv huM hu_norm hu_orth f.property).2.2.1
    conv_lhs => rw [hstep]
    rw [HardySpace.diskFunction_add _ _
        (mem_ball_zero_iff.mp w.property), HardySpace.diskFunction_smul,
      diskFunction_hardyShift _ (mem_ball_zero_iff.mp w.property),
      ← coe_hittW_apply hM_closed hM_inv huM hu_norm hu_orth f]
    have huf : ⟪(⟨u, huM⟩ : M), f⟫_ℂ = ⟪u, (f : HardySpace)⟫_ℂ := rfl
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, huf]
    ring
  exact kernel_identity_of_rank_one_defect
    (hittW hM_closed hM_inv huM hu_norm hu_orth) ⟨u, huM⟩
    (by rw [← Submodule.norm_coe]; exact hu_norm)
    (hittW_apply_u hM_closed hM_inv huM hu_norm hu_orth)
    (hittW_inner hM_closed hM_inv huM hu_norm hu_orth)
    (hkM_eq w₁) (hkM_eq w₂)

end HittOperator

end Hardy
