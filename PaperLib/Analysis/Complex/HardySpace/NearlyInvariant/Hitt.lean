/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Basic
public import PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Operator

import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Nearly Invariant Subspaces and Hitt's Characterization Theorem on $H^2(\mathbb{T})$

This module re-exports general operator/semigroup near invariance, Toeplitz kernel divisibility,
and the Hitt extremal/contraction API from
`PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Basic` and
`PaperLib.Analysis.Complex.HardySpace.NearlyInvariant.Operator`, and proves **Hitt's
characterization theorem** (Hitt 1988, Sarason 1988) on `TauCeti.HardySpace` ($H^2(\mathbb{T})$
on `UnitAddCircle`) together with its converse,

## Main declarations

* `Hardy.exists_hitt_factorization`: **Hitt's characterization theorem** — for every nontrivial
  closed nearly $S^\dagger$-invariant subspace $M \subseteq H^2(\mathbb{T})$ and unit extremal
  vector $u \in M \ominus (M \cap \mathrm{ran}\,S)$, there exist a closed $S^\dagger$-invariant
  subspace $K \subseteq H^2(\mathbb{T})$ containing $e_0$ (hence $K = \top$ or $K = K_\theta$ for
  an inner multiplier $\theta$) and a linear isometry $\Phi : K \to_{\mathrm{li}} H^2(\mathbb{T})$
  with range $M$ realizing pointwise multiplication by $u$ on the open unit disc and
  almost-everywhere boundary multiplication on $\mathbb{T}$, with $\Phi(e_0) = u$.
* `Hardy.isNearlyBackwardShiftInvariant_of_hitt_factorization`: converse of Hitt's theorem —
  every isometric multiplier image $u K$ of a closed $S^\dagger$-invariant subspace $K$ with
  $F_u(0) \neq 0$ is closed and nearly $S^\dagger$-invariant.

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

/-! ### Private radial boundary and disk helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

private lemma mul_circle_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : Circle) :
    (r : ℂ) * (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]

private lemma adjoint_hardyShift_comp_hardyShift (g : HardySpace) :
    ContinuousLinearMap.adjoint hardyShift (hardyShift g) = g := by
  apply hardyBasis.repr.injective
  ext n
  rw [hardyBasis_repr_adjoint_hardyShift, HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis n]
  exact ({ toLinearMap := (hardyShift : HardySpace →ₗ[ℂ] HardySpace)
           norm_map' := norm_hardyShift_apply } : HardySpace →ₗᵢ[ℂ] HardySpace).inner_map_map _ _

private lemma diskFunction_sub_apply (x y : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, HardySpace.diskFunction_add _ _ hw,
    HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg]

private lemma eq_of_eqOn_diskFunction {x y : HardySpace}
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1, x.diskFunction w = y.diskFunction w) : x = y :=
  sub_eq_zero.mp <| (HardySpace.eqOn_diskFunction_zero_iff (x - y)).mp fun w hw ↦ by
    change (x - y).diskFunction w = 0
    rw [diskFunction_sub_apply x y (mem_ball_zero_iff.mp hw), heq w hw, sub_self]

private lemma exists_radialSeq_tendsto_ae_three (x y z : HardySpace) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ᵐ t ∂μT, Tendsto (fun k ↦ x.diskFunction ((radialSeq (ns k) : ℂ) * toC t))
        atTop (𝓝 ((x : L2T) t))) ∧
      (∀ᵐ t ∂μT, Tendsto (fun k ↦ y.diskFunction ((radialSeq (ns k) : ℂ) * toC t))
        atTop (𝓝 ((y : L2T) t))) ∧
      (∀ᵐ t ∂μT, Tendsto (fun k ↦ z.diskFunction ((radialSeq (ns k) : ℂ) * toC t))
        atTop (𝓝 ((z : L2T) t))) := by
  have hx := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    (x.tendsto_eLpNorm_diskFunction_sub.comp tendsto_radialSeq_nhdsLT)
  obtain ⟨ns1, hns1, h1⟩ := hx.exists_seq_tendsto_ae
  have hy := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    ((y.tendsto_eLpNorm_diskFunction_sub.comp tendsto_radialSeq_nhdsLT).comp hns1.tendsto_atTop)
  obtain ⟨ns2, hns2, h2⟩ := hy.exists_seq_tendsto_ae
  have hz := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    (((z.tendsto_eLpNorm_diskFunction_sub.comp tendsto_radialSeq_nhdsLT).comp
      hns1.tendsto_atTop).comp hns2.tendsto_atTop)
  obtain ⟨ns3, hns3, h3⟩ := hz.exists_seq_tendsto_ae
  refine ⟨ns1 ∘ ns2 ∘ ns3, hns1.comp (hns2.comp hns3), ?_, ?_, h3⟩
  · exact h1.mono fun t ht ↦ ht.comp (hns2.comp hns3).tendsto_atTop
  · exact h2.mono fun t ht ↦ ht.comp hns3.tendsto_atTop

private lemma ae_boundary_mul_of_diskFunction_mul {f u k : HardySpace}
    (hmul : ∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = u.diskFunction z * k.diskFunction z) :
    ∀ᵐ t ∂μT, (f : L2T) t = (u : L2T) t * (k : L2T) t := by
  obtain ⟨ns, _, hf, hu, hk⟩ := exists_radialSeq_tendsto_ae_three f u k
  filter_upwards [hf, hu, hk] with t hft hut hkt
  have hprod : Tendsto (fun n ↦ f.diskFunction ((radialSeq (ns n) : ℂ) * toC t))
      atTop (𝓝 ((u : L2T) t * (k : L2T) t)) :=
    (hut.mul hkt).congr fun n ↦
      (hmul _ (mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) _)).symm
  exact tendsto_nhds_unique hft hprod

private lemma eq_of_diskFunction_mul_eq {u k₁ k₂ : HardySpace} (hu : u ≠ 0)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      u.diskFunction z * k₁.diskFunction z = u.diskFunction z * k₂.diskFunction z) :
    k₁ = k₂ := by
  obtain ⟨ns, _, hu_lim, hk₁_lim, hk₂_lim⟩ := exists_radialSeq_tendsto_ae_three u k₁ k₂
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hu_lim, hk₁_lim, hk₂_lim, HardySpace.ae_ne_zero hu] with t hut hk₁t hk₂t hunz
  have hprod : (u : L2T) t * (k₁ : L2T) t = (u : L2T) t * (k₂ : L2T) t := by
    have h1 := hut.mul hk₁t
    have h2 := (hut.mul hk₂t).congr fun n ↦
      (heq _ (mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) _)).symm
    exact tendsto_nhds_unique h1 h2
  exact mul_left_cancel₀ hunz hprod

private lemma one_sub_mul_conj_ne_zero (w₁ w₂ : Metric.ball (0 : ℂ) 1) :
    (1 : ℂ) - (w₁ : ℂ) * starRingEnd ℂ (w₂ : ℂ) ≠ 0 := by
  intro h0
  have hmul := congrArg norm (sub_eq_zero.mp h0)
  rw [norm_one, norm_mul, Complex.norm_conj] at hmul
  have h1 : ‖(w₁ : ℂ)‖ < 1 := mem_ball_zero_iff.mp w₁.property
  have h2 : ‖(w₂ : ℂ)‖ < 1 := mem_ball_zero_iff.mp w₂.property
  have hlt : ‖(w₁ : ℂ)‖ * ‖(w₂ : ℂ)‖ < 1 := by
    nlinarith [norm_nonneg (w₁ : ℂ), norm_nonneg (w₂ : ℂ)]
  linarith

private lemma integrable_norm_sq_L2 (f : L2T) : Integrable (fun t ↦ ‖f t‖ ^ 2) μT :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private lemma bessel_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℂ = 0) (v : E) :
    ‖⟪e₁, v⟫_ℂ‖ ^ 2 + ‖⟪e₂, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have horth1 : ⟪v - ⟪e₁, v⟫_ℂ • e₁, ⟪e₁, v⟫_ℂ • e₁⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one h1, mul_one, ← inner_conj_symm e₁ v]
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hp1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (v - ⟪e₁, v⟫_ℂ • e₁) (⟪e₁, v⟫_ℂ • e₁) horth1
  rw [sub_add_cancel, norm_smul, h1, mul_one] at hp1
  let v₁ : E := v - ⟪e₁, v⟫_ℂ • e₁
  have hv₁_e₂ : ⟪e₂, v₁⟫_ℂ = ⟪e₂, v⟫_ℂ := by
    dsimp only [v₁]
    rw [inner_sub_right, inner_smul_right, inner_eq_zero_symm.mpr h12, mul_zero, sub_zero]
  have horth2 : ⟪v₁ - ⟪e₂, v₁⟫_ℂ • e₂, ⟪e₂, v₁⟫_ℂ • e₂⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one h2, mul_one, ← inner_conj_symm e₂ v₁]
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hp2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (v₁ - ⟪e₂, v₁⟫_ℂ • e₂) (⟪e₂, v₁⟫_ℂ • e₂) horth2
  rw [sub_add_cancel, norm_smul, h2, mul_one, hv₁_e₂] at hp2
  have hnn : 0 ≤ ‖v₁ - ⟪e₂, v⟫_ℂ • e₂‖ * ‖v₁ - ⟪e₂, v⟫_ℂ • e₂‖ := mul_self_nonneg _
  nlinarith [sq ‖⟪e₁, v⟫_ℂ‖, sq ‖⟪e₂, v⟫_ℂ‖, sq ‖v‖, sq ‖v₁‖]

/-! ### Exact isometry of the Hitt quotient map -/

section HittIsometry

private lemma hitt_PK_norm_le {M : Submodule ℂ HardySpace} [CompleteSpace M]
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (w : Metric.ball (0 : ℂ) 1) :
    have : CompleteSpace (ContinuousLinearMap.adjoint
        (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker :=
      (ContinuousLinearMap.adjoint
        (hittW hM_closed hM_inv huM hu_norm hu_orth)).isClosed_ker.completeSpace_coe
    ‖(w : ℂ)‖ ^ 2 *
        ‖(ContinuousLinearMap.adjoint
            (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker.starProjection
          (hittKernel w : M)‖ ^ 2 ≤
      ‖u.diskFunction w‖ ^ 2 := by
  let W := hittW hM_closed hM_inv huM hu_norm hu_orth
  let K := (ContinuousLinearMap.adjoint W).ker
  have : CompleteSpace K := (ContinuousLinearMap.adjoint W).isClosed_ker.completeSpace_coe
  let kM : M := hittKernel w
  have hid0 := hitt_kernel_identity hM_closed hM_inv huM hu_norm hu_orth w w
  change ((1 : ℂ) - (w : ℂ) * starRingEnd ℂ (w : ℂ)) * ⟪kM, kM⟫_ℂ =
    u.diskFunction w * starRingEnd ℂ (u.diskFunction w) -
      (w : ℂ) * starRingEnd ℂ (w : ℂ) * ⟪K.starProjection kM, K.starProjection kM⟫_ℂ at hid0
  have h1 : ((1 : ℂ) - (w : ℂ) * starRingEnd ℂ (w : ℂ)) * ⟪kM, kM⟫_ℂ =
      (((1 - ‖(w : ℂ)‖ ^ 2) * ‖kM‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_pow]; rfl
  have h2 : u.diskFunction w * starRingEnd ℂ (u.diskFunction w) =
      ((‖u.diskFunction w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have h3 : (w : ℂ) * starRingEnd ℂ (w : ℂ) * ⟪K.starProjection kM, K.starProjection kM⟫_ℂ =
      ((‖(w : ℂ)‖ ^ 2 * ‖K.starProjection kM‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_pow]; rfl
  rw [h1, h2, h3, ← Complex.ofReal_sub] at hid0
  have hid := congrArg Complex.re hid0
  rw [Complex.ofReal_re, Complex.ofReal_re] at hid
  have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
  have hnn : 0 ≤ (1 - ‖(w : ℂ)‖ ^ 2) * ‖kM‖ ^ 2 :=
    mul_nonneg (by nlinarith [norm_nonneg (w : ℂ)]) (sq_nonneg _)
  linarith

private lemma hitt_ker_adjoint_rank_le_one {M : Submodule ℂ HardySpace} [CompleteSpace M]
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    {e : M}
    (heK : e ∈ (ContinuousLinearMap.adjoint (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker)
    (he_norm : ‖e‖ = 1) {y : M}
    (hyK : y ∈ (ContinuousLinearMap.adjoint (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker) :
    y = ⟪e, y⟫_ℂ • e := by
  let W := hittW hM_closed hM_inv huM hu_norm hu_orth
  let K := (ContinuousLinearMap.adjoint W).ker
  have : CompleteSpace K := (ContinuousLinearMap.adjoint W).isClosed_ker.completeSpace_coe
  set d : M := y - ⟪e, y⟫_ℂ • e
  have hdK : d ∈ K := K.sub_mem hyK (K.smul_mem _ heK)
  have hed : ⟪e, d⟫_ℂ = 0 := by
    dsimp only [d]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one he_norm,
      mul_one, sub_self]
  by_contra hne
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  let e₂ : M := ((‖d‖⁻¹ : ℝ) : ℂ) • d
  have he₂K : e₂ ∈ K := K.smul_mem _ hdK
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp only [e₂]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd_ne)]
  have he_e₂ : ⟪e, e₂⟫_ℂ = 0 := by
    dsimp only [e₂]; rw [inner_smul_right, hed, mul_zero]
  have hproj_inner : ∀ (w : Metric.ball (0 : ℂ) 1) (x : M), x ∈ K →
      ⟪x, K.starProjection (hittKernel w : M)⟫_ℂ =
        starRingEnd ℂ ((x : HardySpace).diskFunction w) := fun w x hxK ↦ by
    have h1 : ⟪K.starProjection (hittKernel w : M), x⟫_ℂ = ⟪(hittKernel w : M), x⟫_ℂ := by
      have hsp := Submodule.starProjection_add_starProjection_orthogonal (K := K)
        (hittKernel w : M)
      conv_rhs => rw [← hsp]
      rw [inner_add_left]
      have h0 : ⟪Kᗮ.starProjection (hittKernel w : M), x⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal K _).mp
          (Submodule.starProjection_apply_mem Kᗮ _) _ hxK)
      rw [h0, add_zero]
    rw [← inner_conj_symm, h1, inner_hittKernel w x]
  have hbessel : ∀ w : Metric.ball (0 : ℂ) 1,
      ‖(w : ℂ)‖ ^ 2 * (‖(e : HardySpace).diskFunction w‖ ^ 2 +
        ‖(e₂ : HardySpace).diskFunction w‖ ^ 2) ≤ ‖u.diskFunction w‖ ^ 2 := fun w ↦ by
    have hb := bessel_two he_norm he₂_norm he_e₂ (K.starProjection (hittKernel w : M))
    rw [hproj_inner w e heK, hproj_inner w e₂ he₂K, Complex.norm_conj, Complex.norm_conj] at hb
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans
      (hitt_PK_norm_le hM_closed hM_inv huM hu_norm hu_orth w)
  obtain ⟨ns, hns, he1_lim, he2_lim, hu_lim⟩ :=
    exists_radialSeq_tendsto_ae_three (e : HardySpace) (e₂ : HardySpace) u
  have hae_le : ∀ᵐ t ∂μT,
      ‖((e : HardySpace) : L2T) t‖ ^ 2 + ‖((e₂ : HardySpace) : L2T) t‖ ^ 2 ≤
        ‖(u : L2T) t‖ ^ 2 := by
    filter_upwards [he1_lim, he2_lim, hu_lim] with t h1 h2 hu_t
    have hr1 : Tendsto (fun k ↦ ‖(radialSeq (ns k) : ℂ) * toC t‖ ^ 2) atTop (𝓝 1) := by
      have hlim : Tendsto (fun k ↦ radialSeq (ns k) ^ 2) atTop (𝓝 (1 ^ 2)) :=
        (tendsto_radialSeq.comp hns.tendsto_atTop).pow 2
      rw [one_pow] at hlim
      refine hlim.congr fun k ↦ ?_
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (radialSeq_pos _).le]
    have hlhs := hr1.mul ((h1.norm.pow 2).add (h2.norm.pow 2))
    rw [one_mul] at hlhs
    exact le_of_tendsto_of_tendsto hlhs (hu_t.norm.pow 2) (Eventually.of_forall fun k ↦
      hbessel ⟨_, mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) _⟩)
  have hint_le : (∫ t, (‖((e : HardySpace) : L2T) t‖ ^ 2 +
      ‖((e₂ : HardySpace) : L2T) t‖ ^ 2) ∂μT) ≤ ∫ t, ‖(u : L2T) t‖ ^ 2 ∂μT :=
    integral_mono_ae
      ((integrable_norm_sq_L2 ((e : HardySpace) : L2T)).add
        (integrable_norm_sq_L2 ((e₂ : HardySpace) : L2T)))
      (integrable_norm_sq_L2 (u : L2T)) hae_le
  rw [integral_add (integrable_norm_sq_L2 ((e : HardySpace) : L2T))
      (integrable_norm_sq_L2 ((e₂ : HardySpace) : L2T)),
    Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq,
    Lp.integral_norm_sq_eq_norm_sq] at hint_le
  have he1n : ‖((e : HardySpace) : L2T)‖ = 1 := by
    rw [Submodule.norm_coe, Submodule.norm_coe]; exact he_norm
  have he2n : ‖((e₂ : HardySpace) : L2T)‖ = 1 := by
    rw [Submodule.norm_coe, Submodule.norm_coe]; exact he₂_norm
  have hun : ‖(u : L2T)‖ = 1 := by rw [Submodule.norm_coe]; exact hu_norm
  rw [he1n, he2n, hun] at hint_le
  norm_num at hint_le

private lemma exists_inner_of_hitt_ker_unit {M : Submodule ℂ HardySpace} [CompleteSpace M]
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    {e : M}
    (heK : e ∈ (ContinuousLinearMap.adjoint (hittW hM_closed hM_inv huM hu_norm hu_orth)).ker)
    (he_norm : ‖e‖ = 1) :
    ∃ θ : LinfT, IsInnerMultiplier θ ∧
      toeplitz θ (hardyBasis 0) =
        hardyShift (hittQuotient hM_closed hM_inv huM hu_norm hu_orth e) := by
  let W := hittW hM_closed hM_inv huM hu_norm hu_orth
  let J := hittQuotient hM_closed hM_inv huM hu_norm hu_orth
  let K := (ContinuousLinearMap.adjoint W).ker
  have : CompleteSpace K := (ContinuousLinearMap.adjoint W).isClosed_ker.completeSpace_coe
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hPK_eq : ∀ w : Metric.ball (0 : ℂ) 1,
      K.starProjection (hittKernel w : M) =
        starRingEnd ℂ ((e : HardySpace).diskFunction w) • e := fun w ↦ by
    have h1 := hitt_ker_adjoint_rank_le_one hM_closed hM_inv huM hu_norm hu_orth heK he_norm
      (Submodule.starProjection_apply_mem K (hittKernel w : M))
    have h2 : ⟪K.starProjection (hittKernel w : M), e⟫_ℂ = (e : HardySpace).diskFunction w := by
      have hsp := Submodule.starProjection_add_starProjection_orthogonal (K := K)
        (hittKernel w : M)
      have h3 := inner_hittKernel w e
      rw [← hsp, inner_add_left] at h3
      have h0 : ⟪Kᗮ.starProjection (hittKernel w : M), e⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal K _).mp
          (Submodule.starProjection_apply_mem Kᗮ _) _ heK)
      rwa [h0, add_zero] at h3
    rw [← inner_conj_symm, h2] at h1
    exact h1
  let θH : HardySpace := hardyShift (J e)
  have hθH_mul : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (hardyShift (e : HardySpace)).diskFunction w = u.diskFunction w * θH.diskFunction w := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [diskFunction_hardyShift _ hw1, diskFunction_hardyShift _ hw1,
      hittQuotient_diskFunction_mul hM_closed hM_inv huM hu_norm hu_orth e hw]
    ring
  have hSe_le : ∀ w : Metric.ball (0 : ℂ) 1,
      ‖(hardyShift (e : HardySpace)).diskFunction w‖ ^ 2 ≤ ‖u.diskFunction w‖ ^ 2 := fun w ↦ by
    rw [diskFunction_hardyShift _ (mem_ball_zero_iff.mp w.property), norm_mul, mul_pow]
    have h1 := hitt_PK_norm_le hM_closed hM_inv huM hu_norm hu_orth w
    change ‖(w : ℂ)‖ ^ 2 * ‖K.starProjection (hittKernel w : M)‖ ^ 2 ≤ _ at h1
    rw [hPK_eq w, norm_smul, Complex.norm_conj, he_norm, mul_one] at h1
    exact h1
  obtain ⟨ns, _, hSe_lim, hu_lim, _⟩ :=
    exists_radialSeq_tendsto_ae_three (hardyShift (e : HardySpace)) u θH
  have hle_ae : ∀ᵐ t ∂μT, ‖(θH : L2T) t‖ ≤ 1 := by
    filter_upwards [ae_boundary_mul_of_diskFunction_mul hθH_mul, hSe_lim, hu_lim,
      HardySpace.ae_ne_zero hu_ne] with t hmul hSet hut hunz
    have hsq : ‖((hardyShift (e : HardySpace)) : L2T) t‖ ^ 2 ≤ ‖(u : L2T) t‖ ^ 2 :=
      le_of_tendsto_of_tendsto (hSet.norm.pow 2) (hut.norm.pow 2) (Eventually.of_forall fun k ↦
        hSe_le ⟨_, mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) _⟩)
    rw [hmul, norm_mul, mul_pow] at hsq
    have hu_pos : 0 < ‖(u : L2T) t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hunz)
    have hθ_sq : ‖(θH : L2T) t‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith [norm_nonneg ((θH : L2T) t)]
  have hdiff_int : Integrable (fun t ↦ (1 - ‖(θH : L2T) t‖ ^ 2) * ‖(u : L2T) t‖ ^ 2) μT := by
    refine ((integrable_norm_sq_L2 (u : L2T)).sub
      (integrable_norm_sq_L2 ((hardyShift (e : HardySpace)) : L2T))).congr ?_
    filter_upwards [ae_boundary_mul_of_diskFunction_mul hθH_mul] with t hmul
    simp only [Pi.sub_apply]
    rw [hmul, norm_mul, mul_pow]; ring
  have hdiff_zero : ∫ t, (1 - ‖(θH : L2T) t‖ ^ 2) * ‖(u : L2T) t‖ ^ 2 ∂μT = 0 := by
    have heq_int : ∫ t, (1 - ‖(θH : L2T) t‖ ^ 2) * ‖(u : L2T) t‖ ^ 2 ∂μT =
        (∫ t, ‖(u : L2T) t‖ ^ 2 ∂μT) -
          ∫ t, ‖((hardyShift (e : HardySpace)) : L2T) t‖ ^ 2 ∂μT := by
      rw [← integral_sub (integrable_norm_sq_L2 (u : L2T))
        (integrable_norm_sq_L2 ((hardyShift (e : HardySpace)) : L2T))]
      refine integral_congr_ae ?_
      filter_upwards [ae_boundary_mul_of_diskFunction_mul hθH_mul] with t hmul
      rw [hmul, norm_mul, mul_pow]; ring
    rw [heq_int, Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq]
    have h1 : ‖(u : L2T)‖ = 1 := by rw [Submodule.norm_coe]; exact hu_norm
    have h2 : ‖((hardyShift (e : HardySpace)) : L2T)‖ = 1 := by
      rw [Submodule.norm_coe, norm_hardyShift_apply, Submodule.norm_coe]; exact he_norm
    rw [h1, h2, sub_self]
  have hdiff_nn : 0 ≤ᵐ[μT] fun t ↦ (1 - ‖(θH : L2T) t‖ ^ 2) * ‖(u : L2T) t‖ ^ 2 := by
    filter_upwards [hle_ae] with t ht
    exact mul_nonneg (by nlinarith [norm_nonneg ((θH : L2T) t)]) (sq_nonneg _)
  have hθH_bd_ae : ∀ᵐ t ∂μT, ‖(θH : L2T) t‖ = 1 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero,
      HardySpace.ae_ne_zero hu_ne] with t ht hunz
    have h0 : 1 - ‖(θH : L2T) t‖ ^ 2 = 0 :=
      (mul_eq_zero.mp ht).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hunz)).ne'
    nlinarith [norm_nonneg ((θH : L2T) t)]
  have hθ_memLp : MemLp ((θH : L2T) : UnitAddCircle → ℂ) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (hθH_bd_ae.mono fun _ ht ↦ ht.le)
  let θ : LinfT := hθ_memLp.toLp ((θH : L2T) : UnitAddCircle → ℂ)
  have hθ_ae : (θ : UnitAddCircle → ℂ) =ᵐ[μT] (θH : L2T) := hθ_memLp.coeFn_toLp
  have hθ_in : IsInnerMultiplier θ := by
    rw [isInnerMultiplier_iff]
    refine ⟨(mem_hardyMultiplierAlgebra_iff θ).mpr fun n hn ↦ ?_, ?_⟩
    · rw [AddCircle.fourierCoeff_congr_ae hθ_ae]; exact HardySpace.fourierCoeff_eq_zero θH hn
    · filter_upwards [hθ_ae, hθH_bd_ae] with t ht h1; rwa [ht]
  refine ⟨θ, hθ_in, Subtype.ext ?_⟩
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ_in.mem_hardyMultiplierAlgebra]
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_ae θ ((hardyBasis 0 : HardySpace) : L2T),
    hθ_ae, AddCircle.coeFn_fourierLp (T := 1) 2 0] with t h1 h2 h0
  rw [h1, h2, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
    smul_eq_mul, mul_one]

/-- **Exact isometry of the Hitt quotient map $J : M \to H^2(\mathbb{T})$.** -/
private lemma norm_hittQuotient_eq {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0)
    (f : M) :
    ‖hittQuotient hM_closed hM_inv huM hu_norm hu_orth f‖ = ‖f‖ := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let W := hittW hM_closed hM_inv huM hu_norm hu_orth
  let J := hittQuotient hM_closed hM_inv huM hu_norm hu_orth
  let K := (ContinuousLinearMap.adjoint W).ker
  have : CompleteSpace K := (ContinuousLinearMap.adjoint W).isClosed_ker.completeSpace_coe
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hkid := hitt_kernel_identity hM_closed hM_inv huM hu_norm hu_orth
  have hJ_ker_inner : ∀ w₁ w₂ : Metric.ball (0 : ℂ) 1,
      ⟪J (hittKernel w₁ : M), J (hittKernel w₂ : M)⟫_ℂ =
        ⟪(hittKernel w₁ : M), (hittKernel w₂ : M)⟫_ℂ := by
    by_cases hK_bot : K = ⊥
    · have hJ_kM : ∀ w : Metric.ball (0 : ℂ) 1,
          J (hittKernel w : M) =
            starRingEnd ℂ (u.diskFunction w) • HardySpace.reproducingKernel w := fun w ↦ by
        refine eq_of_diskFunction_mul_eq hu_ne fun z hz ↦ ?_
        rw [← hittQuotient_diskFunction_mul hM_closed hM_inv huM hu_norm hu_orth
            (hittKernel w : M) hz,
          ← inner_hittKernel ⟨z, hz⟩ (hittKernel w : M)]
        have hid := hkid ⟨z, hz⟩ w
        have hPK0 : K.starProjection (hittKernel ⟨z, hz⟩ : M) = 0 := by
          have hmem : K.starProjection (hittKernel ⟨z, hz⟩ : M) ∈ K :=
            Submodule.starProjection_apply_mem K _
          have hbot_mem : K.starProjection (hittKernel ⟨z, hz⟩ : M) ∈ (⊥ : Submodule ℂ M) :=
            hK_bot ▸ hmem
          exact (Submodule.mem_bot ℂ).mp hbot_mem
        change ((1 : ℂ) - z * starRingEnd ℂ (w : ℂ)) *
            ⟪(hittKernel ⟨z, hz⟩ : M), (hittKernel w : M)⟫_ℂ =
          u.diskFunction z * starRingEnd ℂ (u.diskFunction w) -
            z * starRingEnd ℂ (w : ℂ) *
              ⟪K.starProjection (hittKernel ⟨z, hz⟩ : M),
                K.starProjection (hittKernel w : M)⟫_ℂ at hid
        rw [hPK0, inner_zero_left, mul_zero, sub_zero] at hid
        have hkval : ⟪(hittKernel ⟨z, hz⟩ : M), (hittKernel w : M)⟫_ℂ =
            u.diskFunction z * starRingEnd ℂ (u.diskFunction w) /
              (1 - z * starRingEnd ℂ (w : ℂ)) :=
          eq_div_of_mul_eq (one_sub_mul_conj_ne_zero ⟨z, hz⟩ w) (by rw [mul_comm]; exact hid)
        rw [hkval, HardySpace.diskFunction_smul,
          HardySpace.diskFunction_reproducingKernel w (mem_ball_zero_iff.mp hz)]
        have hcomm : (1 : ℂ) - z * starRingEnd ℂ (w : ℂ) = 1 - starRingEnd ℂ (w : ℂ) * z := by ring
        rw [hcomm, div_eq_mul_inv, mul_assoc]
      intro w₁ w₂
      rw [hJ_kM w₁, hJ_kM w₂, inner_smul_left, inner_smul_right,
        HardySpace.inner_reproducingKernel,
        HardySpace.diskFunction_reproducingKernel w₂ (mem_ball_zero_iff.mp w₁.property),
        inner_hittKernel w₁ (hittKernel w₂ : M),
        hittQuotient_diskFunction_mul hM_closed hM_inv huM hu_norm hu_orth
          (hittKernel w₂ : M) w₁.property,
        hJ_kM w₂, HardySpace.diskFunction_smul,
        HardySpace.diskFunction_reproducingKernel w₂ (mem_ball_zero_iff.mp w₁.property)]
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
    · obtain ⟨e₀, he₀K, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_bot
      let e : M := ((‖e₀‖⁻¹ : ℝ) : ℂ) • e₀
      have heK : e ∈ K := K.smul_mem _ he₀K
      have he_norm : ‖e‖ = 1 := by
        dsimp only [e]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀_ne)]
      have hPK_eq : ∀ w : Metric.ball (0 : ℂ) 1,
          K.starProjection (hittKernel w : M) =
            starRingEnd ℂ ((e : HardySpace).diskFunction w) • e := fun w ↦ by
        have h1 := hitt_ker_adjoint_rank_le_one hM_closed hM_inv huM hu_norm hu_orth heK he_norm
          (Submodule.starProjection_apply_mem K (hittKernel w : M))
        have h2 : ⟪K.starProjection (hittKernel w : M), e⟫_ℂ = (e : HardySpace).diskFunction w := by
          have hsp := Submodule.starProjection_add_starProjection_orthogonal (K := K)
            (hittKernel w : M)
          have h3 := inner_hittKernel w e
          rw [← hsp, inner_add_left] at h3
          have h0 : ⟪Kᗮ.starProjection (hittKernel w : M), e⟫_ℂ = 0 :=
            inner_eq_zero_symm.mp ((Submodule.mem_orthogonal K _).mp
              (Submodule.starProjection_apply_mem Kᗮ _) _ heK)
          rwa [h0, add_zero] at h3
        rw [← inner_conj_symm, h2] at h1
        exact h1
      obtain ⟨θ, hθ_in, hθ_toeplitz⟩ :=
        exists_inner_of_hitt_ker_unit hM_closed hM_inv huM hu_norm hu_orth heK he_norm
      let θH : HardySpace := hardyShift (J e)
      have hθH_mul : ∀ w ∈ Metric.ball (0 : ℂ) 1,
          w * (e : HardySpace).diskFunction w = u.diskFunction w * θH.diskFunction w := by
        intro w hw
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        dsimp only [θH]
        rw [diskFunction_hardyShift (J e) hw1,
          hittQuotient_diskFunction_mul hM_closed hM_inv huM hu_norm hu_orth e hw]
        ring
      have hJ_kM : ∀ w : Metric.ball (0 : ℂ) 1,
          J (hittKernel w : M) = starRingEnd ℂ (u.diskFunction w) • modelSpaceKernel θ w :=
        fun w ↦ by
        refine eq_of_diskFunction_mul_eq hu_ne fun z hz ↦ ?_
        rw [← hittQuotient_diskFunction_mul hM_closed hM_inv huM hu_norm hu_orth
            (hittKernel w : M) hz,
          ← inner_hittKernel ⟨z, hz⟩ (hittKernel w : M)]
        have hid := hkid ⟨z, hz⟩ w
        change ((1 : ℂ) - z * starRingEnd ℂ (w : ℂ)) *
            ⟪(hittKernel ⟨z, hz⟩ : M), (hittKernel w : M)⟫_ℂ =
          u.diskFunction z * starRingEnd ℂ (u.diskFunction w) -
            z * starRingEnd ℂ (w : ℂ) *
              ⟪K.starProjection (hittKernel ⟨z, hz⟩ : M),
                K.starProjection (hittKernel w : M)⟫_ℂ at hid
        rw [hPK_eq ⟨z, hz⟩, hPK_eq w, inner_smul_left, inner_smul_right,
          inner_self_eq_one_of_norm_eq_one he_norm, mul_one] at hid
        simp only [RingHomCompTriple.comp_apply, RingHom.id_apply] at hid
        have hze := hθH_mul z hz
        have hwe_conj : starRingEnd ℂ (w : ℂ) * starRingEnd ℂ ((e : HardySpace).diskFunction w) =
            starRingEnd ℂ (u.diskFunction w) * starRingEnd ℂ (θH.diskFunction w) := by
          rw [← map_mul, hθH_mul w w.property, map_mul]
        have hrhs : u.diskFunction z * starRingEnd ℂ (u.diskFunction w) -
            z * starRingEnd ℂ (w : ℂ) *
              ((e : HardySpace).diskFunction z * starRingEnd ℂ ((e : HardySpace).diskFunction w)) =
            u.diskFunction z * starRingEnd ℂ (u.diskFunction w) *
              (1 - starRingEnd ℂ (θH.diskFunction w) * θH.diskFunction z) := by
          calc u.diskFunction z * starRingEnd ℂ (u.diskFunction w) -
                z * starRingEnd ℂ (w : ℂ) *
                  ((e : HardySpace).diskFunction z *
                    starRingEnd ℂ ((e : HardySpace).diskFunction w))
              = u.diskFunction z * starRingEnd ℂ (u.diskFunction w) -
                  (z * (e : HardySpace).diskFunction z) *
                    (starRingEnd ℂ (w : ℂ) * starRingEnd ℂ ((e : HardySpace).diskFunction w)) := by
                ring
            _ = u.diskFunction z * starRingEnd ℂ (u.diskFunction w) -
                  (u.diskFunction z * θH.diskFunction z) *
                    (starRingEnd ℂ (u.diskFunction w) * starRingEnd ℂ (θH.diskFunction w)) := by
                rw [hze, hwe_conj]
            _ = _ := by ring
        rw [hrhs] at hid
        have hkval : ⟪(hittKernel ⟨z, hz⟩ : M), (hittKernel w : M)⟫_ℂ =
            u.diskFunction z * starRingEnd ℂ (u.diskFunction w) *
              (1 - starRingEnd ℂ (θH.diskFunction w) * θH.diskFunction z) /
              (1 - z * starRingEnd ℂ (w : ℂ)) :=
          eq_div_of_mul_eq (one_sub_mul_conj_ne_zero ⟨z, hz⟩ w) (by rw [mul_comm]; exact hid)
        rw [hkval, HardySpace.diskFunction_smul,
          diskFunction_modelSpaceKernel hθ_in.mem_hardyMultiplierAlgebra w ⟨z, hz⟩, hθ_toeplitz]
        have hcomm : (1 : ℂ) - z * starRingEnd ℂ (w : ℂ) = 1 - starRingEnd ℂ (w : ℂ) * z := by ring
        rw [hcomm]; ring
      intro w₁ w₂
      rw [hJ_kM w₁, hJ_kM w₂, inner_smul_left, inner_smul_right,
        inner_modelSpaceKernel θ w₁ (modelSpaceKernel_mem_modelSpace hθ_in w₂),
        inner_hittKernel w₁ (hittKernel w₂ : M),
        hittQuotient_diskFunction_mul hM_closed hM_inv huM hu_norm hu_orth
          (hittKernel w₂ : M) w₁.property,
        hJ_kM w₂, HardySpace.diskFunction_smul]
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
  let S : Submodule ℂ M := Submodule.span ℂ (Set.range (hittKernel : Metric.ball (0 : ℂ) 1 → M))
  have hS_dense : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    refine eq_bot_iff.mpr fun g hg ↦ (Submodule.mem_bot ℂ).mpr <| Subtype.ext <|
      (HardySpace.eqOn_diskFunction_zero_iff (g : HardySpace)).mp fun w hw ↦ ?_
    change (g : HardySpace).diskFunction w = 0
    rw [← inner_hittKernel ⟨w, hw⟩ g]
    exact (Submodule.mem_orthogonal S.topologicalClosure g).mp hg
      (hittKernel ⟨w, hw⟩) (Submodule.le_topologicalClosure S
        (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩))
  have hJ_iso_S : ∀ x ∈ S, ‖J x‖ = ‖x‖ := by
    have hinner_S : ∀ x ∈ S, ∀ y ∈ S, ⟪J x, J y⟫_ℂ = ⟪x, y⟫_ℂ := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hxk =>
        obtain ⟨w₁, rfl⟩ := hxk
        intro y hy
        induction hy using Submodule.span_induction with
        | mem _ hyk => obtain ⟨w₂, rfl⟩ := hyk; exact hJ_ker_inner w₁ w₂
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add, inner_add_right, inner_add_right, h1, h2]
        | smul c _ _ h1 => rw [map_smul, inner_smul_right, inner_smul_right, h1]
      | zero => intro y _; simp
      | add _ _ _ _ h1 h2 =>
        intro y hy; rw [map_add, inner_add_left, inner_add_left, h1 y hy, h2 y hy]
      | smul c _ _ h1 => intro y hy; rw [map_smul, inner_smul_left, inner_smul_left, h1 y hy]
    intro x hx
    have hsq : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h := congrArg Complex.re (hinner_S x hx x hx)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
      exact_mod_cast h
    nlinarith [norm_nonneg (J x), norm_nonneg x]
  have hclosed_eq : IsClosed {x : M | ‖J x‖ = ‖x‖} :=
    isClosed_eq (continuous_norm.comp J.continuous) continuous_norm
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr hS_dense).induction hJ_iso_S hclosed_eq f

end HittIsometry

/-! ### Hitt's Characterization Theorem and its Converse -/

section HittTheorem

/-- **Hitt's Characterization Theorem** (Hitt 1988, Sarason 1988).
Let $M \subseteq H^2(\mathbb{T})$ be a closed nearly $S^\dagger$-invariant subspace, and let
$u \in M \ominus (M \cap \mathrm{ran}\,S)$ be a unit extremal vector. Then there exist a closed
$S^\dagger$-invariant subspace $K \subseteq H^2(\mathbb{T})$ containing `hardyBasis 0`
(so either $K = \top$ or $K = K_\theta$ for an inner multiplier $\theta$) and a linear isometry
$\Phi : K \to_{\mathrm{li}} H^2(\mathbb{T})$ such that:
1. $\mathrm{ran}\,\Phi = M$,
2. $(\Phi k).\mathrm{diskFunction}\,z = u.\mathrm{diskFunction}\,z \cdot k.\mathrm{diskFunction}\,z$
   for all $z \in B(0, 1)$,
3. $(\Phi k : L^2(\mathbb{T})) = u \cdot k$ almost everywhere on $\mathbb{T}$,
4. $\Phi(e_0) = u$. -/
theorem exists_hitt_factorization {M : Submodule ℂ HardySpace}
    (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : IsNearlyBackwardShiftInvariant M) {u : HardySpace}
    (huM : u ∈ M) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ f ∈ M ⊓ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace), ⟪u, f⟫_ℂ = 0) :
    ∃ (K : Submodule ℂ HardySpace) (_ : IsClosed (K : Set HardySpace))
      (_ : ∀ k ∈ K, ContinuousLinearMap.adjoint hardyShift k ∈ K)
      (hK_e0 : hardyBasis 0 ∈ K) (Φ : K →ₗᵢ[ℂ] HardySpace),
      LinearMap.range Φ.toLinearMap = M ∧
      (∀ (k : K) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
        (Φ k).diskFunction z = u.diskFunction z * (k : HardySpace).diskFunction z) ∧
      (∀ k : K, ∀ᵐ t ∂AddCircle.haarAddCircle,
        ((Φ k : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
            ((k : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ∧
      Φ ⟨hardyBasis 0, hK_e0⟩ = u ∧
      (K = ⊤ ∨ ∃ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsInnerMultiplier θ ∧ K = modelSpace θ) := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let J := hittQuotient hM_closed hM_inv huM hu_norm hu_orth
  have hJ_iso : Isometry J := AddMonoidHomClass.isometry_of_norm J
    (norm_hittQuotient_eq hM_closed hM_inv huM hu_norm hu_orth)
  let K : Submodule ℂ HardySpace := LinearMap.range (J : M →ₗ[ℂ] HardySpace)
  have hK_closed : IsClosed (K : Set HardySpace) := hJ_iso.isClosedEmbedding.isClosed_range
  have hK_inv : ∀ k ∈ K, ContinuousLinearMap.adjoint hardyShift k ∈ K := by
    rintro k ⟨f, rfl⟩
    refine ⟨hittW hM_closed hM_inv huM hu_norm hu_orth f, ?_⟩
    exact hittQuotient_intertwine hM_closed hM_inv huM hu_norm hu_orth f
  have hK_e0 : hardyBasis 0 ∈ K :=
    ⟨⟨u, huM⟩, hittQuotient_apply_u hM_closed hM_inv huM hu_norm hu_orth⟩
  let JliK : M →ₗᵢ[ℂ] K :=
    { toLinearMap := (J : M →ₗ[ℂ] HardySpace).codRestrict K fun f ↦ ⟨f, rfl⟩
      norm_map' := fun f ↦ by
        rw [← Submodule.norm_coe]
        exact norm_hittQuotient_eq hM_closed hM_inv huM hu_norm hu_orth f }
  let eJM : M ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective JliK
    (by rintro ⟨k, f, rfl⟩; exact ⟨f, Subtype.ext rfl⟩)
  have heJM_apply : ∀ f : M, (eJM f : HardySpace) = J f := fun _ ↦ rfl
  let Φ : K →ₗᵢ[ℂ] HardySpace := M.subtypeₗᵢ.comp eJM.symm.toLinearIsometry
  have hΦ_apply : ∀ f : M, Φ (eJM f) = (f : HardySpace) := fun f ↦ by
    change (eJM.symm (eJM f) : HardySpace) = (f : HardySpace)
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hΦ_J : ∀ k : K, J (eJM.symm k) = (k : HardySpace) := fun k ↦ by
    rw [← heJM_apply (eJM.symm k), LinearIsometryEquiv.apply_symm_apply]
  have hΦ_range : LinearMap.range Φ.toLinearMap = M := by
    ext x
    simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap]
    constructor
    · rintro ⟨k, rfl⟩; exact (eJM.symm k).property
    · intro hx; exact ⟨eJM ⟨x, hx⟩, hΦ_apply ⟨x, hx⟩⟩
  have hΦ_disk : ∀ (k : K) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      (Φ k).diskFunction z = u.diskFunction z * (k : HardySpace).diskFunction z := fun k z hz ↦ by
    have hmul := hittQuotient_diskFunction_mul hM_closed hM_inv huM hu_norm hu_orth
      (eJM.symm k) hz
    have hJk : J (eJM.symm k) = (k : HardySpace) := hΦ_J k
    rwa [hJk] at hmul
  have hΦ_ae : ∀ k : K, ∀ᵐ t ∂μT,
      ((Φ k : HardySpace) : L2T) t = (u : L2T) t * ((k : HardySpace) : L2T) t := fun k ↦
    ae_boundary_mul_of_diskFunction_mul (hΦ_disk k)
  have hΦ_e0 : Φ ⟨hardyBasis 0, hK_e0⟩ = u := by
    have h1 : (⟨hardyBasis 0, hK_e0⟩ : K) = eJM ⟨u, huM⟩ :=
      Subtype.ext (hittQuotient_apply_u hM_closed hM_inv huM hu_norm hu_orth).symm
    rw [h1]
    exact hΦ_apply ⟨u, huM⟩
  have hK_dich : K = ⊤ ∨ ∃ θ : LinfT, IsInnerMultiplier θ ∧ K = modelSpace θ := by
    by_cases htop : K = ⊤
    · exact Or.inl htop
    · obtain ⟨θ, hθ_in, hθ_eq⟩ :=
        exists_isInnerMultiplier_eq_modelSpace_of_adjoint_hardyShift_invariant
          K htop hK_closed hK_inv
      exact Or.inr ⟨θ, hθ_in, hθ_eq.symm⟩
  exact ⟨K, hK_closed, hK_inv, hK_e0, Φ, hΦ_range, hΦ_disk, hΦ_ae, hΦ_e0, hK_dich⟩

/-- **Converse of Hitt's Characterization Theorem.**
If $u \in H^2(\mathbb{T})$ satisfies $F_u(0) \neq 0$, $K \subseteq H^2(\mathbb{T})$ is a closed
$S^\dagger$-invariant subspace, and $\Phi : K \to_{\mathrm{li}} H^2(\mathbb{T})$ is a linear
isometry realizing pointwise multiplication by $u$ on the open unit disc, then $\mathrm{ran}\,\Phi$
is closed and nearly $S^\dagger$-invariant. -/
theorem isNearlyBackwardShiftInvariant_of_hitt_factorization
    {u : HardySpace} (hu0 : u.diskFunction 0 ≠ 0)
    {K : Submodule ℂ HardySpace} (hK_closed : IsClosed (K : Set HardySpace))
    (hK_inv : ∀ k ∈ K, ContinuousLinearMap.adjoint hardyShift k ∈ K)
    (Φ : K →ₗᵢ[ℂ] HardySpace)
    (hΦ : ∀ (k : K) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      (Φ k).diskFunction z = u.diskFunction z * (k : HardySpace).diskFunction z) :
    IsClosed (LinearMap.range Φ.toLinearMap : Set HardySpace) ∧
      IsNearlyBackwardShiftInvariant (LinearMap.range Φ.toLinearMap) := by
  have : CompleteSpace K := hK_closed.completeSpace_coe
  refine ⟨Φ.isometry.isClosedEmbedding.isClosed_range, ?_⟩
  rw [isNearlyBackwardShiftInvariant_iff]
  rintro _ ⟨k, rfl⟩ hf0
  change (Φ k).diskFunction 0 = 0 at hf0
  rw [hΦ k 0 (mem_ball_self zero_lt_one)] at hf0
  have hk0 : (k : HardySpace).diskFunction 0 = 0 := (mul_eq_zero.mp hf0).resolve_left hu0
  let k₁ : K := ⟨ContinuousLinearMap.adjoint hardyShift (k : HardySpace), hK_inv k.val k.property⟩
  have hSk₁ : hardyShift (k₁ : HardySpace) = (k : HardySpace) := by
    have h := eq_smul_add_hardyShift (k : HardySpace)
    rw [hk0, zero_smul, zero_add] at h
    exact h.symm
  have hSΦ : hardyShift (Φ k₁) = Φ k := eq_of_eqOn_diskFunction fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [diskFunction_hardyShift _ hz1, hΦ k₁ z hz, hΦ k z hz, ← hSk₁,
      diskFunction_hardyShift _ hz1]
    ring
  refine ⟨k₁, ?_⟩
  change Φ k₁ = ContinuousLinearMap.adjoint hardyShift (Φ k)
  rw [← hSΦ, adjoint_hardyShift_comp_hardyShift]

end HittTheorem

end Hardy
