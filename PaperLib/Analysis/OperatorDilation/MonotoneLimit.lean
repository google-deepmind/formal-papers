/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Monotone SOT limits, positive square roots, and block-compression identities

This module develops foundational Hilbert-space operator theory over an arbitrary `RCLike 𝕜`
needed in multivariable operator dilation theory:

1. **Positive-operator quadratic inequalities and SOT stability**: the Cauchy–Schwarz inequality
   for positive operators `B`, its consequence `‖B x‖² ≤ C · re ⟪B x, x⟫` whenever `B ≤ C · 1`,
   the resulting operator-norm bound `‖B‖ ≤ C`, and closure of positivity, self-adjointness,
   and the Loewner order under pointwise (strong operator topology) limits.
2. **Vigier's theorem**: every monotone, Loewner-bounded-above (or antitone, bounded-below) net
   of bounded operators on a Hilbert space converges in the strong operator topology to a
   bounded operator lying between the net and the bound (and self-adjoint whenever the upper or
   lower bound is self-adjoint); as a consequence, every family of positive operators with
   uniformly bounded finite partial sums is strongly summable, and a sequence `0 ≤ A n ≤ 1` whose
   quadratic form vanishes on a dense subset converges strongly to `0`.
3. **Positive square root over `RCLike 𝕜`**: `ContinuousLinearMap.posSqrt`, wrapping `CFC.sqrt`
   via `ContinuousLinearMap.realAlgebra`, together with its full uniqueness, norm, conjugation,
   kernel, and range API.
4. **Commuting isometries and block-compression defect equivalence**: the He–Qin–Yang criterion
   showing that a commuting pair of isometries satisfying the two-variable Brehmer positivity
   inequality doubly commutes, and the equivalence between `(1 - C₁† C₁)(1 - C₂† C₂) = 0` for
   compressions of doubly commuting isometries to a co-invariant subspace `Q` and doubly
   commuting of their restrictions to `Qᗮ`.

## Main declarations

* `ContinuousLinearMap.IsPositive.re_inner_sq_le_mul`: positive-operator Cauchy–Schwarz.
* `ContinuousLinearMap.IsPositive.norm_apply_sq_le_mul_re_inner`: quadratic norm control
  `‖B x‖² ≤ C · re ⟪B x, x⟫`.
* `ContinuousLinearMap.IsPositive.opNorm_le_of_re_inner_le`: operator-norm bound `‖B‖ ≤ C`.
* `ContinuousLinearMap.isSelfAdjoint_of_tendsto_pointwise`,
  `ContinuousLinearMap.isPositive_of_tendsto_pointwise`,
  `ContinuousLinearMap.le_of_tendsto_pointwise`: SOT stability of self-adjointness, positivity,
  and the Loewner order.
* `ContinuousLinearMap.exists_sotLimit_of_monotone_bddAbove`,
  `ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow`: Vigier's theorem for monotone and
  antitone nets.
* `ContinuousLinearMap.exists_hasSum_of_nonneg_finset_sum_le`: strong summability of positive
  operator families with bounded finite partial sums.
* `ContinuousLinearMap.tendsto_apply_zero_of_dense_re_inner_tendsto`: strong convergence to zero
  from dense quadratic-form convergence.
* `ContinuousLinearMap.posSqrt`: the positive square root of a bounded operator on a Hilbert space
  over `RCLike 𝕜`, with API (`posSqrt_eq_sqrt`, `posSqrt_nonneg`, `isPositive_posSqrt`,
  `isSelfAdjoint_posSqrt`, `adjoint_posSqrt`, `posSqrt_comp_posSqrt`, `posSqrt_posSqrt_apply`,
  `norm_posSqrt_apply_sq`, `eq_posSqrt_iff`, `posSqrt_zero`, `posSqrt_one`,
  `posSqrt_of_isStarProjection`, `posSqrt_conj`, `ker_posSqrt`,
  `topologicalClosure_range_posSqrt`).
* `ContinuousLinearMap.commute_adjoint_of_isometry_of_brehmer_pair`: He–Qin–Yang lemma.
* `ContinuousLinearMap.one_sub_compression_mul_eq_zero_iff_commute_adjoint_restrict`: equivalence
  between vanishing defect product on `Q` and doubly commuting restrictions on `Qᗮ`.

## References

* Antonello Tamburrino, Antonio Corbo Esposito, Gianpaolo Piscitelli, *Monotonicity of the
  Laplace Transform for dissipative systems: Magnetic Induction Tomography*, arXiv:2505.08959
  (2025) (source licensed under CC0 1.0).
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct

namespace ContinuousLinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section PositiveQuadratic

/-- **Cauchy–Schwarz inequality for positive operators.** If `B` is positive, then
`(re ⟪B x, y⟫)² ≤ re ⟪B x, x⟫ · re ⟪B y, y⟫` for all `x, y : H`. -/
theorem IsPositive.re_inner_sq_le_mul {B : H →L[𝕜] H} (hB : B.IsPositive) (x y : H) :
    (RCLike.re ⟪B x, y⟫_𝕜) ^ 2 ≤ RCLike.re ⟪B x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜 := by
  have hsym : RCLike.re ⟪B y, x⟫_𝕜 = RCLike.re ⟪B x, y⟫_𝕜 := by
    rw [hB.inner_left_eq_inner_right y x, ← inner_conj_symm, RCLike.conj_re]
  have hquad (t : ℝ) : 0 ≤ RCLike.re ⟪B y, y⟫_𝕜 * (t * t) +
      2 * RCLike.re ⟪B x, y⟫_𝕜 * t + RCLike.re ⟪B x, x⟫_𝕜 := by
    have h0 := hB.re_inner_nonneg_left (x + (t : 𝕜) • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul, hsym] at h0
    nlinarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  nlinarith

/-- If a positive operator `B` satisfies `re ⟪B y, y⟫ ≤ C · ‖y‖²` for all `y`, then
`‖B x‖² ≤ C · re ⟪B x, x⟫` for every `x`. -/
theorem IsPositive.norm_apply_sq_le_mul_re_inner {B : H →L[𝕜] H} (hB : B.IsPositive) {C : ℝ}
    (hC : ∀ y, RCLike.re ⟪B y, y⟫_𝕜 ≤ C * ‖y‖ ^ 2) (x : H) :
    ‖B x‖ ^ 2 ≤ C * RCLike.re ⟪B x, x⟫_𝕜 := by
  by_cases hBx : B x = 0
  · simp [hBx]
  · have hpos : 0 < ‖B x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hBx)
    have hcs := hB.re_inner_sq_le_mul x (B x)
    rw [← norm_sq_eq_re_inner (𝕜 := 𝕜)] at hcs
    have h1 : (‖B x‖ ^ 2) ^ 2 ≤ RCLike.re ⟪B x, x⟫_𝕜 * (C * ‖B x‖ ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hC (B x)) (hB.re_inner_nonneg_left x))
    nlinarith

/-- If a positive operator `B` satisfies `0 ≤ C` and `re ⟪B y, y⟫ ≤ C · ‖y‖²` for all `y`, then
`‖B‖ ≤ C`. -/
theorem IsPositive.opNorm_le_of_re_inner_le {B : H →L[𝕜] H} (hB : B.IsPositive) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ y, RCLike.re ⟪B y, y⟫_𝕜 ≤ C * ‖y‖ ^ 2) : ‖B‖ ≤ C := by
  refine B.opNorm_le_bound hC0 fun x ↦ ?_
  have h1 : ‖B x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    calc ‖B x‖ ^ 2 ≤ C * RCLike.re ⟪B x, x⟫_𝕜 := hB.norm_apply_sq_le_mul_re_inner hC x
      _ ≤ C * (C * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hC x) hC0
      _ = (C * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp h1

private lemma re_inner_le_of_le {A B : H →L[𝕜] H} (h : A ≤ B) (x : H) :
    RCLike.re ⟪A x, x⟫_𝕜 ≤ RCLike.re ⟪B x, x⟫_𝕜 := by
  have hpos : 0 ≤ RCLike.re ⟪(B - A) x, x⟫_𝕜 := h.re_inner_nonneg_left x
  simp only [sub_apply, inner_sub_left, map_sub] at hpos
  linarith

private lemma re_inner_le_opNorm_mul_sq (T : H →L[𝕜] H) (x : H) :
    RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖T‖ * ‖x‖ ^ 2 := by
  calc RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖T x‖ * ‖x‖ := re_inner_le_norm (T x) x
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

end PositiveQuadratic

section SOTStability

variable [CompleteSpace H]

/-- Pointwise (SOT) limits preserve self-adjointness of bounded operators. -/
theorem isSelfAdjoint_of_tendsto_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → H →L[𝕜] H} {L : H →L[𝕜] H}
    (hsa : ∀ᶠ i in l, IsSelfAdjoint (A i))
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (L x))) : IsSelfAdjoint L := by
  refine isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  exact tendsto_nhds_unique
    (((hlim x).inner tendsto_const_nhds).congr'
      (hsa.mono fun i hi ↦ isSelfAdjoint_iff_isSymmetric.mp hi x y))
    (tendsto_const_nhds.inner (hlim y))

/-- Pointwise (SOT) limits preserve positivity of bounded operators. -/
theorem isPositive_of_tendsto_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → H →L[𝕜] H} {L : H →L[𝕜] H}
    (hpos : ∀ᶠ i in l, (A i).IsPositive)
    (hlim : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (L x))) : L.IsPositive := by
  refine isPositive_def'.mpr ⟨isSelfAdjoint_of_tendsto_pointwise
    (hpos.mono fun _ hi ↦ hi.isSelfAdjoint) hlim, fun x ↦ ?_⟩
  have hre : Tendsto (fun i ↦ RCLike.re ⟪A i x, x⟫_𝕜) l (𝓝 (RCLike.re ⟪L x, x⟫_𝕜)) :=
    (RCLike.reCLM.continuous.tendsto _).comp ((hlim x).inner tendsto_const_nhds)
  exact ge_of_tendsto hre (hpos.mono fun _ hi ↦ hi.re_inner_nonneg_left x)

/-- Pointwise (SOT) limits preserve the Loewner order. -/
theorem le_of_tendsto_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {A B : ι → H →L[𝕜] H} {L M : H →L[𝕜] H}
    (hle : ∀ᶠ i in l, A i ≤ B i)
    (hA : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (L x)))
    (hB : ∀ x, Tendsto (fun i ↦ B i x) l (𝓝 (M x))) : L ≤ M := by
  rw [le_def]
  exact isPositive_of_tendsto_pointwise hle fun x ↦ by
    simpa only [sub_apply] using (hB x).sub (hA x)

end SOTStability

section Vigier

variable [CompleteSpace H]

/-- **Vigier's theorem (monotone case, general upper bound).** Every monotone net of bounded
operators on a Hilbert space bounded above in the Loewner order converges in the strong operator
topology to a bounded operator `L` satisfying `A i ≤ L ≤ B` for all `i`. -/
private theorem exists_sotLimit_of_monotone_bddAbove_aux {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {A : ι → H →L[𝕜] H} {B : H →L[𝕜] H}
    (hmono : Monotone A) (hbdd : ∀ i, A i ≤ B) :
    ∃ L : H →L[𝕜] H,
      (∀ x, Tendsto (fun i ↦ A i x) atTop (𝓝 (L x))) ∧
      (∀ i, A i ≤ L) ∧ L ≤ B := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set M : ℝ := ‖B - A i₀‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hdiff_bound : ∀ {i j : ι}, i₀ ≤ i → i ≤ j →
      ∀ y, RCLike.re ⟪(A j - A i) y, y⟫_𝕜 ≤ M * ‖y‖ ^ 2 := fun {i j} hi₀ hij y ↦ by
    have hle : A j - A i ≤ B - A i₀ := sub_le_sub (hbdd j) (hmono hi₀)
    exact (re_inner_le_of_le hle y).trans (re_inner_le_opNorm_mul_sq (B - A i₀) y)
  have hquad_conv : ∀ x : H, ∃ r : ℝ,
      Tendsto (fun i ↦ RCLike.re ⟪A i x, x⟫_𝕜) atTop (𝓝 r) := fun x ↦ by
    have hm : Monotone fun i ↦ RCLike.re ⟪A i x, x⟫_𝕜 :=
      fun _ _ hij ↦ re_inner_le_of_le (hmono hij) x
    have hb : BddAbove (Set.range fun i ↦ RCLike.re ⟪A i x, x⟫_𝕜) :=
      ⟨RCLike.re ⟪B x, x⟫_𝕜, by rintro _ ⟨i, rfl⟩; exact re_inner_le_of_le (hbdd i) x⟩
    exact ⟨⨆ i, RCLike.re ⟪A i x, x⟫_𝕜, tendsto_atTop_ciSup hm hb⟩
  have hpointwise : ∀ x : H, ∃ y : H, Tendsto (fun i ↦ A i x) atTop (𝓝 y) := fun x ↦ by
    obtain ⟨r, hr⟩ := hquad_conv x
    refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
    set δ : ℝ := (ε / 2) ^ 2 / (2 * (M + 1))
    have hδ : 0 < δ := by positivity
    have hev : ∀ᶠ i in atTop, dist (RCLike.re ⟪A i x, x⟫_𝕜) r < δ :=
      hr.eventually (Metric.ball_mem_nhds r hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨k₀, hk₀_i₀, hk₀_N⟩ := exists_ge_ge i₀ N
    refine ⟨(fun i ↦ A i x) '' Set.Ici k₀,
      Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨k₀, fun i hi ↦ ⟨i, hi, rfl⟩⟩), ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hstep : ∀ {p q : ι}, k₀ ≤ p → p ≤ q → dist (A q x) (A p x) < ε / 2 := by
      intro p q hp hpq
      have hpos : (A q - A p).IsPositive := hmono hpq
      have hnorm_sq : ‖A q x - A p x‖ ^ 2 ≤
          M * (RCLike.re ⟪A q x, x⟫_𝕜 - RCLike.re ⟪A p x, x⟫_𝕜) := by
        have h := hpos.norm_apply_sq_le_mul_re_inner (hdiff_bound (hk₀_i₀.trans hp) hpq) x
        simpa only [sub_apply, inner_sub_left, map_sub] using h
      have hgap : RCLike.re ⟪A q x, x⟫_𝕜 - RCLike.re ⟪A p x, x⟫_𝕜 < 2 * δ := by
        have h1 := hN q (hk₀_N.trans (hp.trans hpq))
        have h2 := hN p (hk₀_N.trans hp)
        rw [Real.dist_eq] at h1 h2
        linarith [abs_lt.mp h1, abs_lt.mp h2]
      have hlt : ‖A q x - A p x‖ ^ 2 < (ε / 2) ^ 2 := by
        calc ‖A q x - A p x‖ ^ 2
            ≤ M * (RCLike.re ⟪A q x, x⟫_𝕜 - RCLike.re ⟪A p x, x⟫_𝕜) := hnorm_sq
          _ ≤ (M + 1) * (RCLike.re ⟪A q x, x⟫_𝕜 - RCLike.re ⟪A p x, x⟫_𝕜) := by
              have hnonneg : 0 ≤ RCLike.re ⟪A q x, x⟫_𝕜 - RCLike.re ⟪A p x, x⟫_𝕜 :=
                sub_nonneg.mpr (re_inner_le_of_le (hmono hpq) x)
              nlinarith
          _ < (M + 1) * (2 * δ) := mul_lt_mul_of_pos_left hgap (by positivity)
          _ = (ε / 2) ^ 2 := by
              dsimp only [δ]
              field_simp
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hlt
    calc dist (A i x) (A j x) ≤ dist (A i x) (A k x) + dist (A k x) (A j x) := dist_triangle _ _ _
      _ = dist (A k x) (A i x) + dist (A k x) (A j x) := by rw [dist_comm (A i x)]
      _ < ε / 2 + ε / 2 := add_lt_add (hstep hi hik) (hstep hj hjk)
      _ = ε := add_halves ε
  choose f hf using hpointwise
  have hnorm_bound : ∀ i, i₀ ≤ i → ‖A i‖ ≤ ‖A i₀‖ + M := fun i hi ↦ by
    have hdiff_norm : ‖A i - A i₀‖ ≤ M :=
      (hmono hi).opNorm_le_of_re_inner_le hM0 (hdiff_bound le_rfl hi)
    calc ‖A i‖ = ‖A i₀ + (A i - A i₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A i₀‖ + ‖A i - A i₀‖ := norm_add_le _ _
      _ ≤ ‖A i₀‖ + M := add_le_add_right hdiff_norm _
  let Llin : H →ₗ[𝕜] H :=
    { toFun := f
      map_add' := fun x y ↦ tendsto_nhds_unique (by simpa only [map_add] using hf (x + y))
        ((hf x).add (hf y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (by simpa only [map_smul] using hf (c • x))
        ((hf x).const_smul c) }
  let L : H →L[𝕜] H := Llin.mkContinuous (‖A i₀‖ + M) fun x ↦ by
    refine le_of_tendsto (hf x).norm ?_
    filter_upwards [Filter.eventually_ge_atTop i₀] with i hi
    exact (A i).le_of_opNorm_le (hnorm_bound i hi) x
  have hL : ∀ x, Tendsto (fun i ↦ A i x) atTop (𝓝 (L x)) := hf
  have hAi_le_L : ∀ i, A i ≤ L := fun i ↦
    le_of_tendsto_pointwise (Filter.eventually_ge_atTop i |>.mono fun _ hj ↦ hmono hj)
      (fun _ ↦ tendsto_const_nhds) hL
  have hL_le_B : L ≤ B :=
    le_of_tendsto_pointwise (Filter.Eventually.of_forall hbdd) hL (fun _ ↦ tendsto_const_nhds)
  exact ⟨L, hL, hAi_le_L, hL_le_B⟩

/-- **Vigier's theorem (monotone case).** Every monotone net of bounded operators on a Hilbert
space bounded above by a self-adjoint operator `B` converges in the strong operator topology to a
self-adjoint operator `L` satisfying `A i ≤ L ≤ B` for all `i`. -/
theorem exists_sotLimit_of_monotone_bddAbove {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {A : ι → H →L[𝕜] H} {B : H →L[𝕜] H}
    (hB : IsSelfAdjoint B) (hmono : Monotone A) (hbdd : ∀ i, A i ≤ B) :
    ∃ L : H →L[𝕜] H, IsSelfAdjoint L ∧
      (∀ x, Tendsto (fun i ↦ A i x) atTop (𝓝 (L x))) ∧
      (∀ i, A i ≤ L) ∧ L ≤ B := by
  obtain ⟨L, hL, hAi, hLB⟩ := exists_sotLimit_of_monotone_bddAbove_aux hmono hbdd
  have hsaL : IsSelfAdjoint L := by
    have hsub : IsSelfAdjoint (B - L) := (le_def.mp hLB).isSelfAdjoint
    simpa only [sub_sub_cancel] using hB.sub hsub
  exact ⟨L, hsaL, hL, hAi, hLB⟩

/-- **Vigier's theorem (antitone case).** Every antitone net of bounded operators on a Hilbert
space bounded below by a self-adjoint operator `B` converges in the strong operator topology to a
self-adjoint operator `L` satisfying `B ≤ L ≤ A i` for all `i`. -/
theorem exists_sotLimit_of_antitone_bddBelow {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {A : ι → H →L[𝕜] H} {B : H →L[𝕜] H}
    (hB : IsSelfAdjoint B) (hanti : Antitone A) (hbdd : ∀ i, B ≤ A i) :
    ∃ L : H →L[𝕜] H, IsSelfAdjoint L ∧
      (∀ x, Tendsto (fun i ↦ A i x) atTop (𝓝 (L x))) ∧
      (∀ i, L ≤ A i) ∧ B ≤ L := by
  have hmono : Monotone (fun i ↦ -A i) := fun _ _ hij ↦ neg_le_neg (hanti hij)
  have hbdd' : ∀ i, -A i ≤ -B := fun i ↦ neg_le_neg (hbdd i)
  obtain ⟨M, hMsa, hMlim, hAM, hMB⟩ :=
    exists_sotLimit_of_monotone_bddAbove hB.neg hmono hbdd'
  refine ⟨-M, hMsa.neg, fun x ↦ ?_, fun i ↦ neg_le.mp (hAM i), le_neg.mp hMB⟩
  simpa only [neg_apply, neg_neg] using (hMlim x).neg

/-- Every family of positive operators on a Hilbert space whose finite partial sums are bounded
above in the Loewner order by a self-adjoint operator `B` is strongly summable to a positive
operator `S ≤ B`. -/
theorem exists_hasSum_of_nonneg_finset_sum_le {α : Type*} {A : α → H →L[𝕜] H} {B : H →L[𝕜] H}
    (hB : IsSelfAdjoint B) (hpos : ∀ a, 0 ≤ A a) (hbdd : ∀ s : Finset α, ∑ a ∈ s, A a ≤ B) :
    ∃ S : H →L[𝕜] H, 0 ≤ S ∧ S ≤ B ∧ ∀ x, HasSum (fun a ↦ A a x) (S x) := by
  have hmono : Monotone (fun s : Finset α ↦ ∑ a ∈ s, A a) := fun s t hst ↦
    Finset.sum_le_sum_of_subset_of_nonneg hst fun a _ _ ↦ hpos a
  obtain ⟨S, -, hlim, hle, hSB⟩ := exists_sotLimit_of_monotone_bddAbove hB hmono hbdd
  have h0S : 0 ≤ S := by simpa using hle ∅
  refine ⟨S, h0S, hSB, fun x ↦ ?_⟩
  rw [HasSum, SummationFilter.unconditional_filter]
  exact (hlim x).congr fun s ↦ by simp only [sum_apply]

end Vigier

/-- If `0 ≤ A n ≤ 1` for all `n` and `re ⟪A n h, h⟫ → 0` for all `h` in a dense set `F`, then
`A n x → 0` in norm for every `x : H`. -/
theorem tendsto_apply_zero_of_dense_re_inner_tendsto {A : ℕ → H →L[𝕜] H}
    (hpos : ∀ n, 0 ≤ A n) (hle : ∀ n, A n ≤ 1) {F : Set H} (hF : Dense F)
    (hlim : ∀ h ∈ F, Tendsto (fun n ↦ RCLike.re ⟪A n h, h⟫_𝕜) atTop (𝓝 0)) (x : H) :
    Tendsto (fun n ↦ A n x) atTop (𝓝 0) := by
  have hre_le : ∀ n y, RCLike.re ⟪A n y, y⟫_𝕜 ≤ 1 * ‖y‖ ^ 2 := fun n y ↦ by
    have h := re_inner_le_of_le (hle n) y
    simpa only [one_apply_eq_self, inner_self_eq_norm_sq, one_mul] using h
  have hnorm_le : ∀ n, ‖A n‖ ≤ 1 := fun n ↦
    (nonneg_iff_isPositive.mp (hpos n)).opNorm_le_of_re_inner_le zero_le_one (hre_le n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨h, hxh, hhF⟩ := Metric.dense_iff.mp hF x (ε / 2) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hxh
  have hAh : Tendsto (fun n ↦ A n h) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ Real.sqrt (RCLike.re ⟪A n h, h⟫_𝕜)) (fun n ↦ ?_) ?_
    · have hsq : ‖A n h‖ ^ 2 ≤ RCLike.re ⟪A n h, h⟫_𝕜 := by
        simpa only [one_mul] using
          (nonneg_iff_isPositive.mp (hpos n)).norm_apply_sq_le_mul_re_inner (hre_le n) h
      exact (Real.le_sqrt (norm_nonneg _)
        ((nonneg_iff_isPositive.mp (hpos n)).re_inner_nonneg_left h)).mpr hsq
    · have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hlim h hhF)
      simpa only [Function.comp_def, Real.sqrt_zero] using hsqrt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hAh (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hnh : ‖A n h‖ < ε / 2 := by simpa only [dist_zero_right] using hN n hn
  calc ‖A n x‖ = ‖A n (x - h) + A n h‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖A n (x - h)‖ + ‖A n h‖ := norm_add_le _ _
    _ ≤ ‖x - h‖ + ‖A n h‖ := by
        gcongr
        simpa only [one_mul] using (A n).le_of_opNorm_le (hnorm_le n) (x - h)
    _ < ε / 2 + ε / 2 := add_lt_add hxh hnh
    _ = ε := add_halves ε

section PositiveSqrt

variable [CompleteSpace H]

section RealAlgebra

attribute [local instance] realAlgebra realIsScalarTower

/-- The **positive square root** `√T` of a bounded operator `T` on a Hilbert space over
`RCLike 𝕜`, defined via the continuous functional calculus using `ContinuousLinearMap.realAlgebra`.
For non-positive `T`, `CFC.sqrt T` defaults to `0`; for `0 ≤ T`, `T.posSqrt` is the unique
positive operator with `T.posSqrt ∘L T.posSqrt = T`. -/
noncomputable def posSqrt (T : H →L[𝕜] H) : H →L[𝕜] H :=
  CFC.sqrt T

/-- `T.posSqrt` is nonnegative in the Loewner order. -/
theorem posSqrt_nonneg (T : H →L[𝕜] H) : 0 ≤ T.posSqrt :=
  CFC.sqrt_nonneg T

/-- For a positive operator `T`, the square of `T.posSqrt` equals `T`. -/
@[simp]
theorem posSqrt_comp_posSqrt {T : H →L[𝕜] H} (hT : 0 ≤ T) :
    T.posSqrt ∘L T.posSqrt = T :=
  CFC.sqrt_mul_sqrt_self T hT

/-- Pointwise evaluation of `T.posSqrt ∘L T.posSqrt = T` for a positive operator `T`. -/
@[simp]
theorem posSqrt_posSqrt_apply {T : H →L[𝕜] H} (hT : 0 ≤ T) (x : H) :
    T.posSqrt (T.posSqrt x) = T x :=
  congr($(posSqrt_comp_posSqrt hT) x)

/-- **Uniqueness of the positive square root.** For `0 ≤ T`, `S = T.posSqrt` if and only if
`0 ≤ S` and `S ∘L S = T`. -/
theorem eq_posSqrt_iff {T S : H →L[𝕜] H} (hT : 0 ≤ T) :
    S = T.posSqrt ↔ 0 ≤ S ∧ S ∘L S = T := by
  refine ⟨?_, fun ⟨hS, hsq⟩ ↦ (CFC.sqrt_unique hsq hS).symm⟩
  rintro rfl
  exact ⟨posSqrt_nonneg T, posSqrt_comp_posSqrt hT⟩

end RealAlgebra

/-- `T.posSqrt` coincides with `CFC.sqrt T` for any compatible real algebra structure on
`H →L[𝕜] H`. -/
theorem posSqrt_eq_sqrt [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {T : H →L[𝕜] H} (hT : 0 ≤ T) : T.posSqrt = CFC.sqrt T :=
  (CFC.sqrt_unique (posSqrt_comp_posSqrt hT) (posSqrt_nonneg T)).symm

/-- `T.posSqrt` is positive. -/
theorem isPositive_posSqrt (T : H →L[𝕜] H) : T.posSqrt.IsPositive :=
  nonneg_iff_isPositive.mp (posSqrt_nonneg T)

/-- `T.posSqrt` is self-adjoint. -/
theorem isSelfAdjoint_posSqrt (T : H →L[𝕜] H) : IsSelfAdjoint T.posSqrt :=
  (isPositive_posSqrt T).isSelfAdjoint

/-- `T.posSqrt` is its own adjoint. -/
@[simp]
theorem adjoint_posSqrt (T : H →L[𝕜] H) : T.posSqrt† = T.posSqrt :=
  (isSelfAdjoint_posSqrt T).adjoint_eq

/-- For a positive operator `T`, `‖T.posSqrt x‖² = re ⟪T x, x⟫` for every `x : H`. -/
theorem norm_posSqrt_apply_sq {T : H →L[𝕜] H} (hT : 0 ≤ T) (x : H) :
    ‖T.posSqrt x‖ ^ 2 = RCLike.re ⟪T x, x⟫_𝕜 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner 𝕜 H,
    ← (isPositive_posSqrt T).inner_left_eq_inner_right, posSqrt_posSqrt_apply hT]

/-- The positive square root of `0` is `0`. -/
@[simp]
theorem posSqrt_zero : (0 : H →L[𝕜] H).posSqrt = 0 :=
  ((eq_posSqrt_iff (le_refl 0)).mpr ⟨le_refl 0, by simp⟩).symm

/-- The positive square root of `1` is `1`. -/
@[simp]
theorem posSqrt_one : (1 : H →L[𝕜] H).posSqrt = 1 :=
  ((eq_posSqrt_iff (nonneg_iff_isPositive.mpr isPositive_one)).mpr
    ⟨nonneg_iff_isPositive.mpr isPositive_one, by ext x; simp⟩).symm

/-- Every orthogonal projection is its own positive square root. -/
theorem posSqrt_of_isStarProjection {P : H →L[𝕜] H} (hP : IsStarProjection P) :
    P.posSqrt = P := by
  have hP0 : 0 ≤ P := nonneg_iff_isPositive.mpr (IsPositive.of_isStarProjection hP)
  exact ((eq_posSqrt_iff hP0).mpr ⟨hP0, hP.isIdempotentElem.eq⟩).symm

/-- The positive square root commutes with conjugation by a linear isometric equivalence. -/
theorem posSqrt_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {T : H →L[𝕜] H} (hT : 0 ≤ T) :
    ((e : H →L[𝕜] H') ∘L T ∘L (e.symm : H' →L[𝕜] H)).posSqrt =
      (e : H →L[𝕜] H') ∘L T.posSqrt ∘L (e.symm : H' →L[𝕜] H) := by
  have hconj_pos : 0 ≤ (e : H →L[𝕜] H') ∘L T ∘L (e.symm : H' →L[𝕜] H) := by
    rw [nonneg_iff_isPositive]
    simpa only [LinearIsometryEquiv.adjoint_eq_symm] using
      (nonneg_iff_isPositive.mp hT).conj_adjoint (e : H →L[𝕜] H')
  refine ((eq_posSqrt_iff hconj_pos).mpr ⟨?_, ?_⟩).symm
  · rw [nonneg_iff_isPositive]
    simpa only [LinearIsometryEquiv.adjoint_eq_symm] using
      (isPositive_posSqrt T).conj_adjoint (e : H →L[𝕜] H')
  · ext x
    simp [posSqrt_posSqrt_apply hT]

/-- For a positive operator `T`, `ker (T.posSqrt) = ker T`. -/
@[simp]
theorem ker_posSqrt {T : H →L[𝕜] H} (hT : 0 ≤ T) : T.posSqrt.ker = T.ker := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe]
  constructor
  · intro hx
    rw [← posSqrt_posSqrt_apply hT, hx, map_zero]
  · intro hx
    have hsq : ‖T.posSqrt x‖ ^ 2 = 0 := by
      rw [norm_posSqrt_apply_sq hT, hx, inner_zero_left, map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- For a positive operator `T`, the closure of `range (T.posSqrt)` equals `(ker T)ᗮ`. -/
@[simp]
theorem topologicalClosure_range_posSqrt {T : H →L[𝕜] H} (hT : 0 ≤ T) :
    T.posSqrt.range.topologicalClosure = T.kerᗮ := by
  rw [← adjoint_posSqrt T, ← orthogonal_ker, ker_posSqrt hT]

end PositiveSqrt

section DoublyCommuting

variable [CompleteSpace H]

/-- **He–Qin–Yang commuting isometries lemma.** If `R₁` is an isometry commuting with a bounded
operator `R₂` on a Hilbert space and the pair satisfies the two-variable Brehmer positivity
inequality `0 ≤ 1 - R₁ R₁† - R₂ R₂† + (R₁ R₂)(R₁ R₂)†`, then `R₂† R₁ = R₁ R₂†`. In particular,
this applies to any commuting pair of isometries satisfying the two-variable Brehmer inequality. -/
theorem commute_adjoint_of_isometry_of_brehmer_pair {R₁ R₂ : H →L[𝕜] H}
    (hR₁ : Isometry R₁) (hcomm : R₁ ∘L R₂ = R₂ ∘L R₁)
    (hbrehmer : 0 ≤ 1 - R₁ ∘L R₁† - R₂ ∘L R₂† + (R₁ ∘L R₂) ∘L (R₁ ∘L R₂)†) :
    R₂† ∘L R₁ = R₁ ∘L R₂† := by
  have h11 : R₁† ∘L R₁ = 1 := (isometry_iff_adjoint_comp_self R₁).mp hR₁
  have hcomm_adj : R₂† ∘L R₁† = R₁† ∘L R₂† := by
    rw [← adjoint_comp, hcomm, adjoint_comp]
  have hid_l : ∀ T : H →L[𝕜] H, (1 : H →L[𝕜] H) ∘L T = T := fun T ↦ by ext x; simp
  have hid_r : ∀ T : H →L[𝕜] H, T ∘L (1 : H →L[𝕜] H) = T := fun T ↦ by ext x; simp
  -- Define `D = R₂† R₁ - R₁ R₂†`. Conjugating the Brehmer operator by `R₁` yields `-(D† D) ≥ 0`.
  set D : H →L[𝕜] H := R₂† ∘L R₁ - R₁ ∘L R₂†
  have hconj : 0 ≤ R₁† ∘L (1 - R₁ ∘L R₁† - R₂ ∘L R₂† + (R₁ ∘L R₂) ∘L (R₁ ∘L R₂)†) ∘L R₁ :=
    nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hbrehmer).adjoint_conj R₁)
  have hexpand : R₁† ∘L (1 - R₁ ∘L R₁† - R₂ ∘L R₂† + (R₁ ∘L R₂) ∘L (R₁ ∘L R₂)†) ∘L R₁ =
      -(D† ∘L D) := by
    have hDadj : D† = R₁† ∘L R₂ - R₂ ∘L R₁† := by
      simp only [D, map_sub, adjoint_comp, adjoint_adjoint]
    have hterm1 : R₁† ∘L (1 : H →L[𝕜] H) ∘L R₁ = 1 := by rw [hid_l, h11]
    have hterm2 : R₁† ∘L (R₁ ∘L R₁†) ∘L R₁ = 1 := by
      calc R₁† ∘L (R₁ ∘L R₁†) ∘L R₁ = (R₁† ∘L R₁) ∘L (R₁† ∘L R₁) := by simp only [comp_assoc]
        _ = 1 := by rw [h11, hid_l]
    have hterm4 : R₁† ∘L ((R₁ ∘L R₂) ∘L (R₁ ∘L R₂)†) ∘L R₁ = R₂ ∘L R₂† := by
      rw [adjoint_comp]
      calc R₁† ∘L ((R₁ ∘L R₂) ∘L (R₂† ∘L R₁†)) ∘L R₁
          = (R₁† ∘L R₁) ∘L R₂ ∘L R₂† ∘L (R₁† ∘L R₁) := by simp only [comp_assoc]
        _ = R₂ ∘L R₂† := by rw [h11, hid_l, hid_r]
    have hDD : D† ∘L D = R₁† ∘L R₂ ∘L R₂† ∘L R₁ - R₂ ∘L R₂† := by
      rw [hDadj]
      have h1 : (R₁† ∘L R₂) ∘L (R₂† ∘L R₁) = R₁† ∘L R₂ ∘L R₂† ∘L R₁ := by
        simp only [comp_assoc]
      have h2 : (R₁† ∘L R₂) ∘L (R₁ ∘L R₂†) = R₂ ∘L R₂† := by
        calc (R₁† ∘L R₂) ∘L (R₁ ∘L R₂†)
            = R₁† ∘L (R₂ ∘L R₁) ∘L R₂† := by simp only [comp_assoc]
          _ = R₁† ∘L (R₁ ∘L R₂) ∘L R₂† := by rw [← hcomm]
          _ = (R₁† ∘L R₁) ∘L R₂ ∘L R₂† := by simp only [comp_assoc]
          _ = R₂ ∘L R₂† := by rw [h11, hid_l]
      have h3 : (R₂ ∘L R₁†) ∘L (R₂† ∘L R₁) = R₂ ∘L R₂† := by
        calc (R₂ ∘L R₁†) ∘L (R₂† ∘L R₁)
            = R₂ ∘L (R₁† ∘L R₂†) ∘L R₁ := by simp only [comp_assoc]
          _ = R₂ ∘L (R₂† ∘L R₁†) ∘L R₁ := by rw [← hcomm_adj]
          _ = R₂ ∘L R₂† ∘L (R₁† ∘L R₁) := by simp only [comp_assoc]
          _ = R₂ ∘L R₂† := by rw [h11, hid_r]
      have h4 : (R₂ ∘L R₁†) ∘L (R₁ ∘L R₂†) = R₂ ∘L R₂† := by
        calc (R₂ ∘L R₁†) ∘L (R₁ ∘L R₂†)
            = R₂ ∘L (R₁† ∘L R₁) ∘L R₂† := by simp only [comp_assoc]
          _ = R₂ ∘L R₂† := by rw [h11, hid_l]
      rw [sub_comp, comp_sub, comp_sub, h1, h2, h3, h4]
      abel
    rw [add_comp, sub_comp, sub_comp, comp_add, comp_sub, comp_sub, hterm1, hterm2, hterm4, hDD]
    simp only [comp_assoc]
    abel
  rw [hexpand] at hconj
  have hDD_le : D† ∘L D ≤ 0 := neg_nonneg.mp hconj
  have hDD_ge : 0 ≤ D† ∘L D := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self D)
  have hDD_zero : D† ∘L D = 0 := le_antisymm hDD_le hDD_ge
  exact sub_eq_zero.mp (adjoint_comp_self_eq_zero_iff.mp hDD_zero)

private lemma compression_adjoint_comp_self_eq {V : H →L[𝕜] H} (hV : Isometry V)
    {Q : Submodule 𝕜 H} [CompleteSpace Q] (x y : Q) :
    ⟪(1 - (V.compression Q.subtypeL)† ∘L V.compression Q.subtypeL) x, y⟫_𝕜 =
      ⟪Qᗮ.starProjection (V x), Qᗮ.starProjection (V y)⟫_𝕜 := by
  have hVV : V† ∘L V = 1 := (isometry_iff_adjoint_comp_self V).mp hV
  have hinnerV : ⟪V x, V y⟫_𝕜 = ⟪(x : H), y⟫_𝕜 := by
    rw [← adjoint_inner_left V, ← comp_apply, hVV, one_apply_eq_self]
  have hC : ⟪(V.compression Q.subtypeL) x, (V.compression Q.subtypeL) y⟫_𝕜 =
      ⟪Q.starProjection (V x), Q.starProjection (V y)⟫_𝕜 := by
    simp only [compression_apply, Submodule.adjoint_subtypeL, Submodule.subtypeL_apply,
      Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
  have hsplit : ⟪V x, V y⟫_𝕜 =
      ⟪Q.starProjection (V x), Q.starProjection (V y)⟫_𝕜 +
      ⟪Qᗮ.starProjection (V x), Qᗮ.starProjection (V y)⟫_𝕜 := by
    conv_lhs =>
      rw [← Q.starProjection_add_starProjection_orthogonal (V x),
        ← Q.starProjection_add_starProjection_orthogonal (V y)]
    rw [inner_add_left, inner_add_right, inner_add_right]
    have h1 : ⟪Q.starProjection (V x), Qᗮ.starProjection (V y)⟫_𝕜 = 0 := by
      rw [inner_eq_zero_symm]
      exact (Submodule.mem_orthogonal' Q _).mp (Qᗮ.starProjection_apply_mem _) _
        (Q.starProjection_apply_mem _)
    have h2 : ⟪Qᗮ.starProjection (V x), Q.starProjection (V y)⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' Q _).mp (Qᗮ.starProjection_apply_mem _) _
        (Q.starProjection_apply_mem _)
    rw [h1, h2, add_zero, zero_add]
  simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, adjoint_inner_left]
  rw [Submodule.coe_inner, hC, ← hinnerV, hsplit, add_sub_cancel_left]

/-- **Block-matrix doubly-commuting vs. compression-defect equivalence.** Let `V₁, V₂` be doubly
commuting isometries on a Hilbert space `H` and let `Q ≤ H` be a closed subspace whose orthogonal
complement `Qᗮ` is invariant under `V₁` and `V₂` (equivalently, `Q` is invariant under `V₁†` and
`V₂†`). Writing `Cᵢ = Vᵢ.compression Q.subtypeL` and `Rᵢ = Vᵢ.restrict hSᵢ` on `Qᗮ`, the defect
product `(1 - C₁† C₁)(1 - C₂† C₂)` vanishes if and only if `R₁` and `R₂` doubly commute:
`R₂† R₁ = R₁ R₂†`. -/
theorem one_sub_compression_mul_eq_zero_iff_commute_adjoint_restrict
    {V₁ V₂ : H →L[𝕜] H} (hV₁ : Isometry V₁) (hV₂ : Isometry V₂)
    (hdc : V₂† ∘L V₁ = V₁ ∘L V₂†)
    {Q : Submodule 𝕜 H} [CompleteSpace Q]
    (hS₁ : ∀ x ∈ Qᗮ, V₁ x ∈ Qᗮ) (hS₂ : ∀ x ∈ Qᗮ, V₂ x ∈ Qᗮ) :
    (1 - (V₁.compression Q.subtypeL)† ∘L V₁.compression Q.subtypeL) ∘L
        (1 - (V₂.compression Q.subtypeL)† ∘L V₂.compression Q.subtypeL) = 0 ↔
      (V₂.restrict hS₂)† ∘L (V₁.restrict hS₁) = (V₁.restrict hS₁) ∘L (V₂.restrict hS₂)† := by
  set C₁ := V₁.compression Q.subtypeL
  set C₂ := V₂.compression Q.subtypeL
  set R₁ := V₁.restrict hS₁
  set R₂ := V₂.restrict hS₂
  have : CompleteSpace Qᗮ := Q.isClosed_orthogonal.completeSpace_coe
  let B₁ : Q →L[𝕜] Qᗮ := Qᗮ.orthogonalProjectionOnto ∘L V₁ ∘L Q.subtypeL
  let B₂ : Q →L[𝕜] Qᗮ := Qᗮ.orthogonalProjectionOnto ∘L V₂ ∘L Q.subtypeL
  -- Step 1: `1 - Cᵢ† Cᵢ = Bᵢ† Bᵢ` for `i = 1, 2`.
  have hdef₁ : 1 - C₁† ∘L C₁ = B₁† ∘L B₁ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [compression_adjoint_comp_self_eq hV₁ x y, comp_apply, adjoint_inner_left]
    simp only [B₁, comp_apply, Submodule.subtypeL_apply, Submodule.coe_inner,
      Submodule.coe_orthogonalProjectionOnto_apply]
  have hdef₂ : 1 - C₂† ∘L C₂ = B₂† ∘L B₂ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [compression_adjoint_comp_self_eq hV₂ x y, comp_apply, adjoint_inner_left]
    simp only [B₂, comp_apply, Submodule.subtypeL_apply, Submodule.coe_inner,
      Submodule.coe_orthogonalProjectionOnto_apply]
  -- Step 2: `(B₁† B₁)(B₂† B₂) = 0 ↔ B₁ B₂† = 0`.
  have hstep1 : (1 - C₁† ∘L C₁) ∘L (1 - C₂† ∘L C₂) = 0 ↔ B₁ ∘L B₂† = 0 := by
    rw [hdef₁, hdef₂]
    constructor
    · intro h0
      have hsq : (B₁ ∘L B₂†)† ∘L (B₁ ∘L B₂†) = 0 := by
        set M := (B₁ ∘L B₂†)† ∘L (B₁ ∘L B₂†)
        have hMsa : M† = M := (isPositive_adjoint_comp_self _).isSelfAdjoint.adjoint_eq
        have hMsq : M† ∘L M = 0 := by
          rw [hMsa]
          calc M ∘L M
              = B₂ ∘L ((B₁† ∘L B₁) ∘L (B₂† ∘L B₂)) ∘L B₁† ∘L B₁ ∘L B₂† := by
                simp only [M, adjoint_comp, adjoint_adjoint, comp_assoc]
            _ = 0 := by rw [h0, zero_comp, comp_zero]
        exact adjoint_comp_self_eq_zero_iff.mp hMsq
      exact adjoint_comp_self_eq_zero_iff.mp hsq
    · intro h0
      calc (B₁† ∘L B₁) ∘L (B₂† ∘L B₂)
          = B₁† ∘L (B₁ ∘L B₂†) ∘L B₂ := by simp only [comp_assoc]
        _ = 0 := by rw [h0, zero_comp, comp_zero]
  -- Step 3: `R₂† R₁ - R₁ R₂† = B₁ B₂†` on `Qᗮ`.
  have hblock : R₂† ∘L R₁ - R₁ ∘L R₂† = B₁ ∘L B₂† := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    refine ext_inner_right 𝕜 fun v ↦ ?_
    have hR2adj : ∀ w : Qᗮ, ((R₂†) w : H) = Qᗮ.starProjection ((V₂†) w) := fun w ↦ by
      refine ext_inner_right 𝕜 fun z ↦ ?_
      rw [← Q.starProjection_add_starProjection_orthogonal z, inner_add_right, inner_add_right]
      have hzQ : ⟪((R₂†) w : H), Q.starProjection z⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal' Q _).mp ((R₂†) w).property _ (Q.starProjection_apply_mem z)
      have hzQ' : ⟪Qᗮ.starProjection ((V₂†) w), Q.starProjection z⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal' Q _).mp (Qᗮ.starProjection_apply_mem _) _
          (Q.starProjection_apply_mem z)
      rw [hzQ, hzQ', zero_add, zero_add]
      set z' : Qᗮ := Qᗮ.orthogonalProjectionOnto z
      change ⟪((R₂†) w : H), (z' : H)⟫_𝕜 = ⟪Qᗮ.starProjection ((V₂†) w), (z' : H)⟫_𝕜
      rw [← Submodule.coe_inner, adjoint_inner_left R₂ z' w, Submodule.coe_inner,
        coe_restrict_apply, ← adjoint_inner_left V₂, Qᗮ.inner_starProjection_left_eq_right,
        Qᗮ.starProjection_eq_self_iff.mpr z'.property]
    have hB2adj : ∀ w : Qᗮ, ((B₂†) w : H) = Q.starProjection ((V₂†) w) := fun w ↦ by
      refine ext_inner_right 𝕜 fun z ↦ ?_
      rw [← Q.starProjection_add_starProjection_orthogonal z, inner_add_right, inner_add_right]
      have hzS : ⟪((B₂†) w : H), Qᗮ.starProjection z⟫_𝕜 = 0 := by
        rw [inner_eq_zero_symm]
        exact (Submodule.mem_orthogonal' Q _).mp (Qᗮ.starProjection_apply_mem z) _
          ((B₂†) w).property
      have hzS' : ⟪Q.starProjection ((V₂†) w), Qᗮ.starProjection z⟫_𝕜 = 0 := by
        rw [inner_eq_zero_symm]
        exact (Submodule.mem_orthogonal' Q _).mp (Qᗮ.starProjection_apply_mem z) _
          (Q.starProjection_apply_mem _)
      rw [hzS, hzS', add_zero, add_zero]
      set z' : Q := Q.orthogonalProjectionOnto z
      change ⟪((B₂†) w : H), (z' : H)⟫_𝕜 = ⟪Q.starProjection ((V₂†) w), (z' : H)⟫_𝕜
      rw [← Submodule.coe_inner, adjoint_inner_left B₂ z' w]
      simp only [B₂, comp_apply, Submodule.subtypeL_apply, Submodule.coe_inner,
        Submodule.coe_orthogonalProjectionOnto_apply]
      rw [← Qᗮ.inner_starProjection_left_eq_right, Qᗮ.starProjection_eq_self_iff.mpr w.property,
        ← adjoint_inner_left V₂, Q.inner_starProjection_left_eq_right,
        Q.starProjection_eq_self_iff.mpr z'.property]
    have hlhs1 : ⟪((R₂†) (R₁ u) : H), (v : H)⟫_𝕜 = ⟪(V₂†) (V₁ u), (v : H)⟫_𝕜 := by
      rw [hR2adj, Qᗮ.inner_starProjection_left_eq_right,
        Qᗮ.starProjection_eq_self_iff.mpr v.property,
        coe_restrict_apply]
    have hlhs2 : ⟪(R₁ ((R₂†) u) : H), (v : H)⟫_𝕜 =
        ⟪V₁ (Qᗮ.starProjection ((V₂†) u)), (v : H)⟫_𝕜 := by
      rw [coe_restrict_apply, hR2adj]
    have hrhs : ⟪(B₁ ((B₂†) u) : H), (v : H)⟫_𝕜 =
        ⟪V₁ (Q.starProjection ((V₂†) u)), (v : H)⟫_𝕜 := by
      simp only [B₁, comp_apply, Submodule.subtypeL_apply,
        Submodule.coe_orthogonalProjectionOnto_apply, hB2adj]
      rw [Qᗮ.inner_starProjection_left_eq_right, Qᗮ.starProjection_eq_self_iff.mpr v.property]
    have hdc_u : (V₂†) (V₁ u) = V₁ ((V₂†) u) := congr($hdc (u : H))
    have hsplit : V₁ ((V₂†) u) =
        V₁ (Q.starProjection ((V₂†) u)) + V₁ (Qᗮ.starProjection ((V₂†) u)) := by
      rw [← map_add, Q.starProjection_add_starProjection_orthogonal]
    simp only [sub_apply, comp_apply, Submodule.coe_inner, inner_sub_left]
    rw [hlhs1, hlhs2, hrhs, hdc_u, hsplit, inner_add_left, add_sub_cancel_right]
  rw [hstep1, ← hblock, sub_eq_zero]

end DoublyCommuting

section NonVacuityWitnesses

/-- Concrete witness on `EuclideanSpace 𝕜 (Fin 2)` for Vigier's monotone SOT convergence theorem:
the increasing sequence of scalar contractions `(1 - 1 / (n + 1)) • 1` is bounded above by `1`
and converges strongly to `1`. -/
theorem exists_monotone_sotLimit_witness :
    ∃ (A : ℕ → EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)),
      Monotone A ∧ (∀ n, A n ≤ 1) ∧
        ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 ((1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜]
          EuclideanSpace 𝕜 (Fin 2)) x)) := by
  let c : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 1)⁻¹
  let A : ℕ → EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    fun n ↦ ((c n : 𝕜) • (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)))
  have hc_mono : Monotone c := fun m n hmn ↦ by
    dsimp only [c]
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    have h3 : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ h1 h2
    linarith
  have hc_le : ∀ n, c n ≤ 1 := fun n ↦ by
    dsimp only [c]
    have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  refine ⟨A, fun m n hmn ↦ ?_, fun n ↦ ?_, fun x ↦ ?_⟩
  · rw [le_def]
    have hsub : A n - A m = (((c n - c m : ℝ) : 𝕜) • (1 : _ →L[𝕜] _)) := by
      simp only [A, RCLike.ofReal_sub, sub_smul]
    rw [hsub]
    exact isPositive_one.smul_of_nonneg ((RCLike.ofReal_nonneg (K := 𝕜)).mpr
      (sub_nonneg.mpr (hc_mono hmn)))
  · rw [le_def]
    have hsub : (1 : _ →L[𝕜] _) - A n = (((1 - c n : ℝ) : 𝕜) • (1 : _ →L[𝕜] _)) := by
      simp only [A, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    rw [hsub]
    exact isPositive_one.smul_of_nonneg ((RCLike.ofReal_nonneg (K := 𝕜)).mpr
      (sub_nonneg.mpr (hc_le n)))
  · have hlim_c : Tendsto c atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hlim_k : Tendsto (fun n ↦ (c n : 𝕜)) atTop (𝓝 1) := by
      have h := (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hlim_c
      simpa only [Function.comp_def, RCLike.ofReal_one] using h
    simpa only [A, smul_apply, one_apply_eq_self, one_smul] using hlim_k.smul_const x

/-- Concrete witness on `EuclideanSpace 𝕜 (Fin 2)` for `posSqrt`: the positive square root of
`4 • 1` is `2 • 1`. -/
theorem posSqrt_four_smul_one_witness :
    ((4 : 𝕜) • (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))).posSqrt =
      (2 : 𝕜) • 1 := by
  have hpos2 : 0 ≤ ((2 : 𝕜) • (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))) := by
    rw [nonneg_iff_isPositive, ← RCLike.ofReal_ofNat (K := 𝕜) 2]
    exact isPositive_one.smul_of_nonneg ((RCLike.ofReal_nonneg (K := 𝕜)).mpr (by norm_num))
  have hpos4 : 0 ≤ ((4 : 𝕜) • (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))) := by
    rw [nonneg_iff_isPositive, ← RCLike.ofReal_ofNat (K := 𝕜) 4]
    exact isPositive_one.smul_of_nonneg ((RCLike.ofReal_nonneg (K := 𝕜)).mpr (by norm_num))
  refine ((eq_posSqrt_iff hpos4).mpr ⟨hpos2, ?_⟩).symm
  ext x
  simp only [comp_apply, smul_apply, one_apply_eq_self, smul_smul]
  norm_num

/-- Negative witness on `EuclideanSpace 𝕜 (Fin 2)`: there exists a pair of bounded operators
`T₁, T₂` that do not doubly commute (`T₂† ∘L T₁ ≠ T₁ ∘L T₂†`), exhibiting non-vacuity of the
doubly-commuting condition. -/
theorem exists_not_commute_adjoint_witness :
    ∃ T₁ T₂ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      T₂† ∘L T₁ ≠ T₁ ∘L T₂† := by
  let e0 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  let S : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    (innerSL 𝕜 e1).smulRight e0
  have he01 : ⟪e1, e0⟫_𝕜 = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left]
  have he11 : ⟪e1, e1⟫_𝕜 = 1 := by simp [e1]
  have he00 : ⟪e0, e0⟫_𝕜 = 1 := by simp [e0]
  have hSe1 : S e1 = e0 := by
    simp only [S, smulRight_apply, innerSL_apply_apply, he11, one_smul]
  have hSadje0 : (S†) e0 = e1 := by
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [adjoint_inner_left]
    simp only [S, smulRight_apply, innerSL_apply_apply, inner_smul_right, he00, mul_one]
  have hSadje1 : (S†) e1 = 0 := by
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [adjoint_inner_left]
    simp only [S, smulRight_apply, innerSL_apply_apply, inner_smul_right, inner_zero_left]
    rw [← inner_conj_symm, he01, mul_zero]
  refine ⟨S, S, fun h ↦ ?_⟩
  have h1 := congr($h e1)
  simp only [comp_apply, hSe1, hSadje0, hSadje1, map_zero] at h1
  have hnorm : ‖e1‖ = 0 := by rw [h1, norm_zero]
  have hnorm1 : ‖e1‖ = 1 := by simp [e1]
  linarith

end NonVacuityWitnesses

end ContinuousLinearMap
