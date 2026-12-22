/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.PolyhedralFunction
public import PaperLib.Optimization.VariationalAnalysis.TiltStability

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Second-Order Subdifferentials of Polyhedral Functions and Composite Tilt Stability

This module develops second-order variational analysis for polyhedral convex functions on
finite-dimensional real inner product spaces and characterizes tilt-stable local minimizers for
smooth-plus-polyhedral convex composite objectives:

1. **Conjugate second-order inversion**: on any real Hilbert space, the Mordukhovich second-order
   subdifferential of the Fenchel conjugate of a lower semicontinuous epigraph-convex functional
   never taking `⊥` satisfies `u ∈ ∂²(g⋆)(z, y)(w) ↔ -w ∈ ∂²g(y, z)(-u)`.
2. **Polyhedral generalized-Hessian domain containment**: for a polyhedral convex function `g`
   with `z ∈ ∂g(y)`, every direction `w` with `∂²g(y, z)(w)` nonempty lies in the parallel
   subspace `vectorSpan ℝ (∂g⋆(z))`.
3. **Mordukhovich--Rockafellar generalized-Hessian kernel formula**: for a polyhedral convex
   function `g` with `z ∈ ∂g(y)`, `0 ∈ ∂²g(y, z)(d)` holds if and only if
   `d ∈ vectorSpan ℝ (∂g⋆(z))`, equivalently `d ∈ ∂²(g⋆)(z, y)(0)`.
4. **Tilt-stability characterization for smooth-plus-polyhedral composites**: for a convex
   `f : H → ℝ` that is `C²` at `xBar` and a polyhedral convex function `g : H → EReal`, `xBar` is
   a tilt-stable local minimizer of `f + g` if and only if `-∇f(xBar) ∈ ∂g(xBar)` and
   `ker (∇²f(xBar)) ⊓ vectorSpan ℝ (∂g⋆(-∇f(xBar))) = ⊥`.
5. **Concrete examples**: exact kernel evaluation of `∂²|·|` at `(0, 0)` and `(0, 1)` on `ℝ`,
   tilt stability of `|·|` at `0` despite vanishing smooth Hessian, and failure of tilt stability
   for `x ↦ -x + |x|` at `0`.

## Main declarations

- `VariationalAnalysis.mem_innerSecondOrderSubdiff_fenchelConjugate_iff`.
- `VariationalAnalysis.mem_vectorSpan_of_mem_innerSecondOrderSubdiff_polyhedral`.
- `VariationalAnalysis.zero_mem_innerSecondOrderSubdiff_iff_mem_vectorSpan`,
  `VariationalAnalysis.mem_innerSecondOrderSubdiff_fenchelConjugate_zero_iff`,
  `VariationalAnalysis.zero_mem_innerSecondOrderSubdiff_iff_mem_fenchelConjugate_zero`.
- `VariationalAnalysis.isTiltStableMin_add_polyhedral_iff`.
- `VariationalAnalysis.zero_mem_innerSecondOrderSubdiff_abs_zero_zero_iff`,
  `VariationalAnalysis.zero_mem_innerSecondOrderSubdiff_abs_zero_one`,
  `VariationalAnalysis.isTiltStableMin_abs_zero`,
  `VariationalAnalysis.not_isTiltStableMin_neg_add_abs_zero`.

## References

* Tran T. A. Nghia, Nghia V. Vo, Khoa V. H. Vu, *Nonsmooth Newton methods with effective
  subspaces for polyhedral regularization*, arXiv:2511.16514 (2025) (source licensed under CC0
  1.0).
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology BigOperators

namespace VariationalAnalysis

/-! ### Private Helpers -/

private def swapCLE {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    (H × H) ≃L[ℝ] (H × H) :=
  { toFun := fun p ↦ (p.2, p.1)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun p ↦ (p.2, p.1)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_snd.prodMk continuous_fst
    continuous_invFun := continuous_snd.prodMk continuous_fst }

private lemma subdiff_to_epigraph_normalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : H → EReal} (hbot : ∀ x, g x ≠ ⊥) {x z : H}
    (hz : z ∈ TauCeti.subdifferential (innerₗ H) g x) :
    WithLp.toLp 2 (z, (-1 : ℝ)) ∈
      Optimization.normalCone
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ) ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
        (WithLp.toLp 2 (x, (g x).toReal)) := by
  have hx_top : g x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz
  refine ⟨by simp [EReal.coe_toReal hx_top (hbot x)], fun q hq ↦ ?_⟩
  have hq_epi : g (WithLp.ofLp q).1 ≤ ((WithLp.ofLp q).2 : EReal) := hq
  have hq_top : g (WithLp.ofLp q).1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hq_epi
  have hsg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz hq_top
  have hgt : (g (WithLp.ofLp q).1).toReal ≤ (WithLp.ofLp q).2 := by
    rwa [← EReal.coe_toReal hq_top (hbot _), EReal.coe_le_coe_iff] at hq_epi
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, Real.inner_apply]
  rw [innerₗ_apply_apply, real_inner_comm] at hsg; linarith

private lemma epigraph_normalCone_to_subdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : H → EReal} (hbot : ∀ x, g x ≠ ⊥) {x z : H}
    (hx : g x ≠ ⊤)
    (hn : WithLp.toLp 2 (z, (-1 : ℝ)) ∈
      Optimization.normalCone
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ) ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
        (WithLp.toLp 2 (x, (g x).toReal))) :
    z ∈ TauCeti.subdifferential (innerₗ H) g x := by
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hbot hx]
  intro y hy
  have hle := hn.2 (WithLp.toLp 2 (y, (g y).toReal)) (by simp [EReal.coe_toReal hy (hbot y)])
  rw [WithLp.prod_inner_apply] at hle
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, Real.inner_apply] at hle
  rw [innerₗ_apply_apply, real_inner_comm]; linarith

private lemma mem_subdiff_conj_iff_polyhedral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} (hg : IsPolyhedralConvexFun g)
    (x z : H) :
    x ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z ↔
      z ∈ TauCeti.subdifferential (innerₗ H) g x := by
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
    (x := x) (y := z) (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate x)
  rwa [flip_innerₗ] at hrec

private lemma norm_toLp_prod_le {H : Type*} [NormedAddCommGroup H]
    (x : H) (t : ℝ) : ‖WithLp.toLp 2 (x, t)‖ ≤ ‖x‖ + |t| := by
  have hsq : ‖WithLp.toLp 2 (x, t)‖ ^ 2 = ‖x‖ ^ 2 + |t| ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  have h1 : ‖WithLp.toLp 2 (x, t)‖ ^ 2 ≤ (‖x‖ + |t|) ^ 2 := by
    rw [hsq, add_sq]; nlinarith [norm_nonneg x, abs_nonneg t]
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, t)), norm_nonneg x, abs_nonneg t]

private lemma inner_neg_nonpos_of_mem_innerRegularCoderivative_subdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : H → EReal} {y z w u : H}
    (hu : u ∈ innerRegularCoderivative (TauCeti.subdifferential (innerₗ H) g) y z w)
    {v : H} (hv : v ∈ TauCeti.subdifferential (innerₗ H) g y) :
    ⟪-w, v - z⟫_ℝ ≤ 0 := by
  rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff,
    mem_frechetNormalCone_iff_exists_pos] at hu
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  by_cases hvz : v = z
  · simp [hvz, hε.le]
  have hnorm_pos : 0 < ‖v - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hvz)
  obtain ⟨δ, hδ, hball⟩ := hu.2 (ε / ‖v - z‖) (div_pos hε hnorm_pos)
  set t : ℝ := min 1 (δ / (2 * ‖v - z‖))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
  set vt : H := z + t • (v - z)
  have hvt_mem : (y, vt) ∈ SetValuedMap.graph (TauCeti.subdifferential (innerₗ H) g) := by
    change vt ∈ TauCeti.subdifferential (innerₗ H) g y
    rw [show vt = (1 - t) • z + t • v by simp only [vt, smul_sub, sub_smul, one_smul]; abel]
    exact TauCeti.convex_subdifferential (innerₗ H) g y hu.1 hv (sub_nonneg.2 (min_le_left _ _))
      ht_pos.le (sub_add_cancel 1 t)
  have hnorm_eq : ‖(y, vt) - (y, z)‖ = t * ‖v - z‖ := by
    rw [show (y, vt) - (y, z) = (0, t • (v - z)) by ext <;> simp [vt], Prod.norm_def, norm_zero,
      norm_smul, Real.norm_of_nonneg ht_pos.le, max_eq_right (mul_nonneg ht_pos.le (norm_nonneg _))]
  have hnorm_lt : ‖(y, vt) - (y, z)‖ < δ := by
    rw [hnorm_eq]
    have h1 : t * (2 * ‖v - z‖) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith [mul_pos ht_pos hnorm_pos]
  have hineq := hball (y, vt) hvt_mem hnorm_lt
  change ⟪u, y - y⟫_ℝ - ⟪w, vt - z⟫_ℝ ≤ (ε / ‖v - z‖) * ‖(y, vt) - (y, z)‖ at hineq
  rw [sub_self, inner_zero_right, zero_sub, hnorm_eq, show vt - z = t • (v - z) by simp [vt],
    inner_smul_right, ← mul_neg, ← inner_neg_left,
    show ε / ‖v - z‖ * (t * ‖v - z‖) = t * ε by field_simp [hnorm_pos.ne']] at hineq
  exact (mul_le_mul_iff_right₀ ht_pos).1 hineq

private lemma exists_step_epigraph_line_of_innerRegularCoderivative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) {m : ℕ} {a : Fin m → WithLp 2 (H × ℝ)} {b : Fin m → ℝ}
    (hE_eq : (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ) ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} =
      {p : WithLp 2 (H × ℝ) | ∀ i, ⟪a i, p⟫_ℝ ≤ b i})
    {y z w u : H}
    (hu : u ∈ innerRegularCoderivative (TauCeti.subdifferential (innerₗ H) g) y z w)
    {r : ℝ} (hr : 0 < r) :
    ∃ s > (0 : ℝ), ‖s • WithLp.toLp 2 (-w, ⟪z, -w⟫_ℝ)‖ < r ∧
      (g (y - s • w)).toReal = (g y).toReal + s * ⟪z, -w⟫_ℝ ∧
      z ∈ TauCeti.subdifferential (innerₗ H) g (y - s • w) := by
  classical
  have hz : z ∈ TauCeti.subdifferential (innerₗ H) g y := hu.1
  have hy_top : g y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz
  set E : Set (WithLp 2 (H × ℝ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ) ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}
  set p : WithLp 2 (H × ℝ) := WithLp.toLp 2 (y, (g y).toReal)
  set d : WithLp 2 (H × ℝ) := WithLp.toLp 2 (-w, ⟪z, -w⟫_ℝ)
  have hpE : p ∈ E := by simp [E, p, EReal.coe_toReal hy_top (hg.isProper.ne_bot y)]
  have hp_le : ∀ i, ⟪a i, p⟫_ℝ ≤ b i := by rwa [hE_eq] at hpE
  have htan : ∀ i : Fin m, ⟪a i, p⟫_ℝ = b i → ⟪a i, d⟫_ℝ ≤ 0 := fun i hi ↦ by
    have hai_N : a i ∈ Optimization.normalCone E p :=
      ⟨hpE, fun q hq ↦ by rw [hE_eq] at hq; rw [inner_sub_right, hi]; linarith [hq i]⟩
    set ui : H := (WithLp.ofLp (a i)).1
    set αi : ℝ := (WithLp.ofLp (a i)).2
    have hα_nonpos : αi ≤ 0 := by
      have hq1 : WithLp.toLp 2 (y, (g y).toReal + 1) ∈ E := by
        change g y ≤ (((g y).toReal + 1 : ℝ) : EReal)
        calc g y = ((g y).toReal : EReal) := (EReal.coe_toReal hy_top (hg.isProper.ne_bot y)).symm
          _ ≤ (((g y).toReal + 1 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
      have hle := hai_N.2 _ hq1
      rw [WithLp.prod_inner_apply] at hle; simpa [p, ui, αi] using hle
    rw [show ⟪a i, d⟫_ℝ = ⟪ui, -w⟫_ℝ + αi * ⟪z, -w⟫_ℝ by
      rw [WithLp.prod_inner_apply]; simp [d, ui, αi, mul_comm]]
    rcases hα_nonpos.lt_or_eq with hα_neg | hα_zero
    · set β : ℝ := -αi
      have hβ_pos : 0 < β := neg_pos.2 hα_neg
      have hv_N : WithLp.toLp 2 (β⁻¹ • ui, (-1 : ℝ)) ∈ Optimization.normalCone E p := by
        refine ⟨hpE, fun q hq ↦ ?_⟩
        rw [show WithLp.toLp 2 (β⁻¹ • ui, (-1 : ℝ)) = β⁻¹ • a i by
          apply WithLp.ofLp_injective; ext
          · rfl
          · change (-1 : ℝ) = β⁻¹ * αi; simp only [β]; field_simp [hα_neg.ne],
          real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hβ_pos.le) (hai_N.2 q hq)
      have hmul := mul_nonpos_of_nonneg_of_nonpos hβ_pos.le
        (inner_neg_nonpos_of_mem_innerRegularCoderivative_subdiff hu
          (epigraph_normalCone_to_subdiff hg.isProper.ne_bot hy_top hv_N))
      rw [inner_sub_right, real_inner_smul_right, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ hβ_pos.ne', one_mul, real_inner_comm ui (-w),
        real_inner_comm z (-w)] at hmul
      simp only [β] at hmul; linarith
    · have hz_N := subdiff_to_epigraph_normalCone hg.isProper.ne_bot hz
      have hv_N : WithLp.toLp 2 (z + ui, (-1 : ℝ)) ∈ Optimization.normalCone E p := by
        refine ⟨hpE, fun q hq ↦ ?_⟩
        rw [show WithLp.toLp 2 (z + ui, (-1 : ℝ)) = WithLp.toLp 2 (z, (-1 : ℝ)) + a i by
          apply WithLp.ofLp_injective; ext
          · rfl
          · change (-1 : ℝ) = -1 + αi; rw [hα_zero, add_zero], inner_add_left]
        linarith [hz_N.2 q hq, hai_N.2 q hq]
      have hfib := inner_neg_nonpos_of_mem_innerRegularCoderivative_subdiff hu
        (epigraph_normalCone_to_subdiff hg.isProper.ne_bot hy_top hv_N)
      rw [add_sub_cancel_left, real_inner_comm] at hfib
      rw [hα_zero, zero_mul, add_zero]; exact hfib
  let J : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, p⟫_ℝ < b i
  let fJ : Fin m → ℝ := fun i ↦ (b i - ⟪a i, p⟫_ℝ) / (1 + |⟪a i, d⟫_ℝ|)
  let s : ℝ :=
    if hJ : J.Nonempty then min (r / (2 * (1 + ‖d‖))) (J.inf' hJ fJ) else r / (2 * (1 + ‖d‖))
  have hs_pos : 0 < s := by
    dsimp [s]; split_ifs with hJ
    · exact lt_min (div_pos hr (by positivity)) ((Finset.lt_inf'_iff hJ).2 fun i hi ↦
        div_pos (sub_pos.2 (Finset.mem_filter.1 hi).2) (by positivity))
    · exact div_pos hr (by positivity)
  have hs_r : ‖s • d‖ < r := by
    have hs_le : s ≤ r / (2 * (1 + ‖d‖)) := by dsimp [s]; split_ifs <;> simp
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    have h1 : s * (2 * (1 + ‖d‖)) ≤ r := (le_div_iff₀ (by positivity)).1 hs_le
    nlinarith [hs_pos, norm_nonneg d]
  have hps_E : p + s • d ∈ E := by
    rw [hE_eq]; intro i
    rcases (hp_le i).eq_or_lt with heq | hlt
    · rw [inner_add_right, inner_smul_right, heq]
      linarith [mul_nonpos_of_nonneg_of_nonpos hs_pos.le (htan i heq)]
    · have hiJ : i ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
      have hs_le : s ≤ fJ i := by
        dsimp [s]; split_ifs with hJ
        · exact (min_le_right _ _).trans (Finset.inf'_le fJ hiJ)
        · exact absurd ⟨i, hiJ⟩ hJ
      have h1 : s * (1 + |⟪a i, d⟫_ℝ|) ≤ b i - ⟪a i, p⟫_ℝ := (le_div_iff₀ (by positivity)).1 hs_le
      have h2 : s * ⟪a i, d⟫_ℝ ≤ s * (1 + |⟪a i, d⟫_ℝ|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hs_pos.le
      rw [inner_add_right, inner_smul_right]; linarith
  have hps_epi : g (y - s • w) ≤ (((g y).toReal + s * ⟪z, -w⟫_ℝ : ℝ) : EReal) := by
    have hmem : g (WithLp.ofLp (p + s • d)).1 ≤ ((WithLp.ofLp (p + s • d)).2 : EReal) := hps_E
    rwa [show (WithLp.ofLp (p + s • d)).1 = y - s • w by simp [p, d, sub_eq_add_neg, smul_neg],
      show (WithLp.ofLp (p + s • d)).2 = (g y).toReal + s * ⟪z, -w⟫_ℝ by simp [p, d]] at hmem
  have htop : g (y - s • w) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hps_epi
  have heq_val : (g (y - s • w)).toReal = (g y).toReal + s * ⟪z, -w⟫_ℝ := by
    refine le_antisymm ?_ ?_
    · rwa [← EReal.coe_toReal htop (hg.isProper.ne_bot _), EReal.coe_le_coe_iff] at hps_epi
    · have hsg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz htop
      rw [innerₗ_apply_apply, real_inner_comm] at hsg
      rwa [show (y - s • w) - y = s • (-w) by rw [smul_neg]; abel, inner_smul_right] at hsg
  have hz_step : z ∈ TauCeti.subdifferential (innerₗ H) g (y - s • w) := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg.isProper.ne_bot htop]
    intro x hx
    have hsg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz hx
    rw [innerₗ_apply_apply, real_inner_comm] at hsg ⊢
    rw [heq_val, show x - (y - s • w) = (x - y) + s • w by abel, inner_add_right,
      inner_smul_right, inner_neg_right]; linarith
  exact ⟨s, hs_pos, hs_r, heq_val, hz_step⟩

private lemma exists_relint_face_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) {m : ℕ} {a : Fin m → WithLp 2 (H × ℝ)} {b : Fin m → ℝ}
    (hE_eq : (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ) ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} =
      {p : WithLp 2 (H × ℝ) | ∀ i, ⟪a i, p⟫_ℝ ≤ b i})
    {y z : H} (hz : z ∈ TauCeti.subdifferential (innerₗ H) g y) :
    let F : Set H := TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z
    ∃ y₀ ∈ F, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      let yt : H := (1 - t) • y + t • y₀
      yt ∈ F ∧ ∀ d ∈ vectorSpan ℝ F,
        ∀ w' ∈ Optimization.normalCone
          ((WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ) ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
          (WithLp.toLp 2 (yt, (g yt).toReal)),
        ⟪w', WithLp.toLp 2 (d, ⟪z, d⟫_ℝ)⟫_ℝ = 0 := by
  classical
  set F : Set H := TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z
  have hF_conv : Convex ℝ F :=
    TauCeti.convex_subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z
  have hyF : y ∈ F := (mem_subdiff_conj_iff_polyhedral hg y z).2 hz
  set E : Set (WithLp 2 (H × ℝ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ) ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}
  set c : ℝ := (TauCeti.fenchelConjugate (innerₗ H) g z).toReal
  let lift : H → WithLp 2 (H × ℝ) := fun x ↦ WithLp.toLp 2 (x, ⟪z, x⟫_ℝ - c)
  have hlift_eq : ∀ x ∈ F, lift x = WithLp.toLp 2 (x, (g x).toReal) := fun x hx ↦ by
    have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H)
      ((mem_subdiff_conj_iff_polyhedral hg x z).1 hx)
    rw [innerₗ_apply_apply, real_inner_comm] at hfy
    apply WithLp.ofLp_injective; ext
    · rfl
    · change ⟪z, x⟫_ℝ - c = (g x).toReal; linarith
  have hlift_mem : ∀ x ∈ F, lift x ∈ E := fun x hx ↦ by
    rw [hlift_eq x hx]
    have hzx := (mem_subdiff_conj_iff_polyhedral hg x z).1 hx
    simp [E, EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hzx)
      (hg.isProper.ne_bot x)]
  have hlift_le : ∀ x ∈ F, ∀ i : Fin m, ⟪a i, lift x⟫_ℝ ≤ b i := fun x hx i ↦
    (hE_eq ▸ hlift_mem x hx) i
  let J : Finset (Fin m) := Finset.univ.filter fun i ↦ ∃ x ∈ F, ⟪a i, lift x⟫_ℝ < b i
  have hex_y0 : ∃ y₀ ∈ F, ∀ i ∈ J, ⟪a i, lift y₀⟫_ℝ < b i := by
    by_cases hJ : J.Nonempty
    · choose xJ hxJ_mem hxJ_lt using fun i : J ↦ (Finset.mem_filter.1 i.property).2
      set n : ℝ := (J.card : ℝ)
      have hn_pos : 0 < n := Nat.cast_pos.2 (Finset.card_pos.2 hJ)
      set y₀ : H := ∑ i ∈ J.attach, n⁻¹ • xJ i
      have hy₀F : y₀ ∈ F := hF_conv.sum_mem (fun _ _ ↦ inv_nonneg.2 hn_pos.le)
        (by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
        (fun i _ ↦ hxJ_mem i)
      refine ⟨y₀, hy₀F, fun i hi ↦ ?_⟩
      have hlift_y0 : lift y₀ = ∑ j ∈ J.attach, n⁻¹ • lift (xJ j) := by
        apply WithLp.ofLp_injective; ext
        · simp [lift, y₀, Prod.fst_sum]
        · simp only [lift, y₀, WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.snd_sum, Prod.smul_snd,
            smul_eq_mul, inner_sum, inner_smul_right, mul_sub, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      rw [hlift_y0, inner_sum]
      have hsum_lt : ∑ j ∈ J.attach, ⟪a i, n⁻¹ • lift (xJ j)⟫_ℝ < ∑ _j ∈ J.attach, n⁻¹ * b i := by
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨⟨i, hi⟩, Finset.mem_attach _ _, ?_⟩
        · rw [inner_smul_right]
          exact mul_le_mul_of_nonneg_left (hlift_le (xJ j) (hxJ_mem j) i) (inv_nonneg.2 hn_pos.le)
        · rw [inner_smul_right]
          exact mul_lt_mul_of_pos_left (hxJ_lt ⟨i, hi⟩) (inv_pos.2 hn_pos)
      rwa [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hn_pos.ne', one_mul] at hsum_lt
    · exact ⟨y, hyF, fun i hi ↦ absurd ⟨i, hi⟩ hJ⟩
  obtain ⟨y₀, hy₀F, hy₀_lt⟩ := hex_y0
  refine ⟨y₀, hy₀F, fun t ⟨ht_pos, ht_le1⟩ ↦ ?_⟩
  set yt : H := (1 - t) • y + t • y₀
  have hytF : yt ∈ F := hF_conv hyF hy₀F (sub_nonneg.2 ht_le1) ht_pos.le (sub_add_cancel 1 t)
  refine ⟨hytF, fun d hd w' hw' ↦ ?_⟩
  have hD_orth : ∀ i : Fin m, i ∉ J → ⟪a i, WithLp.toLp 2 (d, ⟪z, d⟫_ℝ)⟫_ℝ = 0 := fun i hiJ ↦ by
    have hall_eq : ∀ x ∈ F, ⟪a i, lift x⟫_ℝ = b i := fun x hx ↦
      (hlift_le x hx i).eq_or_lt.resolve_right fun hlt ↦
        hiJ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, hx, hlt⟩⟩)
    rw [vectorSpan_def] at hd
    refine Submodule.span_induction (p := fun v _ ↦ ⟪a i, WithLp.toLp 2 (v, ⟪z, v⟫_ℝ)⟫_ℝ = 0)
      ?_ ?_ ?_ ?_ hd
    · rintro _ hv; obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_vsub.1 hv
      rw [show WithLp.toLp 2 (x₁ -ᵥ x₂, ⟪z, x₁ -ᵥ x₂⟫_ℝ) = lift x₁ - lift x₂ by
        apply WithLp.ofLp_injective; ext <;> simp [lift, vsub_eq_sub, inner_sub_right],
        inner_sub_right, hall_eq x₁ hx₁, hall_eq x₂ hx₂, sub_self]
    · rw [show WithLp.toLp 2 ((0 : H), ⟪z, (0 : H)⟫_ℝ) = 0 by
        apply WithLp.ofLp_injective; ext <;> simp, inner_zero_right]
    · intro v₁ v₂ _ _ hv₁ hv₂
      rw [show WithLp.toLp 2 (v₁ + v₂, ⟪z, v₁ + v₂⟫_ℝ) =
          WithLp.toLp 2 (v₁, ⟪z, v₁⟫_ℝ) + WithLp.toLp 2 (v₂, ⟪z, v₂⟫_ℝ) by
        apply WithLp.ofLp_injective; ext <;> simp [inner_add_right], inner_add_right, hv₁, hv₂,
        add_zero]
    · intro r v _ hv
      rw [show WithLp.toLp 2 (r • v, ⟪z, r • v⟫_ℝ) = r • WithLp.toLp 2 (v, ⟪z, v⟫_ℝ) by
        apply WithLp.ofLp_injective; ext <;> simp [inner_smul_right], inner_smul_right, hv,
        mul_zero]
  set pt : WithLp 2 (H × ℝ) := WithLp.toLp 2 (yt, (g yt).toReal)
  have hpt_eq : pt = (1 - t) • lift y + t • lift y₀ := by
    dsimp only [pt]; rw [← hlift_eq yt hytF]
    apply WithLp.ofLp_injective; ext
    · rfl
    · simp only [lift, yt, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul, inner_add_right, inner_smul_right]; ring
  have hptE : pt ∈ {p | ∀ i, ⟪a i, p⟫_ℝ ≤ b i} := by
    rw [← hE_eq]; dsimp only [pt]; rw [← hlift_eq yt hytF]; exact hlift_mem yt hytF
  have hw'_N : w' ∈ Optimization.normalCone {p | ∀ i, ⟪a i, p⟫_ℝ ≤ b i} pt := by rwa [← hE_eq]
  rw [normalCone_halfspaceInter_eq_hull a b hptE] at hw'_N
  set D : WithLp 2 (H × ℝ) := WithLp.toLp 2 (d, ⟪z, d⟫_ℝ)
  let M : PointedCone ℝ (WithLp 2 (H × ℝ)) :=
    { carrier := {q | ⟪q, D⟫_ℝ = 0}
      add_mem' := fun hx hy ↦ by
        change ⟪_, D⟫_ℝ = 0 at hx hy ⊢; rw [inner_add_left, hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun r _ hx ↦ by
        change ⟪_, D⟫_ℝ = 0 at hx; change ⟪(r : ℝ) • _, D⟫_ℝ = 0
        rw [real_inner_smul_left, hx, mul_zero] }
  have hle : PointedCone.hull ℝ
      {v : WithLp 2 (H × ℝ) | ∃ i : Fin m, ⟪a i, pt⟫_ℝ = b i ∧ v = a i} ≤ M := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    refine hD_orth i fun hiJ ↦ ?_
    rw [hpt_eq, inner_add_right, inner_smul_right, inner_smul_right] at hi
    have h1 := mul_le_mul_of_nonneg_left (hlift_le y hyF i) (sub_nonneg.2 ht_le1)
    have h2 := mul_lt_mul_of_pos_left (hy₀_lt i hiJ) ht_pos
    linarith
  exact hle hw'_N

private lemma inner_gradient_le_sub_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x y : H}
    (hconv : ConvexOn ℝ Set.univ f) (hx : HasGradientAt f (gradient f x) x) :
    ⟪gradient f x, y - x⟫_ℝ ≤ f y - f x := by
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪gradient f x, y - x⟫_ℝ 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa only [zero_add, one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
    have hgrad' : HasFDerivAt f (innerSL ℝ (gradient f x)) (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using
        (hasGradientAt_iff_hasFDerivAt.1 hx).congr_fderiv (by ext v; rfl)
    exact hgrad'.comp_hasDerivAt 0 hl
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hline).mono_left
    (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [slope_def_field]; simp only [zero_smul, add_zero, sub_zero]; rw [div_le_iff₀ ht.1]
  have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le
    (sub_add_cancel 1 t)
  rw [show (1 - t) • x + t • y = x + t • (y - x) by rw [smul_sub, sub_smul, one_smul]; abel,
    smul_eq_mul, smul_eq_mul] at hineq
  linarith

private lemma psd_fderiv_gradient_of_convexOn_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {xBar : H}
    (hconv : ConvexOn ℝ Set.univ f) (hf : ContDiffAt ℝ 2 f xBar) (w : H) :
    0 ≤ ⟪fderiv ℝ (gradient f) xBar w, w⟫_ℝ := by
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient f) xBar :=
    (InnerProductSpace.toDual ℝ H).symm.contDiff.contDiffAt.comp xBar
      (hf.fderiv_right (m := 1) (by norm_num))
  have hl : HasDerivAt (fun t : ℝ ↦ xBar + t • w) w 0 := by
    simpa only [zero_add, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add xBar
  have hgrad_line : HasDerivAt (fun t : ℝ ↦ gradient f (xBar + t • w))
      (fderiv ℝ (gradient f) xBar w) 0 := by
    have hfd' : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) xBar) (xBar + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using (hgrad_c1.differentiableAt one_ne_zero).hasFDerivAt
    exact hfd'.comp_hasDerivAt 0 hl
  have hinner_line : HasDerivAt (fun t : ℝ ↦ ⟪w, gradient f (xBar + t • w) - gradient f xBar⟫_ℝ)
      ⟪w, fderiv ℝ (gradient f) xBar w⟫_ℝ 0 :=
    (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt 0 (hgrad_line.sub_const (gradient f xBar))
  have hxBar_grad : HasGradientAt f (gradient f xBar) xBar :=
    ((hf.of_le one_le_two).differentiableAt one_ne_zero).hasGradientAt
  have hev_c1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 1 f (xBar + t • w) :=
    (hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (by simpa only [zero_smul, add_zero] using (hf.of_le one_le_two).eventually (by decide))
  rw [real_inner_comm]
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hinner_line).mono_left
    (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)) ?_
  filter_upwards [self_mem_nhdsWithin, hev_c1] with t ht htc1
  have ht_pos : 0 < t := ht
  have h1 := inner_gradient_le_sub_of_convexOn hconv hxBar_grad (y := xBar + t • w)
  have h2 := inner_gradient_le_sub_of_convexOn hconv
    (htc1.differentiableAt one_ne_zero).hasGradientAt (y := xBar)
  rw [add_sub_cancel_left] at h1
  rw [show xBar - (xBar + t • w) = -(t • w) by abel, inner_neg_right] at h2
  have hmono : 0 ≤ t * ⟪w, gradient f (xBar + t • w) - gradient f xBar⟫_ℝ := by
    rw [real_inner_comm, inner_sub_left, mul_sub, ← inner_smul_right, ← inner_smul_right]; linarith
  rw [slope_def_field]; simp only [zero_smul, add_zero, sub_self, inner_zero_right, sub_zero]
  exact div_nonneg (nonneg_of_mul_nonneg_right hmono ht_pos) ht_pos.le

private lemma apply_eq_zero_of_selfAdjoint_psd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H}
    (hadj : ContinuousLinearMap.adjoint A = A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ)
    {w : H} (hw : ⟪A w, w⟫_ℝ = 0) : A w = 0 := by
  set c : ℝ := ‖A w‖ ^ 2; set b : ℝ := ⟪A (A w), A w⟫_ℝ; set t : ℝ := -c / (b + 1)
  have hb : 0 ≤ b := hpsd (A w)
  have hquad := hpsd (w + t • A w)
  have hsym : ⟪A (A w), w⟫_ℝ = ⟪A w, A w⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hw, hsym, real_inner_self_eq_norm_sq] at hquad
  have hmul : 0 ≤ (b + 1) ^ 2 * (2 * t * c + t * (t * b)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hsimp : (b + 1) ^ 2 * (2 * t * c + t * (t * b)) = -c ^ 2 * (b + 2) := by
    have hden : b + 1 ≠ 0 := by linarith
    dsimp [t]; field_simp [hden]; ring
  rw [hsimp] at hmul
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg c] : c = 0))

private lemma exists_pos_quadratic_lower_bound_on_submodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {A : H →L[ℝ] H}
    (hadj : ContinuousLinearMap.adjoint A = A) (hpsd : ∀ v : H, 0 ≤ ⟪A v, v⟫_ℝ)
    {L : Submodule ℝ H} (hker : LinearMap.ker A.toLinearMap ⊓ L = ⊥) :
    ∃ κ > (0 : ℝ), ∀ w ∈ L, κ * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ := by
  set S : Set H := (L : Set H) ∩ Metric.sphere (0 : H) 1
  by_cases hSne : S.Nonempty
  · have hS_comp : IsCompact S :=
      (isCompact_sphere (0 : H) 1).inter_left L.isClosed_of_finiteDimensional
    have hq_cont : Continuous (fun w : H ↦ ⟪A w, w⟫_ℝ) := A.continuous.inner continuous_id
    obtain ⟨w₀, hw₀S, hw₀_min⟩ := hS_comp.exists_isMinOn hSne hq_cont.continuousOn
    have hκ_pos : 0 < ⟪A w₀, w₀⟫_ℝ := (hpsd w₀).eq_or_lt.resolve_left fun h0 ↦ by
      have hw₀_mem : w₀ ∈ LinearMap.ker A.toLinearMap ⊓ L :=
        ⟨apply_eq_zero_of_selfAdjoint_psd hadj hpsd h0.symm, hw₀S.1⟩
      rw [hker, Submodule.mem_bot] at hw₀_mem
      have hnorm1 : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw₀S.2
      rw [hw₀_mem, norm_zero] at hnorm1; norm_num at hnorm1
    refine ⟨⟪A w₀, w₀⟫_ℝ, hκ_pos, fun w hw ↦ ?_⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hvS : ‖w‖⁻¹ • w ∈ S := ⟨L.smul_mem ‖w‖⁻¹ hw, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hwn_pos.le), inv_mul_cancel₀ hwn_pos.ne']⟩
      have hle := isMinOn_iff.1 hw₀_min (‖w‖⁻¹ • w) hvS
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖w‖)
      have hcancel : ‖w‖⁻¹ * (‖w‖⁻¹ * ⟪A w, w⟫_ℝ) * ‖w‖ ^ 2 = ⟪A w, w⟫_ℝ := by
        field_simp [hwn_pos.ne']
      linarith
  · refine ⟨1, zero_lt_one, fun w hw ↦ ?_⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    · exfalso; have hwn_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      exact hSne ⟨‖w‖⁻¹ • w, L.smul_mem ‖w‖⁻¹ hw, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hwn_pos.le), inv_mul_cancel₀ hwn_pos.ne']⟩

private lemma ereal_coe_add_le_iff (a t : ℝ) (y : EReal) :
    (a : EReal) + y ≤ (t : EReal) ↔ y ≤ ((t - a : ℝ) : EReal) := by
  cases y with
  | bot => simp
  | top => simp only [EReal.coe_add_top, top_le_iff, EReal.coe_ne_top]
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma isProper_coe_add {H : Type*} {f : H → ℝ} {g : H → EReal}
    (hg : TauCeti.IsProper g) : TauCeti.IsProper (fun x ↦ (f x : EReal) + g x) := by
  refine TauCeti.isProper_iff.2 ⟨fun x h ↦
    (EReal.add_eq_bot_iff.1 h).elim (EReal.coe_ne_bot _) (hg.ne_bot x), ?_⟩
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  exact ⟨x₀, EReal.add_ne_top (EReal.coe_ne_top _) hx₀⟩

private lemma convex_epigraph_coe_add {H : Type*} [AddCommGroup H] [Module ℝ H]
    {f : H → ℝ} {g : H → EReal} (hf : ConvexOn ℝ Set.univ f)
    (hg : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : H × ℝ | (f p.1 : EReal) + g p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, ereal_coe_add_le_iff] at hp₁ hp₂ ⊢
  have hcomb := hg (x := (p₁.1, p₁.2 - f p₁.1)) hp₁ (y := (p₂.1, p₂.2 - f p₂.1)) hp₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hcomb
  have hf_le := hf.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hf_le
  exact hcomb.trans (EReal.coe_le_coe_iff.2 (by linarith))

private lemma lowerSemicontinuous_coe_add {H : Type*} [TopologicalSpace H]
    {f : H → ℝ} {g : H → EReal} (hf : Continuous f)
    (hbot : ∀ x, g x ≠ ⊥) (hclosed : IsClosed {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    LowerSemicontinuous (fun x ↦ (f x : EReal) + g x) := by
  have hclosed_sum : IsClosed {p : H × ℝ | (f p.1 : EReal) + g p.1 ≤ (p.2 : EReal)} := by
    rw [show {p : H × ℝ | (f p.1 : EReal) + g p.1 ≤ (p.2 : EReal)} =
        (fun p : H × ℝ ↦ (p.1, p.2 - f p.1)) ⁻¹' {q : H × ℝ | g q.1 ≤ (q.2 : EReal)} by
      ext ⟨x, t⟩; exact ereal_coe_add_le_iff (f x) t (g x)]
    exact hclosed.preimage (continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst)))
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    rw [show (fun x ↦ (f x : EReal) + g x) ⁻¹' Set.Iic ⊥ = ∅ by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false,
        iff_false]
      exact fun h ↦ (EReal.add_eq_bot_iff.1 h).elim (EReal.coe_ne_bot _) (hbot x)]
    exact isClosed_empty
  | top =>
    rw [show (fun x ↦ (f x : EReal) + g x) ⁻¹' Set.Iic ⊤ = Set.univ by ext x; simp]
    exact isClosed_univ
  | coe r =>
    rw [show (fun x ↦ (f x : EReal) + g x) ⁻¹' Set.Iic (r : EReal) =
      (fun x : H ↦ (x, r)) ⁻¹' {p : H × ℝ | (f p.1 : EReal) + g p.1 ≤ (p.2 : EReal)} by ext x; simp]
    exact hclosed_sum.preimage (continuous_id.prodMk continuous_const)

/-! ### Part 1: Conjugate Second-Order Subdifferential Inversion -/

section ConjugateInversion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Fenchel-conjugate inversion for the second-order subdifferential**: for a lower
semicontinuous epigraph-convex functional `g : H → EReal` never taking `⊥` on a real Hilbert space
`H`, `u ∈ ∂²(g⋆)(z, y)(w) ↔ -w ∈ ∂²g(y, z)(-u)`. -/
theorem mem_innerSecondOrderSubdiff_fenchelConjugate_iff {g : H → EReal}
    (hbot : ∀ x, g x ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous g) (y z w u : H) :
    u ∈ innerSecondOrderSubdiff (TauCeti.fenchelConjugate (innerₗ H) g) z y w ↔
      -w ∈ innerSecondOrderSubdiff g y z (-u) := by
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hbot
  have hconv_conj := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) g
  have hgraph : SetValuedMap.graph (innerLimitingSubdiff (TauCeti.fenchelConjugate (innerₗ H) g)) =
      (swapCLE (H := H)) ⁻¹' SetValuedMap.graph (innerLimitingSubdiff g) := by
    ext ⟨v, x⟩
    simp only [SetValuedMap.mem_graph_iff, Set.mem_preimage, swapCLE,
      ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      innerLimitingSubdiff_eq_subdifferential_of_convex hconv_conj,
      innerLimitingSubdiff_eq_subdifferential_of_convex hconv]
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
      (x := x) (y := v) (by rw [flip_innerₗ]; exact congrFun hbiconj x)
    rwa [flip_innerₗ] at hrec
  have hcomp :
      ((innerSL ℝ u).comp (.fst ℝ H H) - (innerSL ℝ w).comp (.snd ℝ H H)).comp
        ((swapCLE (H := H)).symm : (H × H) →L[ℝ] (H × H)) =
      (innerSL ℝ (-w)).comp (.fst ℝ H H) - (innerSL ℝ (-u)).comp (.snd ℝ H H) := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    change ⟪u, b⟫_ℝ - ⟪w, a⟫_ℝ = ⟪-w, a⟫_ℝ - ⟪-u, b⟫_ℝ
    rw [inner_neg_left, inner_neg_left]; ring
  rw [mem_innerSecondOrderSubdiff_iff, mem_innerLimitingCoderivative_iff,
    mem_limitingCoderivative_iff, hgraph, mem_limitingNormalCone_preimage_iff (swapCLE (H := H)),
    hcomp]
  rfl

end ConjugateInversion

/-! ### Part 2: Polyhedral Generalized-Hessian Domain and Kernel Formulas -/

section PolyhedralKernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Generalized-Hessian domain containment for polyhedral convex functions**: if `g` is a
polyhedral convex function on a finite-dimensional real inner product space, `z ∈ ∂g(y)`, and
`u ∈ ∂²g(y, z)(w)`, then `w` lies in the parallel subspace `vectorSpan ℝ (∂g⋆(z))`. -/
theorem mem_vectorSpan_of_mem_innerSecondOrderSubdiff_polyhedral {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) {y z w u : H}
    (hz : z ∈ TauCeti.subdifferential (innerₗ H) g y)
    (hu : u ∈ innerSecondOrderSubdiff g y z w) :
    w ∈ vectorSpan ℝ
      (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] H × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  set E : Set (WithLp 2 (H × ℝ)) := e ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}
  have hE_poly : TauCeti.IsConvexPolyhedron E :=
    hg.isConvexPolyhedron_epigraph.preimage e.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨m, a, b, hE_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hE_poly
  have hy_top : g y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz
  set pBar : WithLp 2 (H × ℝ) := WithLp.toLp 2 (y, (g y).toReal)
  set wBar : WithLp 2 (H × ℝ) := WithLp.toLp 2 (z, (-1 : ℝ))
  have hwBar_N : wBar ∈ Optimization.normalCone E pBar :=
    subdiff_to_epigraph_normalCone hg.isProper.ne_bot hz
  obtain ⟨rU, rV, hrU_pos, hrV_pos, hred⟩ :=
    exists_reduction_lemma_isConvexPolyhedron hE_poly hwBar_N
  have hsub_eq : innerLimitingSubdiff g = TauCeti.subdifferential (innerₗ H) g :=
    funext fun x ↦ innerLimitingSubdiff_eq_subdifferential_of_convex hg.convex_epigraph x
  rw [mem_innerSecondOrderSubdiff_iff, hsub_eq, mem_innerLimitingCoderivative_iff_exists_seq] at hu
  rcases hu with ⟨yn, un, zn, wn, hreg, hyn, hzn, hwn, _⟩
  have hgy_lim : Tendsto (fun n ↦ (g (yn n)).toReal) atTop (𝓝 (g y).toReal) :=
    (hg.continuousOn_toReal_dom y hy_top).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyn
        (Eventually.of_forall fun n ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hreg n).1))
  have hpn_lim : Tendsto (fun n ↦ WithLp.toLp 2 (yn n, (g (yn n)).toReal)) atTop (𝓝 pBar) :=
    (e.symm.continuous.tendsto (y, (g y).toReal)).comp (hyn.prodMk_nhds hgy_lim)
  have hev_p : ∀ᶠ n in atTop, ‖WithLp.toLp 2 (yn n, (g (yn n)).toReal) - pBar‖ < rU / 2 :=
    (hpn_lim.eventually (Metric.ball_mem_nhds pBar (half_pos hrU_pos))).mono fun n hn ↦ by
      simpa [Metric.mem_ball, dist_eq_norm] using hn
  have hev_z : ∀ᶠ n in atTop, ‖zn n - z‖ < rV :=
    (hzn.eventually (Metric.ball_mem_nhds z hrV_pos)).mono fun n hn ↦ by
      simpa [Metric.mem_ball, dist_eq_norm] using hn
  set L : Submodule ℝ H :=
    vectorSpan ℝ (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z)
  refine L.isClosed_of_finiteDimensional.mem_of_tendsto hwn ?_
  filter_upwards [hev_p, hev_z] with n hpn_lt hzn_lt
  obtain ⟨s, hs_pos, hs_norm, hstep_val, hstep_sub⟩ :=
    exists_step_epigraph_line_of_innerRegularCoderivative hg hE_eq (hreg n) (half_pos hrU_pos)
  set vn : WithLp 2 (H × ℝ) := WithLp.toLp 2 (zn n - z, (0 : ℝ))
  have hvn_norm : ‖vn‖ < rV := by
    have hsq : ‖vn‖ ^ 2 = ‖zn n - z‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [vn]
    have heq : ‖vn‖ = ‖zn n - z‖ := by nlinarith [norm_nonneg vn, norm_nonneg (zn n - z)]
    rwa [heq]
  have hwv_eq : wBar + vn = WithLp.toLp 2 (zn n, (-1 : ℝ)) := by
    apply WithLp.ofLp_injective; ext <;> simp [wBar, vn]
  have hextract : ∀ (x' : H), zn n ∈ TauCeti.subdifferential (innerₗ H) g x' →
      ‖WithLp.toLp 2 (x', (g x').toReal) - pBar‖ < rU →
      x' ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z := by
    intro x' hzx' hx'_lt
    have hx'_top : g x' ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hzx'
    set q : WithLp 2 (H × ℝ) := WithLp.toLp 2 (x', (g x').toReal)
    have hq_N : wBar + vn ∈ Optimization.normalCone E (pBar + (q - pBar)) := by
      rw [add_sub_cancel, hwv_eq]; exact subdiff_to_epigraph_normalCone hg.isProper.ne_bot hzx'
    have horth : ⟪wBar, q - pBar⟫_ℝ = 0 :=
      (mem_polyhedralCriticalCone_iff.1 ((hred (q - pBar) vn hx'_lt hvn_norm).1 hq_N).1).2
    have hwBar_q : wBar ∈ Optimization.normalCone E q := by
      refine ⟨by simp [E, e, q, EReal.coe_toReal hx'_top (hg.isProper.ne_bot x')], fun r' hr' ↦ ?_⟩
      rw [show r' - q = (r' - pBar) - (q - pBar) by abel, inner_sub_right, horth, sub_zero]
      exact hwBar_N.2 r' hr'
    exact (mem_subdiff_conj_iff_polyhedral hg x' z).2
      (epigraph_normalCone_to_subdiff hg.isProper.ne_bot hx'_top hwBar_q)
  have hyn_mem := hextract (yn n) (hreg n).1 (hpn_lt.trans (half_lt_self hrU_pos))
  have hstep_dist :
      ‖WithLp.toLp 2 (yn n - s • wn n, (g (yn n - s • wn n)).toReal) - pBar‖ < rU := by
    rw [show WithLp.toLp 2 (yn n - s • wn n, (g (yn n - s • wn n)).toReal) - pBar =
        (WithLp.toLp 2 (yn n, (g (yn n)).toReal) - pBar) +
          s • WithLp.toLp 2 (-wn n, ⟪zn n, -wn n⟫_ℝ) by
      apply WithLp.ofLp_injective; ext
      · simp [pBar, smul_neg, sub_eq_add_neg]; abel
      · simp [pBar, hstep_val]; ring]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hstep_mem := hextract (yn n - s • wn n) hstep_sub hstep_dist
  have hsub_mem : s • wn n ∈ L := by
    rw [show s • wn n = yn n - (yn n - s • wn n) by abel]
    exact vsub_mem_vectorSpan ℝ hyn_mem hstep_mem
  have := L.smul_mem s⁻¹ hsub_mem
  rwa [inv_smul_smul₀ hs_pos.ne'] at this

/-- **Mordukhovich--Rockafellar generalized-Hessian kernel formula**: for a polyhedral convex
function `g` on a finite-dimensional real inner product space and `z ∈ ∂g(y)`,
`0 ∈ ∂²g(y, z)(d)` holds if and only if `d ∈ vectorSpan ℝ (∂g⋆(z))`. -/
theorem zero_mem_innerSecondOrderSubdiff_iff_mem_vectorSpan {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) {y z d : H}
    (hz : z ∈ TauCeti.subdifferential (innerₗ H) g y) :
    (0 : H) ∈ innerSecondOrderSubdiff g y z d ↔
      d ∈ vectorSpan ℝ
        (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) := by
  constructor
  · exact mem_vectorSpan_of_mem_innerSecondOrderSubdiff_polyhedral hg hz
  · intro hd
    let e : WithLp 2 (H × ℝ) ≃L[ℝ] H × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
    set E : Set (WithLp 2 (H × ℝ)) := e ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}
    have hE_poly : TauCeti.IsConvexPolyhedron E :=
      hg.isConvexPolyhedron_epigraph.preimage e.toContinuousLinearMap.toContinuousAffineMap
    obtain ⟨m, a, b, hE_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hE_poly
    obtain ⟨y₀, -, hy₀⟩ := exists_relint_face_point hg hE_eq hz
    obtain ⟨L, hL⟩ := hg.exists_lipschitzOn_dom
    have hreg_step : ∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
        (0 : H) ∈ innerRegularCoderivative (TauCeti.subdifferential (innerₗ H) g)
          ((1 - t) • y + t • y₀) z d := fun t ht ↦ by
      set yt : H := (1 - t) • y + t • y₀
      obtain ⟨hytF, horth_N⟩ := hy₀ t ht
      have hzt : z ∈ TauCeti.subdifferential (innerₗ H) g yt :=
        (mem_subdiff_conj_iff_polyhedral hg yt z).1 hytF
      have hyt_top : g yt ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hzt
      set pt : WithLp 2 (H × ℝ) := WithLp.toLp 2 (yt, (g yt).toReal)
      have hptE : pt ∈ E := by simp [E, e, pt, EReal.coe_toReal hyt_top (hg.isProper.ne_bot yt)]
      obtain ⟨rE, hrE_pos, hrE⟩ := exists_normalCone_subset_of_isConvexPolyhedron hE_poly hptE
      have hden_pos : 0 < 1 + (L : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one L.coe_nonneg
      rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff,
        mem_frechetNormalCone_iff_exists_pos]
      refine ⟨hzt, fun ε hε ↦ ⟨rE / (1 + (L : ℝ)), div_pos hrE_pos hden_pos,
        fun ⟨x', v'⟩ hmem hnorm ↦ ?_⟩⟩
      have hv' : v' ∈ TauCeti.subdifferential (innerₗ H) g x' := hmem
      have hx'_top : g x' ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv'
      have hx'_lt : ‖x' - yt‖ < rE / (1 + (L : ℝ)) :=
        (norm_fst_le ((x', v') - (yt, z))).trans_lt hnorm
      set q : WithLp 2 (H × ℝ) := WithLp.toLp 2 (x', (g x').toReal)
      have hqE : q ∈ E := by simp [E, e, q, EReal.coe_toReal hx'_top (hg.isProper.ne_bot x')]
      have hq_lt : ‖q - pt‖ < rE := by
        have hlip : |(g x').toReal - (g yt).toReal| ≤ (L : ℝ) * ‖x' - yt‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using
            (lipschitzOnWith_iff_dist_le_mul.1 hL) x' hx'_top yt hyt_top
        have hle := norm_toLp_prod_le (x' - yt) ((g x').toReal - (g yt).toReal)
        rw [show q - pt = WithLp.toLp 2 (x' - yt, (g x').toReal - (g yt).toReal) by
          apply WithLp.ofLp_injective; ext <;> simp [q, pt]]
        have hlt : ‖x' - yt‖ * (1 + (L : ℝ)) < rE := (lt_div_iff₀ hden_pos).1 hx'_lt
        linarith
      have h0 := horth_N d hd _
        (hrE q hqE hq_lt (subdiff_to_epigraph_normalCone hg.isProper.ne_bot hv'))
      rw [WithLp.prod_inner_apply] at h0
      simp only [Real.inner_apply, neg_mul, one_mul] at h0
      change ⟪(0 : H), x' - yt⟫_ℝ - ⟪d, v' - z⟫_ℝ ≤ ε * ‖(x', v') - (yt, z)‖
      rw [inner_zero_left, zero_sub, inner_sub_right, real_inner_comm v' d, real_inner_comm z d,
        show -(⟪v', d⟫_ℝ - ⟪z, d⟫_ℝ) = 0 by linarith]
      exact mul_nonneg hε.le (norm_nonneg _)
    have hsub_eq : innerLimitingSubdiff g = TauCeti.subdifferential (innerₗ H) g :=
      funext fun x ↦ innerLimitingSubdiff_eq_subdifferential_of_convex hg.convex_epigraph x
    rw [mem_innerSecondOrderSubdiff_iff, hsub_eq, mem_innerLimitingCoderivative_iff_exists_seq]
    let tn : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
    have htn_lim : Tendsto tn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun k ↦ (1 - tn k) • y + tn k • y₀, fun _ ↦ 0, fun _ ↦ z, fun _ ↦ d,
      fun k ↦ hreg_step (tn k) ⟨by dsimp [tn]; positivity,
        by dsimp [tn]; rw [div_le_one (by positivity)]; linarith⟩,
      ?_, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub htn_lim).smul_const y).add (htn_lim.smul_const y₀)

/-- **Conjugate generalized-Hessian zero-direction formula for polyhedral convex functions**:
if `g` is polyhedral convex and `z ∈ ∂g(y)`, then
`d ∈ ∂²(g⋆)(z, y)(0) ↔ d ∈ vectorSpan ℝ (∂g⋆(z))`. -/
theorem mem_innerSecondOrderSubdiff_fenchelConjugate_zero_iff {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) {y z d : H}
    (hz : z ∈ TauCeti.subdifferential (innerₗ H) g y) :
    d ∈ innerSecondOrderSubdiff (TauCeti.fenchelConjugate (innerₗ H) g) z y 0 ↔
      d ∈ vectorSpan ℝ
        (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) := by
  rw [mem_innerSecondOrderSubdiff_fenchelConjugate_iff hg.isProper.ne_bot hg.convex_epigraph
    hg.lowerSemicontinuous, neg_zero, zero_mem_innerSecondOrderSubdiff_iff_mem_vectorSpan hg hz,
    Submodule.neg_mem_iff]

/-- **Primal-dual kernel duality for polyhedral second-order subdifferentials**:
if `g` is polyhedral convex and `z ∈ ∂g(y)`, then
`0 ∈ ∂²g(y, z)(d) ↔ d ∈ ∂²(g⋆)(z, y)(0)`. -/
theorem zero_mem_innerSecondOrderSubdiff_iff_mem_fenchelConjugate_zero {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) {y z d : H}
    (hz : z ∈ TauCeti.subdifferential (innerₗ H) g y) :
    (0 : H) ∈ innerSecondOrderSubdiff g y z d ↔
      d ∈ innerSecondOrderSubdiff (TauCeti.fenchelConjugate (innerₗ H) g) z y 0 := by
  rw [zero_mem_innerSecondOrderSubdiff_iff_mem_vectorSpan hg hz,
    mem_innerSecondOrderSubdiff_fenchelConjugate_zero_iff hg hz]

end PolyhedralKernel

/-! ### Part 3: Tilt-Stability Characterization for Smooth-Plus-Polyhedral Composites -/

section CompositeTiltStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Tilt-stability characterization for smooth-plus-polyhedral convex composites**:
if `f : H → ℝ` is convex on `Set.univ` and `C²` at `xBar`, and `g : H → EReal` is a polyhedral
convex function on a finite-dimensional real inner product space, then `xBar` is a tilt-stable
local minimizer of `fun x ↦ (f x : EReal) + g x` if and only if `-gradient f xBar ∈ ∂g(xBar)` and
`LinearMap.ker (fderiv ℝ (gradient f) xBar).toLinearMap ⊓ vectorSpan ℝ (∂g⋆(-gradient f xBar)) = ⊥`.
-/
theorem isTiltStableMin_add_polyhedral_iff {f : H → ℝ} {g : H → EReal} {xBar : H}
    (hconv : ConvexOn ℝ Set.univ f) (hf : ContDiffAt ℝ 2 f xBar) (hg : IsPolyhedralConvexFun g) :
    IsTiltStableMin (fun x ↦ (f x : EReal) + g x) xBar ↔
      (-gradient f xBar) ∈ TauCeti.subdifferential (innerₗ H) g xBar ∧
        LinearMap.ker (fderiv ℝ (gradient f) xBar).toLinearMap ⊓
          vectorSpan ℝ
            (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g)
              (-gradient f xBar)) = ⊥ := by
  set φ : H → EReal := fun x ↦ (f x : EReal) + g x
  set zBar : H := -gradient f xBar
  set A : H →L[ℝ] H := fderiv ℝ (gradient f) xBar
  set L : Submodule ℝ H :=
    vectorSpan ℝ (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) zBar)
  have hf_cont : Continuous f :=
    continuousOn_univ.1 (by simpa only [interior_univ] using hconv.continuousOn_interior)
  have hφ_prop : TauCeti.IsProper φ := isProper_coe_add hg.isProper
  have hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_coe_add hconv hg.convex_epigraph
  have hφ_lsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_coe_add hf_cont hg.isProper.ne_bot hg.isClosed_epigraph
  have hfirst_iff : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ xBar ↔
      zBar ∈ TauCeti.subdifferential (innerₗ H) g xBar := by
    have hf1 : ContDiffAt ℝ 1 f xBar := hf.of_le one_le_two
    have hfd : fderiv ℝ f xBar = innerSL ℝ (gradient f xBar) := by
      have hg' := (hf1.differentiableAt one_ne_zero).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at hg'; rw [hg'.fderiv]; ext v; rfl
    rw [← innerLimitingSubdiff_eq_subdifferential_of_convex hφ_conv xBar,
      ← innerLimitingSubdiff_eq_subdifferential_of_convex hg.convex_epigraph xBar,
      mem_innerLimitingSubdiff_iff, mem_innerLimitingSubdiff_iff,
      show φ = fun y ↦ g y + (f y : EReal) by ext y; exact add_comm _ _,
      mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf1, hfd, ← map_sub, zero_sub]
  have hsum_rule : ∀ w u : H,
      u ∈ innerSecondOrderSubdiff φ xBar 0 w ↔
        u - A w ∈ innerSecondOrderSubdiff g xBar zBar w := fun w u ↦ by
    simpa only [φ, zBar, A, add_neg_cancel] using
      mem_innerSecondOrderSubdiff_add_coe_iff (g := g) (z := zBar) (w := w) (u := u) hf
  constructor
  · intro htilt
    have hzBar := hfirst_iff.1 (htilt.zero_mem_subdifferential hφ_conv)
    refine ⟨hzBar, ?_⟩
    obtain ⟨κ, hκ, r, hr, hloc⟩ :=
      exists_locally_lowerDefinite_of_isTiltStableMin hφ_prop hφ_conv hφ_lsc htilt
    have hld := hloc xBar 0 (hfirst_iff.2 hzBar) (by simpa using hr.le) (by simpa using hr.le)
    rw [eq_bot_iff]
    intro w ⟨hw_ker, hw_L⟩
    rw [Submodule.mem_bot]
    have h0φ : (0 : H) ∈ innerSecondOrderSubdiff φ xBar 0 w := by
      rw [hsum_rule, show A w = 0 from hw_ker, sub_zero]
      exact (zero_mem_innerSecondOrderSubdiff_iff_mem_vectorSpan hg hzBar).2 hw_L
    have hle := hld.apply h0φ
    rw [inner_zero_left] at hle
    have hsq : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hκ
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg w]) (norm_nonneg w))
  · rintro ⟨hzBar, hker⟩
    obtain ⟨κ, hκ, hquad⟩ := exists_pos_quadratic_lower_bound_on_submodule
      (adjoint_fderiv_gradient_eq_of_contDiffAt hf)
      (psd_fderiv_gradient_of_convexOn_contDiffAt hconv hf) hker
    refine isTiltStableMin_of_lowerDefinite_innerSecondOrderSubdiff_at hφ_prop hφ_conv hφ_lsc
      (hfirst_iff.2 hzBar) hκ fun w u hu ↦ ?_
    have hu' := (hsum_rule w u).1 hu
    have hw_L := mem_vectorSpan_of_mem_innerSecondOrderSubdiff_polyhedral hg hzBar hu'
    have hge_g := zero_le_inner_of_mem_innerSecondOrderSubdiff_of_convex hg.isProper
      hg.convex_epigraph hg.lowerSemicontinuous hu'
    rw [inner_sub_left] at hge_g
    linarith [hquad w hw_L]

end CompositeTiltStability

/-! ### Part 4: Concrete Examples -/

section Witnesses

private lemma mem_subdiff_abs_iff (x z : ℝ) :
    z ∈ TauCeti.subdifferential (innerₗ ℝ) (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) x ↔
      ∀ y : ℝ, |x| + z * (y - x) ≤ |y| := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨fun ⟨_, _, h⟩ y ↦ ?_, fun h ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩⟩
  · have hy := h y
    simp only [innerₗ_apply_apply, Real.inner_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
    linarith
  · simp only [innerₗ_apply_apply, Real.inner_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [h y]

private lemma subdiff_abs_conj_zero :
    TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (fun t : ℝ ↦ ((|t| : ℝ) : EReal))) 0 = {0} := by
  ext y
  rw [mem_subdiff_conj_iff_polyhedral isPolyhedralConvexFun_abs, mem_subdiff_abs_iff,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hy y' ↦ by simp [hy, abs_nonneg]⟩
  have h0 := h 0; simp only [zero_mul, add_zero, abs_zero] at h0
  exact abs_eq_zero.1 (le_antisymm h0 (abs_nonneg y))

private lemma subdiff_abs_conj_one :
    TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (fun t : ℝ ↦ ((|t| : ℝ) : EReal))) 1 = Set.Ici 0 := by
  ext y
  rw [mem_subdiff_conj_iff_polyhedral isPolyhedralConvexFun_abs, mem_subdiff_abs_iff, Set.mem_Ici]
  refine ⟨fun h ↦ ?_, fun hy y' ↦ by rw [abs_of_nonneg hy, one_mul]; linarith [le_abs_self y']⟩
  have h0 := h 0; simp only [one_mul, zero_sub, abs_zero] at h0; linarith [neg_le_abs y]

/-- At `(0, 0)`, the generalized Hessian kernel of `x ↦ |x|` on `ℝ` is trivial:
`0 ∈ ∂²|·|(0, 0)(d) ↔ d = 0`. -/
theorem zero_mem_innerSecondOrderSubdiff_abs_zero_zero_iff (d : ℝ) :
    (0 : ℝ) ∈ innerSecondOrderSubdiff (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 0 d ↔ d = 0 := by
  have hz : (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 := by
    rw [mem_subdiff_abs_iff]; intro y; simp [abs_nonneg]
  rw [zero_mem_innerSecondOrderSubdiff_iff_mem_vectorSpan isPolyhedralConvexFun_abs hz,
    subdiff_abs_conj_zero, vectorSpan_singleton, Submodule.mem_bot]

/-- At `(0, 1)`, every direction `d : ℝ` lies in the generalized Hessian kernel of `x ↦ |x|`:
`0 ∈ ∂²|·|(0, 1)(d)`. -/
theorem zero_mem_innerSecondOrderSubdiff_abs_zero_one (d : ℝ) :
    (0 : ℝ) ∈ innerSecondOrderSubdiff (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 1 d := by
  have hz : (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 := by
    rw [mem_subdiff_abs_iff]; intro y; simp [le_abs_self]
  rw [zero_mem_innerSecondOrderSubdiff_iff_mem_vectorSpan isPolyhedralConvexFun_abs hz,
    subdiff_abs_conj_one]
  have h1 : (1 : ℝ) ∈ vectorSpan ℝ (Set.Ici (0 : ℝ)) := by
    simpa only [vsub_eq_sub, sub_zero] using
      vsub_mem_vectorSpan ℝ (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
        (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
  simpa only [smul_eq_mul, mul_one] using (vectorSpan ℝ (Set.Ici (0 : ℝ))).smul_mem d h1

/-- The origin `0` is a tilt-stable local minimizer of `x ↦ |x|` on `ℝ` (the smooth part `f = 0`
has vanishing Hessian, while `vectorSpan ℝ (∂g⋆(0)) = ⊥`). -/
theorem isTiltStableMin_abs_zero :
    IsTiltStableMin (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 := by
  have hgrad0 : gradient (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 :=
    (hasGradientAt_iff_hasFDerivAt.2 (by rw [map_zero]; exact hasFDerivAt_const (0 : ℝ) 0)).gradient
  have htilt : IsTiltStableMin (fun x : ℝ ↦ (((0 : ℝ) : EReal) + ((|x| : ℝ) : EReal))) 0 := by
    rw [isTiltStableMin_add_polyhedral_iff (convexOn_const 0 convex_univ) contDiff_const.contDiffAt
      isPolyhedralConvexFun_abs, hgrad0, neg_zero, subdiff_abs_conj_zero, vectorSpan_singleton,
      inf_bot_eq]
    exact ⟨(mem_subdiff_abs_iff 0 0).2 fun y ↦ by simp [abs_nonneg], rfl⟩
  simpa only [EReal.coe_zero, zero_add] using htilt

/-- Sharpness witness for `isTiltStableMin_add_polyhedral_iff`: `0` is NOT a tilt-stable local
minimizer of `x ↦ -x + |x|` on `ℝ`, because `-gradient (fun x ↦ -x) 0 = 1 ∈ ∂|·|(0)` while
`ker (∇²f(0)) = ⊤` meets `vectorSpan ℝ (∂|·|⋆(1)) = ⊤` nontrivially. -/
theorem not_isTiltStableMin_neg_add_abs_zero :
    ¬ IsTiltStableMin (fun x : ℝ ↦ ((-x : ℝ) : EReal) + ((|x| : ℝ) : EReal)) 0 := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ -x) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hgrad_fun : gradient (fun t : ℝ ↦ -t) = fun _ : ℝ ↦ (-1 : ℝ) := funext fun x ↦
    (hasGradientAt_iff_hasFDerivAt.2
      (((hasFDerivAt_id x).neg).congr_fderiv (by ext; simp))).gradient
  rw [isTiltStableMin_add_polyhedral_iff hconv contDiff_neg.contDiffAt isPolyhedralConvexFun_abs,
    hgrad_fun, neg_neg, subdiff_abs_conj_one]
  rintro ⟨_, hker⟩
  have h1_ker : (1 : ℝ) ∈ LinearMap.ker (fderiv ℝ (fun _ : ℝ ↦ (-1 : ℝ)) 0).toLinearMap := by
    rw [LinearMap.mem_ker]; change fderiv ℝ (fun _ : ℝ ↦ (-1 : ℝ)) 0 1 = 0
    rw [fderiv_const_apply]; rfl
  have h1_span : (1 : ℝ) ∈ vectorSpan ℝ (Set.Ici (0 : ℝ)) := by
    simpa only [vsub_eq_sub, sub_zero] using
      vsub_mem_vectorSpan ℝ (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
        (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
  have h1_bot : (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ) := hker ▸ ⟨h1_ker, h1_span⟩
  rw [Submodule.mem_bot] at h1_bot
  exact one_ne_zero h1_bot

end Witnesses

end VariationalAnalysis
