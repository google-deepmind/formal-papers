/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.OptimalDesign.Basic

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Locally $D$-Optimal Designs, Kiefer–Wolfowitz Equivalence, and Wynn Recursion Bounds

This module builds on `PaperLib.Statistics.OptimalDesign.Basic` to develop:

1. **Locally $D$-optimal designs and the Kiefer–Wolfowitz equivalence theorem**:
   A finite-support design $\xi^*$ with $M(\xi^*) \succ 0$ is locally $D$-optimal for
   $f : \mathcal{X} \to \mathbb{R}^{\iota}$ if and only if
   $f(x)^{\top} M(\xi^*)^{-1} f(x) \le |\iota|$ for every $x \in \mathcal{X}$. The optimal
   information matrix $M(\xi^*)$ is unique, and a locally $D$-optimal design exists whenever
   $\mathcal{X}$ is compact and $f$ is continuous with spanning image.
2. **Deterministic Wynn recursion inequalities**:
   Uniform bounding constants $\gamma, \kappa > 0$ on compact regression families, small-oscillation
   exclusion for directional-variance maximizers, and the discrete decay-recursion threshold.
3. **Empirical information matrices and the rank-one determinant increment**:
   The totalized empirical Fisher information matrix `empiricalInfoMatrix`, the rank-one matrix
   determinant lemma $\det(M + c u u^{\top}) = \det(M) (1 + c \, u^{\top} M^{-1} u)$, and the exact
   one-step log-determinant increment along empirical updates.

## Main declarations

* `PaperLib.ProbabilityTheory.IsLocallyDOptimal`,
  `PaperLib.ProbabilityTheory.isLocallyDOptimal_iff`.
* `PaperLib.ProbabilityTheory.isLocallyDOptimal_iff_quadForm_le_card`,
  `PaperLib.ProbabilityTheory.IsLocallyDOptimal.infoMatrix_eq`,
  `PaperLib.ProbabilityTheory.exists_isLocallyDOptimal_of_compact`.
* `PaperLib.ProbabilityTheory.exists_norm_le_and_quadForm_ge_of_compact`,
  `PaperLib.ProbabilityTheory.notMem_of_isMaxOn_quadForm_of_osc_le`,
  `PaperLib.ProbabilityTheory.eventually_le_of_decay_step`.
* `PaperLib.ProbabilityTheory.empiricalInfoMatrix`,
  `PaperLib.ProbabilityTheory.empiricalInfoMatrix_def`,
  `PaperLib.ProbabilityTheory.empiricalInfoMatrix_eq_infoMatrix`,
  `PaperLib.ProbabilityTheory.empiricalInfoMatrix_posDef_of_ge`,
  `PaperLib.ProbabilityTheory.det_add_smul_elemInfoMatrix`,
  `PaperLib.ProbabilityTheory.log_det_empiricalInfoMatrix_succ_sub`.
-/

public section

open ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix Real

namespace PaperLib.ProbabilityTheory

/-! ### 1. Locally $D$-Optimal Designs and the Kiefer–Wolfowitz Equivalence Theorem -/

section KieferWolfowitz

variable {X ι : Type*}

/-- A discrete design `ξ_star` is locally $D$-optimal for `f : X → ι → ℝ` if its information
matrix `infoMatrix f ξ_star` is positive definite and maximizes `det (infoMatrix f ξ)` over all
discrete designs `ξ` on `X`. -/
@[expose]
def IsLocallyDOptimal [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    Prop :=
  (infoMatrix f ξ_star).PosDef ∧
    ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).det ≤ (infoMatrix f ξ_star).det

/-- Characterization of `IsLocallyDOptimal` via positive definiteness and determinant
maximality. -/
theorem isLocallyDOptimal_iff [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ_star : DiscreteDesign X) :
    IsLocallyDOptimal f ξ_star ↔
      (infoMatrix f ξ_star).PosDef ∧
        ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).det ≤ (infoMatrix f ξ_star).det :=
  Iff.rfl

/-- **Kiefer–Wolfowitz Equivalence Theorem**: for a discrete design `ξ_star` with positive-definite
information matrix `M_* = infoMatrix f ξ_star`, `ξ_star` is locally $D$-optimal if and only if
`f x ⬝ᵥ (M_*⁻¹ *ᵥ f x) ≤ Fintype.card ι` for every `x : X`. -/
theorem isLocallyDOptimal_iff_quadForm_le_card [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) {ξ_star : DiscreteDesign X} (hpos : (infoMatrix f ξ_star).PosDef) :
    IsLocallyDOptimal f ξ_star ↔
      ∀ x : X, f x ⬝ᵥ ((infoMatrix f ξ_star)⁻¹ *ᵥ f x) ≤ Fintype.card ι := by
  set M := infoMatrix f ξ_star
  constructor
  · intro hopt x
    by_contra hlt; push Not at hlt
    let B : Matrix ι ι ℝ := elemInfoMatrix (f x)
    let g : ℝ → ℝ := fun t ↦ Real.log (((1 - t) • M + t • B).det)
    have hB_psd : B.PosSemidef := elemInfoMatrix_posSemidef (f x)
    have hseg_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, ((1 - t) • M + t • B).PosDef := fun t ht ↦
      (hpos.smul (sub_pos.mpr ht.2)).add_posSemidef (hB_psd.smul ht.1)
    have hderiv_at0 : HasDerivAt g (Matrix.trace (M⁻¹ * (B - M))) 0 :=
      Matrix.hasDerivAt_log_det_segment hpos B
    have htr_val : Matrix.trace (M⁻¹ * (B - M)) =
        f x ⬝ᵥ (M⁻¹ *ᵥ f x) - (Fintype.card ι : ℝ) := by
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_elemInfoMatrix,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.trace_one]
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (nhdsWithin 0 {0}ᶜ)
        (nhds (Matrix.trace (M⁻¹ * (B - M)))) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_at0).congr fun t ↦ by simp [slope_def_field, sub_zero]
    have hev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < (g t - g 0) / t :=
      (hlim.mono_left (nhdsWithin_mono 0 fun y hy ↦ ne_of_gt hy)).eventually
        (Ioi_mem_nhds (by linarith))
    have hev_lt1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
      Filter.eventually_and.mpr ⟨self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)⟩
    obtain ⟨t, ht_pos_quot, ht_Ioo⟩ := (hev_pos.and hev_lt1).exists
    have hgt : g 0 < g t := by
      have hmul := mul_pos ht_pos_quot ht_Ioo.1
      rw [div_mul_cancel₀ _ ht_Ioo.1.ne'] at hmul; linarith
    have hdet_lt : M.det < ((1 - t) • M + t • B).det := by
      rw [show g 0 = Real.log M.det by simp [g]] at hgt
      exact (Real.log_lt_log_iff hpos.det_pos (hseg_pos t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).det_pos).mp hgt
    have hle := hopt.2 (DiscreteDesign.mix ξ_star (DiscreteDesign.dirac x) ht_Ioo.1.le ht_Ioo.2.le)
    rw [infoMatrix_mix, infoMatrix_dirac] at hle
    linarith
  · intro hbound
    refine ⟨hpos, fun ξ ↦ ?_⟩
    by_cases hξ_pos : (infoMatrix f ξ).PosDef
    · have hlog_le := Matrix.log_det_le_add_trace_mul_sub hpos hξ_pos
      have htr_le : Matrix.trace (M⁻¹ * (infoMatrix f ξ - M)) ≤ 0 := by
        rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_infoMatrix,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.trace_one]
        have hsum_le : ∑ x ∈ ξ.support, ξ x * (f x ⬝ᵥ (M⁻¹ *ᵥ f x)) ≤
            ∑ x ∈ ξ.support, ξ x * (Fintype.card ι : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hbound x) (ξ.apply_nonneg x)
        rw [← Finset.sum_mul, ξ.sum_support_eq_one, one_mul] at hsum_le; linarith
      exact (Real.log_le_log_iff hξ_pos.det_pos hpos.det_pos).mp (by linarith)
    · have hdet0 : (infoMatrix f ξ).det = 0 := by
        by_contra hne
        exact hξ_pos ((infoMatrix_posSemidef f ξ).posDef_iff_det_ne_zero.mpr hne)
      rw [hdet0]; exact hpos.det_pos.le

/-- Uniqueness of the locally $D$-optimal information matrix: any two locally $D$-optimal designs
for `f : X → ι → ℝ` induce the exact same Fisher information matrix. -/
theorem IsLocallyDOptimal.infoMatrix_eq [Fintype ι] [DecidableEq ι] {f : X → ι → ℝ}
    {ξ₁ ξ₂ : DiscreteDesign X} (h₁ : IsLocallyDOptimal f ξ₁) (h₂ : IsLocallyDOptimal f ξ₂) :
    infoMatrix f ξ₁ = infoMatrix f ξ₂ := by
  by_contra hne
  have hdet_eq : (infoMatrix f ξ₁).det = (infoMatrix f ξ₂).det := le_antisymm (h₂.2 ξ₁) (h₁.2 ξ₂)
  let ξm : DiscreteDesign X :=
    DiscreteDesign.mix ξ₁ ξ₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hMm : infoMatrix f ξm = (1 / 2 : ℝ) • infoMatrix f ξ₁ + (1 / 2 : ℝ) • infoMatrix f ξ₂ := by
    rw [infoMatrix_mix, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hMm_pos : (infoMatrix f ξm).PosDef := hMm ▸
    (h₁.1.smul (by norm_num : (0 : ℝ) < 1 / 2)).add (h₂.1.smul (by norm_num : (0 : ℝ) < 1 / 2))
  have hstrict := Matrix.strictConcaveOn_log_det_posDef.2 h₁.1 h₂.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  rw [← hMm, hdet_eq] at hstrict
  have hdet_lt : (infoMatrix f ξ₂).det < (infoMatrix f ξm).det :=
    (Real.log_lt_log_iff h₂.1.det_pos hMm_pos.det_pos).mp (by linarith)
  linarith [h₂.2 ξm]

private lemma isCompact_convexHull_range_of_continuous {X E : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {Φ : X → E} (hΦ : Continuous Φ) :
    IsCompact (convexHull ℝ (Set.range Φ)) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let n : ℕ := Module.finrank ℝ E + 1
  let Δ : Set (Fin n → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) ∩ {w | ∑ i, w i = 1}
  have hΔ : IsCompact Δ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  let ψ : (Fin n → ℝ) × (Fin n → X) → E := fun p ↦ ∑ i : Fin n, p.1 i • Φ (p.2 i)
  have hψ_cont : Continuous ψ := by fun_prop
  have hdom : IsCompact (Δ ×ˢ (Set.univ : Set (Fin n → X))) := hΔ.prod isCompact_univ
  suffices h : convexHull ℝ (Set.range Φ) = ψ '' (Δ ×ˢ (Set.univ : Set (Fin n → X))) by
    rw [h]; exact hdom.image hψ_cont
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨κ, hfin, z, w, hz, haff, hw_pos, hw_sum, hy_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hy
    have hcard : Fintype.card κ ≤ Fintype.card (Fin n) := by
      have h1 := AffineIndependent.card_le_finrank_succ haff
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
        Submodule.finrank_le _
      simpa [n] using h1.trans (Nat.add_le_add_right h2 1)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    choose x hx using fun i : κ ↦ hz (Set.mem_range_self i)
    let w' : Fin n → ℝ := fun j ↦ if hj : ∃ i : κ, e i = j then w hj.choose else 0
    let x' : Fin n → X := fun j ↦ if hj : ∃ i : κ, e i = j then x hj.choose else x₀
    have hw'_nn : ∀ j, 0 ≤ w' j := fun j ↦ by
      dsimp [w']; split_ifs with hj
      · exact (hw_pos hj.choose).le
      · exact le_rfl
    have hw'_sum : ∑ j : Fin n, w' j = 1 := by
      calc ∑ j : Fin n, w' j
          = ∑ j ∈ Finset.univ.map e, w' j := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
            dsimp [w']; split_ifs with h
            · exact (hj (Finset.mem_map.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩)).elim
            · rfl
        _ = ∑ i : κ, w' (e i) := Finset.sum_map _ e w'
        _ = ∑ i : κ, w i := Finset.sum_congr rfl fun i _ ↦ by
            dsimp [w']; split_ifs with h'
            · exact congrArg w (e.injective h'.choose_spec)
            · exact (h' ⟨i, rfl⟩).elim
        _ = 1 := hw_sum
    have hw'_mem : w' ∈ Δ := ⟨fun j _ ↦ ⟨hw'_nn j,
      hw'_sum ▸ Finset.single_le_sum (fun k _ ↦ hw'_nn k) (Finset.mem_univ j)⟩, hw'_sum⟩
    refine ⟨(w', x'), ⟨hw'_mem, Set.mem_univ _⟩, ?_⟩
    calc ψ (w', x')
        = ∑ j ∈ Finset.univ.map e, w' j • Φ (x' j) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
          dsimp [w']; split_ifs with h
          · exact (hj (Finset.mem_map.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩)).elim
          · simp
      _ = ∑ i : κ, w' (e i) • Φ (x' (e i)) := Finset.sum_map _ e _
      _ = ∑ i : κ, w i • z i := Finset.sum_congr rfl fun i _ ↦ by
          dsimp [w', x']; split_ifs with h'
          · rw [e.injective h'.choose_spec, hx i]
          · exact (h' ⟨i, rfl⟩).elim
      _ = y := hy_eq
  · rintro _ ⟨⟨w, x⟩, ⟨⟨hw_Icc, hw_sum⟩, _⟩, rfl⟩
    exact (convex_convexHull ℝ (Set.range Φ)).sum_mem
      (fun i _ ↦ (hw_Icc i (Set.mem_univ i)).1) hw_sum
      fun i _ ↦ subset_convexHull ℝ (Set.range Φ) ⟨x i, rfl⟩

/-- **Existence of a locally $D$-optimal design** on a compact design space: if `X` is compact and
nonempty, `f : X → ι → ℝ` is continuous, and `Set.range f` spans `ι → ℝ`, then there exists a
locally $D$-optimal discrete design `ξ_star : DiscreteDesign X`. -/
theorem exists_isLocallyDOptimal_of_compact [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ) (hf : Continuous f)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    ∃ ξ_star : DiscreteDesign X, IsLocallyDOptimal f ξ_star := by
  classical
  let Φ : X → Matrix ι ι ℝ := fun x ↦ elemInfoMatrix (f x)
  have hΦ_cont : Continuous Φ :=
    continuous_matrix fun i j ↦ ((continuous_apply i).comp hf).mul ((continuous_apply j).comp hf)
  let K : Set (Matrix ι ι ℝ) := convexHull ℝ (Set.range Φ)
  have hK_cpt : IsCompact K := isCompact_convexHull_range_of_continuous hΦ_cont
  have hK_ne : K.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›; exact ⟨Φ x₀, subset_convexHull ℝ _ ⟨x₀, rfl⟩⟩
  have hM_mem_K : ∀ ξ : DiscreteDesign X, infoMatrix f ξ ∈ K := fun ξ ↦
    (convex_convexHull ℝ _).sum_mem (fun x _ ↦ ξ.apply_nonneg x) ξ.sum_support_eq_one
      fun x _ ↦ subset_convexHull ℝ _ ⟨x, rfl⟩
  have hK_to_design : ∀ M ∈ K, ∃ ξ : DiscreteDesign X, infoMatrix f ξ = M := fun M hM ↦ by
    obtain ⟨κ, _, w, z, hw0, hw1, hz, rfl⟩ :=
      (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hM
    choose x hx using fun i : κ ↦ hz i
    refine ⟨DiscreteDesign.finsetComb Finset.univ w (fun i ↦ DiscreteDesign.dirac (x i))
      (fun i _ ↦ hw0 i) hw1, ?_⟩
    rw [infoMatrix_finsetComb]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [infoMatrix_dirac]; exact congrArg (w i • ·) (hx i)
  obtain ⟨M_star, hM_star_K, hM_star_max⟩ :=
    hK_cpt.exists_isMaxOn hK_ne continuous_id.matrix_det.continuousOn
  obtain ⟨ξ_star, hξ_star_eq⟩ := hK_to_design M_star hM_star_K
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range f)
  have hs_top : Submodule.span ℝ (Set.range ((↑) : s → ι → ℝ)) = ⊤ := by
    simpa [Subtype.range_coe] using hs_span.trans hspan
  let b : Module.Basis s ℝ (ι → ℝ) := Module.Basis.mk hs_li (le_of_eq hs_top.symm)
  have _ : Finite s := Module.Finite.finite_basis b
  let _ : Fintype s := Fintype.ofFinite s
  have hpos_exists : ∃ ξ₀ : DiscreteDesign X, (infoMatrix f ξ₀).PosDef := by
    cases isEmpty_or_nonempty s with
    | inl hs_empty =>
      obtain ⟨x₀⟩ := ‹Nonempty X›
      refine ⟨DiscreteDesign.dirac x₀, ?_⟩
      rw [infoMatrix_posDef_iff_span_eq_top, eq_top_iff]
      intro v _
      have hv_top : v ∈ Submodule.span ℝ (Set.range ((↑) : s → ι → ℝ)) := hs_top ▸ Submodule.mem_top
      rw [Set.range_eq_empty _, Submodule.span_empty, Submodule.mem_bot] at hv_top
      rw [hv_top]; exact Submodule.zero_mem _
    | inr hs_ne =>
      choose x_s hx_s using fun u : s ↦ hs_sub u.property
      let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
      refine ⟨DiscreteDesign.empiricalFin Fintype.card_pos (fun i ↦ x_s (e i)), ?_⟩
      rw [infoMatrix_posDef_iff_span_eq_top, DiscreteDesign.empiricalFin_support, eq_top_iff]
      intro v _
      refine Submodule.span_mono ?_ (hs_top ▸ Submodule.mem_top : v ∈ _)
      rintro _ ⟨u, rfl⟩
      refine ⟨x_s u, ?_, hx_s u⟩
      rw [Finset.coe_image, Set.mem_image]
      exact ⟨e.symm u, Finset.mem_univ _, by simp⟩
  obtain ⟨ξ₀, hξ₀_pos⟩ := hpos_exists
  have hM_star_det_pos : 0 < (infoMatrix f ξ_star).det := by
    rw [hξ_star_eq]; exact lt_of_lt_of_le hξ₀_pos.det_pos (hM_star_max (hM_mem_K ξ₀))
  have hM_star_pos : (infoMatrix f ξ_star).PosDef :=
    (infoMatrix_posSemidef f ξ_star).posDef_iff_det_ne_zero.mpr hM_star_det_pos.ne'
  exact ⟨ξ_star, hM_star_pos, fun ξ ↦ hξ_star_eq ▸ hM_star_max (hM_mem_K ξ)⟩

end KieferWolfowitz

/-! ### 2. Deterministic Wynn Recursion Inequalities -/

section WynnRecursion

/-- **Uniform regression-vector bounding constants** on compact domains: for a compact nonempty
design space `X`, compact nonempty parameter space `Θ`, and continuous family
`f : Θ → X → EuclideanSpace ℝ (Fin p)` (`p ≥ 1`) whose image `Set.range (f θ)` spans
`EuclideanSpace ℝ (Fin p)` for every `θ`, there exist strictly positive constants `γ > 0` and
`κ > 0` such that `‖f θ x‖ ≤ γ` for all `θ, x`, `κ ≤ γ ^ 2`, and for every `θ` and `v` there
exists `x : X` with `κ * ‖v‖ ^ 2 ≤ ⟪v, f θ x⟫_ℝ ^ 2`. -/
theorem exists_norm_le_and_quadForm_ge_of_compact {X Θ : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    {p : ℕ} [NeZero p] (f : Θ → X → EuclideanSpace ℝ (Fin p))
    (hf : Continuous (Function.uncurry f))
    (hspan : ∀ θ : Θ, Submodule.span ℝ (Set.range (f θ)) = ⊤) :
    ∃ γ κ : ℝ, 0 < γ ∧ 0 < κ ∧ κ ≤ γ ^ 2 ∧
      (∀ θ x, ‖f θ x‖ ≤ γ) ∧
      (∀ θ (v : EuclideanSpace ℝ (Fin p)), ∃ x : X, κ * ‖v‖ ^ 2 ≤ ⟪v, f θ x⟫_ℝ ^ 2) := by
  have hmax_norm : ∃ z₀ ∈ (Set.univ : Set (Θ × X)),
      IsMaxOn (fun z : Θ × X ↦ ‖Function.uncurry f z‖) Set.univ z₀ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
  rcases hmax_norm with ⟨z₀, _, hz₀_max⟩
  let γ : ℝ := ‖Function.uncurry f z₀‖
  have hγ_nn : 0 ≤ γ := norm_nonneg _
  have hγ_bound : ∀ θ x, ‖f θ x‖ ≤ γ := fun θ x ↦ by
    simpa [Function.uncurry, γ] using hz₀_max (Set.mem_univ (θ, x))
  let S : Set (EuclideanSpace ℝ (Fin p)) := Metric.sphere 0 1
  let v₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, NeZero.pos p⟩ 1
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  have hv₀S : v₀ ∈ S := by rw [Metric.mem_sphere, dist_zero_right]; exact hv₀_norm
  rcases ‹Nonempty Θ› with ⟨θ₀⟩
  have hprod_cpt : IsCompact (S ×ˢ (Set.univ : Set Θ)) := (isCompact_sphere 0 1).prod isCompact_univ
  let U : {xc : X × ℝ // 0 < xc.2} → Set (EuclideanSpace ℝ (Fin p) × Θ) :=
    fun i ↦ {r | i.val.2 < ⟪r.1, f r.2 i.val.1⟫_ℝ ^ 2}
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦
    isOpen_lt continuous_const
      ((Continuous.inner continuous_fst (hf.comp (continuous_snd.prodMk continuous_const))).pow 2)
  have hcover : S ×ˢ (Set.univ : Set Θ) ⊆ ⋃ i, U i := by
    rintro ⟨v, θ⟩ ⟨hvS, _⟩
    have hv_norm : ‖v‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hvS
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
    have hex_ne : ∃ x : X, ⟪v, f θ x⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall
      have hvv : ⟪v, v⟫_ℝ = 0 := by
        have hv_mem : v ∈ Submodule.span ℝ (Set.range (f θ)) := hspan θ ▸ Submodule.mem_top
        refine Submodule.span_induction (p := fun w _ ↦ ⟪v, w⟫_ℝ = 0) ?_ (inner_zero_right v)
          (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hv_mem
        rintro _ ⟨x, rfl⟩; exact hall x
      exact hv_ne (inner_self_eq_zero.mp hvv)
    rcases hex_ne with ⟨x, hx⟩
    have hpos : 0 < ⟪v, f θ x⟫_ℝ ^ 2 := sq_pos_of_ne_zero hx
    exact Set.mem_iUnion.mpr ⟨⟨(x, ⟪v, f θ x⟫_ℝ ^ 2 / 2), half_pos hpos⟩, half_lt_self hpos⟩
  have hfin := hprod_cpt.elim_finite_subcover U hU_open hcover
  rcases hfin with ⟨t, ht_cov⟩
  have ht_ne : t.Nonempty := by
    have hmem : (v₀, θ₀) ∈ ⋃ i ∈ t, U i := ht_cov (Set.mk_mem_prod hv₀S (Set.mem_univ θ₀))
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  let κ : ℝ := t.inf' ht_ne fun i ↦ i.val.2
  have hκ_pos : 0 < κ := (Finset.lt_inf'_iff ht_ne).mpr fun i _ ↦ i.property
  have hκ_le : ∀ i ∈ t, κ ≤ i.val.2 := fun i hi ↦ Finset.inf'_le (fun j ↦ j.val.2) hi
  have hunit : ∀ (u : EuclideanSpace ℝ (Fin p)) (θ : Θ), u ∈ S →
      ∃ x : X, κ ≤ ⟪u, f θ x⟫_ℝ ^ 2 := fun u θ huS ↦ by
    have hmem : (u, θ) ∈ ⋃ i ∈ t, U i := ht_cov (Set.mk_mem_prod huS (Set.mem_univ θ))
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hi, hUi⟩
    exact ⟨i.val.1, (hκ_le i hi).trans hUi.le⟩
  have hκ_le_γ2 : κ ≤ γ ^ 2 := by
    rcases hunit v₀ θ₀ hv₀S with ⟨x, hx⟩
    have hcs : |⟪v₀, f θ₀ x⟫_ℝ| ≤ γ := by
      have h1 := abs_real_inner_le_norm v₀ (f θ₀ x)
      rw [hv₀_norm, one_mul] at h1; exact h1.trans (hγ_bound _ _)
    exact hx.trans (sq_le_sq.mpr (by rwa [abs_of_nonneg hγ_nn]))
  have hγ_pos : 0 < γ := by
    by_contra h; push Not at h
    have hγ0 : γ = 0 := le_antisymm h hγ_nn
    rw [hγ0] at hκ_le_γ2; nlinarith
  refine ⟨γ, κ, hγ_pos, hκ_pos, hκ_le_γ2, hγ_bound, fun θ v ↦ ?_⟩
  by_cases hv : v = 0
  · rcases ‹Nonempty X› with ⟨x₀⟩; exact ⟨x₀, by rw [hv, norm_zero, inner_zero_left]; norm_num⟩
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin p) := ‖v‖⁻¹ • v
    have huS : u ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
    rcases hunit u θ huS with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hmul : κ * ‖v‖ ^ 2 ≤ ⟪u, f θ x⟫_ℝ ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    have hrhs : ⟪u, f θ x⟫_ℝ ^ 2 * ‖v‖ ^ 2 = ⟪v, f θ x⟫_ℝ ^ 2 := by
      rw [show ⟪u, f θ x⟫_ℝ = ‖v‖⁻¹ * ⟪v, f θ x⟫_ℝ by rw [real_inner_smul_left]]
      field_simp [hnv.ne']
    rwa [hrhs] at hmul

private lemma dotProduct_mulVec_sq_le_of_posSemidef {ι : Type*} [Fintype ι]
    {N : Matrix ι ι ℝ} (hN : N.PosSemidef) (a b : ι → ℝ) :
    (a ⬝ᵥ (N *ᵥ b)) ^ 2 ≤ (a ⬝ᵥ (N *ᵥ a)) * (b ⬝ᵥ (N *ᵥ b)) := by
  have hNt : Nᵀ = N := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hN.isHermitian.eq
  have hsymm : ∀ u v : ι → ℝ, u ⬝ᵥ (N *ᵥ v) = v ⬝ᵥ (N *ᵥ u) := fun u v ↦ by
    calc
      u ⬝ᵥ (N *ᵥ v) = (u ᵥ* N) ⬝ᵥ v := Matrix.dotProduct_mulVec u N v
      _ = (Nᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (N *ᵥ u) := by rw [hNt, dotProduct_comm]
  have hnonneg : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (N *ᵥ v) := fun v ↦ by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hN).2 v
  have hquad : ∀ t : ℝ, 0 ≤ (a ⬝ᵥ (N *ᵥ a)) + 2 * t * (a ⬝ᵥ (N *ᵥ b)) + t ^ 2 * (b ⬝ᵥ (N *ᵥ b)) :=
    fun t ↦ by
      have h0 := hnonneg (a + t • b)
      have hexp : (a + t • b) ⬝ᵥ (N *ᵥ (a + t • b)) =
          (a ⬝ᵥ (N *ᵥ a)) + 2 * t * (a ⬝ᵥ (N *ᵥ b)) + t ^ 2 * (b ⬝ᵥ (N *ᵥ b)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hsymm b a]
        simp only [smul_eq_mul]; ring
      linarith
  have hbb := hnonneg b
  by_cases hbb0 : b ⬝ᵥ (N *ᵥ b) = 0
  · have hab0 : a ⬝ᵥ (N *ᵥ b) = 0 := by
      by_contra hne
      have hspec := hquad (-(a ⬝ᵥ (N *ᵥ a) + 1) / (2 * (a ⬝ᵥ (N *ᵥ b))))
      rw [hbb0, mul_zero, add_zero] at hspec
      have hcancel : 2 * (-(a ⬝ᵥ (N *ᵥ a) + 1) / (2 * (a ⬝ᵥ (N *ᵥ b)))) * (a ⬝ᵥ (N *ᵥ b)) =
          -(a ⬝ᵥ (N *ᵥ a) + 1) := by field_simp
      linarith
    rw [hab0, hbb0]; norm_num
  · have hbb_pos : 0 < b ⬝ᵥ (N *ᵥ b) := lt_of_le_of_ne hbb (Ne.symm hbb0)
    have hmul := mul_nonneg hbb (hquad (-(a ⬝ᵥ (N *ᵥ b)) / (b ⬝ᵥ (N *ᵥ b))))
    have hsimp : (b ⬝ᵥ (N *ᵥ b)) *
        ((a ⬝ᵥ (N *ᵥ a)) + 2 * (-(a ⬝ᵥ (N *ᵥ b)) / (b ⬝ᵥ (N *ᵥ b))) * (a ⬝ᵥ (N *ᵥ b)) +
          (-(a ⬝ᵥ (N *ᵥ b)) / (b ⬝ᵥ (N *ᵥ b))) ^ 2 * (b ⬝ᵥ (N *ᵥ b))) =
        (a ⬝ᵥ (N *ᵥ a)) * (b ⬝ᵥ (N *ᵥ b)) - (a ⬝ᵥ (N *ᵥ b)) ^ 2 := by
      field_simp [hbb_pos.ne']; ring
    linarith

/-- **Small-oscillation exclusion lemma for Wynn maximizers**:
Let `f : X → ι → ℝ` (`[Fintype ι] [Nonempty ι]`) satisfy `0 < κ` and
`∀ v : EuclideanSpace ℝ ι, ∃ x, κ * ‖v‖ ^ 2 ≤ ⟪v, WithLp.toLp 2 (f x)⟫_ℝ ^ 2`.
Let `ξ : DiscreteDesign X` have positive-definite information matrix `M = infoMatrix f ξ`,
let `0 < η < 1`, and let `S ⊆ X` satisfy
`‖WithLp.toLp 2 (f x - f z)‖ ≤ η * Real.sqrt κ` for all `x, z ∈ S` and
`ξ.mass S > ((1 - η) ^ 2 * |ι|)⁻¹`. Then no global maximizer `x_next` of
`x ↦ f x ⬝ᵥ (M⁻¹ *ᵥ f x)` over `X` belongs to `S`. -/
theorem notMem_of_isMaxOn_quadForm_of_osc_le {X ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (f : X → ι → ℝ) {κ η : ℝ} (hκ : 0 < κ) (hη0 : 0 < η) (hη1 : η < 1)
    (hκ_bound : ∀ v : EuclideanSpace ℝ ι,
      ∃ x : X, κ * ‖v‖ ^ 2 ≤ ⟪v, WithLp.toLp 2 (f x)⟫_ℝ ^ 2)
    {ξ : DiscreteDesign X} (hpos : (infoMatrix f ξ).PosDef)
    {S : Set X} (hosc : ∀ x ∈ S, ∀ z ∈ S, ‖WithLp.toLp 2 (f x - f z)‖ ≤ η * Real.sqrt κ)
    (hmass : ((1 - η) ^ 2 * (Fintype.card ι : ℝ))⁻¹ < ξ.mass S)
    {x_next : X}
    (hmax : ∀ x : X,
      f x ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x) ≤ f x_next ⬝ᵥ ((infoMatrix f ξ)⁻¹ *ᵥ f x_next)) :
    x_next ∉ S := by
  classical
  intro hxS
  set M : Matrix ι ι ℝ := infoMatrix f ξ
  set a : ι → ℝ := f x_next
  set d_max : ℝ := a ⬝ᵥ (M⁻¹ *ᵥ a)
  have hp_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hMinv_pos : M⁻¹.PosDef := hpos.inv
  have hd_ge_p : (Fintype.card ι : ℝ) ≤ d_max := by
    have hsum_eq : ∑ x ∈ ξ.support, ξ x * (f x ⬝ᵥ (M⁻¹ *ᵥ f x)) = (Fintype.card ι : ℝ) :=
      sum_quadForm_inv_infoMatrix_eq_card f ξ hpos
    have hsum_le : ∑ x ∈ ξ.support, ξ x * (f x ⬝ᵥ (M⁻¹ *ᵥ f x)) ≤
        ∑ x ∈ ξ.support, ξ x * d_max :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hmax x) (ξ.apply_nonneg x)
    rw [hsum_eq, ← Finset.sum_mul, ξ.sum_support_eq_one, one_mul] at hsum_le
    exact hsum_le
  have hd_pos : 0 < d_max := lt_of_lt_of_le hp_pos hd_ge_p
  set w : ι → ℝ := M⁻¹ *ᵥ a
  have hwa : w ⬝ᵥ a = d_max := dotProduct_comm (M⁻¹ *ᵥ a) a
  have hwMw : w ⬝ᵥ (M *ᵥ w) = d_max := by
    have hM_mul_inv : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
    rw [show M *ᵥ w = a by rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec], hwa]
  set wE : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  obtain ⟨x_star, hx_star⟩ := hκ_bound wE
  have hinner_eq : ⟪wE, WithLp.toLp 2 (f x_star)⟫_ℝ = a ⬝ᵥ (M⁻¹ *ᵥ f x_star) := by
    have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hMinv_pos.isHermitian.eq
    calc
      ⟪wE, WithLp.toLp 2 (f x_star)⟫_ℝ = (M⁻¹ *ᵥ a) ⬝ᵥ f x_star := by
        simp [wE, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      _ = (a ᵥ* (M⁻¹)ᵀ) ⬝ᵥ f x_star := by rw [← Matrix.vecMul_transpose]
      _ = a ⬝ᵥ (M⁻¹ *ᵥ f x_star) := by rw [hMinv_symm, ← Matrix.dotProduct_mulVec]
  have hκw_sq : κ * ‖wE‖ ^ 2 ≤ d_max ^ 2 := by
    rw [hinner_eq] at hx_star
    have hcs := dotProduct_mulVec_sq_le_of_posSemidef hMinv_pos.posSemidef a (f x_star)
    have hprod_le : d_max * (f x_star ⬝ᵥ (M⁻¹ *ᵥ f x_star)) ≤ d_max * d_max :=
      mul_le_mul_of_nonneg_left (hmax x_star) hd_pos.le
    exact hx_star.trans (by simpa [d_max, pow_two] using hcs.trans hprod_le)
  have hnorm_w_le : ‖wE‖ ≤ d_max / Real.sqrt κ := by
    have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    rw [le_div_iff₀ hsqrt_pos]
    have hsq : (‖wE‖ * Real.sqrt κ) ^ 2 ≤ d_max ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hκ.le, mul_comm]; exact hκw_sq
    nlinarith [norm_nonneg wE]
  have hterm_ge : ∀ x ∈ S, (1 - η) ^ 2 * d_max ^ 2 ≤ (w ⬝ᵥ f x) ^ 2 := fun x hx ↦ by
    have hdiff_eq : w ⬝ᵥ a - w ⬝ᵥ f x = ⟪wE, WithLp.toLp 2 (f x_next - f x)⟫_ℝ := by
      simp [wE, a, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hdiff_abs : |w ⬝ᵥ a - w ⬝ᵥ f x| ≤ ‖wE‖ * ‖WithLp.toLp 2 (f x_next - f x)‖ := by
      rw [hdiff_eq]; exact abs_real_inner_le_norm wE (WithLp.toLp 2 (f x_next - f x))
    have hosc_le : ‖WithLp.toLp 2 (f x_next - f x)‖ ≤ η * Real.sqrt κ := hosc x_next hxS x hx
    have hmul_le : ‖wE‖ * ‖WithLp.toLp 2 (f x_next - f x)‖ ≤ η * d_max := by
      have h1 : ‖wE‖ * ‖WithLp.toLp 2 (f x_next - f x)‖ ≤
          (d_max / Real.sqrt κ) * (η * Real.sqrt κ) :=
        mul_le_mul hnorm_w_le hosc_le (norm_nonneg _) (div_nonneg hd_pos.le (Real.sqrt_nonneg κ))
      have hsqrt_ne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
      have h2 : (d_max / Real.sqrt κ) * (η * Real.sqrt κ) = η * d_max := by
        field_simp [hsqrt_ne]
      exact h2 ▸ h1
    have hwf_ge : (1 - η) * d_max ≤ w ⬝ᵥ f x := by
      have hle' := (abs_le.mp (hdiff_abs.trans hmul_le)).2
      rw [hwa] at hle'; linarith
    have h0 : 0 ≤ (1 - η) * d_max := mul_nonneg (sub_nonneg.mpr hη1.le) hd_pos.le
    calc
      (1 - η) ^ 2 * d_max ^ 2 = ((1 - η) * d_max) ^ 2 := by ring
      _ ≤ (w ⬝ᵥ f x) ^ 2 := by nlinarith
  have hsum_ge : ξ.mass S * ((1 - η) ^ 2 * d_max ^ 2) ≤ d_max := by
    refine le_trans ?_ hwMw.le
    rw [dotProduct_infoMatrix_mulVec, DiscreteDesign.mass_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hterm_ge x hx) (ξ.apply_nonneg x)
    · simp only [hx, ↓reduceIte, zero_mul]; exact mul_nonneg (ξ.apply_nonneg x) (sq_nonneg _)
  have hmass_le : ξ.mass S * ((1 - η) ^ 2 * (Fintype.card ι : ℝ)) ≤ 1 := by
    have hprod : ξ.mass S * ((1 - η) ^ 2 * (Fintype.card ι : ℝ)) * d_max ≤ 1 * d_max := by
      rw [one_mul]
      have h1 : ξ.mass S * ((1 - η) ^ 2 * (Fintype.card ι : ℝ)) * d_max ≤
          ξ.mass S * ((1 - η) ^ 2 * d_max ^ 2) := by
        rw [show ξ.mass S * ((1 - η) ^ 2 * d_max ^ 2) =
            ξ.mass S * ((1 - η) ^ 2 * d_max) * d_max by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_ge_p (sq_nonneg _))
            (ξ.mass_nonneg S)) hd_pos.le
      exact h1.trans hsum_ge
    nlinarith
  have hdenom_pos : 0 < (1 - η) ^ 2 * (Fintype.card ι : ℝ) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hη1)) hp_pos
  have hcontr : 1 < ξ.mass S * ((1 - η) ^ 2 * (Fintype.card ι : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hmass hdenom_pos
    rwa [inv_mul_cancel₀ hdenom_pos.ne'] at hmul
  linarith

/-- **Discrete decay-recursion threshold**:
if `n_st ≥ 1`, `0 < β < β_tilde` with `β ≤ 1`, and for all `n ≥ n_st`:
`β_seq n ≤ 1`, `β < β_seq n → β_seq (n + 1) ≤ (n / (n + 1)) * β_seq n`, and
`β_seq n ≤ β → β_seq (n + 1) ≤ β_seq n + 1 / (n + 1)`,
then `β_seq n ≤ β_tilde` for all `n ≥ ⌈β⁻¹⌉₊ * max n_st ⌈1 / (β_tilde - β)⌉₊`. -/
theorem eventually_le_of_decay_step {β_seq : ℕ → ℝ} {n_st : ℕ} (hn_st : 1 ≤ n_st)
    {β β_tilde : ℝ} (hβ_pos : 0 < β) (hβ_le1 : β ≤ 1) (hβ_lt : β < β_tilde)
    (hle1 : ∀ n, n_st ≤ n → β_seq n ≤ 1)
    (hdecay : ∀ n, n_st ≤ n → β < β_seq n → β_seq (n + 1) ≤ ((n : ℝ) / (n + 1 : ℝ)) * β_seq n)
    (hstep : ∀ n, n_st ≤ n → β_seq n ≤ β → β_seq (n + 1) ≤ β_seq n + 1 / (n + 1 : ℝ)) :
    ∀ n, Nat.ceil β⁻¹ * max n_st (Nat.ceil (1 / (β_tilde - β))) ≤ n → β_seq n ≤ β_tilde := by
  let m : ℕ := max n_st (Nat.ceil (1 / (β_tilde - β)))
  have hm_ge_nst : n_st ≤ m := le_max_left _ _
  have hm_ge_1 : 1 ≤ m := hn_st.trans hm_ge_nst
  have hdiff_pos : 0 < β_tilde - β := sub_pos.mpr hβ_lt
  have hinv_m_le : ∀ k, m ≤ k → 1 / ((k : ℝ) + 1) ≤ β_tilde - β := fun k hk ↦ by
    have hceil_le : 1 / (β_tilde - β) ≤ (Nat.ceil (1 / (β_tilde - β)) : ℝ) := Nat.le_ceil _
    have hm_cast : (Nat.ceil (1 / (β_tilde - β)) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    have hk_cast : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : 1 / (β_tilde - β) ≤ (k : ℝ) + 1) hdiff_pos.le
    rw [mul_one_div_cancel hdiff_pos.ne'] at h2; linarith
  have hstay : ∀ k, m ≤ k → β_seq k ≤ β_tilde → ∀ n, k ≤ n → β_seq n ≤ β_tilde := by
    intro k hk hβk n hkn
    induction n, hkn using Nat.le_induction with
    | base => exact hβk
    | succ r hr ih =>
      have hr_m : m ≤ r := hk.trans hr
      have hr_nst : n_st ≤ r := hm_ge_nst.trans hr_m
      by_cases hgt : β < β_seq r
      · exact (hdecay r hr_nst hgt).trans ((mul_le_of_le_one_left (hβ_pos.le.trans hgt.le)
          ((div_le_one (by positivity)).mpr (by linarith))).trans ih)
      · push Not at hgt; linarith [hstep r hr_nst hgt, hinv_m_le r hr_m]
  let K : ℕ := Nat.ceil β⁻¹ * m
  have hceil_ge1 : 1 ≤ Nat.ceil β⁻¹ := by
    exact_mod_cast ((one_le_inv₀ hβ_pos).mpr hβ_le1).trans (Nat.le_ceil β⁻¹)
  have hK_ge_m : m ≤ K := by simpa [K] using Nat.mul_le_mul_right m hceil_ge1
  have hβK : β_seq K ≤ β_tilde := by
    by_cases hex : ∃ j, m ≤ j ∧ j < K ∧ β_seq j ≤ β
    · obtain ⟨j, hjm, hjK, hβj⟩ := hex
      exact hstay j hjm (hβj.trans hβ_lt.le) K hjK.le
    · push Not at hex
      have htele : ∀ j, m ≤ j → j ≤ K → β_seq j ≤ ((m : ℝ) / (j : ℝ)) * β_seq m := by
        intro j hmj hjK
        induction j, hmj using Nat.le_induction with
        | base => rw [div_self (Nat.cast_ne_zero.mpr (by omega)), one_mul]
        | succ r hr ih =>
          have hr_lt_K : r < K := Nat.lt_of_succ_le hjK
          have hd := hdecay r (hm_ge_nst.trans hr) (hex r hr hr_lt_K)
          have hmul := mul_le_mul_of_nonneg_left (ih hr_lt_K.le)
            (by positivity : (0 : ℝ) ≤ (r : ℝ) / ((r : ℝ) + 1))
          have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcancel : ((r : ℝ) / ((r : ℝ) + 1)) * (((m : ℝ) / (r : ℝ)) * β_seq m) =
              ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) * β_seq m := by push_cast; field_simp [hr0]
          exact hd.trans (hcancel ▸ hmul)
      have hmK_le : (m : ℝ) / (K : ℝ) ≤ β := by
        have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hK_ge_m)
        rw [div_le_iff₀ hK_pos, show (m : ℝ) = β * (β⁻¹ * (m : ℝ)) by field_simp [hβ_pos.ne'],
          show (K : ℝ) = (Nat.ceil β⁻¹ : ℝ) * (m : ℝ) by dsimp [K]; push_cast; rfl]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.le_ceil β⁻¹) (Nat.cast_nonneg m)) hβ_pos.le
      exact (((htele K hK_ge_m le_rfl).trans
        (mul_le_of_le_one_right (by positivity) (hle1 m hm_ge_nst))).trans hmK_le).trans hβ_lt.le
  exact hstay K hK_ge_m hβK

end WynnRecursion

/-! ### 3. Empirical Information Matrices and Rank-One Determinant Increment -/

section EmpiricalRankOne

variable {X ι : Type*}

/-- The totalized empirical Fisher information matrix
`n⁻¹ ∑_{i = 1}^n f(x_i) f(x_i)ᵀ` of the first `n` design points (taking value `0` at `n = 0`). -/
@[expose]
noncomputable def empiricalInfoMatrix (f : X → ι → ℝ) (x : ℕ → X) (n : ℕ) : Matrix ι ι ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, elemInfoMatrix (f (x i))

/-- Definitional expansion of `empiricalInfoMatrix`. -/
theorem empiricalInfoMatrix_def (f : X → ι → ℝ) (x : ℕ → X) (n : ℕ) :
    empiricalInfoMatrix f x n = (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, elemInfoMatrix (f (x i)) := rfl

/-- At `n = 0`, `empiricalInfoMatrix` vanishes. -/
@[simp]
theorem empiricalInfoMatrix_zero (f : X → ι → ℝ) (x : ℕ → X) :
    empiricalInfoMatrix f x 0 = 0 := by
  simp [empiricalInfoMatrix]

/-- For `n > 0`, `empiricalInfoMatrix f x n` agrees with
`infoMatrix f (DiscreteDesign.empirical n hn x)`. -/
theorem empiricalInfoMatrix_eq_infoMatrix (f : X → ι → ℝ) (x : ℕ → X) {n : ℕ} (hn : 0 < n) :
    empiricalInfoMatrix f x n = infoMatrix f (DiscreteDesign.empirical n hn x) :=
  (infoMatrix_empirical n hn f x).symm

/-- `empiricalInfoMatrix f x n` depends only on the values `x 1, ..., x n`. -/
theorem empiricalInfoMatrix_congr_le (f : X → ι → ℝ) {x y : ℕ → X} {n : ℕ}
    (hxy : ∀ i, 1 ≤ i → i ≤ n → x i = y i) :
    empiricalInfoMatrix f x n = empiricalInfoMatrix f y n := by
  rw [empiricalInfoMatrix, empiricalInfoMatrix]
  refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [hxy i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2]

/-- One-step recursion for `empiricalInfoMatrix`. -/
theorem empiricalInfoMatrix_succ (f : X → ι → ℝ) (x : ℕ → X) {n : ℕ} (hn : 0 < n) :
    empiricalInfoMatrix f x (n + 1) =
      ((n : ℝ) / (n + 1 : ℝ)) • empiricalInfoMatrix f x n +
        (1 / (n + 1 : ℝ)) • elemInfoMatrix (f (x (n + 1))) := by
  rw [empiricalInfoMatrix_eq_infoMatrix f x (Nat.succ_pos n),
    empiricalInfoMatrix_eq_infoMatrix f x hn]
  exact infoMatrix_empirical_succ n hn f x

/-- Every empirical information matrix is positive semidefinite. -/
theorem empiricalInfoMatrix_posSemidef [Finite ι] (f : X → ι → ℝ) (x : ℕ → X) (n : ℕ) :
    (empiricalInfoMatrix f x n).PosSemidef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empiricalInfoMatrix_zero]; exact Matrix.PosSemidef.zero
  · rw [empiricalInfoMatrix_eq_infoMatrix f x hn]; exact infoMatrix_posSemidef f _

/-- Positive definiteness of `empiricalInfoMatrix` at `n_st ≥ 1` persists for all `n ≥ n_st`. -/
theorem empiricalInfoMatrix_posDef_of_ge [Finite ι] (f : X → ι → ℝ) (x : ℕ → X)
    {n_st : ℕ} (hn_st : 1 ≤ n_st) (hinit : (empiricalInfoMatrix f x n_st).PosDef) :
    ∀ n, n_st ≤ n → (empiricalInfoMatrix f x n).PosDef := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hinit
  | succ k hk ih =>
    have hk_pos : 0 < k := lt_of_lt_of_le hn_st hk
    rw [empiricalInfoMatrix_succ f x hk_pos]
    exact (ih.smul (by positivity : (0 : ℝ) < (k : ℝ) / (k + 1 : ℝ))).add_posSemidef
      ((elemInfoMatrix_posSemidef (f (x (k + 1)))).smul (by positivity))

/-- For `n > 0`, `empiricalInfoMatrix f x n` lies in the convex hull of `{elemInfoMatrix (f z)}`. -/
theorem empiricalInfoMatrix_mem_convexHull (f : X → ι → ℝ) (x : ℕ → X) {n : ℕ} (hn : 0 < n) :
    empiricalInfoMatrix f x n ∈ convexHull ℝ (Set.range (fun z : X ↦ elemInfoMatrix (f z))) := by
  rw [empiricalInfoMatrix_eq_infoMatrix f x hn]
  set ξ := DiscreteDesign.empirical n hn x
  exact (convex_convexHull ℝ _).sum_mem (fun z _ ↦ ξ.apply_nonneg z) ξ.sum_support_eq_one
    fun z _ ↦ subset_convexHull ℝ _ ⟨z, rfl⟩

/-- **Rank-one matrix determinant lemma**: for any real positive-definite matrix `M`, scalar `c`,
and vector `u`, `(M + c • elemInfoMatrix u).det = M.det * (1 + c * (u ⬝ᵥ (M⁻¹ *ᵥ u)))`. -/
theorem det_add_smul_elemInfoMatrix [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (c : ℝ) (u : ι → ℝ) :
    (M + c • elemInfoMatrix u).det = M.det * (1 + c * (u ⬝ᵥ (M⁻¹ *ᵥ u))) := by
  have hrank1 : c • elemInfoMatrix u =
      Matrix.replicateCol Unit (c • u) * Matrix.replicateRow Unit u := by
    ext i j
    simp [elemInfoMatrix_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, mul_assoc]
  rw [hrank1, Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit)
    (isUnit_iff_ne_zero.mpr hM.det_pos.ne') (c • u) u]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact one-step log-determinant increment for empirical information matrices:
`log det M_{n+1} - log det M_n = - |ι| * log (1 + n⁻¹) + log (1 + d_n / n)`,
where `d_n = f(x_{n+1})ᵀ M_n⁻¹ f(x_{n+1})`. -/
theorem log_det_empiricalInfoMatrix_succ_sub [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (x : ℕ → X) {n : ℕ} (hn : 0 < n) (hpos : (empiricalInfoMatrix f x n).PosDef) :
    Real.log (empiricalInfoMatrix f x (n + 1)).det -
        Real.log (empiricalInfoMatrix f x n).det =
      -(Fintype.card ι : ℝ) * Real.log (1 + (n : ℝ)⁻¹) +
        Real.log (1 +
          (f (x (n + 1)) ⬝ᵥ ((empiricalInfoMatrix f x n)⁻¹ *ᵥ f (x (n + 1)))) / (n : ℝ)) := by
  set M := empiricalInfoMatrix f x n
  set u := f (x (n + 1))
  set d := u ⬝ᵥ (M⁻¹ *ᵥ u)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd_nn : 0 ≤ d := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos.inv.posSemidef).2 u
  have hfac : empiricalInfoMatrix f x (n + 1) =
      ((n : ℝ) / ((n : ℝ) + 1)) • (M + (n : ℝ)⁻¹ • elemInfoMatrix u) := by
    rw [empiricalInfoMatrix_succ f x hn, smul_add, smul_smul]
    have hcoeff : ((n : ℝ) / ((n : ℝ) + 1)) * (n : ℝ)⁻¹ = 1 / ((n : ℝ) + 1) := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    rw [hcoeff]
  have hdet_eq : (empiricalInfoMatrix f x (n + 1)).det =
      ((n : ℝ) / ((n : ℝ) + 1)) ^ (Fintype.card ι) * M.det * (1 + d / (n : ℝ)) := by
    rw [hfac, Matrix.det_smul, det_add_smul_elemInfoMatrix hpos (n : ℝ)⁻¹ u]
    rw [show (n : ℝ)⁻¹ * d = d / (n : ℝ) by ring, mul_assoc]
  have hratio_pos : 0 < (n : ℝ) / ((n : ℝ) + 1) := div_pos hn_pos hn1_pos
  have h1d_pos : 0 < 1 + d / (n : ℝ) := by positivity
  have hlog_ratio : Real.log ((n : ℝ) / ((n : ℝ) + 1)) = -Real.log (1 + (n : ℝ)⁻¹) := by
    have hinv : (n : ℝ) / ((n : ℝ) + 1) = (1 + (n : ℝ)⁻¹)⁻¹ := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    rw [hinv, Real.log_inv]
  rw [hdet_eq, Real.log_mul (mul_pos (pow_pos hratio_pos _) hpos.det_pos).ne' h1d_pos.ne',
    Real.log_mul (pow_pos hratio_pos _).ne' hpos.det_pos.ne', Real.log_pow, hlog_ratio]
  ring

end EmpiricalRankOne

end PaperLib.ProbabilityTheory
