module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Polyhedron.TangentCone
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Convex Functions, Composite Duality, and Normal-Cone Reduction

This module develops finite-dimensional polyhedral convex function theory, linear-programming
attainment, Fenchel--Rockafellar polyhedral composite duality, and the Dontchev--Rockafellar
polyhedral normal-cone stability and reduction theorems on real inner product spaces:

1. **Polyhedral convex functions (`IsPolyhedralConvexFun`)**: proper extended-real functions whose
   real epigraph `{(x, t) | g x ≤ t}` is a `TauCeti.IsConvexPolyhedron`; closedness, convexity,
   lower semicontinuity, Fenchel--Moreau biconjugation, and preservation under characteristic
   indicators, linear precomposition, and finite maxima of affine functionals on a polyhedral
   domain.
2. **Finite affine-max representation and domain Lipschitz continuity**: any polyhedral convex
   function on a finite-dimensional real inner product space is the finite maximum of affine
   functionals on a polyhedral effective domain, and is therefore globally Lipschitz continuous on
   its effective domain.
3. **Farkas LP attainment and polyhedral composite duality**: a linear functional bounded below on
   a nonempty convex polyhedron attains its minimum; consequently, every polyhedral convex function
   has nonempty conjugate subdifferential on the effective domain of its conjugate, and linear
   precomposition satisfies exact infimal Fenchel conjugation
   `(h ∘ K)⋆(z) = ⨅ y ∈ {y | K† y = z}, h⋆(y)` with attainment.
4. **Dontchev--Rockafellar polyhedral normal-cone geometry**: active-cone normal-cone formula for
   half-space polyhedra, the critical cone `polyhedralCriticalCone`, local inclusion stability of
   polyhedral normal cones and polyhedral subdifferentials, the Dontchev--Rockafellar reduction
   lemma `w̄ + v ∈ N_P(p̄ + u) ↔ v ∈ N_K(u)` near `(p̄, w̄)`, and its orthogonality consequence for
   perturbations of subgradients of polyhedral conjugates.
5. **Non-degenerate and sharpness witnesses**: the absolute value `x ↦ |x|` on `ℝ` is polyhedral
   convex, whereas the quadratic `x ↦ x^2` is not.

## Main declarations

- `VariationalAnalysis.IsPolyhedralConvexFun`, `VariationalAnalysis.isPolyhedralConvexFun_def`,
  `VariationalAnalysis.isPolyhedralConvexFun_iff`,
  `VariationalAnalysis.isPolyhedralConvexFun_charIndicator`,
  `VariationalAnalysis.isPolyhedralConvexFun_comp_linear`,
  `VariationalAnalysis.isPolyhedralConvexFun_of_finset_max_affine`.
- `VariationalAnalysis.IsPolyhedralConvexFun.exists_max_affine_rep`,
  `VariationalAnalysis.IsPolyhedralConvexFun.exists_lipschitzOn_dom`,
  `VariationalAnalysis.IsPolyhedralConvexFun.continuousOn_toReal_dom`.
- `VariationalAnalysis.exists_isMinOn_inner_of_isConvexPolyhedron`,
  `VariationalAnalysis.IsPolyhedralConvexFun.nonempty_subdifferential_fenchelConjugate`,
  `VariationalAnalysis.exists_adjoint_eq_fenchelConjugate_comp_linear`,
  `VariationalAnalysis.fenchelConjugate_comp_linear_eq_sInf`.
- `VariationalAnalysis.polyhedralCriticalCone`, `VariationalAnalysis.polyhedralCriticalCone_def`,
  `VariationalAnalysis.mem_polyhedralCriticalCone_iff`,
  `VariationalAnalysis.normalCone_halfspaceInter_eq_hull`,
  `VariationalAnalysis.exists_normalCone_subset_of_isConvexPolyhedron`,
  `VariationalAnalysis.IsPolyhedralConvexFun.exists_subdifferential_subset`,
  `VariationalAnalysis.exists_reduction_lemma_isConvexPolyhedron`,
  `VariationalAnalysis.IsPolyhedralConvexFun.exists_subdiff_orthogonal_near`.
- `VariationalAnalysis.isPolyhedralConvexFun_abs`,
  `VariationalAnalysis.not_isPolyhedralConvexFun_sq`.

## References

* Tran T. A. Nghia, Nghia V. Vo, Khoa V. H. Vu, *Nonsmooth Newton methods with effective
  subspaces for polyhedral regularization*, arXiv:2511.16514 (2025) (source licensed under CC0
  1.0).
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology BigOperators

namespace VariationalAnalysis

/-! ### Private epigraph, cone, and half-space helpers -/

private lemma lowerSemicontinuous_of_isClosed_real_epigraph {E : Type*} [TopologicalSpace E]
    {g : E → EReal} (hbot : ∀ x, g x ≠ ⊥)
    (hclosed : IsClosed {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    LowerSemicontinuous g := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    have hpre : g ⁻¹' Set.Iic ⊥ = ∅ := by ext x; simp [hbot x]
    rw [hpre]; exact isClosed_empty
  | top =>
    have hpre : g ⁻¹' Set.Iic ⊤ = Set.univ := by ext x; simp
    rw [hpre]; exact isClosed_univ
  | coe r =>
    have hpre : g ⁻¹' Set.Iic (r : EReal) =
        (fun x : E ↦ (x, r)) ⁻¹' {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
      ext x; simp
    rw [hpre]; exact hclosed.preimage (continuous_id.prodMk continuous_const)

private lemma isConvexPolyhedron_iff_exists_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : Set H} :
    TauCeti.IsConvexPolyhedron P ↔
      ∃ (m : ℕ) (a : Fin m → H) (b : Fin m → ℝ), P = {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} := by
  rw [TauCeti.isConvexPolyhedron_iff]
  constructor
  · rintro ⟨m, g, rfl⟩
    refine ⟨m, fun i ↦ (InnerProductSpace.toDual ℝ H).symm (g i).contLinear, fun i ↦ -(g i 0), ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hlin : g i x = (g i).contLinear x + g i 0 := by
      have h := (g i).map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at h
      exact h
    have hinner : ⟪(InnerProductSpace.toDual ℝ H).symm (g i).contLinear, x⟫_ℝ =
        (g i).contLinear x := by
      simp
    rw [hlin, hinner]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rintro ⟨m, a, b, rfl⟩
    refine ⟨m, fun i ↦ (innerSL ℝ (a i)).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ H (b i), ?_⟩
    ext x
    simp

private lemma mem_active_cone_of_forall_inner_le_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι] (a : ι → H) (b : ι → ℝ) {p v : H}
    (hp : ∀ i, ⟪a i, p⟫_ℝ ≤ b i)
    (hv : ∀ q : H, (∀ i, ⟪a i, q⟫_ℝ ≤ b i) → ⟪v, q - p⟫_ℝ ≤ 0) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, ⟪a i, p⟫_ℝ < b i → c i = 0) ∧
      v = ∑ i : ι, c i • a i := by
  classical
  let I : Finset ι := Finset.univ.filter fun i ↦ ⟪a i, p⟫_ℝ = b i
  have htan : ∀ d : H, (∀ i : I, ⟪a i.val, d⟫_ℝ ≤ 0) → ⟪v, d⟫_ℝ ≤ 0 := by
    intro d hd
    let f : ι → Module.Dual ℝ H := fun i ↦ -(innerSL ℝ (a i)).toLinearMap
    let c₀ : ι → ℝ := fun i ↦ -b i
    have hp_mem : p ∈ TauCeti.polyhedron f c₀ :=
      TauCeti.mem_polyhedron.mpr fun i ↦ by simp [f, c₀, hp i]
    have hevt := TauCeti.eventually_mem_polyhedron_iff
      (fun i ↦ (innerSL ℝ (a i)).continuous.neg) hp_mem
    have htend : Tendsto (fun t : ℝ ↦ p + t • d) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
      have h0 : Tendsto (fun t : ℝ ↦ p + t • d) (𝓝 (0 : ℝ)) (𝓝 (p + (0 : ℝ) • d)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      rw [zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hboth : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧
        (p + t • d ∈ TauCeti.polyhedron f c₀ ↔
          ∀ i ∈ TauCeti.activeSet f c₀ p, 0 ≤ f i ((p + t • d) - p)) :=
      Filter.Eventually.and self_mem_nhdsWithin (htend.eventually hevt)
    obtain ⟨t, ht_pos, ht_iff⟩ := hboth.exists
    have hpt_mem : ∀ i, ⟪a i, p + t • d⟫_ℝ ≤ b i := by
      have hmem : p + t • d ∈ TauCeti.polyhedron f c₀ := ht_iff.mpr fun i hi ↦ by
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [TauCeti.mem_activeSet, f, c₀] using hi⟩
        have hle := hd ⟨i, hiI⟩
        simpa [f, add_sub_cancel_left, inner_smul_right] using
          mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle
      intro i
      simpa [f, c₀] using TauCeti.mem_polyhedron.mp hmem i
    have hv_le := hv (p + t • d) hpt_mem
    rw [add_sub_cancel_left, inner_smul_right] at hv_le
    exact nonpos_of_mul_nonpos_right hv_le ht_pos
  obtain ⟨μ, hμ0, ⟨_, hsum⟩⟩ :=
    (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
      (fun i : I ↦ (innerSL ℝ (a i.val)).toLinearMap)
      (Empty.elim : Empty → Module.Dual ℝ H)
      (innerSL ℝ v).toLinearMap).mp (fun d hd _ ↦ htan d hd)
  refine ⟨fun i ↦ if hi : i ∈ I then μ ⟨i, hi⟩ else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hμ0 ⟨i, hi⟩
    · exact le_rfl
  · intro i hlt
    have hnot : i ∉ I := by simp [I, hlt.ne]
    simp [hnot]
  · apply ext_inner_right ℝ
    intro w
    have hw := congrArg (fun φ : Module.Dual ℝ H ↦ φ w) hsum.symm
    simp only [Fintype.sum_empty, add_zero, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul] at hw
    rw [hw, sum_inner]
    trans ∑ i ∈ I, (if hi : i ∈ I then μ ⟨i, hi⟩ else 0) * ⟪a i, w⟫_ℝ
    · rw [← Finset.sum_attach I (fun i ↦ (if hi : i ∈ I then μ ⟨i, hi⟩ else 0) * ⟪a i, w⟫_ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.property]
    · rw [Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left]
      · intro i _ hi
        simp [hi]

private lemma exists_inner_epigraph_presentation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → EReal}
    (hpoly : TauCeti.IsConvexPolyhedron {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    ∃ (m : ℕ) (u : Fin m → H) (α : Fin m → ℝ) (β : Fin m → ℝ),
      {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} =
        {p : H × ℝ | ∀ i, ⟪u i, p.1⟫_ℝ + α i * p.2 ≤ β i} := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] H × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hpoly₂ : TauCeti.IsConvexPolyhedron (e ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :=
    hpoly.preimage e.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨m, a, b, hEq⟩ := isConvexPolyhedron_iff_exists_inner_le.mp hpoly₂
  refine ⟨m, fun i ↦ (WithLp.ofLp (a i)).1, fun i ↦ (WithLp.ofLp (a i)).2, b, ?_⟩
  ext ⟨x, t⟩
  have hmem : (x, t) ∈ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} ↔
      e.symm (x, t) ∈ e ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := by simp
  rw [hmem, hEq]
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  have hinner : ⟪a i, e.symm (x, t)⟫_ℝ =
      ⟪(WithLp.ofLp (a i)).1, x⟫_ℝ + (WithLp.ofLp (a i)).2 * t := by
    rw [WithLp.prod_inner_apply]; simp [e, mul_comm]
  rw [hinner]

private lemma epigraph_coeff_nonpos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → EReal} (hproper : TauCeti.IsProper g) {m : ℕ} {u : Fin m → H} {α β : Fin m → ℝ}
    (hEq : {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} =
      {p : H × ℝ | ∀ i, ⟪u i, p.1⟫_ℝ + α i * p.2 ≤ β i}) (i : Fin m) :
    α i ≤ 0 := by
  obtain ⟨x₀, hx₀⟩ := hproper.exists_ne_top
  set t₀ : ℝ := (g x₀).toReal
  by_contra hpos; push Not at hpos
  set t : ℝ := max t₀ ((β i - ⟪u i, x₀⟫_ℝ + 1) / α i)
  have hmem : (x₀, t) ∈ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq]
    rw [← EReal.coe_toReal hx₀ (hproper.ne_bot x₀), EReal.coe_le_coe_iff]
    exact le_max_left _ _
  rw [hEq] at hmem
  have hi := hmem i
  have h1 := (div_le_iff₀ hpos).mp (le_max_right t₀ ((β i - ⟪u i, x₀⟫_ℝ + 1) / α i))
  linarith

private lemma epigraph_exists_neg_coeff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → EReal} (hproper : TauCeti.IsProper g) {m : ℕ} {u : Fin m → H} {α β : Fin m → ℝ}
    (hEq : {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} =
      {p : H × ℝ | ∀ i, ⟪u i, p.1⟫_ℝ + α i * p.2 ≤ β i}) :
    ∃ i : Fin m, α i < 0 := by
  by_contra hall; push Not at hall
  have hzero : ∀ i, α i = 0 := fun i ↦ le_antisymm (epigraph_coeff_nonpos hproper hEq i) (hall i)
  obtain ⟨x₀, hx₀⟩ := hproper.exists_ne_top
  set t₀ : ℝ := (g x₀).toReal
  have hmem0 : (x₀, t₀) ∈ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    simp [t₀, EReal.coe_toReal hx₀ (hproper.ne_bot x₀)]
  rw [hEq] at hmem0
  have hmem1 : (x₀, t₀ - 1) ∈ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    rw [hEq]; intro i; have hi := hmem0 i; rw [hzero i, zero_mul, add_zero] at hi ⊢; exact hi
  simp only [Set.mem_ofPred_eq] at hmem1
  rw [← EReal.coe_toReal hx₀ (hproper.ne_bot x₀), EReal.coe_le_coe_iff] at hmem1
  linarith

private lemma isConvexPolyhedron_pointedCone_hull_finset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (G : Finset H) :
    TauCeti.IsConvexPolyhedron (PointedCone.hull ℝ (G : Set H) : Set H) := by
  let C : PointedCone ℝ H := PointedCone.hull ℝ (G : Set H)
  obtain ⟨F, hF⟩ := (Submodule.fg_span G.finite_toSet : C.FG).cone_dualFG
  have hcarrier : (C : Set H) =
      {x : H | ∀ f : F, (-f.val).toContinuousLinearMap.toContinuousAffineMap x ≤ 0} := by
    ext x
    change x ∈ Submodule.span (Nonneg ℝ) (G : Set H) ↔ _
    rw [← hF, PointedCone.mem_dual]
    simp only [LinearMap.id_apply, SetLike.mem_coe, Subtype.forall, Set.mem_ofPred_eq,
      ContinuousLinearMap.coe_toContinuousAffineMap, LinearMap.coe_toContinuousLinearMap',
      LinearMap.neg_apply, Left.neg_nonpos_iff]
  rw [hcarrier]
  exact TauCeti.isConvexPolyhedron_setOf_forall
    (fun f : F ↦ (-f.val).toContinuousLinearMap.toContinuousAffineMap)

private lemma exists_radius_strict_of_fin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (pBar : H) :
    ∃ r > 0, ∀ u : H, ‖u‖ < r → ∀ i : Fin m, ⟪a i, pBar⟫_ℝ < b i → ⟪a i, pBar + u⟫_ℝ < b i := by
  classical
  let J : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, pBar⟫_ℝ < b i
  set M : ℝ := 1 + ∑ i : Fin m, ‖a i‖
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hM_le (i : Fin m) : ‖a i‖ ≤ M := by
    have h := Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) (Finset.mem_univ i); linarith
  by_cases hJ : J.Nonempty
  · have hδ : 0 < J.inf' hJ fun i ↦ b i - ⟪a i, pBar⟫_ℝ :=
      (Finset.lt_inf'_iff hJ).mpr fun i hi ↦ sub_pos.mpr (Finset.mem_filter.mp hi).2
    refine ⟨(J.inf' hJ fun i ↦ b i - ⟪a i, pBar⟫_ℝ) / M, div_pos hδ hM_pos, fun u hu i hi ↦ ?_⟩
    have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [inner_add_right]
    have h1 : ⟪a i, u⟫_ℝ ≤ M * ‖u‖ :=
      (real_inner_le_norm (a i) u).trans (mul_le_mul_of_nonneg_right (hM_le i) (norm_nonneg _))
    have h2 : M * ‖u‖ < J.inf' hJ fun j ↦ b j - ⟪a j, pBar⟫_ℝ := by
      have := (lt_div_iff₀ hM_pos).mp hu; linarith
    have h3 : J.inf' hJ (fun j ↦ b j - ⟪a j, pBar⟫_ℝ) ≤ b i - ⟪a i, pBar⟫_ℝ :=
      Finset.inf'_le (fun j ↦ b j - ⟪a j, pBar⟫_ℝ) hiJ
    linarith
  · exact ⟨1, zero_lt_one, fun _ _ i hi ↦
      absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ hJ⟩

private lemma exists_ball_sub_cone_of_finset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (G : Finset H) (wBar : H) :
    ∃ r > 0,
      (wBar ∉ (PointedCone.hull ℝ (G : Set H) : Set H) →
        ∀ w ∈ (PointedCone.hull ℝ (G : Set H) : Set H), r ≤ ‖wBar - w‖) ∧
      (wBar ∈ (PointedCone.hull ℝ (G : Set H) : Set H) →
        ∀ w₀ ∈ (PointedCone.hull ℝ (G : Set H) : Set H), ∀ lam : ℝ, 0 ≤ lam →
          ‖w₀ - lam • wBar‖ < r → wBar + (w₀ - lam • wBar) ∈
            (PointedCone.hull ℝ (G : Set H) : Set H)) := by
  let C : PointedCone ℝ H := PointedCone.hull ℝ (G : Set H)
  have hC_poly : TauCeti.IsConvexPolyhedron (C : Set H) :=
    isConvexPolyhedron_pointedCone_hull_finset G
  by_cases hw : wBar ∈ (C : Set H)
  · obtain ⟨M, -, hM_cone, hsub, hevt⟩ := hC_poly.exists_cone hw
    obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp hevt
    refine ⟨r, hr_pos, fun hnot ↦ absurd hw hnot, fun _ w₀ hw₀ lam hlam hv ↦ ?_⟩
    set t : ℝ := (1 + lam)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by linarith)
    have h1 : 0 ≤ 1 - t * lam := by
      have hle : t * lam ≤ 1 := by rw [inv_mul_eq_div, div_le_one (by linarith)]; linarith
      linarith
    have hcomb : wBar + t • (w₀ - lam • wBar) ∈ (C : Set H) := by
      have heq : wBar + t • (w₀ - lam • wBar) = (1 - t * lam) • wBar + t • w₀ := by
        rw [sub_smul, one_smul, smul_sub, smul_smul]; abel
      rw [heq]
      exact C.add_mem (PointedCone.smul_mem C h1 hw) (PointedCone.smul_mem C ht_pos.le hw₀)
    have htM : t • (w₀ - lam • wBar) ∈ M := by simpa [add_sub_cancel_left] using hsub _ hcomb
    have hvM : w₀ - lam • wBar ∈ M := by
      simpa [inv_smul_smul₀ ht_pos.ne'] using hM_cone t⁻¹ (inv_pos.mpr ht_pos).le _ htM
    have hdist : dist (wBar + (w₀ - lam • wBar)) wBar < r := by
      simpa [dist_eq_norm, add_sub_cancel_left] using hv
    exact hball hdist (by simpa [add_sub_cancel_left] using hvM)
  · obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hC_poly.isClosed.isOpen_compl wBar hw
    refine ⟨r, hr_pos, fun _ w hwC ↦ ?_, fun hmem ↦ absurd hmem hw⟩
    by_contra hlt; push Not at hlt
    exact hball (by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt) hwC

/-! ### Polyhedral convex functions -/

section PolyhedralFunDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]

/-- An extended-real function `g : H → EReal` is a *polyhedral convex function* if it is proper
and its real epigraph `{(x, t) : H × ℝ | g x ≤ t}` is a convex polyhedron in `H × ℝ`. -/
def IsPolyhedralConvexFun (g : H → EReal) : Prop :=
  TauCeti.IsProper g ∧ TauCeti.IsConvexPolyhedron {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `VariationalAnalysis.IsPolyhedralConvexFun`. -/
theorem isPolyhedralConvexFun_def (g : H → EReal) :
    IsPolyhedralConvexFun g =
      (TauCeti.IsProper g ∧ TauCeti.IsConvexPolyhedron {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) := by
  rfl

/-- Logical characterization of `VariationalAnalysis.IsPolyhedralConvexFun`. -/
@[simp, grind =]
theorem isPolyhedralConvexFun_iff {g : H → EReal} :
    IsPolyhedralConvexFun g ↔
      TauCeti.IsProper g ∧ TauCeti.IsConvexPolyhedron {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := by
  rfl

/-- Every polyhedral convex function is proper. -/
theorem IsPolyhedralConvexFun.isProper {g : H → EReal} (hg : IsPolyhedralConvexFun g) :
    TauCeti.IsProper g :=
  hg.1

/-- The real epigraph of a polyhedral convex function is a convex polyhedron. -/
theorem IsPolyhedralConvexFun.isConvexPolyhedron_epigraph {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) :
    TauCeti.IsConvexPolyhedron {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} :=
  hg.2

/-- The real epigraph of a polyhedral convex function is convex. -/
theorem IsPolyhedralConvexFun.convex_epigraph {g : H → EReal} (hg : IsPolyhedralConvexFun g) :
    Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} :=
  hg.2.convex

/-- The real epigraph of a polyhedral convex function is closed. -/
theorem IsPolyhedralConvexFun.isClosed_epigraph {g : H → EReal} (hg : IsPolyhedralConvexFun g) :
    IsClosed {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} :=
  hg.2.isClosed

/-- Every polyhedral convex function is lower semicontinuous. -/
theorem IsPolyhedralConvexFun.lowerSemicontinuous {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) : LowerSemicontinuous g :=
  lowerSemicontinuous_of_isClosed_real_epigraph hg.isProper.ne_bot hg.isClosed_epigraph

/-- The characteristic indicator `charIndicator C` of a nonempty convex polyhedron `C` is a
polyhedral convex function. -/
theorem isPolyhedralConvexFun_charIndicator {C : Set H} (hC : TauCeti.IsConvexPolyhedron C)
    (hne : C.Nonempty) : IsPolyhedralConvexFun (charIndicator C) := by
  refine isPolyhedralConvexFun_iff.mpr ⟨TauCeti.isProper_iff.mpr ⟨charIndicator_ne_bot C, ?_⟩, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, by simp [hx₀]⟩
  · have hepi : {p : H × ℝ | charIndicator C p.1 ≤ (p.2 : EReal)} =
        ((ContinuousLinearMap.fst ℝ H ℝ).toContinuousAffineMap ⁻¹' C) ∩
          {p : H × ℝ | (-(ContinuousLinearMap.snd ℝ H ℝ)).toContinuousAffineMap p ≤ 0} := by
      ext ⟨x, t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.coe_fst',
        neg_apply, ContinuousLinearMap.coe_snd', Left.neg_nonpos_iff]
      by_cases hx : x ∈ C <;> simp [hx]
    rw [hepi]
    exact (hC.preimage _).inter (TauCeti.isConvexPolyhedron_setOf_le _)

/-- Precomposing a polyhedral convex function with a continuous linear map whose range meets the
effective domain yields a polyhedral convex function. -/
theorem isPolyhedralConvexFun_comp_linear {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [TopologicalSpace H₁] [AddCommGroup H₂] [Module ℝ H₂] [TopologicalSpace H₂]
    (K : H₁ →L[ℝ] H₂) {h : H₂ → EReal} (hh : IsPolyhedralConvexFun h)
    (hdom : ∃ x, h (K x) ≠ ⊤) : IsPolyhedralConvexFun (h ∘ K) := by
  refine isPolyhedralConvexFun_iff.mpr
    ⟨TauCeti.isProper_iff.mpr ⟨fun x ↦ hh.isProper.ne_bot (K x), hdom⟩, ?_⟩
  let A : H₁ × ℝ →ᴬ[ℝ] H₂ × ℝ :=
    (K.prodMap (ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap
  have hepi : {p : H₁ × ℝ | (h ∘ K) p.1 ≤ (p.2 : EReal)} =
      A ⁻¹' {q : H₂ × ℝ | h q.1 ≤ (q.2 : EReal)} := by
    ext ⟨x, t⟩; rfl
  rw [hepi]
  exact hh.isConvexPolyhedron_epigraph.preimage A

end PolyhedralFunDefs

section PolyhedralFunHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every polyhedral convex function on a complete real inner product space equals its Fenchel
biconjugate. -/
theorem IsPolyhedralConvexFun.fenchelConjugate_fenchelConjugate [CompleteSpace H] {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) :
    TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) = g :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg.convex_epigraph
    hg.lowerSemicontinuous hg.isProper.ne_bot

/-- A finite pointwise maximum of affine functionals restricted to a nonempty convex polyhedral
domain (and set to `⊤` outside) is a polyhedral convex function. -/
theorem isPolyhedralConvexFun_of_finset_max_affine {m : ℕ} (hm : 0 < m) (a : Fin m → H)
    (b : Fin m → ℝ) {D : Set H} (hD : TauCeti.IsConvexPolyhedron D) (hne : D.Nonempty) :
    IsPolyhedralConvexFun (fun x : H ↦
      by classical exact
        if x ∈ D then ((Finset.univ.image fun i : Fin m ↦ ⟪a i, x⟫_ℝ + b i).max'
          ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)).image _) : EReal)
        else ⊤) := by
  classical
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  set f : H → EReal := fun x ↦
    if x ∈ D then
      ((Finset.univ.image fun i : Fin m ↦ ⟪a i, x⟫_ℝ + b i).max' (hne_fin.image _) : EReal)
    else ⊤
  refine isPolyhedralConvexFun_iff.mpr
    ⟨TauCeti.isProper_iff.mpr ⟨fun x ↦ by by_cases hx : x ∈ D <;> simp [f, hx], ?_⟩, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, by simp [f, hx₀]⟩
  · let aff : Fin m → (H × ℝ →ᴬ[ℝ] ℝ) := fun i ↦
      ((innerSL ℝ (a i)).comp (ContinuousLinearMap.fst ℝ H ℝ) -
        ContinuousLinearMap.snd ℝ H ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (H × ℝ) (b i)
    have haff (i : Fin m) (x : H) (t : ℝ) : aff i (x, t) = ⟪a i, x⟫_ℝ - t + b i := rfl
    have hepi : {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} =
        ((ContinuousLinearMap.fst ℝ H ℝ).toContinuousAffineMap ⁻¹' D) ∩
          {p : H × ℝ | ∀ i, aff i p ≤ 0} := by
      ext ⟨x, t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.coe_fst', haff]
      by_cases hx : x ∈ D
      · simp only [f, hx, ite_true, EReal.coe_le_coe_iff, true_and, Finset.max'_le_iff,
          Finset.mem_image, Finset.mem_univ, forall_exists_index, forall_apply_eq_imp_iff]
        exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · simp [f, hx]
    rw [hepi]
    exact (hD.preimage _).inter (TauCeti.isConvexPolyhedron_setOf_forall aff)

end PolyhedralFunHilbert

/-! ### Finite affine-max representation and domain Lipschitz continuity -/

section MaxAffineAndLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Finite affine-max representation of polyhedral convex functions.** On a finite-dimensional
real inner product space, every polyhedral convex function has a polyhedral effective domain
`{x | ∀ j, ⟪c j, x⟫_ℝ ≤ d j}` on which `(g x).toReal` equals the finite maximum of `m₁ > 0` affine
functionals `x ↦ ⟪a i, x⟫_ℝ + b i`. -/
theorem IsPolyhedralConvexFun.exists_max_affine_rep {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) :
    ∃ (m₁ m₂ : ℕ) (hm₁ : 0 < m₁) (a : Fin m₁ → H) (b : Fin m₁ → ℝ)
      (c : Fin m₂ → H) (d : Fin m₂ → ℝ),
      {x : H | g x ≠ ⊤} = {x : H | ∀ j, ⟪c j, x⟫_ℝ ≤ d j} ∧
      ∀ x : H, g x ≠ ⊤ →
        (g x).toReal = (Finset.univ.image fun i : Fin m₁ ↦ ⟪a i, x⟫_ℝ + b i).max'
          ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm₁)).image _) := by
  classical
  obtain ⟨m, u, α, β, hEq⟩ := exists_inner_epigraph_presentation hg.isConvexPolyhedron_epigraph
  have hα_le : ∀ i, α i ≤ 0 := epigraph_coeff_nonpos hg.isProper hEq
  obtain ⟨i₀, hi₀⟩ := epigraph_exists_neg_coeff hg.isProper hEq
  let I₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ α i < 0
  let I₂ : Finset (Fin m) := Finset.univ.filter fun i ↦ α i = 0
  have hI₁_ne : I₁.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let e₁ : Fin I₁.card ≃ I₁ := I₁.equivFin.symm
  let e₂ : Fin I₂.card ≃ I₂ := I₂.equivFin.symm
  have hm₁ : 0 < I₁.card := Finset.card_pos.mpr hI₁_ne
  let a : Fin I₁.card → H := fun k ↦ (-α (e₁ k).val)⁻¹ • u (e₁ k).val
  let b : Fin I₁.card → ℝ := fun k ↦ -((-α (e₁ k).val)⁻¹ * β (e₁ k).val)
  let c : Fin I₂.card → H := fun k ↦ u (e₂ k).val
  let d : Fin I₂.card → ℝ := fun k ↦ β (e₂ k).val
  have hdom_iff (x : H) (t : ℝ) :
      g x ≤ (t : EReal) ↔
        (∀ j : Fin I₂.card, ⟪c j, x⟫_ℝ ≤ d j) ∧
        (∀ k : Fin I₁.card, ⟪a k, x⟫_ℝ + b k ≤ t) := by
    have hmem : g x ≤ (t : EReal) ↔ (x, t) ∈ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := Iff.rfl
    rw [hmem, hEq]; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hall
      refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
      · have h0 : α (e₂ j).val = 0 := (Finset.mem_filter.mp (e₂ j).property).2
        have h := hall (e₂ j).val; simp only [c, d, h0, zero_mul, add_zero] at h ⊢; exact h
      · have hpos : 0 < -α (e₁ k).val := neg_pos.mpr (Finset.mem_filter.mp (e₁ k).property).2
        have h := hall (e₁ k).val
        simp only [a, b, real_inner_smul_left]
        have h2 := mul_le_mul_of_nonneg_left (show ⟪u (e₁ k).val, x⟫_ℝ - β (e₁ k).val ≤
          (-α (e₁ k).val) * t by linarith) (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h2; linarith
    · rintro ⟨h2, h1⟩ i
      rcases (hα_le i).lt_or_eq with hlt | heq
      · have hk := h1 (e₁.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)
        have hpos : 0 < -α i := neg_pos.mpr hlt
        simp only [a, b, Equiv.apply_symm_apply, real_inner_smul_left] at hk
        have hmul := mul_le_mul_of_nonneg_left hk hpos.le
        have hcancel : (-α i) * ((-α i)⁻¹ * ⟪u i, x⟫_ℝ + -((-α i)⁻¹ * β i)) =
            ⟪u i, x⟫_ℝ - β i := by
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_neg, ← mul_assoc,
            mul_inv_cancel₀ hpos.ne', one_mul, sub_eq_add_neg]
        linarith
      · have hj := h2 (e₂.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩)
        simp only [c, d, Equiv.apply_symm_apply] at hj; simp [heq, hj]
  refine ⟨I₁.card, I₂.card, hm₁, a, b, c, d, ?_, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx j; exact ((hdom_iff x (g x).toReal).mp (EReal.le_coe_toReal hx)).1 j
    · intro hx
      let Sx : Finset ℝ := Finset.univ.image fun k : Fin I₁.card ↦ ⟪a k, x⟫_ℝ + b k
      have hne_img : Sx.Nonempty :=
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm₁)).image _
      have hle : g x ≤ (Sx.max' hne_img : EReal) := (hdom_iff x (Sx.max' hne_img)).mpr ⟨hx,
        fun k ↦ Finset.le_max' Sx (⟪a k, x⟫_ℝ + b k)
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)⟩
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  · intro x hx
    let Sx : Finset ℝ := Finset.univ.image fun k : Fin I₁.card ↦ ⟪a k, x⟫_ℝ + b k
    have hne_img : Sx.Nonempty :=
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm₁)).image _
    have hgx := (hdom_iff x (g x).toReal).mp (EReal.le_coe_toReal hx)
    refine le_antisymm ?_ ?_
    · have hle : g x ≤ (Sx.max' hne_img : EReal) := (hdom_iff x (Sx.max' hne_img)).mpr ⟨hgx.1,
        fun k ↦ Finset.le_max' Sx (⟪a k, x⟫_ℝ + b k)
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)⟩
      rwa [← EReal.coe_toReal hx (hg.isProper.ne_bot x), EReal.coe_le_coe_iff] at hle
    · exact (Finset.max'_le_iff Sx hne_img).mpr fun r hr ↦ by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr; exact hgx.2 k

/-- Every polyhedral convex function on a finite-dimensional real inner product space is globally
Lipschitz continuous on its effective domain. -/
theorem IsPolyhedralConvexFun.exists_lipschitzOn_dom {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ (g x).toReal) {x : H | g x ≠ ⊤} := by
  classical
  obtain ⟨m₁, m₂, hm₁, a, b, c, d, -, hmax⟩ := hg.exists_max_affine_rep
  have hne : (Finset.univ : Finset (Fin m₁)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm₁)
  set Lr : ℝ := Finset.univ.sup' hne fun i ↦ ‖a i‖
  have hLr : 0 ≤ Lr := le_trans (norm_nonneg (a ⟨0, hm₁⟩))
    (Finset.le_sup' (fun i ↦ ‖a i‖) (Finset.mem_univ _))
  let L : ℝ≥0 := ⟨Lr, hLr⟩
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [Real.dist_eq, dist_eq_norm, hmax x hx, hmax y hy]
  have hstep : ∀ u v : H,
      (Finset.univ.image fun i : Fin m₁ ↦ ⟪a i, u⟫_ℝ + b i).max' (hne.image _) -
        (Finset.univ.image fun i : Fin m₁ ↦ ⟪a i, v⟫_ℝ + b i).max' (hne.image _) ≤
        Lr * ‖u - v‖ := fun u v ↦ by
    have hle : (Finset.univ.image fun i : Fin m₁ ↦ ⟪a i, u⟫_ℝ + b i).max' (hne.image _) ≤
        (Finset.univ.image fun i : Fin m₁ ↦ ⟪a i, v⟫_ℝ + b i).max' (hne.image _) +
          Lr * ‖u - v‖ := by
      refine (Finset.max'_le_iff _ (hne.image _)).mpr fun r hr ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
      let Sv : Finset ℝ := Finset.univ.image fun j : Fin m₁ ↦ ⟪a j, v⟫_ℝ + b j
      have hvi : ⟪a i, v⟫_ℝ + b i ≤ Sv.max' (hne.image _) :=
        Finset.le_max' Sv (⟪a i, v⟫_ℝ + b i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hcs : ⟪a i, u⟫_ℝ - ⟪a i, v⟫_ℝ ≤ Lr * ‖u - v‖ := by
        rw [← inner_sub_right]
        exact (real_inner_le_norm (a i) (u - v)).trans
          (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ i))
            (norm_nonneg _))
      linarith
    linarith
  have hLcoe : (L : ℝ) = Lr := rfl
  rw [hLcoe]
  have hyx : (Finset.univ.image fun i : Fin m₁ ↦ ⟪a i, y⟫_ℝ + b i).max' (hne.image _) -
      (Finset.univ.image fun i : Fin m₁ ↦ ⟪a i, x⟫_ℝ + b i).max' (hne.image _) ≤
      Lr * ‖x - y‖ := by
    simpa only [norm_sub_rev y x] using hstep y x
  exact abs_le.mpr ⟨by linarith, hstep x y⟩

/-- Every polyhedral convex function on a finite-dimensional real inner product space is continuous
on its effective domain. -/
theorem IsPolyhedralConvexFun.continuousOn_toReal_dom {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) :
    ContinuousOn (fun x ↦ (g x).toReal) {x : H | g x ≠ ⊤} := by
  obtain ⟨L, hL⟩ := hg.exists_lipschitzOn_dom
  exact hL.continuousOn

end MaxAffineAndLipschitz

/-! ### Farkas LP attainment and polyhedral composite duality -/

section LPAndCompositeDuality

/-- **Farkas LP attainment theorem.** If a linear functional `x ↦ ⟪c, x⟫_ℝ` is bounded below on a
nonempty convex polyhedron `P = {x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}` in a finite-dimensional real inner
product space, then it attains its minimum on `P`. -/
theorem exists_isMinOn_inner_of_isConvexPolyhedron {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ)
    (c : H) (hne : ({x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}).Nonempty)
    (hbdd : BddBelow ((fun x ↦ ⟪c, x⟫_ℝ) '' {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i})) :
    ∃ x₀ ∈ {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i},
      ∀ x ∈ {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}, ⟪c, x₀⟫_ℝ ≤ ⟪c, x⟫_ℝ := by
  classical
  set P : Set H := {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}
  set α : ℝ := sInf ((fun x ↦ ⟪c, x⟫_ℝ) '' P)
  have hα_le : ∀ x ∈ P, α ≤ ⟪c, x⟫_ℝ := fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩
  have hα_lt : ∀ ε > 0, ∃ x ∈ P, ⟪c, x⟫_ℝ < α + ε := fun ε hε ↦ by
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hne.image _) (lt_add_of_pos_right α hε)
    exact ⟨x, hx, hy⟩
  have hfeas : ∃ x₀ : H, (∀ i, ⟪a i, x₀⟫_ℝ ≤ b i) ∧ ⟪c, x₀⟫_ℝ ≤ α := by
    by_contra hno
    let g' : Option (Fin m) → H × ℝ := fun j ↦ j.elim (c, α) (fun i ↦ (a i, b i))
    let K' : PointedCone ℝ (H × ℝ) := PointedCone.hull ℝ (Set.range g')
    have hneg_e₀ : ((0 : H), (-1 : ℝ)) ∈ K' := by
      by_contra hnot'
      have hfg' : K'.FG := Submodule.fg_span (Set.finite_range g')
      obtain ⟨ψ, hψK', hψneg⟩ := hfg'.exists_cone_dual_nonneg_and_lt_zero hnot'
      let v : H := (InnerProductSpace.toDual ℝ H).symm
        (ψ.comp (LinearMap.inl ℝ H ℝ)).toContinuousLinearMap
      let s : ℝ := ψ (0, 1)
      have hψ_eq (p : H × ℝ) : ψ p = ⟪v, p.1⟫_ℝ + s * p.2 := by
        have hp : p = (p.1, 0) + p.2 • ((0 : H), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hp]
        rw [map_add, map_smul, smul_eq_mul]
        have h1 : ψ (p.1, 0) = ⟪v, p.1⟫_ℝ := by
          have hv : ⟪v, p.1⟫_ℝ = (ψ.comp (LinearMap.inl ℝ H ℝ)).toContinuousLinearMap p.1 := by
            simp [v]
          exact hv.symm
        rw [h1, mul_comm]
      have hs_pos : 0 < s := by
        have h := hψneg; rw [hψ_eq (0, -1), inner_zero_right, zero_add] at h; linarith
      let x₀ : H := (-s⁻¹) • v
      have hbound (q : H) (r : ℝ) (hq : 0 ≤ ψ (q, r)) : ⟪q, x₀⟫_ℝ ≤ r := by
        rw [hψ_eq (q, r), real_inner_comm] at hq
        simp only [x₀, inner_smul_right]
        have hmul := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hs_pos.le)
        have hinv : s⁻¹ * (⟪q, v⟫_ℝ + s * r) = s⁻¹ * ⟪q, v⟫_ℝ + r := by field_simp [hs_pos.ne']
        linarith
      exact hno ⟨x₀,
        fun i ↦ hbound (a i) (b i) (hψK' (g' (some i)) (PointedCone.subset_hull ⟨some i, rfl⟩)),
        hbound c α (hψK' (g' none) (PointedCone.subset_hull ⟨none, rfl⟩))⟩
    obtain ⟨w', hw'⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hneg_e₀
    have hopt := hw'.symm
    simp only [Fintype.sum_option, g', Option.elim_none, Option.elim_some] at hopt
    set lam₀ : ℝ := (w' none : ℝ)
    have hlam₀ : 0 ≤ lam₀ := (w' none).val_nonneg
    have hfst : (0 : H) = lam₀ • c + ∑ i : Fin m, (w' (some i) : ℝ) • a i := by
      have := congrArg Prod.fst hopt
      simpa [lam₀, Prod.fst_sum, Nonneg.coe_smul] using this
    have hsnd : (-1 : ℝ) = lam₀ * α + ∑ i : Fin m, (w' (some i) : ℝ) * b i := by
      have h := congrArg Prod.snd hopt
      simp only [Prod.snd_add, Prod.snd_sum] at h
      exact h
    rcases hlam₀.eq_or_lt with hlam0 | hlampos
    · obtain ⟨x₁, hx₁⟩ := hne
      have h0 : (0 : ℝ) = ∑ i : Fin m, (w' (some i) : ℝ) * ⟪a i, x₁⟫_ℝ := by
        have h := congrArg (fun u ↦ ⟪u, x₁⟫_ℝ) hfst
        simp only [inner_zero_left, ← hlam0, zero_smul, zero_add, sum_inner,
          real_inner_smul_left] at h
        exact h
      have hle : ∑ i : Fin m, (w' (some i) : ℝ) * ⟪a i, x₁⟫_ℝ ≤
          ∑ i : Fin m, (w' (some i) : ℝ) * b i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx₁ i) (w' (some i)).val_nonneg
      rw [← hlam0, zero_mul, zero_add] at hsnd; linarith
    · obtain ⟨x₁, hx₁, hx₁_lt⟩ := hα_lt (1 / (2 * lam₀)) (by positivity)
      have h0 : (0 : ℝ) = lam₀ * ⟪c, x₁⟫_ℝ + ∑ i : Fin m, (w' (some i) : ℝ) * ⟪a i, x₁⟫_ℝ := by
        have h := congrArg (fun u ↦ ⟪u, x₁⟫_ℝ) hfst
        simp only [inner_zero_left, inner_add_left, real_inner_smul_left, sum_inner] at h
        exact h
      have hle : ∑ i : Fin m, (w' (some i) : ℝ) * ⟪a i, x₁⟫_ℝ ≤
          ∑ i : Fin m, (w' (some i) : ℝ) * b i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx₁ i) (w' (some i)).val_nonneg
      have hmul : lam₀ * ⟪c, x₁⟫_ℝ < lam₀ * α + 1 / 2 := by
        have h1 := mul_lt_mul_of_pos_left hx₁_lt hlampos
        have h2 : lam₀ * (α + 1 / (2 * lam₀)) = lam₀ * α + 1 / 2 := by field_simp [hlampos.ne']
        linarith
      linarith
  obtain ⟨x₀, hx₀P, hx₀_le⟩ := hfeas
  exact ⟨x₀, hx₀P, fun x hx ↦ hx₀_le.trans (hα_le x hx)⟩

/-- On a finite-dimensional real inner product space, the subdifferential of the Fenchel conjugate
of a polyhedral convex function is nonempty at every point where the conjugate is finite. -/
theorem IsPolyhedralConvexFun.nonempty_subdifferential_fenchelConjugate {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) {z : H}
    (hz : TauCeti.fenchelConjugate (innerₗ H) g z ≠ ⊤) :
    (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z).Nonempty := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] H × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hpoly₂ : TauCeti.IsConvexPolyhedron (e ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :=
    hg.isConvexPolyhedron_epigraph.preimage e.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨m, a, b, hEq⟩ := isConvexPolyhedron_iff_exists_inner_le.mp hpoly₂
  set P : Set (WithLp 2 (H × ℝ)) := {p | ∀ i, ⟪a i, p⟫_ℝ ≤ b i}
  have hP_eq : P = e ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := hEq.symm
  obtain ⟨x₁, hx₁⟩ := hg.isProper.exists_ne_top
  have hne : P.Nonempty := by
    refine ⟨e.symm (x₁, (g x₁).toReal), ?_⟩
    rw [hP_eq]; simp [EReal.coe_toReal hx₁ (hg.isProper.ne_bot x₁)]
  let c : WithLp 2 (H × ℝ) := WithLp.toLp 2 (-z, (1 : ℝ))
  set α : ℝ := (TauCeti.fenchelConjugate (innerₗ H) g z).toReal
  have hbdd : BddBelow ((fun p ↦ ⟪c, p⟫_ℝ) '' P) := by
    refine ⟨-α, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [hP_eq] at hp
    have hg_le : g (WithLp.ofLp p).1 ≤ ((WithLp.ofLp p).2 : EReal) := hp
    have hx_ne_top : g (WithLp.ofLp p).1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hg_le
    have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hx_ne_top hz
    have hgt : (g (WithLp.ofLp p).1).toReal ≤ (WithLp.ofLp p).2 := by
      rw [← EReal.coe_toReal hx_ne_top (hg.isProper.ne_bot _), EReal.coe_le_coe_iff] at hg_le
      exact hg_le
    have hinner : ⟪c, p⟫_ℝ = -⟪z, (WithLp.ofLp p).1⟫_ℝ + (WithLp.ofLp p).2 := by
      rw [WithLp.prod_inner_apply]; simp [c, inner_neg_left]
    rw [innerₗ_apply_apply, real_inner_comm] at hfy
    linarith
  obtain ⟨p₀, hp₀P, hp₀_min⟩ := exists_isMinOn_inner_of_isConvexPolyhedron a b c hne hbdd
  have hp₀_epi : g (WithLp.ofLp p₀).1 ≤ ((WithLp.ofLp p₀).2 : EReal) := by
    have hp₀' : p₀ ∈ P := hp₀P
    rw [hP_eq] at hp₀'; exact hp₀'
  set x₀ : H := (WithLp.ofLp p₀).1
  set t₀ : ℝ := (WithLp.ofLp p₀).2
  have hx₀_ne_top : g x₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₀_epi
  have hz_mem : z ∈ TauCeti.subdifferential (innerₗ H) g x₀ := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg.isProper.ne_bot
      hx₀_ne_top]
    intro x hx
    have hp_mem : e.symm (x, (g x).toReal) ∈ P := by
      rw [hP_eq]; simp [EReal.coe_toReal hx (hg.isProper.ne_bot x)]
    have hle := hp₀_min _ hp_mem
    have hinner₀ : ⟪c, p₀⟫_ℝ = -⟪z, x₀⟫_ℝ + t₀ := by
      rw [WithLp.prod_inner_apply]; simp [c, x₀, t₀, inner_neg_left]
    have hinnerx : ⟪c, e.symm (x, (g x).toReal)⟫_ℝ = -⟪z, x⟫_ℝ + (g x).toReal := by
      rw [WithLp.prod_inner_apply]; simp [c, e, inner_neg_left]
    have hgt₀ : (g x₀).toReal ≤ t₀ := by
      rw [← EReal.coe_toReal hx₀_ne_top (hg.isProper.ne_bot x₀), EReal.coe_le_coe_iff] at hp₀_epi
      exact hp₀_epi
    rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right]; linarith
  refine ⟨x₀, ?_⟩
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hz_mem
  rwa [flip_innerₗ] at hrec

/-- **Rockafellar polyhedral composite duality (attainment).** For a continuous linear map
`K : H₁ →L[ℝ] H₂` between finite-dimensional real inner product spaces and a polyhedral convex
function `h : H₂ → EReal` whose effective domain meets the range of `K`, if `(h ∘ K)⋆(z) ≠ ⊤`
then there exists `y : H₂` with `K† y = z` and `(h ∘ K)⋆(z) = h⋆(y)`. -/
theorem exists_adjoint_eq_fenchelConjugate_comp_linear {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (K : H₁ →L[ℝ] H₂) {h : H₂ → EReal} (hh : IsPolyhedralConvexFun h)
    (hdom : ∃ x₀ : H₁, h (K x₀) ≠ ⊤) {z : H₁}
    (hz : TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K) z ≠ ⊤) :
    ∃ y : H₂, K.adjoint y = z ∧
      TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K) z =
        TauCeti.fenchelConjugate (innerₗ H₂) h y := by
  classical
  have hhK : IsPolyhedralConvexFun (h ∘ K) := isPolyhedralConvexFun_comp_linear K hh hdom
  obtain ⟨xBar, hxBar⟩ := hhK.nonempty_subdifferential_fenchelConjugate hz
  have hz_sub : z ∈ TauCeti.subdifferential (innerₗ H₁) (h ∘ K) xBar := by
    have hrec := (TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H₁)
      (f := h ∘ K) (x := xBar) (y := z)
      (by rw [flip_innerₗ]; exact congrFun hhK.fenchelConjugate_fenchelConjugate xBar)).mp
    rw [flip_innerₗ] at hrec; exact hrec hxBar
  have hxBar_top : h (K xBar) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hz_sub
  obtain ⟨m, u, α, β, hEq⟩ := exists_inner_epigraph_presentation hh.isConvexPolyhedron_epigraph
  let a : Fin m → WithLp 2 (H₁ × ℝ) := fun i ↦ WithLp.toLp 2 (K.adjoint (u i), α i)
  have hinner_a (i : Fin m) (p : WithLp 2 (H₁ × ℝ)) :
      ⟪a i, p⟫_ℝ = ⟪u i, K (WithLp.ofLp p).1⟫_ℝ + α i * (WithLp.ofLp p).2 := by
    rw [WithLp.prod_inner_apply]
    simp [a, ContinuousLinearMap.adjoint_inner_left, mul_comm]
  set pBar : WithLp 2 (H₁ × ℝ) := WithLp.toLp 2 (xBar, (h (K xBar)).toReal)
  have hpBar : ∀ i, ⟪a i, pBar⟫_ℝ ≤ β i := fun i ↦ by
    rw [hinner_a]
    have hmem : (K xBar, (h (K xBar)).toReal) ∈ {q : H₂ × ℝ | h q.1 ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal hxBar_top (hh.isProper.ne_bot _)]
    rw [hEq] at hmem; exact hmem i
  let vBar : WithLp 2 (H₁ × ℝ) := WithLp.toLp 2 (z, (-1 : ℝ))
  have hvBar : ∀ p : WithLp 2 (H₁ × ℝ), (∀ i, ⟪a i, p⟫_ℝ ≤ β i) → ⟪vBar, p - pBar⟫_ℝ ≤ 0 := by
    intro p hp
    have hmem : (K (WithLp.ofLp p).1, (WithLp.ofLp p).2) ∈
        {q : H₂ × ℝ | h q.1 ≤ (q.2 : EReal)} := by
      rw [hEq]; intro i; simpa [hinner_a] using hp i
    have hle : h (K (WithLp.ofLp p).1) ≤ ((WithLp.ofLp p).2 : EReal) := hmem
    have hx_top : h (K (WithLp.ofLp p).1) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    have hsg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hz_sub hx_top
    have hgt : (h (K (WithLp.ofLp p).1)).toReal ≤ (WithLp.ofLp p).2 := by
      rw [← EReal.coe_toReal hx_top (hh.isProper.ne_bot _), EReal.coe_le_coe_iff] at hle
      exact hle
    have hinner : ⟪vBar, p - pBar⟫_ℝ =
        ⟪z, (WithLp.ofLp p).1 - xBar⟫_ℝ - ((WithLp.ofLp p).2 - (h (K xBar)).toReal) := by
      rw [WithLp.prod_inner_apply]; simp [vBar, pBar]; ring
    rw [innerₗ_apply_apply, real_inner_comm] at hsg
    change (h (K xBar)).toReal + ⟪z, (WithLp.ofLp p).1 - xBar⟫_ℝ ≤
      (h (K (WithLp.ofLp p).1)).toReal at hsg
    linarith
  obtain ⟨c, hc0, hc_inact, hv_sum⟩ :=
    mem_active_cone_of_forall_inner_le_zero a β hpBar hvBar
  let y : H₂ := ∑ i : Fin m, c i • u i
  have hKy : K.adjoint y = z := by
    have hfst := congrArg (fun p : WithLp 2 (H₁ × ℝ) ↦ (WithLp.ofLp p).1) hv_sum
    have h1 : (WithLp.ofLp (∑ i : Fin m, c i • a i)).1 = ∑ i : Fin m, c i • K.adjoint (u i) := by
      simp [a, Prod.fst_sum]
    rw [h1] at hfst
    have hvz : (WithLp.ofLp vBar).1 = z := rfl
    rw [hvz] at hfst
    simpa [y, map_sum, map_smul] using hfst.symm
  have hα_sum : (-1 : ℝ) = ∑ i : Fin m, c i * α i := by
    have hsnd := congrArg (fun p : WithLp 2 (H₁ × ℝ) ↦ (WithLp.ofLp p).2) hv_sum
    have h1 : (WithLp.ofLp (∑ i : Fin m, c i • a i)).2 = ∑ i : Fin m, c i * α i := by
      simp [a, Prod.snd_sum, smul_eq_mul]
    rw [h1] at hsnd; simpa [vBar] using hsnd
  have hy_sub : y ∈ TauCeti.subdifferential (innerₗ H₂) h (K xBar) := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₂) hh.isProper.ne_bot
      hxBar_top]
    intro w hw
    have hw_mem : (w, (h w).toReal) ∈ {q : H₂ × ℝ | h q.1 ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal hw (hh.isProper.ne_bot w)]
    rw [hEq] at hw_mem
    have hact (i : Fin m) : c i * (⟪u i, K xBar⟫_ℝ + α i * (h (K xBar)).toReal) = c i * β i := by
      rcases (hpBar i).eq_or_lt with heq | hlt
      · rw [hinner_a] at heq; dsimp [pBar] at heq; rw [heq]
      · simp [hc_inact i hlt]
    have hsum_eq : ∑ i : Fin m, c i * (⟪u i, K xBar⟫_ℝ + α i * (h (K xBar)).toReal) =
        ∑ i : Fin m, c i * β i := Finset.sum_congr rfl fun i _ ↦ hact i
    have hsum_le : ∑ i : Fin m, c i * (⟪u i, w⟫_ℝ + α i * (h w).toReal) ≤
        ∑ i : Fin m, c i * β i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw_mem i) (hc0 i)
    have hlin (q : H₂) (t : ℝ) : ∑ i : Fin m, c i * (⟪u i, q⟫_ℝ + α i * t) = ⟪y, q⟫_ℝ - t := by
      simp only [mul_add, Finset.sum_add_distrib, y, sum_inner, real_inner_smul_left]
      have h2 : ∑ i : Fin m, c i * (α i * t) = (∑ i : Fin m, c i * α i) * t := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h2, ← hα_sum]; ring
    rw [hlin w (h w).toReal] at hsum_le
    rw [hlin (K xBar) (h (K xBar)).toReal] at hsum_eq
    rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right]
    linarith
  refine ⟨y, hKy, ?_⟩
  rw [TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ H₁) hz_sub,
    TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ H₂) hy_sub]
  simp only [Function.comp_apply, innerₗ_apply_apply]
  rw [← hKy, ContinuousLinearMap.adjoint_inner_right]

/-- **Rockafellar polyhedral composite duality (infimal identity).** For `K : H₁ →L[ℝ] H₂` between
finite-dimensional real inner product spaces and a polyhedral convex function `h : H₂ → EReal`
with `∃ x₀, h (K x₀) ≠ ⊤`, `(h ∘ K)⋆(z) = ⨅ y ∈ {y | K† y = z}, h⋆(y)`. -/
theorem fenchelConjugate_comp_linear_eq_sInf {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (K : H₁ →L[ℝ] H₂) {h : H₂ → EReal} (hh : IsPolyhedralConvexFun h)
    (hdom : ∃ x₀ : H₁, h (K x₀) ≠ ⊤) (z : H₁) :
    TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K) z =
      ⨅ y ∈ {y : H₂ | K.adjoint y = z}, TauCeti.fenchelConjugate (innerₗ H₂) h y := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun y hy ↦ TauCeti.fenchelConjugate_le (innerₗ H₁) fun x ↦ ?_
    have hinner : (innerₗ H₁ x) z = (innerₗ H₂ (K x)) y := by
      simp only [innerₗ_apply_apply]
      rw [← hy, ContinuousLinearMap.adjoint_inner_right]
    rw [hinner]
    exact TauCeti.sub_le_fenchelConjugate (innerₗ H₂) h (K x) y
  · rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K) z) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨y, hy, heq⟩ := exists_adjoint_eq_fenchelConjugate_comp_linear K hh hdom hne
      rw [heq]; exact iInf₂_le y hy

end LPAndCompositeDuality

/-! ### Dontchev--Rockafellar polyhedral normal-cone geometry and reduction lemma -/

section CriticalConeAndNormalGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The critical cone `K_P(p, w) = T_P(p) ∩ {d | ⟪w, d⟫_ℝ = 0}` of a subset `P` at `p` with
respect to a dual vector `w`. -/
def polyhedralCriticalCone (P : Set H) (p w : H) : Set H :=
  posTangentConeAt P p ∩ {d : H | ⟪w, d⟫_ℝ = 0}

/-- Definitional unfolding of `VariationalAnalysis.polyhedralCriticalCone`. -/
theorem polyhedralCriticalCone_def (P : Set H) (p w : H) :
    polyhedralCriticalCone P p w = posTangentConeAt P p ∩ {d : H | ⟪w, d⟫_ℝ = 0} := by
  rfl

/-- Membership characterization for `VariationalAnalysis.polyhedralCriticalCone`. -/
@[simp, grind =]
theorem mem_polyhedralCriticalCone_iff {P : Set H} {p w d : H} :
    d ∈ polyhedralCriticalCone P p w ↔ d ∈ posTangentConeAt P p ∧ ⟪w, d⟫_ℝ = 0 := by
  rfl

/-- In a finite-dimensional real inner product space, the normal cone to a half-space polyhedron
`P = {x | ∀ i : Fin m, ⟪a i, x⟫_ℝ ≤ b i}` at `p ∈ P` equals the conic hull of the active
constraint normals `{a i | ⟪a i, p⟫_ℝ = b i}`. -/
theorem normalCone_halfspaceInter_eq_hull [FiniteDimensional ℝ H] {m : ℕ} (a : Fin m →
    H) (b : Fin m → ℝ)
    {p : H} (hp : p ∈ {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}) :
    Optimization.normalCone {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} p =
      (PointedCone.hull ℝ {v : H | ∃ i : Fin m, ⟪a i, p⟫_ℝ = b i ∧ v = a i} : Set H) := by
  classical
  set P : Set H := {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}
  set A : Set H := {v : H | ∃ i : Fin m, ⟪a i, p⟫_ℝ = b i ∧ v = a i}
  ext v
  constructor
  · intro hv
    obtain ⟨c, hc0, hc_inact, rfl⟩ :=
      mem_active_cone_of_forall_inner_le_zero a b hp hv.2
    refine (PointedCone.hull ℝ A).sum_mem fun i _ ↦ ?_
    rcases (hp i).eq_or_lt with heq | hlt
    · exact PointedCone.smul_mem _ (hc0 i) (PointedCone.subset_hull ⟨i, heq, rfl⟩)
    · rw [hc_inact i hlt, zero_smul]; exact (PointedCone.hull ℝ A).zero_mem
  · intro hv
    have hsub : (PointedCone.hull ℝ A : Set H) ⊆ Optimization.normalCone P p := by
      rw [← Optimization.normalConeProperCone_def hp]
      have hle : PointedCone.hull ℝ A ≤ (Optimization.normalConeProperCone hp).toPointedCone := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, heq, rfl⟩
        change a i ∈ Optimization.normalCone P p
        refine ⟨hp, fun y hy ↦ ?_⟩
        rw [inner_sub_right, heq]; linarith [hy i]
      exact hle
    exact hsub hv

/-- **Dontchev--Rockafellar normal-cone inclusion stability (Theorem 2E.3 for sets).** For any
convex polyhedron `P` in a finite-dimensional real inner product space and `pBar ∈ P`, there
exists `r > 0` such that `N_P(p) ⊆ N_P(pBar)` for all `p ∈ P` with `‖p - pBar‖ < r`. -/
theorem exists_normalCone_subset_of_isConvexPolyhedron [FiniteDimensional ℝ H] {P : Set H}
    (hP : TauCeti.IsConvexPolyhedron P) {pBar : H} (hpBar : pBar ∈ P) :
    ∃ r > 0, ∀ p ∈ P, ‖p - pBar‖ < r →
      Optimization.normalCone P p ⊆ Optimization.normalCone P pBar := by
  classical
  obtain ⟨m, a, b, rfl⟩ := isConvexPolyhedron_iff_exists_inner_le.mp hP
  obtain ⟨r, hr_pos, hr⟩ := exists_radius_strict_of_fin a b pBar
  refine ⟨r, hr_pos, fun p hp hdist ↦ ?_⟩
  rw [normalCone_halfspaceInter_eq_hull a b hp, normalCone_halfspaceInter_eq_hull a b hpBar]
  refine Submodule.span_mono ?_
  rintro v ⟨i, heq, rfl⟩
  refine ⟨i, ?_, rfl⟩
  rcases (hpBar i).eq_or_lt with h | hlt
  · exact h
  · have hlt' := hr (p - pBar) hdist i hlt
    rw [add_sub_cancel] at hlt'; linarith

/-- **Dontchev--Rockafellar subdifferential inclusion stability (Theorem 2E.3 for functions).**
For a polyhedral convex function `g` on a finite-dimensional real inner product space and `xBar`
with `g xBar ≠ ⊤`, there exists `r > 0` such that `∂g(x) ⊆ ∂g(xBar)` for all `x` in the effective
domain with `‖x - xBar‖ < r`. -/
theorem IsPolyhedralConvexFun.exists_subdifferential_subset [FiniteDimensional ℝ H] {g : H → EReal}
    (hg : IsPolyhedralConvexFun g) {xBar : H} (hxBar : g xBar ≠ ⊤) :
    ∃ r > 0, ∀ x : H, g x ≠ ⊤ → ‖x - xBar‖ < r →
      TauCeti.subdifferential (innerₗ H) g x ⊆ TauCeti.subdifferential (innerₗ H) g xBar := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] H × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  set E : Set (WithLp 2 (H × ℝ)) := e ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}
  have hE_poly : TauCeti.IsConvexPolyhedron E :=
    hg.isConvexPolyhedron_epigraph.preimage e.toContinuousLinearMap.toContinuousAffineMap
  set pBar : WithLp 2 (H × ℝ) := WithLp.toLp 2 (xBar, (g xBar).toReal)
  have hpBar : pBar ∈ E := by
    simp [E, e, pBar, EReal.coe_toReal hxBar (hg.isProper.ne_bot xBar)]
  obtain ⟨rE, hrE_pos, hrE⟩ := exists_normalCone_subset_of_isConvexPolyhedron hE_poly hpBar
  obtain ⟨L, hL⟩ := hg.exists_lipschitzOn_dom
  have hden_pos : 0 < 1 + (L : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one L.coe_nonneg
  refine ⟨rE / (1 + (L : ℝ)), div_pos hrE_pos hden_pos, fun x hx hdist z hz ↦ ?_⟩
  set p : WithLp 2 (H × ℝ) := WithLp.toLp 2 (x, (g x).toReal)
  have hp : p ∈ E := by simp [E, e, p, EReal.coe_toReal hx (hg.isProper.ne_bot x)]
  have hlip : |(g x).toReal - (g xBar).toReal| ≤ (L : ℝ) * ‖x - xBar‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hL) x hx xBar hxBar
  have hp_dist : ‖p - pBar‖ < rE := by
    have hsq : ‖p - pBar‖ ^ 2 = ‖x - xBar‖ ^ 2 + ((g x).toReal - (g xBar).toReal) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p, pBar, Real.norm_eq_abs, sq_abs]
    have hle : ‖p - pBar‖ ≤ ‖x - xBar‖ + |(g x).toReal - (g xBar).toReal| := by
      have h1 : ‖p - pBar‖ ^ 2 ≤ (‖x - xBar‖ + |(g x).toReal - (g xBar).toReal|) ^ 2 := by
        rw [hsq, add_sq, sq_abs]
        nlinarith [norm_nonneg (x - xBar), abs_nonneg ((g x).toReal - (g xBar).toReal)]
      nlinarith [norm_nonneg (p - pBar), norm_nonneg (x - xBar),
        abs_nonneg ((g x).toReal - (g xBar).toReal)]
    have hlt : ‖x - xBar‖ * (1 + (L : ℝ)) < rE := (lt_div_iff₀ hden_pos).mp hdist
    linarith
  have hv_mem : WithLp.toLp 2 (z, (-1 : ℝ)) ∈ Optimization.normalCone E p := by
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hq_epi : g (WithLp.ofLp q).1 ≤ ((WithLp.ofLp q).2 : EReal) := hq
    have hq_top : g (WithLp.ofLp q).1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hq_epi
    have hsg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz hq_top
    have hgt : (g (WithLp.ofLp q).1).toReal ≤ (WithLp.ofLp q).2 := by
      rw [← EReal.coe_toReal hq_top (hg.isProper.ne_bot _), EReal.coe_le_coe_iff] at hq_epi
      exact hq_epi
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, p, Real.inner_apply]
    rw [innerₗ_apply_apply, real_inner_comm] at hsg; linarith
  have hv_bar := hrE p hp hp_dist hv_mem
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg.isProper.ne_bot hxBar]
  intro y hy
  have hle := hv_bar.2 (WithLp.toLp 2 (y, (g y).toReal))
    (by simp [E, e, EReal.coe_toReal hy (hg.isProper.ne_bot y)])
  rw [WithLp.prod_inner_apply] at hle
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, pBar, Real.inner_apply] at hle
  rw [innerₗ_apply_apply, real_inner_comm]; linarith

/-- **Dontchev--Rockafellar reduction lemma for convex polyhedra (Lemma 2E.4).** For a convex
polyhedron `P` in a finite-dimensional real inner product space, `pBar ∈ P`, and
`wBar ∈ N_P(pBar)`, letting `K := polyhedralCriticalCone P pBar wBar`, there exist `rU > 0` and
`rV > 0` such that for all `u, v : H` with `‖u‖ < rU` and `‖v‖ < rV`,
`wBar + v ∈ N_P(pBar + u) ↔ v ∈ N_K(u)`. -/
theorem exists_reduction_lemma_isConvexPolyhedron [FiniteDimensional ℝ H] {P : Set H}
    (hP : TauCeti.IsConvexPolyhedron P) {pBar wBar : H}
    (hwBar : wBar ∈ Optimization.normalCone P pBar) :
    ∃ (rU rV : ℝ), 0 < rU ∧ 0 < rV ∧
      ∀ u v : H, ‖u‖ < rU → ‖v‖ < rV →
        (wBar + v ∈ Optimization.normalCone P (pBar + u) ↔
          v ∈ Optimization.normalCone (polyhedralCriticalCone P pBar wBar) u) := by
  classical
  obtain ⟨m, a, b, rfl⟩ := isConvexPolyhedron_iff_exists_inner_le.mp hP
  set P : Set H := {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}
  have hpBar : pBar ∈ P := hwBar.1
  set K : Set H := polyhedralCriticalCone P pBar wBar
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, pBar⟫_ℝ = b i
  obtain ⟨rU, hrU_pos, hrU⟩ := exists_radius_strict_of_fin a b pBar
  choose rS hrS_pos hrS_out hrS_in using
    fun S : Finset (Fin m) ↦ exists_ball_sub_cone_of_finset (S.image a) wBar
  have hpow_ne : I.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset I⟩
  set rV : ℝ := I.powerset.inf' hpow_ne rS
  have hrV_pos : 0 < rV := (Finset.lt_inf'_iff hpow_ne).mpr fun S _ ↦ hrS_pos S
  have hrV_le (S : Finset (Fin m)) (hSI : S ⊆ I) : rV ≤ rS S :=
    Finset.inf'_le rS (Finset.mem_powerset.mpr hSI)
  refine ⟨rU, rV, hrU_pos, hrV_pos, fun u v hu hv ↦ ?_⟩
  have hT_eq : posTangentConeAt P pBar = {d : H | ∀ i ∈ I, ⟪a i, d⟫_ℝ ≤ 0} := by
    let f : Fin m → Module.Dual ℝ H := fun i ↦ -(innerSL ℝ (a i)).toLinearMap
    let c₀ : Fin m → ℝ := fun i ↦ -b i
    have hP_eq : P = TauCeti.polyhedron f c₀ := by
      ext x; simp [P, TauCeti.mem_polyhedron, f, c₀]
    rw [hP_eq, TauCeti.posTangentConeAt_polyhedron (fun i ↦ (innerSL ℝ (a i)).continuous.neg)
      (hP_eq ▸ hpBar)]
    ext d
    simp [I, TauCeti.mem_activeSet, f, c₀]
  obtain ⟨cBar, hcBar0, hcBar_inact, hwBar_eq⟩ :=
    mem_active_cone_of_forall_inner_le_zero a b hpBar hwBar.2
  have hwBar_T : ∀ d ∈ posTangentConeAt P pBar, ⟪wBar, d⟫_ℝ ≤ 0 := fun d hd ↦ by
    rw [hT_eq] at hd; rw [hwBar_eq, sum_inner]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [real_inner_smul_left]
    rcases (hpBar i).eq_or_lt with heq | hlt
    · exact mul_nonpos_of_nonneg_of_nonpos (hcBar0 i)
        (hd i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
    · simp [hcBar_inact i hlt]
  have hu_P_iff : pBar + u ∈ P ↔ u ∈ posTangentConeAt P pBar := by
    rw [hT_eq]
    refine ⟨fun hpu i hi ↦ ?_, fun huT i ↦ ?_⟩
    · have heq : ⟪a i, pBar⟫_ℝ = b i := (Finset.mem_filter.mp hi).2
      have := hpu i; rw [inner_add_right, heq] at this; linarith
    · rcases (hpBar i).eq_or_lt with heq | hlt
      · rw [inner_add_right, heq]
        linarith [huT i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)]
      · exact (hrU u hu i hlt).le
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, pBar + u⟫_ℝ = b i
  have hSI : S ⊆ I := fun i hi ↦ by
    have heq : ⟪a i, pBar + u⟫_ℝ = b i := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (hpBar i).eq_or_lt with h | hlt
    · exact h
    · linarith [hrU u hu i hlt]
  have hS_set : {x : H | ∃ i : Fin m, ⟪a i, pBar + u⟫_ℝ = b i ∧ x = a i} =
      ((S.image a : Finset H) : Set H) := by ext x; simp [S, eq_comm]
  constructor
  · intro hmem
    have hpu : pBar + u ∈ P := hmem.1
    have huT : u ∈ posTangentConeAt P pBar := hu_P_iff.mp hpu
    have hS_cone : wBar + v ∈ (PointedCone.hull ℝ ((S.image a : Finset H) : Set H) : Set H) := by
      have hN := hmem; rw [normalCone_halfspaceInter_eq_hull a b hpu, hS_set] at hN; exact hN
    have hwBar_S : wBar ∈ (PointedCone.hull ℝ ((S.image a : Finset H) : Set H) : Set H) := by
      by_contra hnot
      have hge := (hrV_le S hSI).trans (hrS_out S hnot (wBar + v) hS_cone)
      have hnorm : ‖wBar - (wBar + v)‖ = ‖v‖ := by
        rw [show wBar - (wBar + v) = -v by abel, norm_neg]
      linarith
    have hwu_zero : ⟪wBar, u⟫_ℝ = 0 := by
      have hzero_on_S : ∀ x ∈ ((S.image a : Finset H) : Set H), ⟪x, u⟫_ℝ = 0 := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        have h1 : ⟪a i, pBar + u⟫_ℝ = b i := (Finset.mem_filter.mp hi).2
        have h2 : ⟪a i, pBar⟫_ℝ = b i := (Finset.mem_filter.mp (hSI hi)).2
        rw [inner_add_right, h2] at h1; linarith
      let M_sub : PointedCone ℝ H :=
        { carrier := {w : H | ⟪w, u⟫_ℝ = 0}
          add_mem' := fun hx hy ↦ by
            change ⟪_, u⟫_ℝ = 0 at hx hy ⊢; rw [inner_add_left, hx, hy, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c _ hx ↦ by
            change ⟪_, u⟫_ℝ = 0 at hx; change ⟪(c : ℝ) • _, u⟫_ℝ = 0
            rw [real_inner_smul_left, hx, mul_zero] }
      exact (Submodule.span_le.mpr hzero_on_S : PointedCone.hull ℝ _ ≤ M_sub) hwBar_S
    refine ⟨⟨huT, hwu_zero⟩, fun d hdK ↦ ?_⟩
    obtain ⟨r', hr'_pos, hr'⟩ := exists_radius_strict_of_fin a b (pBar + u)
    set s : ℝ := min 1 (r' / (2 * (1 + ‖d - u‖)))
    have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hr'_pos (by positivity))
    have hs_le1 : s ≤ 1 := min_le_left _ _
    have hsP : (pBar + u) + s • (d - u) ∈ P := fun i ↦ by
      rcases (hpBar i).eq_or_lt with heq | hlt
      · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        have hdI : ⟪a i, d⟫_ℝ ≤ 0 := (hT_eq ▸ hdK.1) i hiI
        have huI : ⟪a i, u⟫_ℝ ≤ 0 := (hT_eq ▸ huT) i hiI
        have hrew : (pBar + u) + s • (d - u) = pBar + ((1 - s) • u + s • d) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [hrew, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, heq]
        linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - s by linarith) huI,
          mul_nonpos_of_nonneg_of_nonpos hs_pos.le hdI]
      · have hnorm : ‖s • (d - u)‖ < r' := by
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
          have h1 : s * (2 * (1 + ‖d - u‖)) ≤ r' :=
            (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
          nlinarith [hs_pos, norm_nonneg (d - u)]
        exact (hr' (s • (d - u)) hnorm i (hrU u hu i hlt)).le
    have hvi := hmem.2 _ hsP
    rw [add_sub_cancel_left, inner_smul_right, inner_add_left, inner_sub_right, hdK.2, hwu_zero,
      sub_self, zero_add] at hvi
    exact nonpos_of_mul_nonpos_right hvi hs_pos
  · intro hvK
    have huT : u ∈ posTangentConeAt P pBar := hvK.1.1
    have hwu : ⟪wBar, u⟫_ℝ = 0 := hvK.1.2
    have hpu : pBar + u ∈ P := hu_P_iff.mpr huT
    have hwBar_S : wBar ∈ (PointedCone.hull ℝ ((S.image a : Finset H) : Set H) : Set H) := by
      have hterm_nonpos (i : Fin m) : cBar i * ⟪a i, u⟫_ℝ ≤ 0 := by
        rcases (hpBar i).eq_or_lt with heq | hlt
        · exact mul_nonpos_of_nonneg_of_nonpos (hcBar0 i)
            ((hT_eq ▸ huT) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
        · simp [hcBar_inact i hlt]
      have hsum0 : ∑ i : Fin m, cBar i * ⟪a i, u⟫_ℝ = 0 := by
        rw [← hwu, hwBar_eq, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      rw [hwBar_eq]
      refine (PointedCone.hull ℝ ((S.image a : Finset H) : Set H)).sum_mem fun i _ ↦ ?_
      rcases (hcBar0 i).eq_or_lt with hc0 | hcpos
      · rw [← hc0, zero_smul]; exact (PointedCone.hull ℝ _).zero_mem
      · have hi_act : ⟪a i, pBar⟫_ℝ = b i := by
          rcases (hpBar i).eq_or_lt with h | hlt
          · exact h
          · linarith [hcBar_inact i hlt]
        have hi_term : cBar i * ⟪a i, u⟫_ℝ = 0 := by
          have hrest : ∑ j ∈ Finset.univ.erase i, cBar j * ⟪a j, u⟫_ℝ ≤ 0 :=
            Finset.sum_nonpos fun j _ ↦ hterm_nonpos j
          have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ cBar j * ⟪a j, u⟫_ℝ)
            (Finset.mem_univ i)
          exact le_antisymm (hterm_nonpos i) (by linarith)
        have hau : ⟪a i, u⟫_ℝ = 0 := (mul_eq_zero.mp hi_term).resolve_left hcpos.ne'
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [inner_add_right, hi_act, hau, add_zero]⟩
        exact PointedCone.smul_mem _ hcpos.le
          (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem a hiS)))
    let aK : Option I → H := fun k ↦ k.elim (-wBar) (fun j ↦ a j.val)
    have hK_eq : K = {d : H | ∀ k : Option I, ⟪aK k, d⟫_ℝ ≤ 0} := by
      ext d
      simp only [K, mem_polyhedralCriticalCone_iff, hT_eq, Set.mem_ofPred_eq, Option.forall,
        aK, Option.elim_none, Option.elim_some, inner_neg_left, Left.neg_nonpos_iff, Subtype.forall]
      refine ⟨fun ⟨hdI, hwd⟩ ↦ ⟨hwd.ge, hdI⟩, fun ⟨hwd_ge, hdI⟩ ↦ ?_⟩
      exact ⟨hdI, le_antisymm (hwBar_T d (by rwa [hT_eq])) hwd_ge⟩
    have huK' : ∀ k : Option I, ⟪aK k, u⟫_ℝ ≤ 0 := by
      have huK_mem : u ∈ K := hvK.1
      rw [hK_eq] at huK_mem
      exact huK_mem
    obtain ⟨cK, hcK0, hcK_inact, hv_eq⟩ := mem_active_cone_of_forall_inner_le_zero
      aK (fun _ ↦ 0) huK' fun y hy ↦ hvK.2 y (hK_eq.symm ▸ hy)
    have hv_split : v = (∑ j : I, cK (some j) • a j.val) - cK none • wBar := by
      have h := hv_eq
      simp only [Fintype.sum_option, aK, Option.elim_none, Option.elim_some, smul_neg] at h
      rw [h]; abel
    have hw₀_mem : ∑ j : I, cK (some j) • a j.val ∈
        (PointedCone.hull ℝ ((S.image a : Finset H) : Set H) : Set H) := by
      refine (PointedCone.hull ℝ _).sum_mem fun j _ ↦ ?_
      rcases (huK' (some j)).eq_or_lt with heq | hlt
      · have hjS : j.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [inner_add_right, (Finset.mem_filter.mp j.property).2, show ⟪a j.val, u⟫_ℝ =
              0 from heq,
            add_zero]⟩
        exact PointedCone.smul_mem _ (hcK0 (some j))
          (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem a hjS)))
      · rw [hcK_inact (some j) hlt, zero_smul]; exact (PointedCone.hull ℝ _).zero_mem
    rw [normalCone_halfspaceInter_eq_hull a b hpu, hS_set, hv_split]
    exact hrS_in S hwBar_S _ hw₀_mem (cK none) (hcK0 none)
      (by rw [← hv_split]; exact lt_of_lt_of_le hv (hrV_le S hSI))

/-- **Subdifferential orthogonality under small dual perturbations.** For a polyhedral convex
function `g` on a finite-dimensional real inner product space and `zBar ∈ ∂g(xBar)`, there exists
`rV > 0` such that whenever `‖z - zBar‖ < rV` and `xBar ∈ ∂g⋆(z)`, the perturbation `z - zBar` is
orthogonal to the affine direction space `vectorSpan ℝ (∂g⋆(z))`. -/
theorem IsPolyhedralConvexFun.exists_subdiff_orthogonal_near [FiniteDimensional ℝ H]
    {g : H → EReal} (hg : IsPolyhedralConvexFun g) {xBar zBar : H}
    (hzBar : zBar ∈ TauCeti.subdifferential (innerₗ H) g xBar) :
    ∃ rV > 0, ∀ z : H, ‖z - zBar‖ < rV →
      xBar ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z →
      z - zBar ∈
        (vectorSpan ℝ
          (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z))ᗮ := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] H × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  set E : Set (WithLp 2 (H × ℝ)) := e ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}
  have hE_poly : TauCeti.IsConvexPolyhedron E :=
    hg.isConvexPolyhedron_epigraph.preimage e.toContinuousLinearMap.toContinuousAffineMap
  have hxBar_top : g xBar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hzBar
  set pBar : WithLp 2 (H × ℝ) := WithLp.toLp 2 (xBar, (g xBar).toReal)
  set wBar : WithLp 2 (H × ℝ) := WithLp.toLp 2 (zBar, (-1 : ℝ))
  have hpBar : pBar ∈ E := by
    simp [E, e, pBar, EReal.coe_toReal hxBar_top (hg.isProper.ne_bot xBar)]
  have hsub_to_normal : ∀ (x z : H), z ∈ TauCeti.subdifferential (innerₗ H) g x →
      WithLp.toLp 2 (z, (-1 : ℝ)) ∈
        Optimization.normalCone E (WithLp.toLp 2 (x, (g x).toReal)) := by
    intro x z hz
    have hx_top : g x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz
    refine ⟨by simp [E, e, EReal.coe_toReal hx_top (hg.isProper.ne_bot x)], fun q hq ↦ ?_⟩
    have hq_epi : g (WithLp.ofLp q).1 ≤ ((WithLp.ofLp q).2 : EReal) := hq
    have hq_top : g (WithLp.ofLp q).1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hq_epi
    have hsg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz hq_top
    have hgt : (g (WithLp.ofLp q).1).toReal ≤ (WithLp.ofLp q).2 := by
      rw [← EReal.coe_toReal hq_top (hg.isProper.ne_bot _), EReal.coe_le_coe_iff] at hq_epi
      exact hq_epi
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, Real.inner_apply]
    rw [innerₗ_apply_apply, real_inner_comm] at hsg; linarith
  obtain ⟨rU, rV, hrU_pos, hrV_pos, hred⟩ :=
    exists_reduction_lemma_isConvexPolyhedron hE_poly (hsub_to_normal xBar zBar hzBar)
  obtain ⟨L, hL⟩ := hg.exists_lipschitzOn_dom
  set K : Set (WithLp 2 (H × ℝ)) := polyhedralCriticalCone E pBar wBar
  have hK_zero : (0 : WithLp 2 (H × ℝ)) ∈ K := ⟨zero_mem_posTangentConeAt_of_mem hpBar, by simp⟩
  have hK_smul : ∀ (c : ℝ), 0 ≤ c → ∀ u ∈ K, c • u ∈ K := fun c hc u hu ↦ by
    refine ⟨smul_mem_posTangentConeAt hu.1 hc, ?_⟩
    change ⟪wBar, c • u⟫_ℝ = 0
    rw [inner_smul_right, hu.2, mul_zero]
  refine ⟨rV, hrV_pos, fun z hz_dist hxBar_sub ↦ ?_⟩
  have hsub_iff (y : H) :
      y ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z ↔
        z ∈ TauCeti.subdifferential (innerₗ H) g y := by
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
      (x := y) (y := z) (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate y)
    rwa [flip_innerₗ] at hrec
  have horth_pt : ∀ y ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) g) z, ⟪z - zBar, y - xBar⟫_ℝ = 0 := by
    intro y hy
    have hconv :=
      TauCeti.convex_subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z
    have hden : 0 < (1 + (L : ℝ)) * (1 + ‖y - xBar‖) :=
      mul_pos (add_pos_of_pos_of_nonneg zero_lt_one L.coe_nonneg)
        (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _))
    set t : ℝ := min 1 (rU / (2 * (1 + (L : ℝ)) * (1 + ‖y - xBar‖)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hrU_pos (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    set y' : H := (1 - t) • xBar + t • y
    have hy'_sub : y' ∈ TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) g) z :=
      hconv hxBar_sub hy (by linarith) ht_pos.le (by ring)
    have hz_y' : z ∈ TauCeti.subdifferential (innerₗ H) g y' := (hsub_iff y').mp hy'_sub
    have hy'_top : g y' ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz_y'
    have hy'_diff : y' - xBar = t • (y - xBar) := by
      simp only [y', sub_smul, one_smul, smul_sub]; abel
    set u : WithLp 2 (H × ℝ) := WithLp.toLp 2 (y' - xBar, (g y').toReal - (g xBar).toReal)
    set v : WithLp 2 (H × ℝ) := WithLp.toLp 2 (z - zBar, (0 : ℝ))
    have hu_norm : ‖u‖ < rU := by
      have hlip : |(g y').toReal - (g xBar).toReal| ≤ (L : ℝ) * ‖y' - xBar‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using
          (lipschitzOnWith_iff_dist_le_mul.mp hL) y' hy'_top xBar hxBar_top
      have hsq : ‖u‖ ^ 2 = ‖y' - xBar‖ ^ 2 + ((g y').toReal - (g xBar).toReal) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [u, Real.norm_eq_abs, sq_abs]
      have hle : ‖u‖ ≤ (1 + (L : ℝ)) * ‖y' - xBar‖ := by
        have h1 : ‖u‖ ^ 2 ≤ (‖y' - xBar‖ + |(g y').toReal - (g xBar).toReal|) ^ 2 := by
          rw [hsq, add_sq, sq_abs]
          nlinarith [norm_nonneg (y' - xBar), abs_nonneg ((g y').toReal - (g xBar).toReal)]
        have h2 : ‖u‖ ≤ ‖y' - xBar‖ + |(g y').toReal - (g xBar).toReal| := by
          nlinarith [norm_nonneg u, norm_nonneg (y' - xBar),
            abs_nonneg ((g y').toReal - (g xBar).toReal)]
        linarith
      have hnorm_y' : ‖y' - xBar‖ = t * ‖y - xBar‖ := by
        rw [hy'_diff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_bound : t * (2 * (1 + (L : ℝ)) * (1 + ‖y - xBar‖)) ≤ rU :=
        (le_div_iff₀ (show 0 < 2 * (1 + (L : ℝ)) * (1 + ‖y - xBar‖) by linarith)).mp
          (min_le_right _ _)
      have hsmall : (1 + (L : ℝ)) * (t * ‖y - xBar‖) ≤ rU / 2 := by
        have hposL : 0 ≤ 1 + (L : ℝ) := by linarith [L.coe_nonneg]
        nlinarith [ht_pos]
      rw [hnorm_y'] at hle; linarith
    have hv_norm : ‖v‖ < rV := by
      have hsq : ‖v‖ ^ 2 = ‖z - zBar‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [v]
      have hnorm : ‖v‖ = ‖z - zBar‖ := by nlinarith [norm_nonneg v, norm_nonneg (z - zBar)]
      rwa [hnorm]
    have hpu_eq : pBar + u = WithLp.toLp 2 (y', (g y').toReal) := by
      apply WithLp.ofLp_injective; ext <;> simp [pBar, u]
    have hwv_eq : wBar + v = WithLp.toLp 2 (z, (-1 : ℝ)) := by
      apply WithLp.ofLp_injective; ext <;> simp [wBar, v]
    have hv_NK : v ∈ Optimization.normalCone K u :=
      (hred u v hu_norm hv_norm).mp (by rw [hpu_eq, hwv_eq]; exact hsub_to_normal y' z hz_y')
    have hle0 : ⟪v, (0 : WithLp 2 (H × ℝ)) - u⟫_ℝ ≤ 0 := hv_NK.2 0 hK_zero
    have hle2 : ⟪v, (2 : ℝ) • u - u⟫_ℝ ≤ 0 :=
      hv_NK.2 ((2 : ℝ) • u) (hK_smul 2 (by norm_num) u hv_NK.1)
    rw [zero_sub, inner_neg_right] at hle0
    rw [show (2 : ℝ) • u - u = u by module] at hle2
    have hvu0 : ⟪v, u⟫_ℝ = 0 := le_antisymm hle2 (by linarith)
    rw [WithLp.prod_inner_apply] at hvu0
    simp only [v, u, Real.inner_apply, zero_mul, add_zero, hy'_diff, inner_smul_right] at hvu0
    exact (mul_eq_zero.mp hvu0).resolve_left ht_pos.ne'
  rw [Submodule.mem_orthogonal', vectorSpan_def]
  intro u hu
  refine Submodule.span_induction (p := fun d _ ↦ ⟪z - zBar, d⟫_ℝ = 0) ?_ ?_ ?_ ?_ hu
  · intro d hd
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_vsub.mp hd
    rw [vsub_eq_sub, show y₁ - y₂ = (y₁ - xBar) - (y₂ - xBar) by abel, inner_sub_right,
      horth_pt y₁ hy₁, horth_pt y₂ hy₂, sub_self]
  · exact inner_zero_right _
  · intro d₁ d₂ _ _ h₁ h₂; rw [inner_add_right, h₁, h₂, add_zero]
  · intro c d _ hd; rw [inner_smul_right, hd, mul_zero]

end CriticalConeAndNormalGeometry

/-! ### Non-degenerate and sharpness witnesses -/

section Witnesses

/-- Non-degenerate witness: the absolute value `x ↦ |x|` on `ℝ` is a polyhedral convex function. -/
theorem isPolyhedralConvexFun_abs : IsPolyhedralConvexFun (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) := by
  refine isPolyhedralConvexFun_iff.mpr ⟨TauCeti.isProper_coe (fun x : ℝ ↦ |x|), ?_⟩
  let g : Fin 2 → (ℝ × ℝ →ᴬ[ℝ] ℝ) := fun i ↦
    if i = 0 then
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
    else (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hepi : {p : ℝ × ℝ | ((|p.1| : ℝ) : EReal) ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | ∀ i : Fin 2, g i p ≤ 0} := by
    ext ⟨x, t⟩
    have hg0 : g 0 (x, t) = x - t := rfl
    have hg1 : g 1 (x, t) = -x - t := rfl
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Fin.forall_fin_two, hg0, hg1, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hepi]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Sharpness witness: the quadratic function `x ↦ x ^ 2` on `ℝ` is not a polyhedral convex
function. -/
theorem not_isPolyhedralConvexFun_sq :
    ¬ IsPolyhedralConvexFun (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) := by
  intro hpoly
  obtain ⟨L, hL⟩ := hpoly.exists_lipschitzOn_dom
  have hdom : ∀ x : ℝ, (((x ^ 2 : ℝ) : EReal)) ≠ ⊤ := fun x ↦ EReal.coe_ne_top _
  set x : ℝ := (L : ℝ) + 1
  have hlip := (lipschitzOnWith_iff_dist_le_mul.mp hL) x (hdom x) 0 (hdom 0)
  simp only [EReal.toReal_coe, Real.dist_eq, sq, zero_mul, sub_zero] at hlip
  have hx_pos : 0 < x := by linarith [L.coe_nonneg]
  rw [abs_of_pos (mul_pos hx_pos hx_pos), abs_of_pos hx_pos] at hlip
  nlinarith

end Witnesses

end VariationalAnalysis
