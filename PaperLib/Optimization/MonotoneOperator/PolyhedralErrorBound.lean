module

public import PaperLib.Optimization.MonotoneOperator.PolyhedralMultifunction

import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Small-Residual Polyhedral Subregularity and Projected-Gradient Error Bounds

This module extends Robinson's polyhedral metric subregularity theorem
(`PaperLib.Optimization.MonotoneOperator.PolyhedralMultifunction`) to global small-residual
neighborhoods and derives the Luo--Tseng local projected-gradient error bound for affine variational
inequalities over convex polyhedra in finite-dimensional real inner product spaces.

## Main declarations

* `MonotoneOperator.exists_norm_lt_metricSubregularity_of_isPolyhedralMultifunction`: global
  small-residual Robinson error bound `dist(x, zer(F)) ≤ κ * ‖y‖` whenever `y ∈ F x` and
  `‖y‖ < ε`.
* `MonotoneOperator.exists_projGrad_errorBound_of_isConvexPolyhedron`: Luo--Tseng local
  projected-gradient error bound `dist(x, VI(D, T)) ≤ ℓ * ‖P_D(x - ρ⁻¹ • T x) - x‖` when
  `‖P_D(x - ρ⁻¹ • T x) - x‖ < ε`.
* `MonotoneOperator.not_norm_lt_metricSubregular_cube_real`: cubic sharpness counterexample on `ℝ`
  showing failure of the small-residual bound for the non-polyhedral monotone operator `x ↦ {x^3}`.

## References

* Nguyen Nang Thieu, *Dynamical Systems and Nonconvex Quadratic Programs*, arXiv:2609.06088
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace MonotoneOperator

section SmallResidualSubregularity

private lemma exists_norm_snd_mul_ge_one_of_disjoint_zero {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {P : Set (E × G)} (hP : TauCeti.IsConvexPolyhedron P) (hdisj : ∀ x : E, (x, (0 : G)) ∉ P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ P, 1 ≤ M * ‖p.2‖ := by
  classical let e := WithLp.prodContinuousLinearEquiv 2 ℝ E G
  obtain ⟨m, a, b, hP₂_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp
    (hP.preimage e.toContinuousLinearMap.toContinuousAffineMap)
  let a₁ : Fin m → E := fun i ↦ (a i).ofLp.1; let a₂ : Fin m → G := fun i ↦ (a i).ofLp.2
  let gen : Option (Fin m) → E × ℝ := Option.elim' (0, 1) (fun i ↦ (a₁ i, b i))
  have hmem : ((0 : E), (-1 : ℝ)) ∈ PointedCone.hull ℝ (Set.range gen) := by
    by_contra hnot
    obtain ⟨f, hfC, hf_neg⟩ :=
      (Submodule.fg_span (Set.finite_range gen)).exists_cone_dual_nonneg_and_lt_zero hnot
    have hf1_pos : 0 < f (0, 1) := by
      have : f (0, -1) = -f (0, 1) := by simpa using map_neg f ((0 : E), (1 : ℝ))
      linarith
    let g : E →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ -(f (0, 1))⁻¹ * f (u, 0)
        map_add' := fun u₁ u₂ ↦ by
          rw [show (u₁ + u₂, (0 : ℝ)) = (u₁, 0) + (u₂, 0) by ext <;> simp, map_add]; ring
        map_smul' := fun r u ↦ by
          rw [show (r • u, (0 : ℝ)) = r • (u, (0 : ℝ)) by ext <;> simp, map_smul]
          simp only [smul_eq_mul, RingHom.id_apply]; ring }
    let x : E := (InnerProductSpace.toDual ℝ E).symm g.toContinuousLinearMap
    refine hdisj x (show WithLp.toLp 2 (x, (0 : G)) ∈
        e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P by
      rw [hP₂_eq]; intro i
      have hge : 0 ≤ f (a₁ i, b i) := hfC _ (PointedCone.subset_hull ⟨some i, rfl⟩)
      have hsplit : f (a₁ i, b i) = f (a₁ i, 0) + b i * f (0, 1) := by
        rw [show (a₁ i, b i) = (a₁ i, 0) + b i • ((0 : E), (1 : ℝ)) by ext <;> simp,
          map_add, map_smul, smul_eq_mul]
      have hinner : ⟪a i, WithLp.toLp 2 (x, (0 : G))⟫_ℝ = -(f (0, 1))⁻¹ * f (a₁ i, 0) := by
        rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right, add_zero, real_inner_comm]
        simp [x, g, a₁]
      rw [hinner]; have hdiv := mul_nonneg (inv_nonneg.mpr hf1_pos.le) (hsplit ▸ hge)
      rw [mul_add, ← mul_assoc, mul_comm (f (0, 1))⁻¹ (b i), mul_assoc,
        inv_mul_cancel₀ hf1_pos.ne', mul_one] at hdiv; linarith)
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmem
  have hw_fst : ∑ i : Fin m, (w (some i) : ℝ) • a₁ i = 0 := by
    simpa [Fintype.sum_option, gen, Prod.fst_sum, Nonneg.coe_smul] using congrArg Prod.fst hw
  have hw_snd : (w none : ℝ) + ∑ i : Fin m, (w (some i) : ℝ) * b i = -1 := by
    have h2 := congrArg Prod.snd hw
    simp only [Fintype.sum_option, gen, Option.elim'_none, Option.elim'_some, Prod.snd_add,
      Prod.snd_sum, Prod.smul_snd] at h2
    change (w none : ℝ) * 1 + ∑ i : Fin m, (w (some i) : ℝ) * b i = -1 at h2; linarith
  let v : G := ∑ i : Fin m, (w (some i) : ℝ) • a₂ i
  refine ⟨‖v‖, norm_nonneg v, fun ⟨x, y⟩ hxy ↦ ?_⟩
  have hxy₂ : WithLp.toLp 2 (x, y) ∈ e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P := hxy
  rw [hP₂_eq] at hxy₂
  have hsum : ∑ i : Fin m, (w (some i) : ℝ) * (⟪a₁ i, x⟫_ℝ + ⟪a₂ i, y⟫_ℝ) ≤
      ∑ i : Fin m, (w (some i) : ℝ) * b i := Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (by simpa [WithLp.prod_inner_apply, a₁, a₂] using hxy₂ i)
      (w (some i)).val_nonneg
  have hlhs : ∑ i : Fin m, (w (some i) : ℝ) * (⟪a₁ i, x⟫_ℝ + ⟪a₂ i, y⟫_ℝ) = ⟪v, y⟫_ℝ := by
    simp only [mul_add, Finset.sum_add_distrib, v, sum_inner, real_inner_smul_left]
    have h0 := congrArg (fun u : E ↦ ⟪u, x⟫_ℝ) hw_fst
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h0; rw [h0, zero_add]
  have hcs : -⟪v, y⟫_ℝ ≤ ‖v‖ * ‖y‖ := by
    simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-v) y
  linarith [(w none).val_nonneg]

/-- **Global small-residual Robinson error bound** for polyhedral multifunctions: if
$F : E \to \mathcal{P}(G)$ is a polyhedral multifunction between finite-dimensional real inner
product spaces, then there exist $\varepsilon > 0$ and $\kappa > 0$ such that
$\mathrm{dist}(x, \mathrm{zer}(F)) \le \kappa \|y\|$ for all $x \in E$ and $y \in F(x)$
satisfying $\|y\| < \varepsilon$ (with no prior bound on $\mathrm{dist}(x, \mathrm{zer}(F))$). -/
theorem exists_norm_lt_metricSubregularity_of_isPolyhedralMultifunction {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {F : E → Set G} (hF : IsPolyhedralMultifunction F) :
    ∃ ε > 0, ∃ κ > 0, ∀ x : E, ∀ y ∈ F x, ‖y‖ < ε →
      Metric.infDist x (zeroSet F) ≤ κ * ‖y‖ := by
  classical obtain ⟨s, hs, hgr⟩ := hF
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E G
  let π₂ : WithLp 2 (E × G) →L[ℝ] G := (ContinuousLinearMap.snd ℝ E G).comp e.toContinuousLinearMap
  have hpiece : ∀ P : Set (E × G), ∃ c > 0, ∃ M ≥ (0 : ℝ), P ∈ s →
      (∀ x : E, ∀ y : G, (x, y) ∈ P → Metric.infDist x (zeroSet F) ≤ c * ‖y‖) ∨
        (∀ x : E, ∀ y : G, (x, y) ∈ P → 1 ≤ M * ‖y‖) := fun P ↦ by
    by_cases hP : P ∈ s
    · have hP₂ : TauCeti.IsConvexPolyhedron (e ⁻¹' P) :=
        (hs P hP).preimage e.toContinuousLinearMap.toContinuousAffineMap
      by_cases hmeet : ({z ∈ e ⁻¹' P | π₂ z = 0}).Nonempty
      · obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound_inter_affine hP₂ π₂ 0 hmeet
        have hpoly := TauCeti.isConvexPolyhedron_inter_affine hP₂ π₂ 0
        refine ⟨c, hc_pos, 0, le_rfl, fun _ ↦ Or.inl fun x y hxy ↦ ?_⟩
        set z := GameTheory.hilbertProjection {z ∈ e ⁻¹' P | π₂ z = 0} hmeet
          hpoly.isClosed.isComplete hpoly.convex (WithLp.toLp 2 (x, y))
        have hz := GameTheory.hilbertProjection_mem {z ∈ e ⁻¹' P | π₂ z = 0} hmeet
          hpoly.isClosed.isComplete hpoly.convex (WithLp.toLp 2 (x, y))
        have hz_zer : z.ofLp.1 ∈ zeroSet F := by
          change (z.ofLp.1, (0 : G)) ∈ graph F; rw [hgr, Set.mem_iUnion₂]
          refine ⟨P, hP, ?_⟩
          have h2 : z.ofLp.2 = 0 := hz.2
          have h1 : (z.ofLp.1, z.ofLp.2) ∈ P := hz.1
          rwa [h2] at h1
        have hnorm : ‖x - z.ofLp.1‖ ≤ ‖WithLp.toLp 2 (x, y) - z‖ := by
          have hsq : ‖x - z.ofLp.1‖ ^ 2 ≤ ‖WithLp.toLp 2 (x, y) - z‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            have : (WithLp.toLp 2 (x, y) - z).fst = x - z.ofLp.1 := rfl
            rw [this]; linarith [sq_nonneg ‖(WithLp.toLp 2 (x, y) - z).snd‖]
          nlinarith [norm_nonneg (x - z.ofLp.1), norm_nonneg (WithLp.toLp 2 (x, y) - z)]
        exact ((Metric.infDist_le_dist_of_mem hz_zer).trans_eq (dist_eq_norm _ _)).trans <|
          hnorm.trans (by simpa [z, π₂, e, sub_zero] using hc (WithLp.toLp 2 (x, y)) hxy)
      · obtain ⟨M, hM_nn, hM⟩ := exists_norm_snd_mul_ge_one_of_disjoint_zero (hs P hP)
          (fun x hx ↦ hmeet ⟨WithLp.toLp 2 (x, (0 : G)), hx, rfl⟩)
        exact ⟨1, zero_lt_one, M, hM_nn, fun _ ↦ Or.inr fun x y hxy ↦ hM (x, y) hxy⟩
    · exact ⟨1, zero_lt_one, 0, le_rfl, fun h ↦ (hP h).elim⟩
  choose c hc_pos M hM_nn hdisj using hpiece
  let Mtot : ℝ := 1 + ∑ P ∈ s, M P
  have hMtot_pos : 0 < Mtot :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun P _ ↦ hM_nn P)
  refine ⟨Mtot⁻¹, inv_pos.mpr hMtot_pos, 1 + ∑ P ∈ s, c P,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun P _ ↦ (hc_pos P).le),
    fun x y hy hy_lt ↦ ?_⟩
  have hxy_gr : (x, y) ∈ graph F := hy; rw [hgr, Set.mem_iUnion₂] at hxy_gr
  obtain ⟨P, hP, hxyP⟩ := hxy_gr
  rcases hdisj P hP with hbd | hge
  · exact (hbd x y hxyP).trans (mul_le_mul_of_nonneg_right
      (by linarith [Finset.single_le_sum (fun Q _ ↦ (hc_pos Q).le) hP]) (norm_nonneg y))
  · exfalso
    have h1 := hge x y hxyP
    have hMP : M P ≤ Mtot := by
      linarith [Finset.single_le_sum (fun Q _ ↦ hM_nn Q) hP]
    have h2 : M P * ‖y‖ < Mtot * Mtot⁻¹ := by
      have hmul1 : M P * ‖y‖ ≤ Mtot * ‖y‖ := mul_le_mul_of_nonneg_right hMP (norm_nonneg y)
      have hmul2 : Mtot * ‖y‖ < Mtot * Mtot⁻¹ := mul_lt_mul_of_pos_left hy_lt hMtot_pos
      linarith
    rw [mul_inv_cancel₀ hMtot_pos.ne'] at h2
    linarith

/-- **Luo--Tseng local projected-gradient error bound** for affine variational inequalities on
convex polyhedra: for any nonempty convex polyhedron `D`, continuous affine map `T : E →ᴬ[ℝ] E`,
and `ρ > 0`, there exist `ε > 0` and `ℓ > 0` such that
`Metric.infDist x (VI(D, T)) ≤ ℓ * ‖P_D(x - ρ⁻¹ • T x) - x‖` whenever
`‖P_D(x - ρ⁻¹ • T x) - x‖ < ε`. -/
theorem exists_projGrad_errorBound_of_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : TauCeti.IsConvexPolyhedron D) (hD_ne : D.Nonempty)
    (T : E →ᴬ[ℝ] E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∃ ℓ > 0, ∀ x : E,
      let p := GameTheory.hilbertProjection D hD_ne hD.isClosed.isComplete hD.convex
        (x - ρ⁻¹ • T x)
      ‖p - x‖ < ε →
        Metric.infDist x {z : E | GameTheory.IsVariationalInequalitySol D (fun u ↦ T u) z} ≤
          ℓ * ‖p - x‖ := by
  let F : E → Set E := opAdd (VariationalAnalysis.convexNormalCone D) (ofFun fun u ↦ T u)
  have hF_poly : IsPolyhedralMultifunction F :=
    (isPolyhedralMultifunction_convexNormalCone hD).add_continuousAffineMap T
  have hzer : zeroSet F = {z : E | GameTheory.IsVariationalInequalitySol D (fun u ↦ T u) z} := by
    ext z
    simp only [mem_zeroSet_iff, F, mem_opAdd_iff, mem_ofFun_iff,
      VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_ofPred_eq,
      GameTheory.isVariationalInequalitySol_iff]
    constructor
    · rintro ⟨v, ⟨hz, hv⟩, u, rfl, hsum⟩
      refine ⟨hz, fun y hy ↦ ?_⟩
      have hv_eq : v = -T z := eq_neg_of_add_eq_zero_left hsum
      have hle := hv y hy
      rw [hv_eq, inner_neg_left, neg_nonpos] at hle
      exact hle
    · rintro ⟨hz, hvi⟩
      refine ⟨-T z, ⟨hz, fun y hy ↦ ?_⟩, T z, rfl, neg_add_cancel (T z)⟩
      rw [inner_neg_left, neg_nonpos]
      exact hvi y hy
  obtain ⟨εF, hεF_pos, κ, hκ_pos, hbd⟩ :=
    exists_norm_lt_metricSubregularity_of_isPolyhedralMultifunction hF_poly
  let L : ℝ := ρ + ‖T.contLinear‖
  have hL_pos : 0 < L := add_pos_of_pos_of_nonneg hρ (norm_nonneg _)
  refine ⟨εF / L, div_pos hεF_pos hL_pos, κ * L + 1, by positivity, fun x ↦ ?_⟩
  dsimp only
  set p := GameTheory.hilbertProjection D hD_ne hD.isClosed.isComplete hD.convex (x - ρ⁻¹ • T x)
  intro hlt
  have hproj_mem : p ∈ D :=
    GameTheory.hilbertProjection_mem D hD_ne hD.isClosed.isComplete hD.convex _
  have hproj_vi : ∀ y ∈ D, ⟪(x - ρ⁻¹ • T x) - p, y - p⟫_ℝ ≤ 0 := fun y hy ↦
    GameTheory.inner_hilbertProjection_le_zero hD_ne hD.isClosed.isComplete hD.convex _ hy
  let y_p : E := ρ • (x - p) + (T p - T x)
  have hy_p_mem : y_p ∈ F p := by
    refine ⟨ρ • (x - p) - T x, ⟨hproj_mem, fun y hy ↦ ?_⟩, T p, rfl, by
      dsimp [y_p]; abel⟩
    have h1 := hproj_vi y hy
    have hmul := mul_le_mul_of_nonneg_left h1 hρ.le
    rw [mul_zero, ← real_inner_smul_left] at hmul
    have hvec : ρ • ((x - ρ⁻¹ • T x) - p) = ρ • (x - p) - T x := by
      rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, smul_sub]
      abel
    rwa [hvec] at hmul
  have hy_p_norm : ‖y_p‖ ≤ L * ‖p - x‖ := by
    have hTdiff : T p - T x = T.contLinear (p - x) := by
      simpa [vsub_eq_sub] using (T.contLinear_apply_vsub p x).symm
    have h1 : ‖ρ • (x - p)‖ = ρ * ‖p - x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_sub_rev]
    have h2 : ‖T p - T x‖ ≤ ‖T.contLinear‖ * ‖p - x‖ := by
      rw [hTdiff]; exact T.contLinear.le_opNorm (p - x)
    calc ‖y_p‖ ≤ ‖ρ • (x - p)‖ + ‖T p - T x‖ := norm_add_le _ _
      _ ≤ ρ * ‖p - x‖ + ‖T.contLinear‖ * ‖p - x‖ := by linarith
      _ = L * ‖p - x‖ := by ring
  have hy_p_lt : ‖y_p‖ < εF := by
    have hmul : L * ‖p - x‖ < L * (εF / L) := mul_lt_mul_of_pos_left hlt hL_pos
    rw [mul_div_cancel₀ _ hL_pos.ne'] at hmul
    exact hy_p_norm.trans_lt hmul
  have hp_bd := hbd p y_p hy_p_mem hy_p_lt
  rw [hzer] at hp_bd
  by_cases hne_sol : ({z : E | GameTheory.IsVariationalInequalitySol D (fun u ↦ T u) z}).Nonempty
  · have htri : Metric.infDist x
        {z : E | GameTheory.IsVariationalInequalitySol D (fun u ↦ T u) z} ≤
        ‖p - x‖ + Metric.infDist p
          {z : E | GameTheory.IsVariationalInequalitySol D (fun u ↦ T u) z} := by
      have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := p)
        (s := {z : E | GameTheory.IsVariationalInequalitySol D (fun u ↦ T u) z})
      rw [dist_eq_norm, norm_sub_rev] at h1
      linarith
    calc Metric.infDist x {z : E | GameTheory.IsVariationalInequalitySol D (fun u ↦ T u) z}
        ≤ ‖p - x‖ +
            Metric.infDist p {z : E | GameTheory.IsVariationalInequalitySol D (fun u ↦ T u) z} :=
          htri
      _ ≤ ‖p - x‖ + κ * ‖y_p‖ := add_le_add le_rfl hp_bd
      _ ≤ ‖p - x‖ + κ * (L * ‖p - x‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hy_p_norm hκ_pos.le)
      _ = (κ * L + 1) * ‖p - x‖ := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne_sol
    rw [hne_sol, Metric.infDist_empty]
    positivity

end SmallResidualSubregularity

section Witnesses

/-- The monotone cubic operator $x \mapsto \{x^3\}$ on $\mathbb{R}$ also fails the global
small-residual linear error bound. -/
theorem not_norm_lt_metricSubregular_cube_real :
    ¬ ∃ ε > 0, ∃ κ > 0, ∀ x : ℝ, ∀ y ∈ ofFun (fun t : ℝ ↦ t ^ 3) x, ‖y‖ < ε →
      Metric.infDist x (zeroSet (ofFun fun t : ℝ ↦ t ^ 3)) ≤ κ * ‖y‖ := by
  have hzer : zeroSet (ofFun fun t : ℝ ↦ t ^ 3) = {0} := by ext x; simp [pow_eq_zero_iff]
  rintro ⟨ε, hε, κ, hκ, hbd⟩
  let x : ℝ := min (ε / (ε + 2)) (1 / (κ + 2))
  have hx_pos : 0 < x := lt_min (by positivity) (by positivity)
  have hx_lt_eps : x ^ 3 < ε := by
    have h1 : x ≤ ε / (ε + 2) := min_le_left _ _
    have h2 : ε / (ε + 2) < ε := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have h3 : x ^ 3 ≤ x := by
      have hx_lt_one : x < 1 := by
        have h1' : x ≤ 1 / (κ + 2) := min_le_right _ _
        have h2' : 1 / (κ + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      nlinarith [sq_nonneg x]
    linarith
  have hdist : Metric.infDist x (zeroSet (ofFun fun t : ℝ ↦ t ^ 3)) = x := by
    rw [hzer, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos]
  have hineq := hbd x (x ^ 3) rfl (by
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hx_pos 3)]; exact hx_lt_eps)
  rw [hdist, Real.norm_eq_abs, abs_of_pos (pow_pos hx_pos 3)] at hineq
  have hle : x ≤ 1 / (κ + 2) := min_le_right _ _
  have h2 : κ * x ^ 2 < 1 := by
    have hx_sq : x ^ 2 ≤ (1 / (κ + 2)) ^ 2 := pow_le_pow_left₀ hx_pos.le hle 2
    have hlt : κ * (1 / (κ + 2)) ^ 2 < 1 := by
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]; nlinarith
    nlinarith
  nlinarith

end Witnesses

end MonotoneOperator
