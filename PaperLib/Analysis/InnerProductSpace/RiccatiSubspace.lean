module

public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.InnerProductSpace.Polar.Unitary
public import TauCeti.Analysis.InnerProductSpace.Projection.GraphSubspace
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Integral
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Pairwise

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Invariance Defect, Polar Subspace Alignment, and the Stewart–Riccati Equivalence

Hilbert-space subspace perturbation and operator invariance infrastructure over `[RCLike 𝕜]`:

1. **Idempotent-range and isometric-image projection gap bounds**:
   `Submodule.projectionGap_range_le_norm_sub_of_isIdempotentElem`,
   `Submodule.starProjection_map_linearIsometry`, and
   `Submodule.projectionGap_map_linearIsometry_le`.
2. **Polar alignment of nearby equal-dimension subspaces**:
   `Submodule.exists_linearIsometryEquiv_norm_sub_le`.
3. **Graph representation of acute equal-dimension subspaces**:
   `Submodule.exists_isAngularOperator_graphSubspace_eq`,
   `Submodule.exists_isAngularOperator_graphSubspace_eq_and_le_one`, and
   `Submodule.exists_graphMap_norm_eq`.
4. **Invariance defect**: `ContinuousLinearMap.invarianceDefect` with operator-projection equality,
   vanishing criterion (`invtSubmodule`), Lipschitz continuity in `projectionGap`, and global upper
   bound relative to an invariant subspace.
5. **Block decomposition, Sylvester separation, and Stewart–Riccati lower bound**:
   `diagBlockSub`, `diagBlockOrth`, `offDiagBlockToSub`, `sylvesterSep`, `riccatiRadius`,
   `riccatiOp`, `apply_graph_eq_add_riccatiOp`, symmetric reduction, and
   `sylvesterSep_div_four_mul_projectionGap_le_invarianceDefect`.
6. **Nontrivial `Fin 2` witnesses**: positive witness on `diag(1, 0)` and zero-separation sharpness
   witness on `1`.

## Main declarations

* `Submodule.directedProjectionGap_range_le_norm_sub_of_isIdempotentElem`,
  `Submodule.projectionGap_range_le_norm_sub_of_isIdempotentElem`,
  `Submodule.starProjection_map_linearIsometry`, `Submodule.projectionGap_map_linearIsometry_le`
* `Submodule.exists_linearIsometryEquiv_norm_sub_le`
* `Submodule.exists_isAngularOperator_graphSubspace_eq`,
  `Submodule.exists_isAngularOperator_graphSubspace_eq_and_le_one`,
  `Submodule.exists_graphMap_norm_eq`
* `ContinuousLinearMap.invarianceDefect`, `ContinuousLinearMap.invarianceDefect_def`,
  `ContinuousLinearMap.invarianceDefect_eq_norm_comp_starProjection`,
  `ContinuousLinearMap.invarianceDefect_nonneg`, `ContinuousLinearMap.invarianceDefect_le_norm`,
  `ContinuousLinearMap.invarianceDefect_le_iff`, `ContinuousLinearMap.invarianceDefect_eq_zero_iff`,
  `ContinuousLinearMap.abs_invarianceDefect_sub_le`,
  `ContinuousLinearMap.invarianceDefect_le_two_mul_norm_mul_projectionGap`
* `ContinuousLinearMap.diagBlockSub`, `ContinuousLinearMap.diagBlockOrth`,
  `ContinuousLinearMap.offDiagBlockToSub`, `ContinuousLinearMap.sylvesterSep`,
  `ContinuousLinearMap.riccatiRadius`, `ContinuousLinearMap.riccatiOp`,
  `ContinuousLinearMap.offDiagBlockToSub_eq_zero_of_isSymmetric`,
  `ContinuousLinearMap.riccatiRadius_eq_one_of_isSymmetric`,
  `ContinuousLinearMap.sylvesterSep_div_four_mul_projectionGap_le_invarianceDefect`
* `ContinuousLinearMap.riccatiSubspace_finTwo_pos_witness`,
  `ContinuousLinearMap.riccatiSubspace_finTwo_sharpness_witness`

## References

* Yuanchao Xu, Claire Valva, Ben Gao, Isao Ishikawa, *Learning Kolmogorov Backward Operators for
  Spectral Analysis and Forecasting: A Data-Driven Variational Galerkin Framework*,
  arXiv:2610.39580 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace InnerProduct

/-! ### Idempotent-range and isometric-image projection gap bounds -/

namespace Submodule

section IdempotentAndIsometry

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For bounded operators `P, Q : E →L[𝕜] E` with `P` idempotent (`IsIdempotentElem P`) whose
ranges admit orthogonal projections, the directed projection gap from `range P` to `range Q` is
bounded above by `‖P - Q‖`. -/
theorem directedProjectionGap_range_le_norm_sub_of_isIdempotentElem {P Q : E →L[𝕜] E}
    (hP : IsIdempotentElem P)
    [(LinearMap.range P.toLinearMap).HasOrthogonalProjection]
    [(LinearMap.range Q.toLinearMap).HasOrthogonalProjection] :
    (LinearMap.range P.toLinearMap).directedProjectionGap (LinearMap.range Q.toLinearMap) ≤
      ‖P - Q‖ := by
  refine (directedProjectionGap_le_iff _ _ (norm_nonneg _)).2 fun x ⟨y, hy⟩ ↦ ?_
  subst hy
  have hPx : P (P y) = P y := by
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun hP.eq y
  have hmin :
      ‖(LinearMap.range Q.toLinearMap)ᗮ.starProjection (P y)‖ ≤ ‖P y - Q (P y)‖ := by
    rw [starProjection_orthogonal_val, starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      (⟨Q (P y), ⟨P y, rfl⟩⟩ : LinearMap.range Q.toLinearMap)
  calc ‖(LinearMap.range Q.toLinearMap)ᗮ.starProjection (P y)‖
      ≤ ‖P y - Q (P y)‖ := hmin
    _ = ‖(P - Q) (P y)‖ := by rw [sub_apply, hPx]
    _ ≤ ‖P - Q‖ * ‖P y‖ := ContinuousLinearMap.le_opNorm _ _

/-- For continuous idempotents `P, Q : E →L[𝕜] E` whose ranges admit orthogonal projections,
the projection gap between `range P` and `range Q` is bounded above by `‖P - Q‖`. -/
theorem projectionGap_range_le_norm_sub_of_isIdempotentElem {P Q : E →L[𝕜] E}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    [(LinearMap.range P.toLinearMap).HasOrthogonalProjection]
    [(LinearMap.range Q.toLinearMap).HasOrthogonalProjection] :
    (LinearMap.range P.toLinearMap).projectionGap (LinearMap.range Q.toLinearMap) ≤
      ‖P - Q‖ := by
  rw [projectionGap_eq_max]
  exact max_le (directedProjectionGap_range_le_norm_sub_of_isIdempotentElem hP)
    (by simpa [norm_sub_rev] using
      directedProjectionGap_range_le_norm_sub_of_isIdempotentElem (P := Q) (Q := P) hQ)

/-- On complete Hilbert spaces, the orthogonal projection onto the image of a subspace `K` under a
linear isometry `Q : F →ₗᵢ[𝕜] E` is given by `Q ∘L P_K ∘L Q†`. -/
theorem starProjection_map_linearIsometry {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] [CompleteSpace E]
    (Q : F →ₗᵢ[𝕜] E) (K : Submodule 𝕜 F) [K.HasOrthogonalProjection]
    [(K.map Q.toLinearMap).HasOrthogonalProjection] :
    (K.map Q.toLinearMap).starProjection =
      Q.toContinuousLinearMap ∘L K.starProjection ∘L Q.toContinuousLinearMap† := by
  ext x
  refine eq_starProjection_of_mem_of_inner_eq_zero (K := K.map Q.toLinearMap) ?_ fun w hw ↦ ?_
  · exact ⟨K.starProjection ((Q.toContinuousLinearMap†) x),
      K.starProjection_apply_mem _, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := hw
    have hinner :
        ⟪Q (K.starProjection ((Q.toContinuousLinearMap†) x)), Q u⟫_𝕜 = ⟪x, Q u⟫_𝕜 := by
      rw [Q.inner_map_map, inner_starProjection_left_eq_right,
        starProjection_eq_self_iff.2 hu, ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [inner_sub_left]
    exact sub_eq_zero.2 hinner.symm

/-- For two linear isometries `Q₁, Q₂ : F →ₗᵢ[𝕜] E` between complete Hilbert spaces and a
subspace `K : Submodule 𝕜 F`, the projection gap between `Q₁(K)` and `Q₂(K)` is at most
`2 * ‖Q₁ - Q₂‖`. -/
theorem projectionGap_map_linearIsometry_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] [CompleteSpace E]
    (Q₁ Q₂ : F →ₗᵢ[𝕜] E) (K : Submodule 𝕜 F) [K.HasOrthogonalProjection]
    [(K.map Q₁.toLinearMap).HasOrthogonalProjection]
    [(K.map Q₂.toLinearMap).HasOrthogonalProjection] :
    (K.map Q₁.toLinearMap).projectionGap (K.map Q₂.toLinearMap) ≤
      2 * ‖Q₁.toContinuousLinearMap - Q₂.toContinuousLinearMap‖ := by
  set L₁ : F →L[𝕜] E := Q₁.toContinuousLinearMap
  set L₂ : F →L[𝕜] E := Q₂.toContinuousLinearMap
  have hL₁ : ‖L₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simp [L₁, Q₁.norm_map]
  have hL₂ : ‖L₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simp [L₂, Q₂.norm_map]
  have hP : ‖K.starProjection‖ ≤ 1 := starProjection_norm_le K
  have hdiff : L₁ ∘L K.starProjection ∘L L₁† - L₂ ∘L K.starProjection ∘L L₂† =
      (L₁ - L₂) ∘L K.starProjection ∘L L₁† + L₂ ∘L K.starProjection ∘L (L₁ - L₂)† := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, map_sub]; abel
  have hbound (A B : F →L[𝕜] E) : ‖A ∘L K.starProjection ∘L B†‖ ≤ ‖A‖ * ‖B‖ := by
    calc ‖A ∘L K.starProjection ∘L B†‖
        ≤ ‖A‖ * (‖K.starProjection‖ * ‖B†‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ = ‖A‖ * (‖K.starProjection‖ * ‖B‖) := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A‖ * (1 * ‖B‖) := by gcongr
      _ = ‖A‖ * ‖B‖ := by rw [one_mul]
  rw [projectionGap_def, starProjection_map_linearIsometry Q₁ K,
    starProjection_map_linearIsometry Q₂ K, hdiff]
  have h1 : ‖(L₁ - L₂) ∘L K.starProjection ∘L L₁†‖ ≤ ‖L₁ - L₂‖ :=
    (hbound (L₁ - L₂) L₁).trans (mul_le_of_le_one_right (norm_nonneg _) hL₁)
  have h2 : ‖L₂ ∘L K.starProjection ∘L (L₁ - L₂)†‖ ≤ ‖L₁ - L₂‖ :=
    (hbound L₂ (L₁ - L₂)).trans (mul_le_of_le_one_left (norm_nonneg _) hL₂)
  linarith [norm_add_le ((L₁ - L₂) ∘L K.starProjection ∘L L₁†)
    (L₂ ∘L K.starProjection ∘L (L₁ - L₂)†)]

end IdempotentAndIsometry

/-! ### Polar alignment of nearby equal-dimension subspaces -/

section PolarAlignment

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Polar alignment of nearby equal-dimension subspaces**: given finite-dimensional subspaces
`U, V : Submodule 𝕜 E` of equal dimension with `U.projectionGap V < 1`, there exists a linear
isometric equivalence `Q : U ≃ₗᵢ[𝕜] V` such that
`‖V.subtypeL ∘L Q.toLinearIsometry.toContinuousLinearMap - U.subtypeL‖ ≤ 2 * U.projectionGap V`. -/
theorem exists_linearIsometryEquiv_norm_sub_le (U V : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V]
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V) (hgap : U.projectionGap V < 1) :
    ∃ Q : U ≃ₗᵢ[𝕜] V,
      ‖V.subtypeL ∘L Q.toLinearIsometry.toContinuousLinearMap - U.subtypeL‖ ≤
        2 * U.projectionGap V := by
  set d : ℝ := U.projectionGap V
  have hd0 : 0 ≤ d := U.projectionGap_nonneg V
  set R : U →L[𝕜] V := V.orthogonalProjectionOnto ∘L U.subtypeL
  have hR_orth (u : U) : ‖Vᗮ.starProjection (u : E)‖ ≤ d * ‖u‖ :=
    (U.directedProjectionGap_le_iff V hd0).1
      (U.directedProjectionGap_le_projectionGap V) (u : E) u.property
  have hR_near (u : U) : |‖R u‖ ^ 2 - ‖u‖ ^ 2| ≤ d ^ 2 * ‖u‖ ^ 2 := by
    have hpyth := norm_sq_eq_add_norm_sq_starProjection (u : E) V
    have hRu : ‖R u‖ = ‖V.starProjection (u : E)‖ := rfl
    have hsub : ‖R u‖ ^ 2 - ‖u‖ ^ 2 = -(‖Vᗮ.starProjection (u : E)‖ ^ 2) := by
      rw [hRu, ← Submodule.norm_coe u]; linarith
    rw [hsub, abs_neg, abs_of_nonneg (sq_nonneg _)]
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hR_orth u) 2
  obtain ⟨Q, -, hQ⟩ :=
    LinearMap.exists_linearIsometryEquiv_comp_operatorAbs_eq_and_norm_apply_sub_le
      R.toLinearMap hdim hR_near
  refine ⟨Q, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_⟩
  have hRu_sub : ‖(R u : E) - (u : E)‖ ≤ d * ‖u‖ := by
    have h1 : (R u : E) - (u : E) = -Vᗮ.starProjection (u : E) := by
      rw [starProjection_orthogonal_val]
      change V.starProjection (u : E) - (u : E) = -((u : E) - V.starProjection (u : E)); abel
    rw [h1, norm_neg]; exact hR_orth u
  have hQu_sub : ‖(Q u : E) - (R u : E)‖ ≤ d ^ 2 * ‖u‖ := by
    rw [← Submodule.coe_sub, Submodule.norm_coe, norm_sub_rev]; exact hQ u
  have htri : ‖(Q u : E) - (u : E)‖ ≤ ‖(Q u : E) - (R u : E)‖ + ‖(R u : E) - (u : E)‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le ((Q u : E) - (R u : E)) ((R u : E) - (u : E))
  have hd_sq : d ^ 2 ≤ d := by nlinarith
  calc ‖(V.subtypeL ∘L Q.toLinearIsometry.toContinuousLinearMap - U.subtypeL) u‖
      = ‖(Q u : E) - (u : E)‖ := rfl
    _ ≤ d ^ 2 * ‖u‖ + d * ‖u‖ := by linarith
    _ ≤ 2 * d * ‖u‖ := by nlinarith [norm_nonneg u]

end PolarAlignment

/-! ### Graph representation of acute equal-dimension subspaces -/

section GraphRepresentation

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Helper bound: if `0 ≤ d ≤ 1 / √2`, then `d / √(1 - d²) ≤ √2 * d` and `≤ 1`. -/
private lemma div_sqrt_one_sub_sq_le_sqrt_two_mul {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / √2) :
    d / √(1 - d ^ 2) ≤ √2 * d ∧ d / √(1 - d ^ 2) ≤ 1 := by
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.2 zero_lt_two
  have hd_sq : d ^ 2 ≤ 1 / 2 := by
    have h1 := pow_le_pow_left₀ hd0 hd 2
    rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at h1
  have hden_ge : 1 / √2 ≤ √(1 - d ^ 2) := by
    rw [show (1 : ℝ) / √2 = √(1 / 2) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hden_pos : 0 < √(1 - d ^ 2) := lt_of_lt_of_le (by positivity) hden_ge
  have hle_sqrt2 : d / √(1 - d ^ 2) ≤ √2 * d := by
    rw [div_le_iff₀ hden_pos]
    have h1 : (1 : ℝ) ≤ √2 * √(1 - d ^ 2) := by
      have := mul_le_mul_of_nonneg_left hden_ge hsqrt2_pos.le
      rwa [mul_one_div_cancel hsqrt2_pos.ne'] at this
    nlinarith
  refine ⟨hle_sqrt2, hle_sqrt2.trans ?_⟩
  calc √2 * d ≤ √2 * (1 / √2) := by gcongr
    _ = 1 := mul_one_div_cancel hsqrt2_pos.ne'

/-- **Graph representation of acute equal-dimension subspaces**: for finite-dimensional subspaces
`U, V : Submodule 𝕜 E` of equal dimension with `U.projectionGap V < 1`, there exists an angular
operator `X : E →L[𝕜] E` from `U` to `Uᗮ` whose graph subspace equals `V`, with exact norm
`‖X‖ = U.projectionGap V / √(1 - U.projectionGap V ^ 2)` and `U.projectionGap V ≤ ‖X‖`. -/
theorem exists_isAngularOperator_graphSubspace_eq (U V : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V]
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V) (hgap : U.projectionGap V < 1) :
    ∃ X : E →L[𝕜] E,
      U.IsAngularOperator X ∧
      U.graphSubspace X = V ∧
      ‖X‖ = U.projectionGap V / √(1 - U.projectionGap V ^ 2) ∧
      U.projectionGap V ≤ ‖X‖ := by
  set d : ℝ := U.projectionGap V
  have hd0 : 0 ≤ d := U.projectionGap_nonneg V
  have hdisj : Disjoint V Uᗮ :=
    disjoint_orthogonal_of_directedProjectionGap_lt_one V U
      ((V.directedProjectionGap_le_projectionGap U).trans_lt (projectionGap_comm U V ▸ hgap))
  let f : V →ₗ[𝕜] U := U.orthogonalProjectionOnto.toLinearMap ∘ₗ V.subtype
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv0 : U.starProjection (v : E) = 0 := by
      simpa [f] using congrArg (Subtype.val : U → E) hv
    exact Subtype.ext (Submodule.disjoint_def.1 hdisj (v : E) v.property
      ((U.starProjection_apply_eq_zero_iff).1 hv0))
  let e : V ≃ₗ[𝕜] U := LinearEquiv.ofBijective f
    ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).1 hf_inj⟩
  let Z : U →L[𝕜] Uᗮ :=
    (Uᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ V.subtype ∘ₗ e.symm.toLinearMap)
      |>.toContinuousLinearMap
  let X : E →L[𝕜] E := Uᗮ.subtypeL ∘L Z ∘L U.orthogonalProjectionOnto
  have hX_ang : U.IsAngularOperator X :=
    U.isAngularOperator_subtypeL_comp_comp_orthogonalProjectionOnto Z
  have hX_graph : U.graphSubspace X = V := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, hu, rfl⟩ := mem_graphSubspace.1 hy
      set v : V := e.symm ⟨u, hu⟩
      have hfv : U.starProjection (v : E) = u := by
        have h1 : f v = ⟨u, hu⟩ := e.apply_symm_apply ⟨u, hu⟩
        exact congrArg (Subtype.val : U → E) h1
      have hXu : X u = Uᗮ.starProjection (v : E) := by
        change (Z (U.orthogonalProjectionOnto u) : E) = Uᗮ.starProjection (v : E)
        have hPu : U.orthogonalProjectionOnto u = ⟨u, hu⟩ :=
          Subtype.ext (U.starProjection_eq_self_iff.2 hu)
        rw [hPu]; rfl
      rw [hXu, ← hfv, U.starProjection_add_starProjection_orthogonal (v : E)]
      exact v.property
    · intro hy
      refine mem_graphSubspace.2 ⟨U.starProjection y, U.starProjection_apply_mem y, ?_⟩
      have hsym : e.symm (U.orthogonalProjectionOnto y) = ⟨y, hy⟩ := by
        have hev : e ⟨y, hy⟩ = U.orthogonalProjectionOnto y := Subtype.ext rfl
        rw [← hev, e.symm_apply_apply]
      have hXy : X (U.starProjection y) = Uᗮ.starProjection y := by
        rw [hX_ang.apply_starProjection]
        change (Uᗮ.orthogonalProjectionOnto (e.symm (U.orthogonalProjectionOnto y) : E) : E) =
          Uᗮ.starProjection y
        rw [hsym]; rfl
      rw [hXy, U.starProjection_add_starProjection_orthogonal y]
  have : (U.graphSubspace X).HasOrthogonalProjection := hX_graph.symm ▸ inferInstance
  have hgap_eq : d = ‖X‖ / √(1 + ‖X‖ ^ 2) := by
    have h2 : U.projectionGap (U.graphSubspace X) = U.projectionGap V := by congr 1
    exact h2.symm.trans hX_ang.projectionGap_graphSubspace
  have hden_pos : 0 < √(1 - d ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hden_add : 0 < √(1 + ‖X‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hnorm_eq : ‖X‖ = d / √(1 - d ^ 2) := by
    rw [eq_div_iff hden_pos.ne']
    have hmul : d * √(1 + ‖X‖ ^ 2) = ‖X‖ := by rw [hgap_eq, div_mul_cancel₀ _ hden_add.ne']
    have hsq_d : d ^ 2 * (1 + ‖X‖ ^ 2) = ‖X‖ ^ 2 := by
      have h1 : (d * √(1 + ‖X‖ ^ 2)) ^ 2 = ‖X‖ ^ 2 := congrArg (fun r : ℝ ↦ r ^ 2) hmul
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
    refine (pow_left_inj₀ (by positivity) hd0 two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by nlinarith)]; linarith
  have hd_le : d ≤ ‖X‖ := by
    rw [hnorm_eq, le_div_iff₀ hden_pos]
    have hsqrt_le : √(1 - d ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one
    nlinarith
  exact ⟨X, hX_ang, hX_graph, hnorm_eq, hd_le⟩

/-- When `U.projectionGap V ≤ 1 / √2` for finite-dimensional subspaces `U, V` of equal dimension,
the angular operator `X` representing `V` as a graph over `U` satisfies
`‖X‖ ≤ √2 * U.projectionGap V` and `‖X‖ ≤ 1`. -/
theorem exists_isAngularOperator_graphSubspace_eq_and_le_one (U V : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V]
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V) (hgap : U.projectionGap V ≤ 1 / √2) :
    ∃ X : E →L[𝕜] E,
      U.IsAngularOperator X ∧
      U.graphSubspace X = V ∧
      ‖X‖ = U.projectionGap V / √(1 - U.projectionGap V ^ 2) ∧
      U.projectionGap V ≤ ‖X‖ ∧
      ‖X‖ ≤ √2 * U.projectionGap V ∧
      ‖X‖ ≤ 1 := by
  have hsqrt2_gt_one : (1 : ℝ) < √2 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hgap_lt : U.projectionGap V < 1 :=
    hgap.trans_lt ((div_lt_one (by positivity)).2 hsqrt2_gt_one)
  obtain ⟨X, hX_ang, hX_graph, hnorm_eq, hd_le⟩ :=
    exists_isAngularOperator_graphSubspace_eq U V hdim hgap_lt
  obtain ⟨hle_sqrt2, hle_one⟩ :=
    div_sqrt_one_sub_sq_le_sqrt_two_mul (U.projectionGap_nonneg V) hgap
  exact ⟨X, hX_ang, hX_graph, hnorm_eq, hd_le, hnorm_eq.le.trans hle_sqrt2,
    hnorm_eq.le.trans hle_one⟩

/-- Extracting the reduced graph operator `Z : U →L[𝕜] Uᗮ` for finite-dimensional subspaces
`U, V : Submodule 𝕜 E` of equal dimension with `U.projectionGap V < 1`: `‖Z‖` equals
`U.projectionGap V / √(1 - U.projectionGap V ^ 2)` and `V = {u + Z u | u ∈ U}`. -/
theorem exists_graphMap_norm_eq (U V : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V]
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V) (hgap : U.projectionGap V < 1) :
    ∃ Z : U →L[𝕜] Uᗮ,
      ‖Z‖ = U.projectionGap V / √(1 - U.projectionGap V ^ 2) ∧
      U.projectionGap V ≤ ‖Z‖ ∧
      ∀ v : E, v ∈ V ↔ ∃ u : U, (u : E) + (Z u : E) = v := by
  obtain ⟨X, hX_ang, hX_graph, hnorm_eq, hd_le⟩ :=
    exists_isAngularOperator_graphSubspace_eq U V hdim hgap
  let Z : U →L[𝕜] Uᗮ := Uᗮ.orthogonalProjectionOnto ∘L X ∘L U.subtypeL
  have hZX (u : U) : (Z u : E) = X (u : E) :=
    Uᗮ.starProjection_eq_self_iff.2 (hX_ang.apply_mem_orthogonal (u : E))
  have hnorm_Z : ‖Z‖ = ‖X‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun u ↦ ?_
      rw [← Submodule.norm_coe, hZX]; exact X.le_opNorm (u : E)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Z) fun x ↦ ?_
      have h1 : X x = (Z (U.orthogonalProjectionOnto x) : E) := by
        rw [← hX_ang.apply_starProjection x, hZX]; rfl
      rw [h1, Submodule.norm_coe]
      exact (Z.le_opNorm (U.orthogonalProjectionOnto x)).trans
        (mul_le_mul_of_nonneg_left (U.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg Z))
  refine ⟨Z, hnorm_Z.trans hnorm_eq, hd_le.trans_eq hnorm_Z.symm, fun v ↦ ?_⟩
  rw [← hX_graph, mem_graphSubspace]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, by rwa [hZX]⟩,
    fun ⟨u, h⟩ ↦ ⟨u, u.property, by rwa [hZX] at h⟩⟩

end GraphRepresentation

end Submodule

/-! ### Invariance defect of a bounded linear operator -/

namespace ContinuousLinearMap

section InvarianceDefect

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The *invariance defect* `‖P_{Vᗮ} T|_V‖` of a bounded operator `T : E →L[𝕜] E` on a subspace
`V : Submodule 𝕜 E` admitting an orthogonal projection. It vanishes iff `V` is `T`-invariant. -/
def invarianceDefect (T : E →L[𝕜] E) (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] : ℝ :=
  ‖Vᗮ.starProjection ∘L T ∘L V.subtypeL‖

/-- Definitional expansion of `ContinuousLinearMap.invarianceDefect`. -/
theorem invarianceDefect_def (T : E →L[𝕜] E) (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] :
    T.invarianceDefect V = ‖Vᗮ.starProjection ∘L T ∘L V.subtypeL‖ := rfl

/-- The invariance defect equals the ambient operator norm `‖P_{Vᗮ} T P_V‖`. -/
theorem invarianceDefect_eq_norm_comp_starProjection (T : E →L[𝕜] E) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] :
    T.invarianceDefect V = ‖Vᗮ.starProjection ∘L T ∘L V.starProjection‖ := by
  rw [invarianceDefect_def]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h1 : (Vᗮ.starProjection ∘L T ∘L V.subtypeL) v =
        (Vᗮ.starProjection ∘L T ∘L V.starProjection) (v : E) := by
      simp [Submodule.starProjection_eq_self_iff.2 v.property]
    rw [h1]; exact le_opNorm _ (v : E)
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖(Vᗮ.starProjection ∘L T ∘L V.subtypeL) (V.orthogonalProjectionOnto x)‖ ≤ _
    exact (le_opNorm _ (V.orthogonalProjectionOnto x)).trans
      (mul_le_mul_of_nonneg_left (V.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg _))

/-- The invariance defect is nonnegative. -/
theorem invarianceDefect_nonneg (T : E →L[𝕜] E) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] : 0 ≤ T.invarianceDefect V :=
  norm_nonneg _

/-- The invariance defect is at most `‖T‖`. -/
theorem invarianceDefect_le_norm (T : E →L[𝕜] E) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] : T.invarianceDefect V ≤ ‖T‖ := by
  rw [invarianceDefect_def]
  refine opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
  exact (Vᗮ.norm_starProjection_apply_le (T (v : E))).trans (T.le_opNorm (v : E))

/-- For `c ≥ 0`, `T.invarianceDefect V ≤ c` iff `‖P_{Vᗮ} (T v)‖ ≤ c * ‖v‖` for every `v ∈ V`. -/
theorem invarianceDefect_le_iff (T : E →L[𝕜] E) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] {c : ℝ} (hc : 0 ≤ c) :
    T.invarianceDefect V ≤ c ↔ ∀ v ∈ V, ‖Vᗮ.starProjection (T v)‖ ≤ c * ‖v‖ := by
  rw [invarianceDefect_def, opNorm_le_iff hc]
  exact ⟨fun h v hv ↦ h ⟨v, hv⟩, fun h v ↦ h v.val v.property⟩

/-- The invariance defect of `T` on `V` vanishes if and only if `V` is `T`-invariant. -/
@[simp, grind =]
theorem invarianceDefect_eq_zero_iff (T : E →L[𝕜] E) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] :
    T.invarianceDefect V = 0 ↔ V ∈ Module.End.invtSubmodule (T : Module.End 𝕜 E) := by
  rw [invarianceDefect_def, norm_eq_zero, ContinuousLinearMap.ext_iff, Module.End.mem_invtSubmodule]
  refine ⟨fun h v hv ↦ ?_, fun h v ↦ V.starProjection_orthogonal_apply_eq_zero (h v.property)⟩
  have hmem : T v ∈ Vᗮᗮ := (Vᗮ.starProjection_apply_eq_zero_iff).1 (h ⟨v, hv⟩)
  rwa [V.orthogonal_orthogonal] at hmem

/-- **Lipschitz continuity of the invariance defect**: for any subspaces `V, W` admitting
orthogonal projections,
`|T.invarianceDefect V - T.invarianceDefect W| ≤ 2 * ‖T‖ * V.projectionGap W`. -/
theorem abs_invarianceDefect_sub_le (T : E →L[𝕜] E) (V W : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] :
    |T.invarianceDefect V - T.invarianceDefect W| ≤ 2 * ‖T‖ * V.projectionGap W := by
  rw [invarianceDefect_eq_norm_comp_starProjection T V,
    invarianceDefect_eq_norm_comp_starProjection T W]
  have hdiff : Vᗮ.starProjection ∘L T ∘L V.starProjection -
      Wᗮ.starProjection ∘L T ∘L W.starProjection =
      (Vᗮ.starProjection - Wᗮ.starProjection) ∘L T ∘L V.starProjection +
        Wᗮ.starProjection ∘L T ∘L (V.starProjection - W.starProjection) := by
    simp only [sub_comp, comp_sub]; abel
  have h1 : ‖(Vᗮ.starProjection - Wᗮ.starProjection) ∘L T ∘L V.starProjection‖ ≤
      ‖T‖ * V.projectionGap W := by
    calc ‖(Vᗮ.starProjection - Wᗮ.starProjection) ∘L T ∘L V.starProjection‖
        ≤ ‖Vᗮ.starProjection - Wᗮ.starProjection‖ * (‖T‖ * ‖V.starProjection‖) :=
          (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ = Vᗮ.projectionGap Wᗮ * (‖T‖ * ‖V.starProjection‖) := by
          rw [Submodule.projectionGap_def]
      _ ≤ Vᗮ.projectionGap Wᗮ * (‖T‖ * 1) := by
          gcongr
          · exact Vᗮ.projectionGap_nonneg Wᗮ
          · exact V.starProjection_norm_le
      _ = ‖T‖ * V.projectionGap W := by
          rw [Submodule.projectionGap_orthogonal, mul_one, mul_comm]
  have h2 : ‖Wᗮ.starProjection ∘L T ∘L (V.starProjection - W.starProjection)‖ ≤
      ‖T‖ * V.projectionGap W := by
    calc ‖Wᗮ.starProjection ∘L T ∘L (V.starProjection - W.starProjection)‖
        ≤ ‖Wᗮ.starProjection‖ * (‖T‖ * ‖V.starProjection - W.starProjection‖) :=
          (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ = ‖Wᗮ.starProjection‖ * (‖T‖ * V.projectionGap W) := by
          rw [Submodule.projectionGap_def]
      _ ≤ 1 * (‖T‖ * V.projectionGap W) := by
          gcongr
          · exact mul_nonneg (norm_nonneg T) (V.projectionGap_nonneg W)
          · exact Wᗮ.starProjection_norm_le
      _ = ‖T‖ * V.projectionGap W := one_mul _
  calc |‖Vᗮ.starProjection ∘L T ∘L V.starProjection‖ -
          ‖Wᗮ.starProjection ∘L T ∘L W.starProjection‖|
      ≤ ‖Vᗮ.starProjection ∘L T ∘L V.starProjection -
          Wᗮ.starProjection ∘L T ∘L W.starProjection‖ := abs_norm_sub_norm_le _ _
    _ ≤ ‖(Vᗮ.starProjection - Wᗮ.starProjection) ∘L T ∘L V.starProjection‖ +
          ‖Wᗮ.starProjection ∘L T ∘L (V.starProjection - W.starProjection)‖ := by
          rw [hdiff]; exact norm_add_le _ _
    _ ≤ 2 * ‖T‖ * V.projectionGap W := by linarith

/-- **Global upper bound for the invariance defect**: if `E₀` is `T`-invariant, then for every
subspace `V` admitting an orthogonal projection,
`T.invarianceDefect V ≤ 2 * ‖T‖ * V.projectionGap E₀`. -/
theorem invarianceDefect_le_two_mul_norm_mul_projectionGap (T : E →L[𝕜] E)
    {V E₀ : Submodule 𝕜 E} [V.HasOrthogonalProjection] [E₀.HasOrthogonalProjection]
    (hE₀ : E₀ ∈ Module.End.invtSubmodule (T : Module.End 𝕜 E)) :
    T.invarianceDefect V ≤ 2 * ‖T‖ * V.projectionGap E₀ := by
  have hlip := abs_invarianceDefect_sub_le T V E₀
  rwa [(invarianceDefect_eq_zero_iff T E₀).2 hE₀, sub_zero,
    abs_of_nonneg (T.invarianceDefect_nonneg V)] at hlip

end InvarianceDefect

/-! ### Block decomposition, Sylvester separation, and the Stewart–Riccati bound -/

section BlockAndSylvester

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The `(1, 1)` compression `P_{E₀} T|_{E₀} : E₀ →L[𝕜] E₀` of `T` to `E₀`. -/
def diagBlockSub (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E) [E₀.HasOrthogonalProjection] :
    E₀ →L[𝕜] E₀ :=
  E₀.orthogonalProjectionOnto ∘L T ∘L E₀.subtypeL

/-- The `(2, 2)` compression `P_{E₀ᗮ} T|_{E₀ᗮ} : E₀ᗮ →L[𝕜] E₀ᗮ` of `T` to `E₀ᗮ`. -/
def diagBlockOrth (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E) [E₀.HasOrthogonalProjection] :
    E₀ᗮ →L[𝕜] E₀ᗮ :=
  E₀ᗮ.orthogonalProjectionOnto ∘L T ∘L E₀ᗮ.subtypeL

/-- The `(1, 2)` coupling block `P_{E₀} T|_{E₀ᗮ} : E₀ᗮ →L[𝕜] E₀` of `T`. -/
def offDiagBlockToSub (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E) [E₀.HasOrthogonalProjection] :
    E₀ᗮ →L[𝕜] E₀ :=
  E₀.orthogonalProjectionOnto ∘L T ∘L E₀ᗮ.subtypeL

/-- Definitional expansion of `ContinuousLinearMap.diagBlockSub`. -/
theorem diagBlockSub_def (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E) [E₀.HasOrthogonalProjection] :
    T.diagBlockSub E₀ = E₀.orthogonalProjectionOnto ∘L T ∘L E₀.subtypeL := rfl

/-- Definitional expansion of `ContinuousLinearMap.diagBlockOrth`. -/
theorem diagBlockOrth_def (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E) [E₀.HasOrthogonalProjection] :
    T.diagBlockOrth E₀ = E₀ᗮ.orthogonalProjectionOnto ∘L T ∘L E₀ᗮ.subtypeL := rfl

/-- Definitional expansion of `ContinuousLinearMap.offDiagBlockToSub`. -/
theorem offDiagBlockToSub_def (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E)
    [E₀.HasOrthogonalProjection] :
    T.offDiagBlockToSub E₀ = E₀.orthogonalProjectionOnto ∘L T ∘L E₀ᗮ.subtypeL := rfl

@[simp, grind =]
theorem coe_diagBlockSub_apply (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E)
    [E₀.HasOrthogonalProjection] (u : E₀) :
    (T.diagBlockSub E₀ u : E) = E₀.starProjection (T (u : E)) := rfl

@[simp, grind =]
theorem coe_diagBlockOrth_apply (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E)
    [E₀.HasOrthogonalProjection] (w : E₀ᗮ) :
    (T.diagBlockOrth E₀ w : E) = E₀ᗮ.starProjection (T (w : E)) := rfl

@[simp, grind =]
theorem coe_offDiagBlockToSub_apply (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E)
    [E₀.HasOrthogonalProjection] (w : E₀ᗮ) :
    (T.offDiagBlockToSub E₀ w : E) = E₀.starProjection (T (w : E)) := rfl

/-- On an invariant subspace `E₀`, the `(1, 1)` block `diagBlockSub T E₀` agrees with `T`. -/
theorem coe_diagBlockSub_apply_of_mem_invtSubmodule {T : E →L[𝕜] E} {E₀ : Submodule 𝕜 E}
    [E₀.HasOrthogonalProjection]
    (hE₀ : E₀ ∈ Module.End.invtSubmodule (T : Module.End 𝕜 E)) (u : E₀) :
    (T.diagBlockSub E₀ u : E) = T (u : E) :=
  E₀.starProjection_eq_self_iff.2 ((Module.End.mem_invtSubmodule _).1 hE₀ u.property)

/-- For a symmetric operator `T` with invariant subspace `E₀`, the `(1, 2)` off-diagonal block
`offDiagBlockToSub T E₀` vanishes because `E₀ᗮ` is also `T`-invariant. -/
theorem offDiagBlockToSub_eq_zero_of_isSymmetric {T : E →L[𝕜] E} {E₀ : Submodule 𝕜 E}
    [E₀.HasOrthogonalProjection] (hT : (T : E →ₗ[𝕜] E).IsSymmetric)
    (hE₀ : E₀ ∈ Module.End.invtSubmodule (T : Module.End 𝕜 E)) :
    T.offDiagBlockToSub E₀ = 0 := by
  ext w
  rw [coe_offDiagBlockToSub_apply, zero_apply, Submodule.coe_zero]
  have hcomm := hT.starProjection_apply_comm hE₀ (w : E)
  rw [coe_coe] at hcomm
  rw [hcomm, (E₀.starProjection_apply_eq_zero_iff).2 w.property, map_zero]

end BlockAndSylvester

section SylvesterSep

variable {𝕜 F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The **Sylvester separation** `sep(D, A) := inf {‖D Z - Z A‖ | Z : G →L[𝕜] F, ‖Z‖ = 1}` of
two bounded operators `D : F →L[𝕜] F` and `A : G →L[𝕜] G`. On a trivial operator space, the set
is empty and `sInf` returns `0`. -/
def sylvesterSep (D : F →L[𝕜] F) (A : G →L[𝕜] G) : ℝ :=
  sInf {r : ℝ | ∃ Z : G →L[𝕜] F, ‖Z‖ = 1 ∧ r = ‖D.sylvester A Z‖}

/-- Definitional expansion of `ContinuousLinearMap.sylvesterSep`. -/
theorem sylvesterSep_def (D : F →L[𝕜] F) (A : G →L[𝕜] G) :
    D.sylvesterSep A =
      sInf {r : ℝ | ∃ Z : G →L[𝕜] F, ‖Z‖ = 1 ∧ r = ‖D.sylvester A Z‖} := rfl

/-- The Sylvester separation is always nonnegative. -/
theorem sylvesterSep_nonneg (D : F →L[𝕜] F) (A : G →L[𝕜] G) : 0 ≤ D.sylvesterSep A :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

end SylvesterSep

section SylvesterSepRCLike

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Fundamental coercivity inequality of the Sylvester separation:
`D.sylvesterSep A * ‖Z‖ ≤ ‖D.sylvester A Z‖` for every `Z : G →L[𝕜] F`. -/
theorem sylvesterSep_mul_norm_le (D : F →L[𝕜] F) (A : G →L[𝕜] G) (Z : G →L[𝕜] F) :
    D.sylvesterSep A * ‖Z‖ ≤ ‖D.sylvester A Z‖ := by
  rcases eq_or_ne Z 0 with rfl | hZ
  · simp
  have hnorm_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  set Z₀ : G →L[𝕜] F := ((‖Z‖⁻¹ : ℝ) : 𝕜) • Z
  have hZ₀_norm : ‖Z₀‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hle : D.sylvesterSep A ≤ ‖D.sylvester A Z₀‖ :=
    csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨Z₀, hZ₀_norm, rfl⟩
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hnorm_pos)] at hle
  have := mul_le_mul_of_nonneg_right hle hnorm_pos.le
  rwa [mul_comm (‖Z‖⁻¹), mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one] at this

/-- Lower bound characterization of `sylvesterSep`: on a nontrivial operator space `G →L[𝕜] F`,
if `c * ‖Z‖ ≤ ‖D.sylvester A Z‖` for all `Z`, then `c ≤ D.sylvesterSep A`. -/
theorem le_sylvesterSep_of_forall_mul_norm_le [Nontrivial (G →L[𝕜] F)]
    (D : F →L[𝕜] F) (A : G →L[𝕜] G) {c : ℝ}
    (hc : ∀ Z : G →L[𝕜] F, c * ‖Z‖ ≤ ‖D.sylvester A Z‖) :
    c ≤ D.sylvesterSep A := by
  obtain ⟨W, hW⟩ := exists_ne (0 : G →L[𝕜] F)
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.2 hW
  set W₀ : G →L[𝕜] F := ((‖W‖⁻¹ : ℝ) : 𝕜) • W
  have hW₀_norm : ‖W₀‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hW_pos),
      inv_mul_cancel₀ hW_pos.ne']
  refine le_csInf ⟨‖D.sylvester A W₀‖, W₀, hW₀_norm, rfl⟩ ?_
  rintro r ⟨Z, hZ, rfl⟩
  simpa [hZ] using hc Z

/-- Strict positivity of `sylvesterSep` from a positive uniform lower bound on `G →L[𝕜] F`
(guarded by `[Nontrivial (G →L[𝕜] F)]`). -/
theorem sylvesterSep_pos_of_forall_mul_norm_le [Nontrivial (G →L[𝕜] F)]
    (D : F →L[𝕜] F) (A : G →L[𝕜] G) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ Z : G →L[𝕜] F, c * ‖Z‖ ≤ ‖D.sylvester A Z‖) :
    0 < D.sylvesterSep A :=
  hc0.trans_le (le_sylvesterSep_of_forall_mul_norm_le D A hc)

end SylvesterSepRCLike

section Riccati

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The **Riccati locality radius** `r(T, E₀) := if ‖B‖ = 0 then 1 else min 1 (sep(D, A) / (2‖B‖))`
for the block decomposition of `T` along `E₀ ⊕ E₀ᗮ`, where `A = diagBlockSub T E₀`,
`D = diagBlockOrth T E₀`, and `B = offDiagBlockToSub T E₀`. -/
def riccatiRadius (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E) [E₀.HasOrthogonalProjection] : ℝ :=
  if ‖T.offDiagBlockToSub E₀‖ = 0 then 1
  else
    min 1 ((T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) /
      (2 * ‖T.offDiagBlockToSub E₀‖))

/-- Definitional expansion of `ContinuousLinearMap.riccatiRadius`. -/
theorem riccatiRadius_def (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E)
    [E₀.HasOrthogonalProjection] :
    T.riccatiRadius E₀ =
      if ‖T.offDiagBlockToSub E₀‖ = 0 then 1
      else min 1
        ((T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) /
          (2 * ‖T.offDiagBlockToSub E₀‖)) := rfl

/-- The Riccati locality radius is always at most `1`. -/
theorem riccatiRadius_le_one (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E)
    [E₀.HasOrthogonalProjection] : T.riccatiRadius E₀ ≤ 1 := by
  rw [riccatiRadius_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

/-- The Riccati locality radius is nonnegative. -/
theorem riccatiRadius_nonneg (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E)
    [E₀.HasOrthogonalProjection] : 0 ≤ T.riccatiRadius E₀ := by
  rw [riccatiRadius_def]
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg (sylvesterSep_nonneg _ _) (by positivity))

/-- When the Sylvester separation is positive, the Riccati locality radius is positive. -/
theorem riccatiRadius_pos (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E)
    [E₀.HasOrthogonalProjection]
    (hsep : 0 < (T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀)) :
    0 < T.riccatiRadius E₀ := by
  rw [riccatiRadius_def]
  split_ifs with hB
  · exact zero_lt_one
  · have hBpos : 0 < ‖T.offDiagBlockToSub E₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB)
    exact lt_min zero_lt_one (div_pos hsep (by positivity))

/-- Key quadratic damping bound encoded by `riccatiRadius`:
`‖B‖ * r ≤ sep(D, A) / 2` for `r = T.riccatiRadius E₀`. -/
theorem norm_offDiagBlockToSub_mul_riccatiRadius_le (T : E →L[𝕜] E) (E₀ : Submodule 𝕜 E)
    [E₀.HasOrthogonalProjection] :
    ‖T.offDiagBlockToSub E₀‖ * T.riccatiRadius E₀ ≤
      (T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) / 2 := by
  rw [riccatiRadius_def]
  split_ifs with hB
  · rw [hB, zero_mul]; exact div_nonneg (sylvesterSep_nonneg _ _) zero_le_two
  · have hBpos : 0 < ‖T.offDiagBlockToSub E₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB)
    calc ‖T.offDiagBlockToSub E₀‖ * min 1
            ((T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) /
              (2 * ‖T.offDiagBlockToSub E₀‖))
        ≤ ‖T.offDiagBlockToSub E₀‖ *
            ((T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) /
              (2 * ‖T.offDiagBlockToSub E₀‖)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hBpos.le
      _ = (T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) / 2 := by
          field_simp [hBpos.ne']

/-- For a symmetric operator `T` with invariant subspace `E₀`, `T.riccatiRadius E₀ = 1`. -/
theorem riccatiRadius_eq_one_of_isSymmetric {T : E →L[𝕜] E} {E₀ : Submodule 𝕜 E}
    [E₀.HasOrthogonalProjection] (hT : (T : E →ₗ[𝕜] E).IsSymmetric)
    (hE₀ : E₀ ∈ Module.End.invtSubmodule (T : Module.End 𝕜 E)) :
    T.riccatiRadius E₀ = 1 := by
  rw [riccatiRadius_def, offDiagBlockToSub_eq_zero_of_isSymmetric hT hE₀, norm_zero]
  simp

/-- The **algebraic Riccati operator** `Ric(Z) := D Z - Z A - Z B Z` on `Z : G →L[𝕜] F`. -/
def riccatiOp {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (D : F →L[𝕜] F) (A : G →L[𝕜] G) (B : F →L[𝕜] G) (Z : G →L[𝕜] F) : G →L[𝕜] F :=
  D ∘L Z - Z ∘L A - Z ∘L B ∘L Z

/-- Definitional expansion of `ContinuousLinearMap.riccatiOp`. -/
theorem riccatiOp_def {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (D : F →L[𝕜] F) (A : G →L[𝕜] G) (B : F →L[𝕜] G) (Z : G →L[𝕜] F) :
    riccatiOp D A B Z = D ∘L Z - Z ∘L A - Z ∘L B ∘L Z := rfl

@[simp, grind =]
theorem riccatiOp_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (D : F →L[𝕜] F) (A : G →L[𝕜] G) (B : F →L[𝕜] G) (Z : G →L[𝕜] F) (u : G) :
    riccatiOp D A B Z u = D (Z u) - Z (A u) - Z (B (Z u)) := rfl

/-- The linear part of `riccatiOp` is the Sylvester operator `D.sylvester A Z`. -/
theorem riccatiOp_eq_sylvester_sub {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (D : F →L[𝕜] F) (A : G →L[𝕜] G) (B : F →L[𝕜] G) (Z : G →L[𝕜] F) :
    riccatiOp D A B Z = D.sylvester A Z - Z ∘L B ∘L Z := by
  rw [riccatiOp_def, sylvester_apply]

/-- Block-Riccati identity on a graph subspace `V = {u + Z u | u ∈ E₀}` over a `T`-invariant
subspace `E₀`: for every `u : E₀`, `T (u + Z u) = u' + Z u' + Ric(Z) u` where
`u' = A u + B (Z u) ∈ E₀`. -/
theorem apply_graph_eq_add_riccatiOp {T : E →L[𝕜] E} {E₀ : Submodule 𝕜 E}
    [E₀.HasOrthogonalProjection]
    (hE₀ : E₀ ∈ Module.End.invtSubmodule (T : Module.End 𝕜 E))
    (Z : E₀ →L[𝕜] E₀ᗮ) (u : E₀) :
    let u' : E₀ := T.diagBlockSub E₀ u + T.offDiagBlockToSub E₀ (Z u)
    T ((u : E) + (Z u : E)) =
      (u' : E) + (Z u' : E) +
        (riccatiOp (T.diagBlockOrth E₀) (T.diagBlockSub E₀)
          (T.offDiagBlockToSub E₀) Z u : E) := by
  dsimp only
  have hTu : T (u : E) = (T.diagBlockSub E₀ u : E) :=
    (coe_diagBlockSub_apply_of_mem_invtSubmodule hE₀ u).symm
  have hTZ : T (Z u : E) =
      (T.offDiagBlockToSub E₀ (Z u) : E) + (T.diagBlockOrth E₀ (Z u) : E) := by
    rw [coe_offDiagBlockToSub_apply, coe_diagBlockOrth_apply,
      E₀.starProjection_add_starProjection_orthogonal (T (Z u : E))]
  have hric :
      (riccatiOp (T.diagBlockOrth E₀) (T.diagBlockSub E₀) (T.offDiagBlockToSub E₀) Z u : E) =
        (T.diagBlockOrth E₀ (Z u) : E) -
          (Z (T.diagBlockSub E₀ u + T.offDiagBlockToSub E₀ (Z u)) : E) := by
    rw [riccatiOp_apply, map_add, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_add]; abel
  rw [map_add, hTu, hTZ, hric, Submodule.coe_add]; abel

/-- On a graph subspace `V = {u + Z u | u ∈ E₀}`, every vector `w ∈ E₀ᗮ` satisfies
`‖w‖ ≤ √(1 + ‖Z‖²) * ‖P_{Vᗮ} w‖`. -/
private lemma norm_le_sqrt_mul_starProjection_orthogonal {E₀ V : Submodule 𝕜 E}
    [V.HasOrthogonalProjection] {Z : E₀ →L[𝕜] E₀ᗮ}
    (hZ_mem : ∀ v : E, v ∈ V ↔ ∃ u : E₀, (u : E) + (Z u : E) = v) (w : E₀ᗮ) :
    ‖(w : E)‖ ≤ √(1 + ‖Z‖ ^ 2) * ‖Vᗮ.starProjection (w : E)‖ := by
  obtain ⟨u, hu⟩ := (hZ_mem (V.starProjection (w : E))).1 (V.starProjection_apply_mem (w : E))
  have horth : ⟪(w : E) - (Z u : E), (u : E)⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal u.property (E₀ᗮ.sub_mem w.property (Z u).property)
  have hpyth :
      ‖Vᗮ.starProjection (w : E)‖ ^ 2 = ‖(w : E) - (Z u : E)‖ ^ 2 + ‖(u : E)‖ ^ 2 := by
    have hsplit : Vᗮ.starProjection (w : E) = ((w : E) - (Z u : E)) + (-(u : E)) := by
      rw [Submodule.starProjection_orthogonal_val, ← hu]; abel
    rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _
      (by rw [inner_neg_right, horth, neg_zero]), norm_neg]
  have htri : ‖(w : E)‖ ≤ ‖(w : E) - (Z u : E)‖ + ‖Z‖ * ‖(u : E)‖ := by
    have h1 : ‖(w : E)‖ ≤ ‖(w : E) - (Z u : E)‖ + ‖(Z u : E)‖ := by
      simpa [sub_add_cancel] using norm_add_le ((w : E) - (Z u : E)) (Z u : E)
    have h2 : ‖(Z u : E)‖ ≤ ‖Z‖ * ‖(u : E)‖ := by
      simpa [Submodule.norm_coe] using Z.le_opNorm u
    linarith
  have hcs : (‖(w : E) - (Z u : E)‖ + ‖Z‖ * ‖(u : E)‖) ^ 2 ≤
      (1 + ‖Z‖ ^ 2) * (‖(w : E) - (Z u : E)‖ ^ 2 + ‖(u : E)‖ ^ 2) := by
    nlinarith [sq_nonneg (‖Z‖ * ‖(w : E) - (Z u : E)‖ - ‖(u : E)‖)]
  have hsq : ‖(w : E)‖ ^ 2 ≤ (√(1 + ‖Z‖ ^ 2) * ‖Vᗮ.starProjection (w : E)‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hpyth]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **Stewart–Riccati lower bound**: let `E₀` be a finite-dimensional `T`-invariant subspace
with positive Sylvester separation `δ := (T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀)`.
Then for every finite-dimensional subspace `V` of the same dimension satisfying
`V.projectionGap E₀ ≤ T.riccatiRadius E₀ / √2`,
`(δ / 4) * V.projectionGap E₀ ≤ T.invarianceDefect V`. -/
theorem sylvesterSep_div_four_mul_projectionGap_le_invarianceDefect
    (T : E →L[𝕜] E) {V E₀ : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 E₀]
    (hE₀ : E₀ ∈ Module.End.invtSubmodule (T : Module.End 𝕜 E))
    (hdim : Module.finrank 𝕜 V = Module.finrank 𝕜 E₀)
    (hsep : 0 < (T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀))
    (hdist : V.projectionGap E₀ ≤ T.riccatiRadius E₀ / √2) :
    ((T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) / 4) * V.projectionGap E₀ ≤
      T.invarianceDefect V := by
  set d : ℝ := V.projectionGap E₀
  set δ : ℝ := (T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀)
  set r : ℝ := T.riccatiRadius E₀
  set A : E₀ →L[𝕜] E₀ := T.diagBlockSub E₀
  set D : E₀ᗮ →L[𝕜] E₀ᗮ := T.diagBlockOrth E₀
  set B : E₀ᗮ →L[𝕜] E₀ := T.offDiagBlockToSub E₀
  have hd0 : 0 ≤ d := V.projectionGap_nonneg E₀
  have hr1 : r ≤ 1 := T.riccatiRadius_le_one E₀
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.2 zero_lt_two
  have hd_le_inv_sqrt2 : d ≤ 1 / √2 :=
    hdist.trans (div_le_div_of_nonneg_right hr1 hsqrt2_pos.le)
  have hgap_lt : E₀.projectionGap V < 1 := by
    rw [Submodule.projectionGap_comm]
    have hsqrt2_gt : (1 : ℝ) < √2 :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact hd_le_inv_sqrt2.trans_lt ((div_lt_one hsqrt2_pos).2 hsqrt2_gt)
  obtain ⟨Z, hZ_norm, hd_le_Z, hZ_mem⟩ :=
    Submodule.exists_graphMap_norm_eq E₀ V hdim.symm hgap_lt
  rw [Submodule.projectionGap_comm] at hZ_norm hd_le_Z
  set t : ℝ := ‖Z‖
  have ht0 : 0 ≤ t := norm_nonneg Z
  have ht_le_sqrt2 : t ≤ √2 * d :=
    hZ_norm.le.trans (Submodule.div_sqrt_one_sub_sq_le_sqrt_two_mul hd0 hd_le_inv_sqrt2).1
  have ht_le_r : t ≤ r :=
    ht_le_sqrt2.trans ((mul_le_mul_of_nonneg_left hdist hsqrt2_pos.le).trans_eq
      (mul_div_cancel₀ r hsqrt2_pos.ne'))
  have ht_le_one : t ≤ 1 := ht_le_r.trans hr1
  have hI_nonneg : 0 ≤ T.invarianceDefect V := T.invarianceDefect_nonneg V
  have hric_le : ‖riccatiOp D A B Z‖ ≤ (1 + t ^ 2) * T.invarianceDefect V := by
    refine opNorm_le_bound _ (mul_nonneg (by positivity) hI_nonneg) fun u ↦ ?_
    set v : E := (u : E) + (Z u : E)
    have hv_mem : v ∈ V := (hZ_mem v).2 ⟨u, rfl⟩
    have hv'_mem : ((A u + B (Z u) : E₀) : E) + (Z (A u + B (Z u)) : E) ∈ V :=
      (hZ_mem _).2 ⟨A u + B (Z u), rfl⟩
    have hPv : Vᗮ.starProjection (T v) = Vᗮ.starProjection (riccatiOp D A B Z u : E) := by
      change Vᗮ.starProjection (T ((u : E) + (Z u : E))) = _
      rw [apply_graph_eq_add_riccatiOp hE₀ Z u, map_add,
        V.starProjection_orthogonal_apply_eq_zero hv'_mem, zero_add]
    have hnorm_v : ‖v‖ ≤ √(1 + t ^ 2) * ‖u‖ := by
      have hpyth_v : ‖v‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖(Z u : E)‖ ^ 2 := by
        rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _
          (Submodule.inner_right_of_mem_orthogonal u.property (Z u).property)]
      have hZu : ‖(Z u : E)‖ ^ 2 ≤ t ^ 2 * ‖(u : E)‖ ^ 2 := by
        simpa [mul_pow, Submodule.norm_coe] using
          pow_le_pow_left₀ (norm_nonneg _) (Z.le_opNorm u) 2
      have hsq_v : ‖v‖ ^ 2 ≤ (√(1 + t ^ 2) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hpyth_v]
        change ‖(u : E)‖ ^ 2 + ‖(Z u : E)‖ ^ 2 ≤ (1 + t ^ 2) * ‖(u : E)‖ ^ 2
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq_v
    have hdef_v : ‖Vᗮ.starProjection (T v)‖ ≤ T.invarianceDefect V * ‖v‖ :=
      (T.invarianceDefect_le_iff V hI_nonneg).1 le_rfl v hv_mem
    calc ‖riccatiOp D A B Z u‖ = ‖(riccatiOp D A B Z u : E)‖ := (Submodule.norm_coe _).symm
      _ ≤ √(1 + t ^ 2) * ‖Vᗮ.starProjection (riccatiOp D A B Z u : E)‖ :=
          norm_le_sqrt_mul_starProjection_orthogonal hZ_mem _
      _ = √(1 + t ^ 2) * ‖Vᗮ.starProjection (T v)‖ := by rw [hPv]
      _ ≤ √(1 + t ^ 2) * (T.invarianceDefect V * ‖v‖) := by gcongr
      _ ≤ √(1 + t ^ 2) * (T.invarianceDefect V * (√(1 + t ^ 2) * ‖u‖)) := by gcongr
      _ = (√(1 + t ^ 2) ^ 2) * T.invarianceDefect V * ‖u‖ := by ring
      _ = (1 + t ^ 2) * T.invarianceDefect V * ‖u‖ := by rw [Real.sq_sqrt (by positivity)]
  have hlin : δ * t ≤ ‖D.sylvester A Z‖ := D.sylvesterSep_mul_norm_le A Z
  have hquad : ‖Z ∘L B ∘L Z‖ ≤ (δ / 2) * t := by
    have hBr : ‖B‖ * r ≤ δ / 2 := T.norm_offDiagBlockToSub_mul_riccatiRadius_le E₀
    calc ‖Z ∘L B ∘L Z‖ ≤ ‖Z‖ * (‖B‖ * ‖Z‖) :=
          (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ = (‖B‖ * t) * t := by ring
      _ ≤ (‖B‖ * r) * t := by gcongr
      _ ≤ (δ / 2) * t := by gcongr
  have hric_ge : (δ / 2) * t ≤ ‖riccatiOp D A B Z‖ := by
    have htri : ‖D.sylvester A Z‖ ≤ ‖riccatiOp D A B Z‖ + ‖Z ∘L B ∘L Z‖ := by
      simpa [riccatiOp_eq_sylvester_sub, sub_add_cancel] using
        norm_add_le (D.sylvester A Z - Z ∘L B ∘L Z) (Z ∘L B ∘L Z)
    linarith
  have h1t : 1 + t ^ 2 ≤ 2 := by nlinarith
  have hdt : (δ / 4) * d ≤ (δ / 4) * t := mul_le_mul_of_nonneg_left hd_le_Z (by positivity)
  nlinarith

end Riccati

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private lemma finTwo_basis_props :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ e₀ ≠ 0 ∧ e₁ ≠ 0 ∧ ⟪e₀, e₁⟫_ℝ = 0 ∧
      e₁ ∈ (Submodule.span ℝ {e₀})ᗮ ∧
      Nontrivial (↥(Submodule.span ℝ {e₀}) →L[ℝ] ↥(Submodule.span ℝ {e₀})ᗮ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := by intro h; rw [h, norm_zero] at he₀; exact zero_ne_one he₀
  have he₁_ne : e₁ ≠ 0 := by intro h; rw [h, norm_zero] at he₁; exact zero_ne_one he₁
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have he₁_orth : e₁ ∈ (Submodule.span ℝ {e₀})ᗮ :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).2 h01
  have hN :
      Nontrivial (↥(Submodule.span ℝ {e₀}) →L[ℝ] ↥(Submodule.span ℝ {e₀})ᗮ) := by
    let E₀ := Submodule.span ℝ {e₀}
    let f : E₀ →L[ℝ] E₀ᗮ :=
      (E₀ᗮ.orthogonalProjectionOnto ∘L smulRight (innerSL ℝ e₀) e₁) ∘L E₀.subtypeL
    refine ⟨⟨f, 0, fun hf ↦ ?_⟩⟩
    have hval := congrArg (fun g : E₀ →L[ℝ] E₀ᗮ ↦
      ((g ⟨e₀, Submodule.subset_span rfl⟩ : E₀ᗮ) : EuclideanSpace ℝ (Fin 2))) hf
    change E₀ᗮ.starProjection (⟪e₀, e₀⟫_ℝ • e₁) = 0 at hval
    rw [real_inner_self_eq_norm_sq, he₀, one_pow, one_smul,
      E₀ᗮ.starProjection_eq_self_iff.2 he₁_orth] at hval
    exact he₁_ne hval
  exact ⟨he₀, he₁, he₀_ne, he₁_ne, h01, he₁_orth, hN⟩

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: for the diagonal projection `T = diag(1, 0)`
and its invariant line `E₀ = ℝ ∙ e₀`, the Sylvester separation equals `1`, the Riccati locality
radius equals `1`, `T.invarianceDefect E₀ = 0`, and on the tilted line `V = ℝ ∙ (2 e₀ + e₁)`
(satisfying `V.projectionGap E₀ ≤ 1 / √2`), both `V.projectionGap E₀` and `T.invarianceDefect V`
are strictly positive and satisfy the two-sided Stewart–Riccati bound. -/
theorem riccatiSubspace_finTwo_pos_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (E₀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      E₀ ∈ Module.End.invtSubmodule (T : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      Module.finrank ℝ V = Module.finrank ℝ E₀ ∧
      (T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) = 1 ∧
      T.riccatiRadius E₀ = 1 ∧
      T.invarianceDefect E₀ = 0 ∧
      V.projectionGap E₀ ≤ T.riccatiRadius E₀ / √2 ∧
      0 < V.projectionGap E₀ ∧
      0 < T.invarianceDefect V ∧
      ((T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) / 4) * V.projectionGap E₀ ≤
        T.invarianceDefect V ∧
      T.invarianceDefect V ≤ 2 * ‖T‖ * V.projectionGap E₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  obtain ⟨he₀, he₁, he₀_ne, -, horth01, he₁_orth, hNontriv⟩ := finTwo_basis_props
  have he₀_norm : ‖e₀‖ = 1 := he₀
  have he₁_norm : ‖e₁‖ = 1 := he₁
  let E₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let v : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + e₁
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v}
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := E₀.starProjection
  have horth10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth01
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₁, x⟫_ℝ) h
    simp only [v, inner_add_right, inner_smul_right, horth10, mul_zero, zero_add,
      real_inner_self_eq_norm_sq, inner_zero_right] at h0
    rw [he₁_norm, one_pow] at h0
    exact one_ne_zero h0
  have hE₀_invt :
      E₀ ∈ Module.End.invtSubmodule (T : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) :=
    fun x _ ↦ E₀.starProjection_apply_mem x
  have hT_symm :
      (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    fun x y ↦ E₀.inner_starProjection_left_eq_right x y
  have hdim : Module.finrank ℝ V = Module.finrank ℝ E₀ := by
    rw [finrank_span_singleton hv_ne, finrank_span_singleton he₀_ne]
  have hA : T.diagBlockSub E₀ = 1 := by
    refine ContinuousLinearMap.ext fun u ↦ Subtype.ext ?_
    change E₀.starProjection (E₀.starProjection (u : EuclideanSpace ℝ (Fin 2))) = (u : _)
    simp [Submodule.starProjection_eq_self_iff.2 u.property]
  have hD : T.diagBlockOrth E₀ = 0 := by
    refine ContinuousLinearMap.ext fun w ↦ Subtype.ext ?_
    change E₀ᗮ.starProjection (E₀.starProjection (w : EuclideanSpace ℝ (Fin 2))) = 0
    rw [(E₀.starProjection_apply_eq_zero_iff).2 w.property, map_zero]
  have hsep : (T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) = 1 := by
    rw [hD, hA]
    refine le_antisymm ?_ (le_sylvesterSep_of_forall_mul_norm_le 0 1 fun Z ↦ ?_)
    · obtain ⟨W, hW⟩ := exists_ne (0 : E₀ →L[ℝ] E₀ᗮ)
      have hW_pos : 0 < ‖W‖ := norm_pos_iff.2 hW
      let W₀ : E₀ →L[ℝ] E₀ᗮ := ‖W‖⁻¹ • W
      have hW₀_norm : ‖W₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hW_pos),
          inv_mul_cancel₀ hW_pos.ne']
      have hle : (0 : E₀ᗮ →L[ℝ] E₀ᗮ).sylvesterSep 1 ≤
          ‖(0 : E₀ᗮ →L[ℝ] E₀ᗮ).sylvester 1 W₀‖ :=
        csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨W₀, hW₀_norm, rfl⟩
      have hval : (0 : E₀ᗮ →L[ℝ] E₀ᗮ).sylvester 1 W₀ = -W₀ := by
        ext u; simp [sylvester_apply]
      rwa [hval, norm_neg, hW₀_norm] at hle
    · have hval : (0 : E₀ᗮ →L[ℝ] E₀ᗮ).sylvester 1 Z = -Z := by
        ext u; simp [sylvester_apply]
      rw [hval, norm_neg, one_mul]
  have hrad : T.riccatiRadius E₀ = 1 :=
    riccatiRadius_eq_one_of_isSymmetric hT_symm hE₀_invt
  have hdef0 : T.invarianceDefect E₀ = 0 := (invarianceDefect_eq_zero_iff T E₀).2 hE₀_invt
  let X : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • smulRight (innerSL ℝ e₀) e₁
  have hX_ang : E₀.IsAngularOperator X := (Submodule.isAngularOperator_iff).2
    ⟨fun x hx ↦ by simp [X, (Submodule.mem_orthogonal_singleton_iff_inner_right).1 hx],
      fun _ ↦ E₀ᗮ.smul_mem _ (E₀ᗮ.smul_mem _ he₁_orth)⟩
  have hX_graph : E₀.graphSubspace X = V := by
    ext y; rw [Submodule.mem_graphSubspace]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      refine Submodule.mem_span_singleton.2 ⟨c / 2, ?_⟩
      simp only [X, v, smul_apply, smulRight_apply, innerSL_apply_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, smul_add, smul_smul]
      rw [he₀_norm]; ring_nf
    · intro hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine ⟨(2 * c) • e₀, Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      simp only [X, v, smul_apply, smulRight_apply, innerSL_apply_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, smul_add, smul_smul]
      rw [he₀_norm]; ring_nf
  have hX_norm : ‖X‖ = 1 / 2 := by
    refine le_antisymm (opNorm_le_bound _ (by norm_num) fun x ↦ ?_) ?_
    · have hinner_le : |⟪e₀, x⟫_ℝ| ≤ ‖x‖ := by
        have := abs_real_inner_le_norm e₀ x; rwa [he₀_norm, one_mul] at this
      simp only [X, smul_apply, smulRight_apply, innerSL_apply_apply, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [he₁_norm, mul_one]; linarith
    · have h1 := X.le_opNorm e₀
      have hval : X e₀ = (1 / 2 : ℝ) • e₁ := by
        simp only [X, smul_apply, smulRight_apply, innerSL_apply_apply,
          real_inner_self_eq_norm_sq]
        rw [he₀_norm, one_pow, one_smul]
      rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        he₁_norm, mul_one, he₀_norm, mul_one] at h1
      exact h1
  have hgap : V.projectionGap E₀ = (1 / 2) / √(1 + (1 / 2 : ℝ) ^ 2) := by
    have : (E₀.graphSubspace X).HasOrthogonalProjection := hX_graph.symm ▸ inferInstance
    have h2 : E₀.projectionGap (E₀.graphSubspace X) = E₀.projectionGap V := by congr 1
    rw [Submodule.projectionGap_comm, ← h2, hX_ang.projectionGap_graphSubspace, hX_norm]
  have hgap_pos : 0 < V.projectionGap E₀ := by rw [hgap]; positivity
  have hgap_le : V.projectionGap E₀ ≤ T.riccatiRadius E₀ / √2 := by
    rw [hgap, hrad, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 zero_lt_two), one_mul]
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]; norm_num
  have hlb := sylvesterSep_div_four_mul_projectionGap_le_invarianceDefect
    T hE₀_invt hdim (by rw [hsep]; exact zero_lt_one) hgap_le
  have hub := invarianceDefect_le_two_mul_norm_mul_projectionGap T (V := V) hE₀_invt
  have hdefV_pos : 0 < T.invarianceDefect V :=
    (show 0 < ((T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) / 4) *
      V.projectionGap E₀ by rw [hsep]; positivity).trans_le hlb
  exact ⟨T, E₀, V, hE₀_invt, hdim, hsep, hrad, hdef0, hgap_le, hgap_pos, hdefV_pos, hlb, hub⟩

/-- Negative / sharpness witness on `EuclideanSpace ℝ (Fin 2)`: for the identity operator `T = 1`
and `E₀ = ℝ ∙ e₀`, the Sylvester separation vanishes (`sylvesterSep = 0`), and the orthogonal
line `V = ℝ ∙ e₁` satisfies `V.projectionGap E₀ = 1` while `T.invarianceDefect V = 0`, showing
that `0 < sylvesterSep` is essential for any bound
`c * V.projectionGap E₀ ≤ T.invarianceDefect V`. -/
theorem riccatiSubspace_finTwo_sharpness_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (E₀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      E₀ ∈ Module.End.invtSubmodule (T : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      Module.finrank ℝ V = Module.finrank ℝ E₀ ∧
      (T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) = 0 ∧
      V.projectionGap E₀ = 1 ∧
      T.invarianceDefect V = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  obtain ⟨-, he₁, he₀_ne, he₁_ne, -, he₁_orth, hNontriv⟩ := finTwo_basis_props
  have he₁_norm : ‖e₁‖ = 1 := he₁
  let E₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 1
  have hE₀_invt :
      E₀ ∈ Module.End.invtSubmodule (T : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) :=
    fun _ hx ↦ hx
  have hV_invt :
      V ∈ Module.End.invtSubmodule (T : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) :=
    fun _ hx ↦ hx
  have hdim : Module.finrank ℝ V = Module.finrank ℝ E₀ := by
    rw [finrank_span_singleton he₁_ne, finrank_span_singleton he₀_ne]
  have hA : T.diagBlockSub E₀ = 1 :=
    ContinuousLinearMap.ext fun u ↦ Subtype.ext (E₀.starProjection_eq_self_iff.2 u.property)
  have hD : T.diagBlockOrth E₀ = 1 :=
    ContinuousLinearMap.ext fun w ↦ Subtype.ext (E₀ᗮ.starProjection_eq_self_iff.2 w.property)
  have hsep : (T.diagBlockOrth E₀).sylvesterSep (T.diagBlockSub E₀) = 0 := by
    rw [hD, hA]
    refine le_antisymm ?_ (sylvesterSep_nonneg 1 1)
    obtain ⟨W, hW⟩ := exists_ne (0 : E₀ →L[ℝ] E₀ᗮ)
    have hW_pos : 0 < ‖W‖ := norm_pos_iff.2 hW
    let W₀ : E₀ →L[ℝ] E₀ᗮ := ‖W‖⁻¹ • W
    have hW₀_norm : ‖W₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hW_pos),
        inv_mul_cancel₀ hW_pos.ne']
    have hle : (1 : E₀ᗮ →L[ℝ] E₀ᗮ).sylvesterSep 1 ≤
        ‖(1 : E₀ᗮ →L[ℝ] E₀ᗮ).sylvester 1 W₀‖ :=
      csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨W₀, hW₀_norm, rfl⟩
    have hval : (1 : E₀ᗮ →L[ℝ] E₀ᗮ).sylvester 1 W₀ = 0 := by ext u; simp [sylvester_apply]
    rwa [hval, norm_zero] at hle
  have hgap : V.projectionGap E₀ = 1 := by
    refine le_antisymm (V.projectionGap_le_one E₀) ?_
    have h1 : ‖E₀ᗮ.starProjection e₁‖ ≤ V.directedProjectionGap E₀ * ‖e₁‖ :=
      (V.directedProjectionGap_le_iff E₀ (V.directedProjectionGap_nonneg E₀)).1 le_rfl e₁
        (Submodule.subset_span rfl)
    rw [E₀ᗮ.starProjection_eq_self_iff.2 he₁_orth, he₁_norm, mul_one] at h1
    exact h1.trans (V.directedProjectionGap_le_projectionGap E₀)
  exact ⟨T, E₀, V, hE₀_invt, hdim, hsep, hgap, (invarianceDefect_eq_zero_iff T V).2 hV_invt⟩

end Witnesses

end ContinuousLinearMap
