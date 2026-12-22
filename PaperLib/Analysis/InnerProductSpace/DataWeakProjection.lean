module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Distance

/-!
# Subspace Inf–Sup Observability, Data-Weak Variational Projections, and Mass-Matrix Filtering

Hilbert-space subspace observability, Parametrized-Background Data-Weak (PBDW) predictor–corrector
variational projections, and finite-element $M$-weighted mass-matrix filtering on `Mathlib` and
`TauCeti.Analysis.InnerProductSpace.Projection.Gap`:

1. **Subspace inf–sup constant (`Submodule.subspaceInfSup`)**: $\beta(V, W) =
   \inf_{v \in V \setminus \{0\}} \|P_W v\| / \|v\|$, with the exact Pythagorean identity
   $\beta(V, W)^2 + \delta(V, W)^2 = 1$ bridging to `Submodule.directedProjectionGap`, the
   inf–sup inner-product formula, monotonicity/antitonicity, dimension obstruction,
   finite-dimensional positivity criterion, and isometric invariance.
2. **Projected Gram matrix and PBDW reconstruction**: `Submodule.projectedGramMatrix`,
   `Submodule.pbdwPredictor`, `Submodule.pbdwCorrector`, `Submodule.pbdwOptCorrector`, and
   `Submodule.pbdwState`, with positive definiteness, normal equations, exact observation
   interpolation, exactness on $V_n \sqcup (W \sqcap V_n^\perp)$, coupled $(u, v, \eta)$
   variational optimality and unique attainment, unique minimum-orthogonal-norm characterization,
   sharp BCDDPW a priori error bounds, and operator stability.
3. **$M$-weighted mass-matrix filtering algebra**: `Matrix.massInner`, `Matrix.IsMassOrthonormal`,
   `Matrix.massProjector`, `Matrix.massCrossGram`, `Matrix.massFilterCoeff`,
   `Matrix.massFilterPredictor`, `Matrix.massFilterCorrector`, `Matrix.massFilterMultiplier`,
   `Matrix.massFilterState`, and `Matrix.pbdwMassLagrangian`, with projector algebra, normal
   equations, observation interpolation, multiplier orthogonality, exact quadratic optimality, and
   Hilbert-coordinate bridges via `Matrix.gram ℝ ℒ`.
4. **Nontrivial `EuclideanSpace ℝ (Fin 2)` witnesses**: oblique-line ($\beta = 1/\sqrt{2}$),
   orthogonal ($\beta = 0$), sharp BCDDPW error-bound attainment, and `IsMassOrthonormal` witnesses.

## Main declarations

* `Submodule.subspaceInfSup`, `Submodule.subspaceInfSup_sq_add_directedProjectionGap_sq`,
  `Submodule.subspaceInfSup_eq_sInf_sSup`, `Submodule.subspaceInfSup_eq_zero_of_finrank_lt`,
  `Submodule.disjoint_orthogonal_of_subspaceInfSup_pos`,
  `Submodule.subspaceInfSup_pos_iff_disjoint_orthogonal`,
  `Submodule.subspaceInfSup_map_linearIsometryEquiv`.
* `Submodule.projectedGramMatrix`, `Submodule.posDef_projectedGramMatrix_iff`,
  `Submodule.posDef_projectedGramMatrix_of_subspaceInfSup_pos`,
  `Submodule.isUnit_projectedGramMatrix_of_subspaceInfSup_pos`.
* `Submodule.pbdwPredictor`, `Submodule.pbdwCorrector`, `Submodule.pbdwOptCorrector`,
  `Submodule.pbdwState`, `Submodule.inner_starProjection_pbdwPredictor`,
  `Submodule.starProjection_pbdwState`, `Submodule.pbdwState_eq_self_of_mem`,
  `Submodule.norm_pbdwOptCorrector_le`, `Submodule.eq_pbdwState_and_pbdwPredictor_iff_norm_eq`,
  `Submodule.eq_pbdwState_iff_min_orthogonal_norm`, `Submodule.norm_pbdwState_sub_le`,
  `Submodule.norm_pbdwState_sub_le_sup_inf_orthogonal`, `Submodule.norm_pbdwPredictor_le`,
  `Submodule.norm_pbdwState_le`.
* `Matrix.massInner`, `Matrix.IsMassOrthonormal`, `Matrix.massProjector`, `Matrix.massCrossGram`,
  `Matrix.massFilterCoeff`, `Matrix.massFilterPredictor`, `Matrix.massFilterCorrector`,
  `Matrix.massFilterMultiplier`, `Matrix.massFilterState`, `Matrix.pbdwMassLagrangian`,
  `Matrix.eq_massFilterState_iff_of_posDef`, `Matrix.starProjection_span_sum_smul_eq_massProjector`,
  `Matrix.sum_smul_massFilterState_eq_pbdwState`.
* `Submodule.subspaceInfSup_finTwo_oblique_witness`,
  `Submodule.subspaceInfSup_finTwo_orthogonal_witness`,
  `Submodule.pbdwState_finTwo_sharp_witness`, `Matrix.isMassOrthonormal_finTwo_witness`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Matrix BigOperators ComplexOrder

/-! ### Subspace inf–sup observability constant -/

namespace Submodule

section SubspaceInfSup

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (V W : Submodule 𝕜 E) [W.HasOrthogonalProjection]

/-- The Babuška–Aziz / Maday–Patera–Penn–Yano subspace inf–sup (observability) constant
`β(V, W) = inf {‖P_W v‖ / ‖v‖ | v ∈ V, v ≠ 0}`. Defaults to `0` when `V = ⊥`. -/
def subspaceInfSup : ℝ :=
  sInf ((fun v : E ↦ ‖W.starProjection v‖ / ‖v‖) '' {v ∈ (V : Set E) | v ≠ 0})

theorem subspaceInfSup_def :
    V.subspaceInfSup W =
      sInf ((fun v : E ↦ ‖W.starProjection v‖ / ‖v‖) '' {v ∈ (V : Set E) | v ≠ 0}) := rfl

private lemma bddBelow_subspaceInfSup_set :
    BddBelow ((fun v : E ↦ ‖W.starProjection v‖ / ‖v‖) '' {v ∈ (V : Set E) | v ≠ 0}) :=
  ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩

/-- The subspace inf–sup constant is nonnegative. -/
theorem subspaceInfSup_nonneg : 0 ≤ V.subspaceInfSup W :=
  Real.sInf_nonneg fun _ ⟨_, _, hv⟩ ↦ hv ▸ by positivity

@[simp, grind =]
theorem subspaceInfSup_bot_left : (⊥ : Submodule 𝕜 E).subspaceInfSup W = 0 := by
  have hemp : {v ∈ ((⊥ : Submodule 𝕜 E) : Set E) | v ≠ 0} = ∅ := by ext v; simp
  rw [subspaceInfSup_def, hemp, Set.image_empty, Real.sInf_empty]

/-- The subspace inf–sup constant is at most `1`. -/
theorem subspaceInfSup_le_one : V.subspaceInfSup W ≤ 1 := by
  by_cases hV : V = ⊥
  · rw [hV, subspaceInfSup_bot_left]; exact zero_le_one
  · obtain ⟨v, hv, hv0⟩ := exists_mem_ne_zero_of_ne_bot hV
    exact (csInf_le (bddBelow_subspaceInfSup_set V W) ⟨v, ⟨hv, hv0⟩, rfl⟩).trans
      ((div_le_one (norm_pos_iff.mpr hv0)).2 (W.norm_starProjection_apply_le v))

/-- Coercivity inequality `β(V, W) * ‖v‖ ≤ ‖P_W v‖` for all `v ∈ V`. -/
theorem subspaceInfSup_mul_norm_le {v : E} (hv : v ∈ V) :
    V.subspaceInfSup W * ‖v‖ ≤ ‖W.starProjection v‖ := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · exact (le_div_iff₀ (norm_pos_iff.mpr hv0)).1
      (csInf_le (bddBelow_subspaceInfSup_set V W) ⟨v, ⟨hv, hv0⟩, rfl⟩)

/-- Lower-bound characterization of `Submodule.subspaceInfSup` for `V ≠ ⊥`. -/
theorem le_subspaceInfSup_iff (hV : V ≠ ⊥) {c : ℝ} :
    c ≤ V.subspaceInfSup W ↔ ∀ v ∈ V, c * ‖v‖ ≤ ‖W.starProjection v‖ := by
  refine ⟨fun hc v hv ↦ (mul_le_mul_of_nonneg_right hc (norm_nonneg v)).trans
    (subspaceInfSup_mul_norm_le V W hv), fun h ↦ ?_⟩
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := exists_mem_ne_zero_of_ne_bot hV
  refine le_csInf ⟨_, v₀, ⟨hv₀, hv₀_ne⟩, rfl⟩ fun _ ⟨v, ⟨hv, hv0⟩, hr⟩ ↦ ?_
  exact hr ▸ (le_div_iff₀ (norm_pos_iff.mpr hv0)).2 (h v hv)

@[simp, grind =]
theorem subspaceInfSup_bot_right : V.subspaceInfSup (⊥ : Submodule 𝕜 E) = 0 := by
  refine le_antisymm ?_ (subspaceInfSup_nonneg V ⊥)
  by_cases hV : V = ⊥
  · rw [hV, subspaceInfSup_bot_left]
  · obtain ⟨v, hv, hv0⟩ := exists_mem_ne_zero_of_ne_bot hV
    have h := subspaceInfSup_mul_norm_le V (⊥ : Submodule 𝕜 E) hv
    rw [starProjection_bot, zero_apply, norm_zero] at h
    exact nonpos_of_mul_nonpos_left h (norm_pos_iff.mpr hv0)

/-- A nontrivial subspace has inf–sup constant `1` with respect to itself. -/
theorem subspaceInfSup_self [V.HasOrthogonalProjection] (hV : V ≠ ⊥) : V.subspaceInfSup V = 1 :=
  le_antisymm (subspaceInfSup_le_one V V) <| (le_subspaceInfSup_iff V V hV).2 fun v hv ↦ by
    rw [one_mul, starProjection_eq_self_iff.2 hv]

/-- Monotonicity of `Submodule.subspaceInfSup` in the observation subspace `W`. -/
theorem subspaceInfSup_mono_right {W₁ W₂ : Submodule 𝕜 E} [W₁.HasOrthogonalProjection]
    [W₂.HasOrthogonalProjection] (hW : W₁ ≤ W₂) :
    V.subspaceInfSup W₁ ≤ V.subspaceInfSup W₂ := by
  by_cases hV : V = ⊥
  · simp [hV]
  · refine (le_subspaceInfSup_iff V W₂ hV).2 fun v hv ↦ ?_
    have hproj : W₁.starProjection (W₂.starProjection v) = W₁.starProjection v :=
      ext_inner_left 𝕜 fun w ↦ by
        rw [← inner_starProjection_left_eq_right W₁, ← inner_starProjection_left_eq_right W₂,
          starProjection_eq_self_iff.2 (hW (W₁.starProjection_apply_mem w)),
          inner_starProjection_left_eq_right W₁]
    exact (subspaceInfSup_mul_norm_le V W₁ hv).trans
      (hproj ▸ W₁.norm_starProjection_apply_le (W₂.starProjection v))

/-- Antitonicity of `Submodule.subspaceInfSup` in the trial subspace `V` (for `V₁ ≠ ⊥`). -/
theorem subspaceInfSup_anti_left {V₁ V₂ : Submodule 𝕜 E} (hV : V₁ ≤ V₂) (hV₁ : V₁ ≠ ⊥) :
    V₂.subspaceInfSup W ≤ V₁.subspaceInfSup W :=
  (le_subspaceInfSup_iff V₁ W hV₁).2 fun _ hv ↦ subspaceInfSup_mul_norm_le V₂ W (hV hv)

/-- **Pythagorean trigonometric identity bridging `Submodule.subspaceInfSup` and `TauCeti`'s
`Submodule.directedProjectionGap`**: `β(V, W) ^ 2 + δ(V, W) ^ 2 = 1` for `V ≠ ⊥`. -/
theorem subspaceInfSup_sq_add_directedProjectionGap_sq [V.HasOrthogonalProjection] (hV : V ≠ ⊥) :
    V.subspaceInfSup W ^ 2 + V.directedProjectionGap W ^ 2 = 1 := by
  set β := V.subspaceInfSup W; set s := V.directedProjectionGap W
  have hβ0 : 0 ≤ β := subspaceInfSup_nonneg V W
  have hs0 : 0 ≤ s := directedProjectionGap_nonneg V W
  have h1β : 0 ≤ 1 - β ^ 2 := by nlinarith [subspaceInfSup_le_one V W]
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [directedProjectionGap_le_one V W]
  have hle : β ^ 2 + s ^ 2 ≤ 1 := by
    have hs_le : s ≤ √(1 - β ^ 2) := (directedProjectionGap_le_iff V W (Real.sqrt_nonneg _)).2
      fun v hv ↦ (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 <| by
        have hpy := norm_sq_eq_add_norm_sq_starProjection v W
        have hco : (β * ‖v‖) ^ 2 ≤ ‖W.starProjection v‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (subspaceInfSup_mul_norm_le V W hv) 2
        rw [mul_pow, Real.sq_sqrt h1β]; rw [mul_pow] at hco; linarith
    have := pow_le_pow_left₀ hs0 hs_le 2; rw [Real.sq_sqrt h1β] at this; linarith
  have hge : 1 ≤ β ^ 2 + s ^ 2 := by
    have hβ_ge : √(1 - s ^ 2) ≤ β := (le_subspaceInfSup_iff V W hV).2 fun v hv ↦
      (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 <| by
        have hpy := norm_sq_eq_add_norm_sq_starProjection v W
        have hgap : ‖Wᗮ.starProjection v‖ ^ 2 ≤ (s * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((directedProjectionGap_le_iff V W hs0).1 le_rfl v hv) 2
        rw [mul_pow, Real.sq_sqrt h1s]; rw [mul_pow] at hgap; linarith
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hβ_ge 2; rw [Real.sq_sqrt h1s] at this; linarith
  exact le_antisymm hle hge

/-- Expressing `Submodule.subspaceInfSup` via `TauCeti`'s `Submodule.directedProjectionGap`. -/
theorem subspaceInfSup_eq_sqrt_one_sub_directedProjectionGap_sq [V.HasOrthogonalProjection]
    (hV : V ≠ ⊥) : V.subspaceInfSup W = √(1 - V.directedProjectionGap W ^ 2) := by
  have hpy := subspaceInfSup_sq_add_directedProjectionGap_sq V W hV
  rw [show 1 - V.directedProjectionGap W ^ 2 = V.subspaceInfSup W ^ 2 by linarith,
    Real.sqrt_sq (subspaceInfSup_nonneg V W)]

/-- Strictly positive inf–sup constant implies `Disjoint V Wᗮ` (`V ⊓ Wᗮ = ⊥`). -/
theorem disjoint_orthogonal_of_subspaceInfSup_pos (hβ : 0 < V.subspaceInfSup W) :
    Disjoint V Wᗮ := disjoint_def.2 fun v hvV hvW ↦ by
  have hco := subspaceInfSup_mul_norm_le V W hvV
  rw [(starProjection_apply_eq_zero_iff W).2 hvW, norm_zero] at hco
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right hco hβ) (norm_nonneg v))

/-- Dimension obstruction: if `dim W < dim V` for finite-dimensional subspaces, `β(V, W) = 0`. -/
theorem subspaceInfSup_eq_zero_of_finrank_lt [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
    (hdim : Module.finrank 𝕜 W < Module.finrank 𝕜 V) : V.subspaceInfSup W = 0 := by
  let f : V →ₗ[𝕜] W := (W.orthogonalProjectionOnto.comp V.subtypeL).toLinearMap
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hdim)
  have hproj : W.starProjection (v : E) = 0 := by
    rw [← W.coe_orthogonalProjectionOnto_apply]
    exact congrArg Subtype.val (LinearMap.mem_ker.1 hv_ker)
  refine le_antisymm ?_ (subspaceInfSup_nonneg V W)
  have hco := subspaceInfSup_mul_norm_le V W v.property
  rw [hproj, norm_zero] at hco
  exact nonpos_of_mul_nonpos_left hco (norm_pos_iff.mpr fun h ↦ hv_ne (Subtype.ext h))

/-- For a nontrivial finite-dimensional `V`, `0 < β(V, W) ↔ Disjoint V Wᗮ` (`V ⊓ Wᗮ = ⊥`). -/
theorem subspaceInfSup_pos_iff_disjoint_orthogonal [FiniteDimensional 𝕜 V] (hV : V ≠ ⊥) :
    0 < V.subspaceInfSup W ↔ Disjoint V Wᗮ := by
  refine ⟨disjoint_orthogonal_of_subspaceInfSup_pos V W, fun hdisj ↦ ?_⟩
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := exists_mem_ne_zero_of_ne_bot hV
  let S : Set V := Metric.sphere (0 : V) 1
  have hS_ne : S.Nonempty := ⟨(‖v₀‖⁻¹ : 𝕜) • ⟨v₀, hv₀⟩, by
    simp [S, norm_smul, norm_ne_zero_iff.2 hv₀_ne]⟩
  let g : V → ℝ := fun u ↦ ‖W.starProjection (u : E)‖
  have hg : Continuous g := (W.starProjection.comp V.subtypeL).continuous.norm
  obtain ⟨u, huS, hu_min⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hS_ne hg.continuousOn
  have hu_ne : (u : E) ≠ 0 := fun h0 ↦ by
    have : ‖(u : E)‖ = 1 := by simpa [S] using huS
    rw [h0, norm_zero] at this; exact zero_ne_one this
  have hgu_pos : 0 < g u := norm_pos_iff.mpr fun h0 ↦
    hu_ne (disjoint_def.1 hdisj u.val u.property ((starProjection_apply_eq_zero_iff W).1 h0))
  refine hgu_pos.trans_le ((le_subspaceInfSup_iff V W hV).2 fun v hv ↦ ?_)
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let w : V := (‖v‖⁻¹ : 𝕜) • ⟨v, hv⟩
    have hwS : w ∈ S := by simp [S, w, norm_smul, hv_pos.ne']
    have hgw : g w = ‖W.starProjection v‖ / ‖v‖ := by
      simp [g, w, map_smul, norm_smul, div_eq_inv_mul]
    exact (le_div_iff₀ hv_pos).1 (hgw ▸ hu_min hwS)

private lemma starProjection_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) [(W.map e.toLinearMap).HasOrthogonalProjection]
    (x : E) : (W.map e.toLinearMap).starProjection (e x) = e (W.starProjection x) := by
  refine (W.map e.toLinearMap).eq_starProjection_of_mem_of_inner_eq_zero
    ⟨W.starProjection x, W.starProjection_apply_mem x, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  change ⟪e x - e (W.starProjection x), e w⟫_𝕜 = 0
  rw [← map_sub, e.inner_map_map]
  exact W.inner_left_of_mem_orthogonal hw (W.sub_starProjection_mem_orthogonal x)

/-- Isometric invariance of `Submodule.subspaceInfSup`. -/
theorem subspaceInfSup_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) [(W.map e.toLinearMap).HasOrthogonalProjection] :
    (V.map e.toLinearMap).subspaceInfSup (W.map e.toLinearMap) = V.subspaceInfSup W := by
  rw [subspaceInfSup_def, subspaceInfSup_def]; congr 1; ext r; constructor
  · rintro ⟨_, ⟨⟨v, hv, rfl⟩, hv0⟩, rfl⟩
    refine ⟨v, ⟨hv, fun h ↦ hv0 (by simp [h])⟩, ?_⟩
    dsimp only; change ‖W.starProjection v‖ / ‖v‖ =
      ‖(W.map e.toLinearMap).starProjection (e v)‖ / ‖e v‖
    rw [starProjection_map_linearIsometryEquiv W e v, e.norm_map, e.norm_map]
  · rintro ⟨v, ⟨hv, hv_ne⟩, rfl⟩
    refine ⟨e v, ⟨⟨v, hv, rfl⟩, fun h ↦ hv_ne (e.injective (by simpa using h))⟩, ?_⟩
    dsimp only; rw [starProjection_map_linearIsometryEquiv W e v, e.norm_map, e.norm_map]

end SubspaceInfSup

section SubspaceInfSupReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (V W : Submodule ℝ E) [W.HasOrthogonalProjection]

private lemma inner_div_norm_le_starProjection (v : E) {w : E} (hw : w ∈ W) (hw0 : w ≠ 0) :
    ⟪v, w⟫_ℝ / ‖w‖ ≤ ‖W.starProjection v‖ := by
  rw [div_le_iff₀ (norm_pos_iff.mpr hw0)]
  calc
    ⟪v, w⟫_ℝ = ⟪v, W.starProjection w⟫_ℝ := by rw [starProjection_eq_self_iff.2 hw]
    _ = ⟪W.starProjection v, w⟫_ℝ := (inner_starProjection_left_eq_right W v w).symm
    _ ≤ ‖W.starProjection v‖ * ‖w‖ := real_inner_le_norm _ _

/-- Variational supremum identity for the orthogonal projection norm when `W ≠ ⊥`. -/
theorem norm_starProjection_eq_sSup_inner_div (hW : W ≠ ⊥) (v : E) :
    ‖W.starProjection v‖ =
      sSup ((fun w : E ↦ ⟪v, w⟫_ℝ / ‖w‖) '' {w ∈ (W : Set E) | w ≠ 0}) := by
  have hbdd : BddAbove ((fun w : E ↦ ⟪v, w⟫_ℝ / ‖w‖) '' {w ∈ (W : Set E) | w ≠ 0}) :=
    ⟨‖W.starProjection v‖, by
      rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩; exact inner_div_norm_le_starProjection W v hw hw0⟩
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := exists_mem_ne_zero_of_ne_bot hW
  refine le_antisymm ?_ (csSup_le ⟨_, w₀, ⟨hw₀, hw₀_ne⟩, rfl⟩ fun _ ⟨w, ⟨hw, hw0⟩, hr⟩ ↦
    hr ▸ inner_div_norm_le_starProjection W v hw hw0)
  by_cases hp : W.starProjection v = 0
  · rw [hp, norm_zero]
    have h0 : ⟪v, w₀⟫_ℝ / ‖w₀‖ = 0 := by
      rw [← starProjection_eq_self_iff.2 hw₀, ← inner_starProjection_left_eq_right, hp,
        inner_zero_left, zero_div]
    exact h0 ▸ le_csSup hbdd ⟨w₀, ⟨hw₀, hw₀_ne⟩, rfl⟩
  · have hval : ⟪v, W.starProjection v⟫_ℝ / ‖W.starProjection v‖ = ‖W.starProjection v‖ := by
      have h1 : ⟪v, W.starProjection v⟫_ℝ = ⟪W.starProjection v, W.starProjection v⟫_ℝ := by
        nth_rw 1 [← starProjection_eq_self_iff.2 (W.starProjection_apply_mem v)]
        exact (inner_starProjection_left_eq_right W v _).symm
      rw [h1, real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hp)]
    exact hval ▸ le_csSup hbdd ⟨W.starProjection v, ⟨W.starProjection_apply_mem v, hp⟩, rfl⟩

/-- **Inf–sup inner-product characterization**: when `W ≠ ⊥`, `β(V, W)` equals
`inf_{v ∈ V \ {0}} sup_{w ∈ W \ {0}} ⟪v, w⟫ / (‖v‖ * ‖w‖)`. -/
theorem subspaceInfSup_eq_sInf_sSup (hW : W ≠ ⊥) :
    V.subspaceInfSup W =
      sInf ((fun v : E ↦
          sSup ((fun w : E ↦ ⟪v, w⟫_ℝ / (‖v‖ * ‖w‖)) '' {w ∈ (W : Set E) | w ≠ 0})) ''
        {v ∈ (V : Set E) | v ≠ 0}) := by
  have hpt : ∀ v : E, v ≠ 0 →
      sSup ((fun w : E ↦ ⟪v, w⟫_ℝ / (‖v‖ * ‖w‖)) '' {w ∈ (W : Set E) | w ≠ 0}) =
        ‖W.starProjection v‖ / ‖v‖ := fun v hv0 ↦ by
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := exists_mem_ne_zero_of_ne_bot hW
    have hle_pt : ∀ w ∈ W, w ≠ 0 → ⟪v, w⟫_ℝ / (‖v‖ * ‖w‖) ≤ ‖W.starProjection v‖ / ‖v‖ :=
      fun w hw hw0 ↦ by
        rw [mul_comm, ← div_div, div_le_div_iff_of_pos_right hpos]
        exact inner_div_norm_le_starProjection W v hw hw0
    have hbdd : BddAbove ((fun w : E ↦ ⟪v, w⟫_ℝ / (‖v‖ * ‖w‖)) '' {w ∈ (W : Set E) | w ≠ 0}) :=
      ⟨‖W.starProjection v‖ / ‖v‖, by rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩; exact hle_pt w hw hw0⟩
    refine le_antisymm (csSup_le ⟨_, w₀, ⟨hw₀, hw₀_ne⟩, rfl⟩ fun _ ⟨w, ⟨hw, hw0⟩, hr⟩ ↦
      hr ▸ hle_pt w hw hw0) ?_
    rw [div_le_iff₀ hpos, norm_starProjection_eq_sSup_inner_div W hW v]
    refine csSup_le ⟨_, w₀, ⟨hw₀, hw₀_ne⟩, rfl⟩ fun _ ⟨w, ⟨hw, hw0⟩, hr⟩ ↦ ?_
    rw [← hr, ← div_le_iff₀ hpos, div_div, mul_comm ‖w‖ ‖v‖]
    exact le_csSup hbdd ⟨w, ⟨hw, hw0⟩, rfl⟩
  rw [subspaceInfSup_def]; congr 1; ext r; constructor
  · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩; exact ⟨v, ⟨hv, hv0⟩, hpt v hv0⟩
  · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩; exact ⟨v, ⟨hv, hv0⟩, (hpt v hv0).symm⟩

end SubspaceInfSupReal

/-! ### Projected Gram matrix and PBDW predictor–corrector reconstruction -/

section ProjectedGram

variable {E ν : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (W : Submodule ℝ E) [W.HasOrthogonalProjection]

/-- The projected Gram matrix `G_{ij} = ⟪P_W (ρ i), P_W (ρ j)⟫_ℝ` of a family `ρ : ν → E`. -/
def projectedGramMatrix (ρ : ν → E) : Matrix ν ν ℝ :=
  Matrix.of fun i j ↦ ⟪W.starProjection (ρ i), W.starProjection (ρ j)⟫_ℝ

theorem projectedGramMatrix_def (ρ : ν → E) :
    W.projectedGramMatrix ρ =
      Matrix.of fun i j ↦ ⟪W.starProjection (ρ i), W.starProjection (ρ j)⟫_ℝ := rfl

@[simp, grind =] theorem projectedGramMatrix_apply (ρ : ν → E) (i j : ν) :
    W.projectedGramMatrix ρ i j = ⟪W.starProjection (ρ i), W.starProjection (ρ j)⟫_ℝ := rfl

/-- `W.projectedGramMatrix ρ` coincides with `Matrix.gram ℝ (W.starProjection ∘ ρ)`. -/
theorem projectedGramMatrix_eq_gram (ρ : ν → E) :
    W.projectedGramMatrix ρ = Matrix.gram ℝ (W.starProjection ∘ ρ) := rfl

theorem projectedGramMatrix_apply_eq_inner_right (ρ : ν → E) (i j : ν) :
    W.projectedGramMatrix ρ i j = ⟪ρ i, W.starProjection (ρ j)⟫_ℝ := by
  rw [projectedGramMatrix_apply, inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.2 (W.starProjection_apply_mem _)]

/-- Symmetry of the projected Gram matrix. -/
theorem isSymm_projectedGramMatrix (ρ : ν → E) : (W.projectedGramMatrix ρ).IsSymm :=
  Matrix.isHermitian_iff_isSymm.1 (Matrix.isHermitian_gram ℝ (W.starProjection ∘ ρ))

/-- Positive semidefiniteness of the projected Gram matrix on any finite index type. -/
theorem posSemidef_projectedGramMatrix [Finite ν] (ρ : ν → E) :
    (W.projectedGramMatrix ρ).PosSemidef := Matrix.posSemidef_gram ℝ (W.starProjection ∘ ρ)

/-- `W.projectedGramMatrix ρ` is positive definite iff `W.starProjection ∘ ρ` is linearly
independent over `ℝ`. -/
theorem posDef_projectedGramMatrix_iff [Finite ν] (ρ : ν → E) :
    (W.projectedGramMatrix ρ).PosDef ↔ LinearIndependent ℝ (W.starProjection ∘ ρ) :=
  Matrix.posDef_gram_iff_linearIndependent

/-- Positive definiteness of `W.projectedGramMatrix ρ` under linear independence and
`Disjoint (span (range ρ)) Wᗮ`. -/
theorem posDef_projectedGramMatrix_of_disjoint_orthogonal [Finite ν] {ρ : ν → E}
    (hli : LinearIndependent ℝ ρ) (hdisj : Disjoint (Submodule.span ℝ (Set.range ρ)) Wᗮ) :
    (W.projectedGramMatrix ρ).PosDef := by
  rw [posDef_projectedGramMatrix_iff, linearIndependent_iff]
  intro f hf
  have hproj : W.starProjection (Finsupp.linearCombination ℝ ρ f) = 0 := by
    simpa [Finsupp.linearCombination_apply, map_finsuppSum, map_smul] using hf
  have hmem : Finsupp.linearCombination ℝ ρ f ∈ Submodule.span ℝ (Set.range ρ) := by
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact linearIndependent_iff.1 hli f
    (disjoint_def.1 hdisj _ hmem ((starProjection_apply_eq_zero_iff W).1 hproj))

/-- Positive definiteness of `W.projectedGramMatrix ρ` when `ρ` is linearly independent and
`0 < (span (range ρ)).subspaceInfSup W`. -/
theorem posDef_projectedGramMatrix_of_subspaceInfSup_pos [Finite ν] {ρ : ν → E}
    (hli : LinearIndependent ℝ ρ) (hβ : 0 < (Submodule.span ℝ (Set.range ρ)).subspaceInfSup W) :
    (W.projectedGramMatrix ρ).PosDef :=
  posDef_projectedGramMatrix_of_disjoint_orthogonal W hli
    (disjoint_orthogonal_of_subspaceInfSup_pos _ W hβ)

/-- Invertibility (`IsUnit`) of `W.projectedGramMatrix ρ` when `ρ` is linearly independent and
`0 < (span (range ρ)).subspaceInfSup W`. -/
theorem isUnit_projectedGramMatrix_of_subspaceInfSup_pos [Fintype ν] [DecidableEq ν] {ρ : ν → E}
    (hli : LinearIndependent ℝ ρ) (hβ : 0 < (Submodule.span ℝ (Set.range ρ)).subspaceInfSup W) :
    IsUnit (W.projectedGramMatrix ρ) :=
  (posDef_projectedGramMatrix_of_subspaceInfSup_pos W hli hβ).isUnit

end ProjectedGram

section PbdwProjection

variable {E ν : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (W : Submodule ℝ E) [W.HasOrthogonalProjection]

/-- The PBDW data-weak corrector `η(w, v) = P_W w - P_W v ∈ W`. -/
def pbdwCorrector (w v : E) : E := W.starProjection w - W.starProjection v

theorem pbdwCorrector_def (w v : E) :
    W.pbdwCorrector w v = W.starProjection w - W.starProjection v := rfl
@[simp, grind =] theorem pbdwCorrector_zero_left (v : E) :
    W.pbdwCorrector 0 v = -W.starProjection v := by simp [pbdwCorrector_def]
@[simp, grind =] theorem pbdwCorrector_zero_right (w : E) :
    W.pbdwCorrector w 0 = W.starProjection w := by simp [pbdwCorrector_def]
@[simp, grind =] theorem pbdwCorrector_self (w : E) :
    W.pbdwCorrector w w = 0 := by simp [pbdwCorrector_def]
@[simp, grind =] theorem pbdwCorrector_add (w₁ w₂ v₁ v₂ : E) :
    W.pbdwCorrector (w₁ + w₂) (v₁ + v₂) = W.pbdwCorrector w₁ v₁ + W.pbdwCorrector w₂ v₂ := by
  simp only [pbdwCorrector_def, map_add]; abel
@[simp, grind =] theorem pbdwCorrector_smul (a : ℝ) (w v : E) :
    W.pbdwCorrector (a • w) (a • v) = a • W.pbdwCorrector w v := by
  simp [pbdwCorrector_def, smul_sub]

/-- Every PBDW corrector lies in `W`. -/
theorem pbdwCorrector_mem (w v : E) : W.pbdwCorrector w v ∈ W :=
  W.sub_mem (W.starProjection_apply_mem w) (W.starProjection_apply_mem v)

variable [Fintype ν] [DecidableEq ν]

/-- The PBDW reduced-basis predictor
`v*(w) = ∑ j, ((G⁻¹ *ᵥ (i ↦ ⟪P_W w, P_W (ρ i)⟫_ℝ)) j) • ρ j` with `G = W.projectedGramMatrix ρ`. -/
def pbdwPredictor (ρ : ν → E) (w : E) : E :=
  ∑ j : ν,
    ((W.projectedGramMatrix ρ)⁻¹.mulVec
      (fun i ↦ ⟪W.starProjection w, W.starProjection (ρ i)⟫_ℝ)) j • ρ j

theorem pbdwPredictor_def (ρ : ν → E) (w : E) :
    W.pbdwPredictor ρ w =
      ∑ j : ν,
        ((W.projectedGramMatrix ρ)⁻¹.mulVec
          (fun i ↦ ⟪W.starProjection w, W.starProjection (ρ i)⟫_ℝ)) j • ρ j := rfl

/-- The optimal PBDW corrector `η*(w) = P_W w - P_W (v*(w))`. -/
def pbdwOptCorrector (ρ : ν → E) (w : E) : E := W.pbdwCorrector w (W.pbdwPredictor ρ w)

theorem pbdwOptCorrector_def (ρ : ν → E) (w : E) :
    W.pbdwOptCorrector ρ w = W.pbdwCorrector w (W.pbdwPredictor ρ w) := rfl

/-- The PBDW reconstructed state `u*(w) = v*(w) + η*(w)`. -/
def pbdwState (ρ : ν → E) (w : E) : E := W.pbdwPredictor ρ w + W.pbdwOptCorrector ρ w

theorem pbdwState_def (ρ : ν → E) (w : E) :
    W.pbdwState ρ w = W.pbdwPredictor ρ w + W.pbdwOptCorrector ρ w := rfl

@[simp, grind =] theorem pbdwPredictor_zero (ρ : ν → E) : W.pbdwPredictor ρ 0 = 0 := by
  simp [pbdwPredictor_def, show (fun _ : ν ↦ (0 : ℝ)) = 0 from rfl]
@[simp, grind =] theorem pbdwPredictor_add (ρ : ν → E) (w₁ w₂ : E) :
    W.pbdwPredictor ρ (w₁ + w₂) = W.pbdwPredictor ρ w₁ + W.pbdwPredictor ρ w₂ := by
  have hrhs : (fun i ↦ ⟪W.starProjection (w₁ + w₂), W.starProjection (ρ i)⟫_ℝ) =
      (fun i ↦ ⟪W.starProjection w₁, W.starProjection (ρ i)⟫_ℝ) +
        (fun i ↦ ⟪W.starProjection w₂, W.starProjection (ρ i)⟫_ℝ) := by
    ext i; simp [map_add, inner_add_left]
  simp only [pbdwPredictor_def, hrhs, Matrix.mulVec_add, Pi.add_apply, add_smul,
    Finset.sum_add_distrib]
@[simp, grind =] theorem pbdwPredictor_smul (ρ : ν → E) (a : ℝ) (w : E) :
    W.pbdwPredictor ρ (a • w) = a • W.pbdwPredictor ρ w := by
  have hrhs : (fun i ↦ ⟪W.starProjection (a • w), W.starProjection (ρ i)⟫_ℝ) =
      a • (fun i ↦ ⟪W.starProjection w, W.starProjection (ρ i)⟫_ℝ) := by
    ext i; simp [map_smul, inner_smul_left]
  simp only [pbdwPredictor_def, hrhs, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]
@[simp, grind =] theorem pbdwPredictor_starProjection (ρ : ν → E) (w : E) :
    W.pbdwPredictor ρ (W.starProjection w) = W.pbdwPredictor ρ w := by
  simp only [pbdwPredictor_def, starProjection_eq_self_iff.2 (W.starProjection_apply_mem w)]
@[simp, grind =] theorem pbdwOptCorrector_zero (ρ : ν → E) :
    W.pbdwOptCorrector ρ 0 = 0 := by simp [pbdwOptCorrector_def]
@[simp, grind =] theorem pbdwOptCorrector_add (ρ : ν → E) (w₁ w₂ : E) :
    W.pbdwOptCorrector ρ (w₁ + w₂) = W.pbdwOptCorrector ρ w₁ + W.pbdwOptCorrector ρ w₂ := by
  simp [pbdwOptCorrector_def]
@[simp, grind =] theorem pbdwOptCorrector_smul (ρ : ν → E) (a : ℝ) (w : E) :
    W.pbdwOptCorrector ρ (a • w) = a • W.pbdwOptCorrector ρ w := by simp [pbdwOptCorrector_def]
@[simp, grind =] theorem pbdwOptCorrector_starProjection (ρ : ν → E) (w : E) :
    W.pbdwOptCorrector ρ (W.starProjection w) = W.pbdwOptCorrector ρ w := by
  simp only [pbdwOptCorrector_def, pbdwCorrector_def, pbdwPredictor_starProjection,
    starProjection_eq_self_iff.2 (W.starProjection_apply_mem w)]
@[simp, grind =] theorem pbdwState_zero (ρ : ν → E) :
    W.pbdwState ρ 0 = 0 := by simp [pbdwState_def]
@[simp, grind =] theorem pbdwState_add (ρ : ν → E) (w₁ w₂ : E) :
    W.pbdwState ρ (w₁ + w₂) = W.pbdwState ρ w₁ + W.pbdwState ρ w₂ := by
  simp only [pbdwState_def, pbdwPredictor_add, pbdwOptCorrector_add]; abel
@[simp, grind =] theorem pbdwState_smul (ρ : ν → E) (a : ℝ) (w : E) :
    W.pbdwState ρ (a • w) = a • W.pbdwState ρ w := by
  simp only [pbdwState_def, pbdwPredictor_smul, pbdwOptCorrector_smul, smul_add]
@[simp, grind =] theorem pbdwState_starProjection (ρ : ν → E) (w : E) :
    W.pbdwState ρ (W.starProjection w) = W.pbdwState ρ w := by
  simp only [pbdwState_def, pbdwPredictor_starProjection, pbdwOptCorrector_starProjection]

/-- The PBDW predictor belongs to `Submodule.span ℝ (Set.range ρ)`. -/
theorem pbdwPredictor_mem (ρ : ν → E) (w : E) :
    W.pbdwPredictor ρ w ∈ Submodule.span ℝ (Set.range ρ) :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The optimal PBDW corrector belongs to `W`. -/
theorem pbdwOptCorrector_mem (ρ : ν → E) (w : E) : W.pbdwOptCorrector ρ w ∈ W :=
  W.pbdwCorrector_mem w _

/-- Exact observation interpolation: `P_W (pbdwState W ρ w) = P_W w`. -/
@[simp, grind =] theorem starProjection_pbdwState (ρ : ν → E) (w : E) :
    W.starProjection (W.pbdwState ρ w) = W.starProjection w := by
  rw [pbdwState_def, pbdwOptCorrector_def, pbdwCorrector_def, map_add, map_sub,
    starProjection_eq_self_iff.2 (W.starProjection_apply_mem w),
    starProjection_eq_self_iff.2 (W.starProjection_apply_mem _), add_sub_cancel]

/-- Idempotence of the PBDW reconstruction operator. -/
@[simp, grind =] theorem pbdwState_pbdwState (ρ : ν → E) (w : E) :
    W.pbdwState ρ (W.pbdwState ρ w) = W.pbdwState ρ w := by
  rw [← pbdwState_starProjection, starProjection_pbdwState, pbdwState_starProjection]

/-- Normal equations for the PBDW predictor against every basis vector `ρ i`. -/
theorem inner_starProjection_pbdwPredictor_basis {ρ : ν → E}
    (hG : IsUnit (W.projectedGramMatrix ρ)) (w : E) (i : ν) :
    ⟪W.starProjection (W.pbdwPredictor ρ w), W.starProjection (ρ i)⟫_ℝ =
      ⟪W.starProjection w, W.starProjection (ρ i)⟫_ℝ := by
  set G := W.projectedGramMatrix ρ
  set b : ν → ℝ := fun k ↦ ⟪W.starProjection w, W.starProjection (ρ k)⟫_ℝ
  rw [pbdwPredictor_def, map_sum, sum_inner]
  have hsum :
      (∑ j : ν, ⟪W.starProjection ((G⁻¹.mulVec b) j • ρ j), W.starProjection (ρ i)⟫_ℝ) =
        (G.mulVec (G⁻¹.mulVec b)) i := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_left, RCLike.conj_to_real, ← projectedGramMatrix_apply W ρ j i,
      (isSymm_projectedGramMatrix W ρ).apply i j, mul_comm]
  rw [hsum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).1 hG),
    Matrix.one_mulVec]

/-- Normal equations for the PBDW predictor on all of `span (range ρ)`. -/
theorem inner_starProjection_pbdwPredictor {ρ : ν → E} (hG : IsUnit (W.projectedGramMatrix ρ))
    (w : E) {v : E} (hv : v ∈ Submodule.span ℝ (Set.range ρ)) :
    ⟪W.starProjection (W.pbdwPredictor ρ w), W.starProjection v⟫_ℝ =
      ⟪W.starProjection w, W.starProjection v⟫_ℝ := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
    rw [map_add, inner_add_right, inner_add_right, hx, hy]) (fun _ _ _ hx ↦ by
    rw [map_smul, inner_smul_right, inner_smul_right, hx]) hv
  rintro _ ⟨i, rfl⟩; exact inner_starProjection_pbdwPredictor_basis W hG w i

/-- Orthogonality of the optimal PBDW corrector: `η*(w) ∈ W ⊓ (span (range ρ))ᗮ`. -/
theorem pbdwOptCorrector_mem_inf_orthogonal {ρ : ν → E} (hG : IsUnit (W.projectedGramMatrix ρ))
    (w : E) : W.pbdwOptCorrector ρ w ∈ W ⊓ (Submodule.span ℝ (Set.range ρ))ᗮ := by
  refine ⟨W.pbdwOptCorrector_mem ρ w, (mem_orthogonal _ _).2 fun v hv ↦ ?_⟩
  have hproj : ∀ x : E, ⟪v, W.starProjection x⟫_ℝ = ⟪W.starProjection x, W.starProjection v⟫_ℝ :=
    fun x ↦ calc
      ⟪v, W.starProjection x⟫_ℝ = ⟪W.starProjection x, v⟫_ℝ := real_inner_comm _ _
      _ = ⟪W.starProjection (W.starProjection x), v⟫_ℝ := by
        rw [starProjection_eq_self_iff.2 (W.starProjection_apply_mem x)]
      _ = ⟪W.starProjection x, W.starProjection v⟫_ℝ := inner_starProjection_left_eq_right W _ v
  rw [pbdwOptCorrector_def, pbdwCorrector_def, inner_sub_right, hproj, hproj,
    inner_starProjection_pbdwPredictor W hG w hv, sub_self]

/-- Direct-sum membership: `u*(w) ∈ span (range ρ) ⊔ (W ⊓ (span (range ρ))ᗮ)`. -/
theorem pbdwState_mem_sup_inf_orthogonal {ρ : ν → E} (hG : IsUnit (W.projectedGramMatrix ρ))
    (w : E) :
    W.pbdwState ρ w ∈
      Submodule.span ℝ (Set.range ρ) ⊔ (W ⊓ (Submodule.span ℝ (Set.range ρ))ᗮ) :=
  Submodule.add_mem_sup (W.pbdwPredictor_mem ρ w) (W.pbdwOptCorrector_mem_inf_orthogonal hG w)

private lemma disjoint_span_orthogonal_of_isUnit_projectedGramMatrix {ρ : ν → E}
    (hG : IsUnit (W.projectedGramMatrix ρ)) : Disjoint (Submodule.span ℝ (Set.range ρ)) Wᗮ := by
  have hli : LinearIndependent ℝ (W.starProjection ∘ ρ) :=
    (posDef_projectedGramMatrix_iff W ρ).1 <|
      (posSemidef_projectedGramMatrix W ρ).posDef_iff_det_ne_zero.2
        ((Matrix.isUnit_iff_isUnit_det _).1 hG).ne_zero
  refine disjoint_def.2 fun x hx hxW ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  have hproj0 : ∑ i : ν, c i • (W.starProjection ∘ ρ) i = 0 := by
    simpa [map_sum, map_smul] using (starProjection_apply_eq_zero_iff W).2 hxW
  simp [Fintype.linearIndependent_iff.1 hli c hproj0]

/-- Exactness of the PBDW predictor on `span (range ρ)`. -/
theorem pbdwPredictor_eq_self_of_mem {ρ : ν → E} (hG : IsUnit (W.projectedGramMatrix ρ))
    {u : E} (hu : u ∈ Submodule.span ℝ (Set.range ρ)) : W.pbdwPredictor ρ u = u := by
  have hdiff_proj : W.starProjection (W.pbdwPredictor ρ u - u) = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).1 <| by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_starProjection_pbdwPredictor W hG u (W.pbdwPredictor_mem ρ u),
        inner_starProjection_pbdwPredictor W hG u hu]
      linarith [real_inner_comm (W.starProjection (W.pbdwPredictor ρ u)) (W.starProjection u)]
  exact sub_eq_zero.1 <| disjoint_def.1
    (disjoint_span_orthogonal_of_isUnit_projectedGramMatrix W hG) _
    (Submodule.sub_mem _ (W.pbdwPredictor_mem ρ u) hu)
    ((starProjection_apply_eq_zero_iff W).1 hdiff_proj)

/-- Exactness of the PBDW state reconstruction on `span (range ρ)`. -/
theorem pbdwState_eq_self_of_mem {ρ : ν → E} (hG : IsUnit (W.projectedGramMatrix ρ))
    {u : E} (hu : u ∈ Submodule.span ℝ (Set.range ρ)) : W.pbdwState ρ u = u := by
  rw [pbdwState_def, pbdwOptCorrector_def, pbdwPredictor_eq_self_of_mem W hG hu,
    pbdwCorrector_self, add_zero]

/-- Exactness of the PBDW state reconstruction on `span (range ρ) ⊔ (W ⊓ (span (range ρ))ᗮ)`. -/
theorem pbdwState_eq_self_of_mem_sup_inf_orthogonal {ρ : ν → E}
    (hG : IsUnit (W.projectedGramMatrix ρ)) {z : E}
    (hz : z ∈ Submodule.span ℝ (Set.range ρ) ⊔ (W ⊓ (Submodule.span ℝ (Set.range ρ))ᗮ)) :
    W.pbdwState ρ z = z := by
  rcases mem_sup.1 hz with ⟨v, hv, η, ⟨hηW, hηO⟩, rfl⟩
  rw [pbdwState_add, pbdwState_eq_self_of_mem W hG hv]; congr 1
  have hpred : W.pbdwPredictor ρ η = 0 := by
    have hrhs : (fun i ↦ ⟪W.starProjection η, W.starProjection (ρ i)⟫_ℝ) = 0 := by
      ext i
      rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hηW,
        starProjection_eq_self_iff.2 hηW]
      exact inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hηO
    simp [pbdwPredictor_def, hrhs]
  rw [pbdwState_def, pbdwOptCorrector_def, hpred, pbdwCorrector_zero_right, zero_add,
    starProjection_eq_self_iff.2 hηW]

/-- Exact Pythagorean excess identity for coupled `(u, v)` PBDW feasibility. -/
theorem norm_sub_sq_eq_pbdwOptCorrector_add {ρ : ν → E} (hG : IsUnit (W.projectedGramMatrix ρ))
    {w u v : E} (hobs : W.starProjection u = W.starProjection w)
    (hv : v ∈ Submodule.span ℝ (Set.range ρ)) :
    ‖u - v‖ ^ 2 = ‖W.pbdwOptCorrector ρ w‖ ^ 2 + ‖W.starProjection (W.pbdwPredictor ρ w - v)‖ ^ 2 +
      ‖Wᗮ.starProjection (u - v)‖ ^ 2 := by
  have hpy := norm_sq_eq_add_norm_sq_starProjection (u - v) W
  have hsplit : W.starProjection (u - v) =
      W.pbdwOptCorrector ρ w + W.starProjection (W.pbdwPredictor ρ w - v) := by
    rw [pbdwOptCorrector_def, pbdwCorrector_def, map_sub, map_sub, hobs]; abel
  have hη := W.pbdwOptCorrector_mem_inf_orthogonal hG w
  have horth : ⟪W.pbdwOptCorrector ρ w, W.starProjection (W.pbdwPredictor ρ w - v)⟫_ℝ = 0 := by
    rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hη.1]
    exact inner_left_of_mem_orthogonal (Submodule.sub_mem _ (W.pbdwPredictor_mem ρ w) hv) hη.2
  have hW_sq : ‖W.starProjection (u - v)‖ ^ 2 =
      ‖W.pbdwOptCorrector ρ w‖ ^ 2 + ‖W.starProjection (W.pbdwPredictor ρ w - v)‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  linarith

/-- **Coupled `(u, v, η)` variational optimality**: `‖pbdwOptCorrector W ρ w‖ ≤ ‖u - v‖`. -/
theorem norm_pbdwOptCorrector_le {ρ : ν → E} (hG : IsUnit (W.projectedGramMatrix ρ))
    {w u v : E} (hobs : W.starProjection u = W.starProjection w)
    (hv : v ∈ Submodule.span ℝ (Set.range ρ)) : ‖W.pbdwOptCorrector ρ w‖ ≤ ‖u - v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    have hex := norm_sub_sq_eq_pbdwOptCorrector_add W hG hobs hv
    nlinarith [sq_nonneg ‖W.starProjection (W.pbdwPredictor ρ w - v)‖,
      sq_nonneg ‖Wᗮ.starProjection (u - v)‖]

/-- **Unique attainment in coupled `(u, v, η)` variational optimality**. -/
theorem eq_pbdwState_and_pbdwPredictor_iff_norm_eq {ρ : ν → E}
    (hG : IsUnit (W.projectedGramMatrix ρ)) {w u v : E}
    (hobs : W.starProjection u = W.starProjection w) (hv : v ∈ Submodule.span ℝ (Set.range ρ)) :
    ‖u - v‖ = ‖W.pbdwOptCorrector ρ w‖ ↔ u = W.pbdwState ρ w ∧ v = W.pbdwPredictor ρ w := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rw [pbdwState_def, add_sub_cancel_left]⟩
  have hex := norm_sub_sq_eq_pbdwOptCorrector_add W hG hobs hv; rw [heq] at hex
  have h1 : W.starProjection (W.pbdwPredictor ρ w - v) = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
    le_antisymm (by nlinarith [sq_nonneg ‖Wᗮ.starProjection (u - v)‖]) (sq_nonneg _)
  have h2 : Wᗮ.starProjection (u - v) = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
    le_antisymm (by nlinarith [sq_nonneg ‖W.starProjection (W.pbdwPredictor ρ w - v)‖])
      (sq_nonneg _)
  have hv_eq : v = W.pbdwPredictor ρ w := (sub_eq_zero.1 <| disjoint_def.1
    (disjoint_span_orthogonal_of_isUnit_projectedGramMatrix W hG) _
    (Submodule.sub_mem _ (W.pbdwPredictor_mem ρ w) hv)
    ((starProjection_apply_eq_zero_iff W).1 h1)).symm
  have huv_mem : u - v ∈ W := by
    rw [← orthogonal_orthogonal W]; exact (starProjection_apply_eq_zero_iff Wᗮ).1 h2
  have hsub : u - v = W.pbdwOptCorrector ρ w := by
    rw [← starProjection_eq_self_iff.2 huv_mem, map_sub, hobs, hv_eq,
      pbdwOptCorrector_def, pbdwCorrector_def]
  exact ⟨by rw [pbdwState_def, ← hv_eq, ← hsub, add_sub_cancel], hv_eq⟩

/-- **Unique minimum-orthogonal-norm characterization of `Submodule.pbdwState`**. -/
theorem eq_pbdwState_iff_min_orthogonal_norm {Vn : Submodule ℝ E} [Vn.HasOrthogonalProjection]
    {ρ : ν → E} (hspan : Submodule.span ℝ (Set.range ρ) = Vn)
    (hG : IsUnit (W.projectedGramMatrix ρ)) (u w : E) :
    u = W.pbdwState ρ w ↔
      W.starProjection u = W.starProjection w ∧
        ‖Vnᗮ.starProjection u‖ ≤ ‖Vnᗮ.starProjection (W.pbdwState ρ w)‖ := by
  subst hspan
  have hη_orth : (Submodule.span ℝ (Set.range ρ))ᗮ.starProjection (W.pbdwState ρ w) =
      W.pbdwOptCorrector ρ w := by
    rw [pbdwState_def, map_add, (starProjection_apply_eq_zero_iff _).2
      (le_orthogonal_orthogonal _ (W.pbdwPredictor_mem ρ w)), zero_add,
      starProjection_eq_self_iff.2 (W.pbdwOptCorrector_mem_inf_orthogonal hG w).2]
  refine ⟨by rintro rfl; exact ⟨W.starProjection_pbdwState ρ w, le_rfl⟩, fun ⟨hobs, hle⟩ ↦ ?_⟩
  rw [hη_orth, starProjection_orthogonal_val] at hle
  have hge := norm_pbdwOptCorrector_le W hG hobs
    ((Submodule.span ℝ (Set.range ρ)).starProjection_apply_mem u)
  exact ((eq_pbdwState_and_pbdwPredictor_iff_norm_eq W hG hobs
    ((Submodule.span ℝ (Set.range ρ)).starProjection_apply_mem u)).1 (le_antisymm hle hge)).1

private lemma subspaceInfSup_mul_norm_le_of_mem_sup_inf_orthogonal {V : Submodule ℝ E} {x : E}
    (hx : x ∈ V ⊔ (W ⊓ Vᗮ)) : V.subspaceInfSup W * ‖x‖ ≤ ‖W.starProjection x‖ := by
  rcases mem_sup.1 hx with ⟨v, hv, η, ⟨hηW, hηO⟩, rfl⟩
  have hvη : ⟪v, η⟫_ℝ = 0 := V.inner_right_of_mem_orthogonal hv hηO
  have hPvη : ⟪W.starProjection v, η⟫_ℝ = 0 := by
    rw [inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hηW]; exact hvη
  have hβ0 : 0 ≤ V.subspaceInfSup W := subspaceInfSup_nonneg V W
  have hβ2 : V.subspaceInfSup W ^ 2 ≤ 1 := by nlinarith [subspaceInfSup_le_one V W]
  have hβv : (V.subspaceInfSup W * ‖v‖) ^ 2 ≤ ‖W.starProjection v‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (subspaceInfSup_mul_norm_le V W hv) 2
  rw [mul_pow] at hβv
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, norm_add_sq_real, hvη, mul_zero, add_zero, map_add,
    starProjection_eq_self_iff.2 hηW, norm_add_sq_real, hPvη, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖η‖]

private lemma pbdw_oblique_error_bound {e x y : E} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (he : e = x - y) (hWe : W.starProjection e = 0) (hxy : ⟪x, y⟫_ℝ = 0)
    (hco : β * ‖x‖ ≤ ‖W.starProjection x‖) : ‖e‖ ≤ β⁻¹ * ‖y‖ := by
  have he_sq : ‖e‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [he, norm_sub_sq_real, hxy, mul_zero, sub_zero]
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero, zero_pow two_ne_zero, zero_add] at he_sq
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 he_sq]
    exact le_mul_of_one_le_left (norm_nonneg y) ((one_le_inv₀ hβ0).2 hβ1)
  have hWx_eq : W.starProjection x = W.starProjection y :=
    sub_eq_zero.1 (by rw [← map_sub, ← he, hWe])
  have hpy_x := norm_sq_eq_add_norm_sq_starProjection x W
  have hpy_y := norm_sq_eq_add_norm_sq_starProjection y W
  have hβx_sq : β ^ 2 * ‖x‖ ^ 2 ≤ ‖W.starProjection x‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hco 2
  have hWpx_sq : ‖Wᗮ.starProjection x‖ ^ 2 ≤ (1 - β ^ 2) * ‖x‖ ^ 2 := by linarith
  have hinner_split :
      ‖W.starProjection x‖ ^ 2 + ⟪Wᗮ.starProjection x, Wᗮ.starProjection y⟫_ℝ = 0 := by
    have hsplit : ∀ z : E, z = W.starProjection z + Wᗮ.starProjection z := fun z ↦ by
      rw [starProjection_orthogonal_val, add_sub_cancel]
    have h0 : ⟪W.starProjection x + Wᗮ.starProjection x,
        W.starProjection y + Wᗮ.starProjection y⟫_ℝ = 0 := by rwa [← hsplit x, ← hsplit y]
    rw [inner_add_left, inner_add_right, inner_add_right,
      W.inner_right_of_mem_orthogonal (W.starProjection_apply_mem x)
        (Wᗮ.starProjection_apply_mem y),
      W.inner_left_of_mem_orthogonal (W.starProjection_apply_mem y)
        (Wᗮ.starProjection_apply_mem x),
      add_zero, zero_add, ← hWx_eq, real_inner_self_eq_norm_sq] at h0
    exact h0
  have hcs_sq :
      ‖W.starProjection x‖ ^ 4 ≤ ‖Wᗮ.starProjection x‖ ^ 2 * ‖Wᗮ.starProjection y‖ ^ 2 := by
    have hcs : ‖W.starProjection x‖ ^ 2 ≤ ‖Wᗮ.starProjection x‖ * ‖Wᗮ.starProjection y‖ :=
      (show ‖W.starProjection x‖ ^ 2 = -⟪Wᗮ.starProjection x, Wᗮ.starProjection y⟫_ℝ by linarith) ▸
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have := pow_le_pow_left₀ (sq_nonneg _) hcs 2; rwa [← pow_mul, mul_pow] at this
  have hmul : β ^ 2 * ‖x‖ ^ 2 * ‖W.starProjection x‖ ^ 2 ≤
      (1 - β ^ 2) * ‖x‖ ^ 2 * ‖Wᗮ.starProjection y‖ ^ 2 := by
    calc β ^ 2 * ‖x‖ ^ 2 * ‖W.starProjection x‖ ^ 2
        ≤ ‖W.starProjection x‖ ^ 4 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; gcongr
      _ ≤ (1 - β ^ 2) * ‖x‖ ^ 2 * ‖Wᗮ.starProjection y‖ ^ 2 := hcs_sq.trans (by gcongr)
  have hcancel : β ^ 2 * ‖W.starProjection x‖ ^ 2 ≤ (1 - β ^ 2) * ‖Wᗮ.starProjection y‖ ^ 2 :=
    le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hx0))
  have hWx_le_y : ‖W.starProjection x‖ ^ 2 ≤ (1 - β ^ 2) * ‖y‖ ^ 2 := by
    rw [hWx_eq] at hcancel ⊢; nlinarith
  rw [← div_eq_inv_mul, le_div_iff₀' hβ0]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1
    (by rw [mul_pow, he_sq]; nlinarith)

/-- **Sharp a priori error bound (BCDDPW 2017)**:
`‖pbdwState W ρ w - u‖ ≤ (Vn.subspaceInfSup W)⁻¹ * ‖P_{Vnᗮ} u‖`. -/
theorem norm_pbdwState_sub_le {Vn : Submodule ℝ E} [Vn.HasOrthogonalProjection] {ρ : ν → E}
    (hspan : Submodule.span ℝ (Set.range ρ) = Vn) (hG : IsUnit (W.projectedGramMatrix ρ))
    (hβ : 0 < Vn.subspaceInfSup W) {w u : E} (hobs : W.starProjection w = W.starProjection u) :
    ‖W.pbdwState ρ w - u‖ ≤ (Vn.subspaceInfSup W)⁻¹ * ‖Vnᗮ.starProjection u‖ := by
  subst hspan
  set V := Submodule.span ℝ (Set.range ρ)
  set x := W.pbdwPredictor ρ w - V.starProjection u
  set y := Vᗮ.starProjection u - W.pbdwOptCorrector ρ w
  have hxV : x ∈ V := V.sub_mem (W.pbdwPredictor_mem ρ w) (V.starProjection_apply_mem u)
  have hη := W.pbdwOptCorrector_mem_inf_orthogonal hG w
  have he : W.pbdwState ρ w - u = x - y := by
    rw [pbdwState_def]
    conv_lhs => rw [← add_sub_cancel (V.starProjection u) u, ← starProjection_orthogonal_val]
    simp only [x, y]; abel
  have hWe : W.starProjection (W.pbdwState ρ w - u) = 0 := by
    rw [map_sub, starProjection_pbdwState, hobs, sub_self]
  have hstep := pbdw_oblique_error_bound W hβ (subspaceInfSup_le_one V W) he hWe
    (V.inner_right_of_mem_orthogonal hxV (Vᗮ.sub_mem (Vᗮ.starProjection_apply_mem u) hη.2))
    (subspaceInfSup_mul_norm_le V W hxV)
  have hηy : ⟪W.pbdwOptCorrector ρ w, y⟫_ℝ = 0 := by
    rw [show y = -(W.pbdwState ρ w - u) + x by rw [he]; abel, inner_add_right, inner_neg_right,
      V.inner_left_of_mem_orthogonal hxV hη.2, add_zero, neg_eq_zero,
      ← starProjection_eq_self_iff.2 hη.1, inner_starProjection_left_eq_right, hWe,
      inner_zero_right]
  have hy_le : ‖y‖ ≤ ‖Vᗮ.starProjection u‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    have : ‖Vᗮ.starProjection u‖ ^ 2 = ‖W.pbdwOptCorrector ρ w‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [show Vᗮ.starProjection u = W.pbdwOptCorrector ρ w + y by simp [y],
        norm_add_sq_real, hηy, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖W.pbdwOptCorrector ρ w‖]
  exact hstep.trans (mul_le_mul_of_nonneg_left hy_le (inv_nonneg.2 hβ.le))

/-- **Refined BCDDPW a priori error bound onto `Vn ⊔ (W ⊓ Vnᗮ)`**. -/
theorem norm_pbdwState_sub_le_sup_inf_orthogonal {Vn : Submodule ℝ E}
    [(Vn ⊔ (W ⊓ Vnᗮ)).HasOrthogonalProjection] {ρ : ν → E}
    (hspan : Submodule.span ℝ (Set.range ρ) = Vn) (hG : IsUnit (W.projectedGramMatrix ρ))
    (hβ : 0 < Vn.subspaceInfSup W) {w u : E} (hobs : W.starProjection w = W.starProjection u) :
    ‖W.pbdwState ρ w - u‖ ≤
      (Vn.subspaceInfSup W)⁻¹ * ‖(Vn ⊔ (W ⊓ Vnᗮ))ᗮ.starProjection u‖ := by
  subst hspan
  set V := Submodule.span ℝ (Set.range ρ); set S := V ⊔ (W ⊓ Vᗮ)
  set x := W.pbdwState ρ w - S.starProjection u
  have hxS : x ∈ S :=
    S.sub_mem (W.pbdwState_mem_sup_inf_orthogonal hG w) (S.starProjection_apply_mem u)
  have he : W.pbdwState ρ w - u = x - Sᗮ.starProjection u := by
    conv_lhs => rw [← add_sub_cancel (S.starProjection u) u, ← starProjection_orthogonal_val]
    simp only [x]; abel
  have hWe : W.starProjection (W.pbdwState ρ w - u) = 0 := by
    rw [map_sub, starProjection_pbdwState, hobs, sub_self]
  exact pbdw_oblique_error_bound W hβ (subspaceInfSup_le_one V W) he hWe
    (S.inner_right_of_mem_orthogonal hxS (Sᗮ.starProjection_apply_mem u))
    (subspaceInfSup_mul_norm_le_of_mem_sup_inf_orthogonal W hxS)

/-- Operator stability of the PBDW predictor: `‖pbdwPredictor W ρ w‖ ≤ β(Vn, W)⁻¹ * ‖P_W w‖`. -/
theorem norm_pbdwPredictor_le {Vn : Submodule ℝ E} {ρ : ν → E}
    (hspan : Submodule.span ℝ (Set.range ρ) = Vn) (hG : IsUnit (W.projectedGramMatrix ρ))
    (hβ : 0 < Vn.subspaceInfSup W) (w : E) :
    ‖W.pbdwPredictor ρ w‖ ≤ (Vn.subspaceInfSup W)⁻¹ * ‖W.starProjection w‖ := by
  subst hspan
  have hnorm_le : ‖W.starProjection (W.pbdwPredictor ρ w)‖ ≤ ‖W.starProjection w‖ := by
    have hsq : ‖W.starProjection (W.pbdwPredictor ρ w)‖ ^ 2 ≤
        ‖W.starProjection w‖ * ‖W.starProjection (W.pbdwPredictor ρ w)‖ := by
      rw [← real_inner_self_eq_norm_sq,
        inner_starProjection_pbdwPredictor W hG w (W.pbdwPredictor_mem ρ w)]
      exact real_inner_le_norm _ _
    by_cases h0 : ‖W.starProjection (W.pbdwPredictor ρ w)‖ = 0
    · rw [h0]; exact norm_nonneg _
    · nlinarith [lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)]
  rw [← div_eq_inv_mul, le_div_iff₀' hβ]
  exact (subspaceInfSup_mul_norm_le _ W (W.pbdwPredictor_mem ρ w)).trans hnorm_le

/-- Operator stability of the PBDW state reconstruction:
`‖pbdwState W ρ w‖ ≤ β(Vn, W)⁻¹ * ‖P_W w‖`. -/
theorem norm_pbdwState_le {Vn : Submodule ℝ E} {ρ : ν → E}
    (hspan : Submodule.span ℝ (Set.range ρ) = Vn) (hG : IsUnit (W.projectedGramMatrix ρ))
    (hβ : 0 < Vn.subspaceInfSup W) (w : E) :
    ‖W.pbdwState ρ w‖ ≤ (Vn.subspaceInfSup W)⁻¹ * ‖W.starProjection w‖ := by
  subst hspan
  have hco := subspaceInfSup_mul_norm_le_of_mem_sup_inf_orthogonal W
    (W.pbdwState_mem_sup_inf_orthogonal hG w)
  rw [starProjection_pbdwState] at hco
  rw [← div_eq_inv_mul, le_div_iff₀' hβ]; exact hco

end PbdwProjection

end Submodule

/-! ### $M$-weighted mass-matrix filtering algebra -/

namespace Matrix

section MassInnerAndProjector

variable {ι ν μ : Type*} [Fintype ι]

/-- The $M$-weighted bilinear inner product `x ⬝ᵥ (M *ᵥ y)` on `ι → ℝ`. -/
def massInner (M : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ := dotProduct x (M.mulVec y)

theorem massInner_def (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    massInner M x y = dotProduct x (M.mulVec y) := rfl
@[simp, grind =] theorem massInner_zero_left (M : Matrix ι ι ℝ) (y : ι → ℝ) :
    massInner M 0 y = 0 := by simp [massInner_def]
@[simp, grind =] theorem massInner_zero_right (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    massInner M x 0 = 0 := by simp [massInner_def]
@[simp, grind =] theorem massInner_add_left (M : Matrix ι ι ℝ) (x₁ x₂ y : ι → ℝ) :
    massInner M (x₁ + x₂) y = massInner M x₁ y + massInner M x₂ y := by
  simp [massInner_def, add_dotProduct]
@[simp, grind =] theorem massInner_add_right (M : Matrix ι ι ℝ) (x y₁ y₂ : ι → ℝ) :
    massInner M x (y₁ + y₂) = massInner M x y₁ + massInner M x y₂ := by
  simp [massInner_def, mulVec_add, dotProduct_add]
@[simp, grind =] theorem massInner_smul_left (M : Matrix ι ι ℝ) (a : ℝ) (x y : ι → ℝ) :
    massInner M (a • x) y = a * massInner M x y := by simp [massInner_def]
@[simp, grind =] theorem massInner_smul_right (M : Matrix ι ι ℝ) (a : ℝ) (x y : ι → ℝ) :
    massInner M x (a • y) = a * massInner M x y := by simp [massInner_def, mulVec_smul]
@[simp, grind =] theorem massInner_one [DecidableEq ι] (x y : ι → ℝ) :
    massInner (1 : Matrix ι ι ℝ) x y = dotProduct x y := by simp [massInner_def]

/-- Symmetry of `Matrix.massInner` when `M.IsSymm`. -/
theorem massInner_comm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : ι → ℝ) :
    massInner M x y = massInner M y x := by
  rw [massInner_def, massInner_def, dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

/-- Nonnegativity of `Matrix.massInner M x x` when `M.PosSemidef`. -/
theorem massInner_self_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : ι → ℝ) :
    0 ≤ massInner M x x := by simpa [massInner_def] using hM.dotProduct_mulVec_nonneg x

/-- Strict positivity of `Matrix.massInner M x x` when `M.PosDef` and `x ≠ 0`. -/
theorem massInner_self_pos {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < massInner M x x := by simpa [massInner_def] using hM.dotProduct_mulVec_pos hx

/-- Definiteness of `Matrix.massInner M x x` when `M.PosDef`. -/
theorem massInner_self_eq_zero_iff {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : ι → ℝ} :
    massInner M x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact (massInner_self_pos hM hx).ne' h, fun h ↦ by simp [h]⟩

/-- Predicate asserting $M$-orthonormality of the columns of `B`: `Bᵀ * M * B = 1`. -/
def IsMassOrthonormal [DecidableEq ν] (M : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) : Prop :=
  Bᵀ * M * B = 1

@[simp, grind =] theorem isMassOrthonormal_iff [DecidableEq ν] (M : Matrix ι ι ℝ)
    (B : Matrix ι ν ℝ) : IsMassOrthonormal M B ↔ Bᵀ * M * B = 1 := Iff.rfl

/-- The $M$-weighted cross-Gramian `G = 𝒲ᵀ * M * Φ`. -/
def massCrossGram (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ) : Matrix μ ν ℝ :=
  𝒲ᵀ * M * Φ

theorem massCrossGram_def (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ) :
    massCrossGram M 𝒲 Φ = 𝒲ᵀ * M * Φ := rfl

/-- Transpose of the cross-Gramian when `M.IsSymm`: `(𝒲ᵀ * M * Φ)ᵀ = Φᵀ * M * 𝒲`. -/
theorem transpose_massCrossGram {M : Matrix ι ι ℝ} (hM : M.IsSymm) (𝒲 : Matrix ι μ ℝ)
    (Φ : Matrix ι ν ℝ) : (massCrossGram M 𝒲 Φ)ᵀ = Φᵀ * M * 𝒲 := by
  rw [massCrossGram_def, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]

section MassProjector

variable [Fintype ν]

/-- The $M$-orthogonal coordinate projector `B * Bᵀ * M`. -/
def massProjector (M : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) : Matrix ι ι ℝ := B * Bᵀ * M

theorem massProjector_def (M : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) :
    massProjector M B = B * Bᵀ * M := rfl

/-- An $M$-orthonormal matrix preserves Euclidean `dotProduct` into `Matrix.massInner`. -/
theorem IsMassOrthonormal.massInner_mulVec [DecidableEq ν] {M : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hB : IsMassOrthonormal M B) (x y : ν → ℝ) :
    massInner M (B.mulVec x) (B.mulVec y) = dotProduct x y := by
  rw [massInner_def, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
    mulVec_mulVec, (isMassOrthonormal_iff M B).1 hB, one_mulVec]

/-- An $M$-orthonormal matrix has injective `mulVec`. -/
theorem IsMassOrthonormal.mulVec_injective [DecidableEq ν] {M : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hB : IsMassOrthonormal M B) : Function.Injective B.mulVec := fun _ _ hxy ↦ by
  simpa only [mulVec_mulVec, (isMassOrthonormal_iff M B).1 hB, one_mulVec] using
    congrArg (Bᵀ * M).mulVec hxy

/-- Idempotence of `Matrix.massProjector` for an $M$-orthonormal basis matrix `B`. -/
theorem massProjector_mul_self [DecidableEq ν] {M : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hB : IsMassOrthonormal M B) :
    massProjector M B * massProjector M B = massProjector M B := by
  rw [massProjector_def, show B * Bᵀ * M * (B * Bᵀ * M) = B * (Bᵀ * M * B) * Bᵀ * M by
    simp only [Matrix.mul_assoc], (isMassOrthonormal_iff M B).1 hB, Matrix.mul_one]

/-- Idempotence of the complementary projector `1 - massProjector M B`. -/
theorem one_sub_massProjector_mul_self [DecidableEq ι] [DecidableEq ν] {M : Matrix ι ι ℝ}
    {B : Matrix ι ν ℝ} (hB : IsMassOrthonormal M B) :
    (1 - massProjector M B) * (1 - massProjector M B) = 1 - massProjector M B := by
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    massProjector_mul_self hB, sub_self, sub_zero]

/-- $M$-symmetry of `Matrix.massProjector`: `(B * Bᵀ * M)ᵀ * M = M * (B * Bᵀ * M)`. -/
theorem transpose_massProjector_mul {M : Matrix ι ι ℝ} (hM : M.IsSymm) (B : Matrix ι ν ℝ) :
    (massProjector M B)ᵀ * M = M * massProjector M B := by
  rw [massProjector_def, transpose_mul, transpose_mul, transpose_transpose, hM.eq]
  simp only [Matrix.mul_assoc]

/-- $M$-symmetry of `1 - massProjector M B`. -/
theorem transpose_one_sub_massProjector_mul [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (B : Matrix ι ν ℝ) : (1 - massProjector M B)ᵀ * M = M * (1 - massProjector M B) := by
  rw [transpose_sub, transpose_one, sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one,
    transpose_massProjector_mul hM B]

/-- $M$-self-adjointness of `massProjector M B` inside `Matrix.massInner`. -/
theorem massInner_massProjector_left {M : Matrix ι ι ℝ} (hM : M.IsSymm) (B : Matrix ι ν ℝ)
    (x y : ι → ℝ) :
    massInner M ((massProjector M B).mulVec x) y =
      massInner M x ((massProjector M B).mulVec y) := by
  rw [massInner_def, massInner_def, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
    transpose_massProjector_mul hM B, ← dotProduct_mulVec, mulVec_mulVec]

/-- $M$-orthogonality between `massProjector M B` and `1 - massProjector M B`. -/
theorem massInner_massProjector_one_sub [DecidableEq ι] [DecidableEq ν] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {B : Matrix ι ν ℝ} (hB : IsMassOrthonormal M B) (x y : ι → ℝ) :
    massInner M ((massProjector M B).mulVec x) ((1 - massProjector M B).mulVec y) = 0 := by
  rw [massInner_massProjector_left hM B, mulVec_mulVec, mul_sub, Matrix.mul_one,
    massProjector_mul_self hB, sub_self, zero_mulVec, massInner_zero_right]

/-- Quadratic-form idempotence of `1 - massProjector M B` in the $M$-inner product. -/
theorem massInner_one_sub_massProjector_self [DecidableEq ι] [DecidableEq ν] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {B : Matrix ι ν ℝ} (hB : IsMassOrthonormal M B) (x : ι → ℝ) :
    massInner M ((1 - massProjector M B).mulVec x) ((1 - massProjector M B).mulVec x) =
      massInner M x ((1 - massProjector M B).mulVec x) := by
  set Q := 1 - massProjector M B
  rw [massInner_def, dotProduct_mulVec]; nth_rw 1 [← vecMul_transpose]
  rw [vecMul_vecMul, transpose_one_sub_massProjector_mul hM B, ← dotProduct_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, one_sub_massProjector_mul_self hB, ← mulVec_mulVec, massInner_def]

/-- Action of `massProjector M B` on columns of `B`. -/
theorem massProjector_mulVec_of_col [DecidableEq ν] {M : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hB : IsMassOrthonormal M B) (c : ν → ℝ) :
    (massProjector M B).mulVec (B.mulVec c) = B.mulVec c := by
  rw [massProjector_def, mulVec_mulVec, show B * Bᵀ * M * B = B * (Bᵀ * M * B) by
    simp only [Matrix.mul_assoc], (isMassOrthonormal_iff M B).1 hB, Matrix.mul_one]

/-- `1 - massProjector M B` annihilates the column space of `B`. -/
theorem one_sub_massProjector_mulVec_of_col [DecidableEq ι] [DecidableEq ν] {M : Matrix ι ι ℝ}
    {B : Matrix ι ν ℝ} (hB : IsMassOrthonormal M B) (c : ν → ℝ) :
    (1 - massProjector M B).mulVec (B.mulVec c) = 0 := by
  rw [sub_mulVec, one_mulVec, massProjector_mulVec_of_col hB c, sub_self]

end MassProjector

end MassInnerAndProjector

section MassLagrangian

variable {ι ν μ : Type*} [Fintype ι] [Fintype ν] [Fintype μ]

/-- The discrete $M$-weighted PBDW Lagrangian
`ℒ(u, λ) = massInner M u ((1 - Φ * Φᵀ * M) *ᵥ u) - λ ⬝ᵥ ((𝒲ᵀ * M) *ᵥ u - l)`. -/
def pbdwMassLagrangian [DecidableEq ι] (M : Matrix ι ι ℝ) (Φ : Matrix ι ν ℝ) (𝒲 : Matrix ι μ ℝ)
    (l : μ → ℝ) (u : ι → ℝ) (lam : μ → ℝ) : ℝ :=
  massInner M u ((1 - massProjector M Φ).mulVec u) - dotProduct lam ((𝒲ᵀ * M).mulVec u - l)

theorem pbdwMassLagrangian_def [DecidableEq ι] (M : Matrix ι ι ℝ) (Φ : Matrix ι ν ℝ)
    (𝒲 : Matrix ι μ ℝ) (l : μ → ℝ) (u : ι → ℝ) (lam : μ → ℝ) :
    pbdwMassLagrangian M Φ 𝒲 l u lam =
      massInner M u ((1 - massProjector M Φ).mulVec u) -
        dotProduct lam ((𝒲ᵀ * M).mulVec u - l) := rfl

end MassLagrangian

section MassFilter

variable {ι ν μ : Type*} [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype μ]

/-- The PBDW mass-matrix filter reduced-basis coefficients `(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ l)`. -/
def massFilterCoeff (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ) (l : μ → ℝ) :
    ν → ℝ :=
  ((massCrossGram M 𝒲 Φ)ᵀ * massCrossGram M 𝒲 Φ)⁻¹.mulVec ((massCrossGram M 𝒲 Φ)ᵀ.mulVec l)

theorem massFilterCoeff_def (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ) (l : μ → ℝ) :
    massFilterCoeff M 𝒲 Φ l =
      ((massCrossGram M 𝒲 Φ)ᵀ * massCrossGram M 𝒲 Φ)⁻¹.mulVec
        ((massCrossGram M 𝒲 Φ)ᵀ.mulVec l) := rfl

/-- The mass-matrix filter predictor `v* = Φ *ᵥ c*`. -/
def massFilterPredictor (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ) (l : μ → ℝ) :
    ι → ℝ := Φ.mulVec (massFilterCoeff M 𝒲 Φ l)

theorem massFilterPredictor_def (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ)
    (l : μ → ℝ) : massFilterPredictor M 𝒲 Φ l = Φ.mulVec (massFilterCoeff M 𝒲 Φ l) := rfl

/-- The mass-matrix filter data-weak corrector `η* = 𝒲 *ᵥ l - (𝒲 * 𝒲ᵀ * M) *ᵥ v*`. -/
def massFilterCorrector (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ) (l : μ → ℝ) :
    ι → ℝ := 𝒲.mulVec l - (massProjector M 𝒲).mulVec (massFilterPredictor M 𝒲 Φ l)

theorem massFilterCorrector_def (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ)
    (l : μ → ℝ) :
    massFilterCorrector M 𝒲 Φ l =
      𝒲.mulVec l - (massProjector M 𝒲).mulVec (massFilterPredictor M 𝒲 Φ l) := rfl

/-- The mass-matrix filter Lagrange multiplier `λ* = l - G *ᵥ c*`. -/
def massFilterMultiplier (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ) (l : μ → ℝ) :
    μ → ℝ := l - (massCrossGram M 𝒲 Φ).mulVec (massFilterCoeff M 𝒲 Φ l)

theorem massFilterMultiplier_def (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ)
    (l : μ → ℝ) :
    massFilterMultiplier M 𝒲 Φ l =
      l - (massCrossGram M 𝒲 Φ).mulVec (massFilterCoeff M 𝒲 Φ l) := rfl

/-- The mass-matrix filter reconstructed state `u* = v* + η*`. -/
def massFilterState (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ) (l : μ → ℝ) :
    ι → ℝ := massFilterPredictor M 𝒲 Φ l + massFilterCorrector M 𝒲 Φ l

theorem massFilterState_def (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ) (Φ : Matrix ι ν ℝ) (l : μ → ℝ) :
    massFilterState M 𝒲 Φ l = massFilterPredictor M 𝒲 Φ l + massFilterCorrector M 𝒲 Φ l := rfl

/-- Quadratic-form rewrite of `pbdwMassLagrangian` when `M.IsSymm` and `IsMassOrthonormal M Φ`. -/
theorem pbdwMassLagrangian_eq_massInner_one_sub [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {Φ : Matrix ι ν ℝ} (hΦ : IsMassOrthonormal M Φ) (𝒲 : Matrix ι μ ℝ) (l : μ → ℝ) (u : ι → ℝ)
    (lam : μ → ℝ) :
    pbdwMassLagrangian M Φ 𝒲 l u lam =
      massInner M ((1 - massProjector M Φ).mulVec u) ((1 - massProjector M Φ).mulVec u) -
        dotProduct lam ((𝒲ᵀ * M).mulVec u - l) := by
  rw [pbdwMassLagrangian_def, massInner_one_sub_massProjector_self hM hΦ u]

/-- The corrector equals the observation synthesis of the multiplier: `η* = 𝒲 *ᵥ λ*`. -/
theorem massFilterCorrector_eq_mulVec_massFilterMultiplier (M : Matrix ι ι ℝ) (𝒲 : Matrix ι μ ℝ)
    (Φ : Matrix ι ν ℝ) (l : μ → ℝ) :
    massFilterCorrector M 𝒲 Φ l = 𝒲.mulVec (massFilterMultiplier M 𝒲 Φ l) := by
  rw [massFilterCorrector_def, massFilterPredictor_def, massFilterMultiplier_def, mulVec_sub,
    massProjector_def, mulVec_mulVec, mulVec_mulVec, massCrossGram_def]
  simp only [Matrix.mul_assoc]

/-- Exact normal equations `(Gᵀ * G) *ᵥ c* = Gᵀ *ᵥ l` when `Gᵀ * G` is invertible. -/
theorem massCrossGram_transpose_mul_massFilterCoeff {M : Matrix ι ι ℝ} {𝒲 : Matrix ι μ ℝ}
    {Φ : Matrix ι ν ℝ} (hG : IsUnit ((massCrossGram M 𝒲 Φ)ᵀ * massCrossGram M 𝒲 Φ)) (l : μ → ℝ) :
    ((massCrossGram M 𝒲 Φ)ᵀ * massCrossGram M 𝒲 Φ).mulVec (massFilterCoeff M 𝒲 Φ l) =
      (massCrossGram M 𝒲 Φ)ᵀ.mulVec l := by
  rw [massFilterCoeff_def, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hG), one_mulVec]

/-- Exact observation constraint `(𝒲ᵀ * M) *ᵥ u* = l` whenever `𝒲` is $M$-orthonormal. -/
theorem observation_mulVec_massFilterState [DecidableEq μ] {M : Matrix ι ι ℝ} {𝒲 : Matrix ι μ ℝ}
    (h𝒲 : IsMassOrthonormal M 𝒲) (Φ : Matrix ι ν ℝ) (l : μ → ℝ) :
    (𝒲ᵀ * M).mulVec (massFilterState M 𝒲 Φ l) = l := by
  rw [massFilterState_def, massFilterPredictor_def,
    massFilterCorrector_eq_mulVec_massFilterMultiplier, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    (isMassOrthonormal_iff M 𝒲).1 h𝒲, one_mulVec, massFilterMultiplier_def, massCrossGram_def,
    add_sub_cancel]

/-- Cross-Gramian orthogonality of the multiplier: `Gᵀ *ᵥ λ* = 0`. -/
theorem transpose_massCrossGram_mulVec_massFilterMultiplier {M : Matrix ι ι ℝ} {𝒲 : Matrix ι μ ℝ}
    {Φ : Matrix ι ν ℝ} (hG : IsUnit ((massCrossGram M 𝒲 Φ)ᵀ * massCrossGram M 𝒲 Φ)) (l : μ → ℝ) :
    (massCrossGram M 𝒲 Φ)ᵀ.mulVec (massFilterMultiplier M 𝒲 Φ l) = 0 := by
  rw [massFilterMultiplier_def, mulVec_sub, mulVec_mulVec,
    massCrossGram_transpose_mul_massFilterCoeff hG l, sub_self]

/-- Euler–Lagrange residual identity: `(1 - Φ * Φᵀ * M) *ᵥ u* = 𝒲 *ᵥ λ*`. -/
theorem one_sub_massProjector_mulVec_massFilterState [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {Φ : Matrix ι ν ℝ} (hΦ : IsMassOrthonormal M Φ) (𝒲 : Matrix ι μ ℝ)
    (l : μ → ℝ) (hG : IsUnit ((massCrossGram M 𝒲 Φ)ᵀ * massCrossGram M 𝒲 Φ)) :
    (1 - massProjector M Φ).mulVec (massFilterState M 𝒲 Φ l) =
      𝒲.mulVec (massFilterMultiplier M 𝒲 Φ l) := by
  rw [massFilterState_def, massFilterPredictor_def,
    massFilterCorrector_eq_mulVec_massFilterMultiplier, mulVec_add,
    one_sub_massProjector_mulVec_of_col hΦ, zero_add, sub_mulVec, one_mulVec, massProjector_def,
    mulVec_mulVec, show Φ * Φᵀ * M * 𝒲 = Φ * (Φᵀ * M * 𝒲) by simp only [Matrix.mul_assoc],
    ← mulVec_mulVec, ← transpose_massCrossGram hM 𝒲 Φ,
    transpose_massCrossGram_mulVec_massFilterMultiplier hG l, mulVec_zero, sub_zero]

/-- **Exact quadratic optimality characterization of `Matrix.massFilterState`**. -/
theorem eq_massFilterState_iff_of_posDef [DecidableEq ι] [DecidableEq μ] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {Φ : Matrix ι ν ℝ} (hΦ : IsMassOrthonormal M Φ) {𝒲 : Matrix ι μ ℝ}
    (h𝒲 : IsMassOrthonormal M 𝒲) (l : μ → ℝ)
    (hG : IsUnit ((massCrossGram M 𝒲 Φ)ᵀ * massCrossGram M 𝒲 Φ)) (u : ι → ℝ) :
    u = massFilterState M 𝒲 Φ l ↔
      (𝒲ᵀ * M).mulVec u = l ∧
        massInner M ((1 - massProjector M Φ).mulVec u) ((1 - massProjector M Φ).mulVec u) ≤
          massInner M ((1 - massProjector M Φ).mulVec (massFilterState M 𝒲 Φ l))
            ((1 - massProjector M Φ).mulVec (massFilterState M 𝒲 Φ l)) := by
  have hMs : M.IsSymm := isHermitian_iff_isSymm.1 hM.isHermitian
  set uStar := massFilterState M 𝒲 Φ l; set lamStar := massFilterMultiplier M 𝒲 Φ l
  set Q := 1 - massProjector M Φ
  refine ⟨by rintro rfl; exact ⟨observation_mulVec_massFilterState h𝒲 Φ l, le_rfl⟩,
    fun ⟨hobs, hle⟩ ↦ ?_⟩
  set d := u - uStar
  have hobs_d : (𝒲ᵀ * M).mulVec d = 0 := by
    rw [mulVec_sub, hobs, observation_mulVec_massFilterState h𝒲 Φ l, sub_self]
  have hcross : massInner M (Q.mulVec uStar) (Q.mulVec d) = 0 := by
    have hQMQ : Qᵀ * (M * Q) = M * Q := by
      rw [← Matrix.mul_assoc, transpose_one_sub_massProjector_mul hMs Φ, Matrix.mul_assoc,
        one_sub_massProjector_mul_self hΦ]
    calc
      massInner M (Q.mulVec uStar) (Q.mulVec d)
        = dotProduct (uStar ᵥ* (Qᵀ * (M * Q))) d := by
          rw [massInner_def, mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul]
      _ = dotProduct ((Q.mulVec uStar) ᵥ* M) d := by
          rw [hQMQ, ← transpose_one_sub_massProjector_mul hMs Φ, ← vecMul_vecMul, vecMul_transpose]
      _ = dotProduct lamStar ((𝒲ᵀ * M).mulVec d) := by
          rw [one_sub_massProjector_mulVec_massFilterState hMs hΦ 𝒲 l hG,
            ← vecMul_transpose, vecMul_vecMul, dotProduct_mulVec]
      _ = 0 := by rw [hobs_d, dotProduct_zero]
  have hpy : massInner M (Q.mulVec u) (Q.mulVec u) =
      massInner M (Q.mulVec uStar) (Q.mulVec uStar) + massInner M (Q.mulVec d) (Q.mulVec d) := by
    rw [show Q.mulVec u = Q.mulVec uStar + Q.mulVec d by rw [mulVec_sub, add_sub_cancel],
      massInner_add_left, massInner_add_right, massInner_add_right, hcross,
      massInner_comm hMs (Q.mulVec d), hcross, add_zero, zero_add]
  have hQd0 : Q.mulVec d = 0 := (massInner_self_eq_zero_iff hM).1
    (le_antisymm (by linarith) (massInner_self_nonneg hM.posSemidef _))
  have hd_col : d = Φ.mulVec ((Φᵀ * M).mulVec d) := calc
    d = (massProjector M Φ).mulVec d :=
      sub_eq_zero.1 (by simpa [Q, sub_mulVec, one_mulVec] using hQd0)
    _ = Φ.mulVec ((Φᵀ * M).mulVec d) := by rw [massProjector_def, Matrix.mul_assoc, mulVec_mulVec]
  set c := (Φᵀ * M).mulVec d
  have hGTG_c : ((massCrossGram M 𝒲 Φ)ᵀ * massCrossGram M 𝒲 Φ).mulVec c = 0 := by
    rw [← mulVec_mulVec, massCrossGram_def, ← mulVec_mulVec, ← hd_col, hobs_d, mulVec_zero]
  have hc0 : c = 0 := by
    simpa only [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hG),
      one_mulVec, mulVec_zero] using
      congrArg ((massCrossGram M 𝒲 Φ)ᵀ * massCrossGram M 𝒲 Φ)⁻¹.mulVec hGTG_c
  exact sub_eq_zero.1 (show d = 0 by rw [hd_col, hc0, mulVec_zero])

end MassFilter

/-! ### Hilbert-coordinate bridges for finite bases -/

section HilbertCoordinateBridge

variable {E ι ν μ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Coordinate inner-product identity for any finite family `ℒ : ι → E`. -/
theorem inner_sum_smul_eq_massInner_gram (ℒ : ι → E) (x y : ι → ℝ) :
    ⟪∑ i : ι, x i • ℒ i, ∑ i : ι, y i • ℒ i⟫_ℝ = massInner (Matrix.gram ℝ ℒ) x y := by
  rw [sum_inner]
  simp only [massInner_def, mulVec, dotProduct, Matrix.gram_apply, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Equivalence between Hilbert orthonormality of synthesized columns and
`Matrix.IsMassOrthonormal (Matrix.gram ℝ ℒ) B`. -/
theorem orthonormal_sum_smul_iff_isMassOrthonormal_gram [DecidableEq ν] (ℒ : ι → E)
    (B : Matrix ι ν ℝ) :
    Orthonormal ℝ (fun j : ν ↦ ∑ i : ι, B i j • ℒ i) ↔
      IsMassOrthonormal (Matrix.gram ℝ ℒ) B := by
  rw [orthonormal_iff_ite, isMassOrthonormal_iff, ← Matrix.ext_iff]
  refine forall_congr' fun p ↦ forall_congr' fun q ↦ ?_
  rw [inner_sum_smul_eq_massInner_gram, Matrix.one_apply]
  have hlhs : massInner (Matrix.gram ℝ ℒ) (fun i ↦ B i p) (fun i ↦ B i q) =
      (Bᵀ * Matrix.gram ℝ ℒ * B) p q := by
    simp only [massInner_def, Matrix.mul_apply, Matrix.transpose_apply, mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs]

private lemma starProjection_span_orthonormal [Fintype ν] {b : ν → E}
    [(Submodule.span ℝ (Set.range b)).HasOrthogonalProjection] (hb : Orthonormal ℝ b) (x : E) :
    (Submodule.span ℝ (Set.range b)).starProjection x = ∑ j : ν, ⟪x, b j⟫_ℝ • b j := by
  classical
  refine (Submodule.span ℝ (Set.range b)).eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) ?_
  intro q hq
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hq
  rintro _ ⟨k, rfl⟩
  rw [inner_sub_left, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.1 hb, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]

private lemma inner_sum_smul_col_eq_mulVec (ℒ : ι → E) (B : Matrix ι ν ℝ) (x : ι → ℝ) (j : ν) :
    ⟪∑ i : ι, x i • ℒ i, ∑ i : ι, B i j • ℒ i⟫_ℝ = ((Bᵀ * Matrix.gram ℝ ℒ).mulVec x) j := by
  rw [real_inner_comm, inner_sum_smul_eq_massInner_gram]
  simp only [massInner_def, mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_sum_smul_col_eq_massCrossGram (ℒ : ι → E) (𝒲 : Matrix ι μ ℝ)
    (Φ : Matrix ι ν ℝ) (i : μ) (j : ν) :
    ⟪∑ k : ι, Φ k j • ℒ k, ∑ k : ι, 𝒲 k i • ℒ k⟫_ℝ = massCrossGram (Matrix.gram ℝ ℒ) 𝒲 Φ i j := by
  rw [inner_sum_smul_col_eq_mulVec, massCrossGram_def]
  simp only [mulVec, dotProduct, Matrix.mul_apply]

private lemma sum_smul_mulVec_eq_sum_col [Fintype ν] (ℒ : ι → E) (B : Matrix ι ν ℝ) (c : ν → ℝ) :
    ∑ i : ι, (B.mulVec c) i • ℒ i = ∑ j : ν, c j • ∑ i : ι, B i j • ℒ i := by
  simp only [mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring

/-- Coordinate representation of orthogonal projection onto `span {∑ i, B i j • ℒ i}`. -/
theorem starProjection_span_sum_smul_eq_massProjector [Fintype ν] [DecidableEq ν] (ℒ : ι → E)
    {B : Matrix ι ν ℝ}
    [(Submodule.span ℝ (Set.range fun j : ν ↦ ∑ i : ι, B i j • ℒ i)).HasOrthogonalProjection]
    (hB : IsMassOrthonormal (Matrix.gram ℝ ℒ) B) (x : ι → ℝ) :
    (Submodule.span ℝ (Set.range fun j : ν ↦ ∑ i : ι, B i j • ℒ i)).starProjection
        (∑ i : ι, x i • ℒ i) =
      ∑ i : ι, ((massProjector (Matrix.gram ℝ ℒ) B).mulVec x) i • ℒ i := by
  have hb := (orthonormal_sum_smul_iff_isMassOrthonormal_gram ℒ B).2 hB
  rw [starProjection_span_orthonormal hb, massProjector_def, Matrix.mul_assoc, ← mulVec_mulVec,
    sum_smul_mulVec_eq_sum_col]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_sum_smul_col_eq_mulVec]

/-- Normal-equation matrix bridge: `Gᵀ * G` coincides with `W.projectedGramMatrix ρ`. -/
theorem transpose_massCrossGram_mul_eq_projectedGramMatrix [Fintype μ] [DecidableEq μ]
    (ℒ : ι → E) {𝒲 : Matrix ι μ ℝ}
    [(Submodule.span ℝ (Set.range fun i : μ ↦ ∑ k : ι, 𝒲 k i • ℒ k)).HasOrthogonalProjection]
    (h𝒲 : IsMassOrthonormal (Matrix.gram ℝ ℒ) 𝒲) (Φ : Matrix ι ν ℝ) :
    (massCrossGram (Matrix.gram ℝ ℒ) 𝒲 Φ)ᵀ * massCrossGram (Matrix.gram ℝ ℒ) 𝒲 Φ =
      (Submodule.span ℝ (Set.range fun i : μ ↦ ∑ k : ι, 𝒲 k i • ℒ k)).projectedGramMatrix
        (fun j : ν ↦ ∑ k : ι, Φ k j • ℒ k) := by
  set wObs : μ → E := fun i ↦ ∑ k : ι, 𝒲 k i • ℒ k
  set ρ : ν → E := fun j ↦ ∑ k : ι, Φ k j • ℒ k
  have hw : Orthonormal ℝ wObs := (orthonormal_sum_smul_iff_isMassOrthonormal_gram ℒ 𝒲).2 h𝒲
  ext p q
  rw [Matrix.mul_apply, Submodule.projectedGramMatrix_apply,
    starProjection_span_orthonormal hw (ρ p), starProjection_span_orthonormal hw (ρ q), sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    orthonormal_iff_ite.1 hw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum_smul_col_eq_massCrossGram ℒ 𝒲 Φ i p,
    inner_sum_smul_col_eq_massCrossGram ℒ 𝒲 Φ i q, mul_comm]

section FilterBridges

variable [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

/-- Hilbert-coordinate predictor bridge from `massFilterPredictor` to `Submodule.pbdwPredictor`. -/
theorem sum_smul_massFilterPredictor_eq_pbdwPredictor (ℒ : ι → E) {𝒲 : Matrix ι μ ℝ}
    [(Submodule.span ℝ (Set.range fun i : μ ↦ ∑ k : ι, 𝒲 k i • ℒ k)).HasOrthogonalProjection]
    (h𝒲 : IsMassOrthonormal (Matrix.gram ℝ ℒ) 𝒲) (Φ : Matrix ι ν ℝ) (u₀ : ι → ℝ) :
    ∑ i : ι, (massFilterPredictor (Matrix.gram ℝ ℒ) 𝒲 Φ
        ((𝒲ᵀ * Matrix.gram ℝ ℒ).mulVec u₀)) i • ℒ i =
      (Submodule.span ℝ (Set.range fun i : μ ↦ ∑ k : ι, 𝒲 k i • ℒ k)).pbdwPredictor
        (fun j : ν ↦ ∑ k : ι, Φ k j • ℒ k) (∑ i : ι, u₀ i • ℒ i) := by
  set wObs : μ → E := fun i ↦ ∑ k : ι, 𝒲 k i • ℒ k
  set ρ : ν → E := fun j ↦ ∑ k : ι, Φ k j • ℒ k
  set W := Submodule.span ℝ (Set.range wObs)
  have hw : Orthonormal ℝ wObs := (orthonormal_sum_smul_iff_isMassOrthonormal_gram ℒ 𝒲).2 h𝒲
  have hrhs : (massCrossGram (Matrix.gram ℝ ℒ) 𝒲 Φ)ᵀ.mulVec ((𝒲ᵀ * Matrix.gram ℝ ℒ).mulVec u₀) =
      fun j ↦ ⟪W.starProjection (∑ i : ι, u₀ i • ℒ i), W.starProjection (ρ j)⟫_ℝ := by
    ext j
    have hproj_eq : ⟪W.starProjection (∑ i : ι, u₀ i • ℒ i), W.starProjection (ρ j)⟫_ℝ =
        ⟪ρ j, W.starProjection (∑ i : ι, u₀ i • ℒ i)⟫_ℝ := by
      rw [← W.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (W.starProjection_apply_mem _), real_inner_comm]
    rw [hproj_eq, starProjection_span_orthonormal hw (∑ i : ι, u₀ i • ℒ i), inner_sum,
      mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_sum_smul_col_eq_mulVec ℒ 𝒲 u₀ i, Matrix.transpose_apply,
      inner_sum_smul_col_eq_massCrossGram ℒ 𝒲 Φ i j, mul_comm]
  rw [massFilterPredictor_def, sum_smul_mulVec_eq_sum_col, massFilterCoeff_def,
    transpose_massCrossGram_mul_eq_projectedGramMatrix ℒ h𝒲 Φ, hrhs, Submodule.pbdwPredictor_def]

/-- Hilbert-coordinate corrector bridge from `massFilterCorrector` to
`Submodule.pbdwOptCorrector`. -/
theorem sum_smul_massFilterCorrector_eq_pbdwOptCorrector (ℒ : ι → E) {𝒲 : Matrix ι μ ℝ}
    [(Submodule.span ℝ (Set.range fun i : μ ↦ ∑ k : ι, 𝒲 k i • ℒ k)).HasOrthogonalProjection]
    (h𝒲 : IsMassOrthonormal (Matrix.gram ℝ ℒ) 𝒲) (Φ : Matrix ι ν ℝ) (u₀ : ι → ℝ) :
    ∑ i : ι, (massFilterCorrector (Matrix.gram ℝ ℒ) 𝒲 Φ
        ((𝒲ᵀ * Matrix.gram ℝ ℒ).mulVec u₀)) i • ℒ i =
      (Submodule.span ℝ (Set.range fun i : μ ↦ ∑ k : ι, 𝒲 k i • ℒ k)).pbdwOptCorrector
        (fun j : ν ↦ ∑ k : ι, Φ k j • ℒ k) (∑ i : ι, u₀ i • ℒ i) := by
  have hobs : ∑ i : ι, (𝒲.mulVec ((𝒲ᵀ * Matrix.gram ℝ ℒ).mulVec u₀)) i • ℒ i =
      (Submodule.span ℝ (Set.range fun i : μ ↦ ∑ k : ι, 𝒲 k i • ℒ k)).starProjection
        (∑ i : ι, u₀ i • ℒ i) := by
    rw [starProjection_span_sum_smul_eq_massProjector ℒ h𝒲 u₀, massProjector_def,
      Matrix.mul_assoc, mulVec_mulVec]
  rw [massFilterCorrector_def]
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [hobs, ← starProjection_span_sum_smul_eq_massProjector ℒ h𝒲,
    sum_smul_massFilterPredictor_eq_pbdwPredictor ℒ h𝒲 Φ u₀,
    Submodule.pbdwOptCorrector_def, Submodule.pbdwCorrector_def]

/-- End-to-end Hilbert-coordinate state bridge from `massFilterState` to `Submodule.pbdwState`. -/
theorem sum_smul_massFilterState_eq_pbdwState (ℒ : ι → E) {𝒲 : Matrix ι μ ℝ}
    [(Submodule.span ℝ (Set.range fun i : μ ↦ ∑ k : ι, 𝒲 k i • ℒ k)).HasOrthogonalProjection]
    (h𝒲 : IsMassOrthonormal (Matrix.gram ℝ ℒ) 𝒲) (Φ : Matrix ι ν ℝ) (u₀ : ι → ℝ) :
    ∑ i : ι, (massFilterState (Matrix.gram ℝ ℒ) 𝒲 Φ
        ((𝒲ᵀ * Matrix.gram ℝ ℒ).mulVec u₀)) i • ℒ i =
      (Submodule.span ℝ (Set.range fun i : μ ↦ ∑ k : ι, 𝒲 k i • ℒ k)).pbdwState
        (fun j : ν ↦ ∑ k : ι, Φ k j • ℒ k) (∑ i : ι, u₀ i • ℒ i) := by
  rw [massFilterState_def]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [sum_smul_massFilterPredictor_eq_pbdwPredictor ℒ h𝒲 Φ u₀,
    sum_smul_massFilterCorrector_eq_pbdwOptCorrector ℒ h𝒲 Φ u₀, Submodule.pbdwState_def]

end FilterBridges

end HilbertCoordinateBridge

end Matrix

/-! ### Nontrivial `EuclideanSpace ℝ (Fin 2)` witnesses -/

namespace Submodule

section Witnesses

private lemma finTwo_single_ne (i : Fin 2) :
    (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := fun h ↦ by
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) h; simp at this

private lemma finTwo_e0_add_e1_ne :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1) ≠ 0 := fun h ↦ by
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at this

private lemma finTwo_e0_add_e1_norm :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1‖ = √2 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1‖ ^ 2 = 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma finTwo_proj_e0_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}).starProjection x =
      x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine (Submodule.span ℝ {e₀}).eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀))) fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [inner_smul_right, inner_sub_left, inner_smul_left]
  simp [e₀, EuclideanSpace.inner_single_right]

/-- Oblique-line witness on `EuclideanSpace ℝ (Fin 2)`: `V = ℝ ∙ (e₀ + e₁)` and `W = ℝ ∙ e₀` have
`β(V, W) = 1 / √2`, `δ(V, W) = 1 / √2`, and `β(V, W) ^ 2 + δ(V, W) ^ 2 = 1`. -/
theorem subspaceInfSup_finTwo_oblique_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀ + e₁}
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    V.subspaceInfSup W = 1 / √2 ∧ V.directedProjectionGap W = 1 / √2 ∧
      V.subspaceInfSup W ^ 2 + V.directedProjectionGap W ^ 2 = 1 := by
  extract_lets e₀ e₁ V W
  have hV_ne : V ≠ ⊥ := fun h0 ↦ finTwo_e0_add_e1_ne
    ((Submodule.mem_bot ℝ).1 (h0 ▸ subset_span (Set.mem_singleton _)))
  have hproj : W.starProjection (e₀ + e₁) = e₀ := by rw [finTwo_proj_e0_apply]; simp [e₀, e₁]
  have hβ : V.subspaceInfSup W = 1 / √2 := by
    refine le_antisymm ?_ ((le_subspaceInfSup_iff V W hV_ne).2 fun v hv ↦ ?_)
    · have hco := subspaceInfSup_mul_norm_le V W (subset_span (Set.mem_singleton (e₀ + e₁)))
      rw [hproj, finTwo_e0_add_e1_norm, show ‖e₀‖ = 1 by simp [e₀]] at hco
      exact (le_div_iff₀ (Real.sqrt_pos.2 zero_lt_two)).2 hco
    · obtain ⟨c, rfl⟩ := mem_span_singleton.1 hv
      rw [map_smul, hproj, norm_smul, norm_smul, finTwo_e0_add_e1_norm,
        show ‖e₀‖ = 1 by simp [e₀]]
      field_simp [(Real.sqrt_pos.2 zero_lt_two).ne']; exact le_rfl
  have hpy := subspaceInfSup_sq_add_directedProjectionGap_sq V W hV_ne
  have hgap : V.directedProjectionGap W = 1 / √2 :=
    (sq_eq_sq₀ (directedProjectionGap_nonneg V W) (by positivity)).1 <| by
      rw [hβ, div_pow, one_pow, Real.sq_sqrt zero_le_two] at hpy
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; linarith
  exact ⟨hβ, hgap, hpy⟩

/-- Orthogonal-line witness on `EuclideanSpace ℝ (Fin 2)`: `V = ℝ ∙ e₁` and `W = ℝ ∙ e₀` are
nontrivial subspaces with `β(V, W) = 0`. -/
theorem subspaceInfSup_finTwo_orthogonal_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    V ≠ ⊥ ∧ W ≠ ⊥ ∧ V.subspaceInfSup W = 0 := by
  extract_lets e₀ e₁ V W
  refine ⟨fun h0 ↦ finTwo_single_ne 1 ((mem_bot ℝ).1 (h0 ▸ subset_span (Set.mem_singleton _))),
    fun h0 ↦ finTwo_single_ne 0 ((mem_bot ℝ).1 (h0 ▸ subset_span (Set.mem_singleton _))),
    le_antisymm ?_ (subspaceInfSup_nonneg V W)⟩
  have hco := subspaceInfSup_mul_norm_le V W (subset_span (Set.mem_singleton e₁))
  rw [show W.starProjection e₁ = 0 by rw [finTwo_proj_e0_apply]; simp [e₁],
    norm_zero, show ‖e₁‖ = 1 by simp [e₁], mul_one] at hco
  exact hco

/-- Sharp PBDW error-bound witness on `EuclideanSpace ℝ (Fin 2)`: with `ρ 0 = e₀ + e₁`,
`W = ℝ ∙ e₀`, and `u = e₁`, the BCDDPW error bound is attained with exact equality `1`. -/
theorem pbdwState_finTwo_sharp_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let ρ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀ + e₁
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ (Set.range ρ)
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    IsUnit (W.projectedGramMatrix ρ) ∧ 0 < V.subspaceInfSup W ∧ W.pbdwState ρ e₁ = 0 ∧
      ‖W.pbdwState ρ e₁ - e₁‖ = (V.subspaceInfSup W)⁻¹ * ‖Vᗮ.starProjection e₁‖ ∧
      ‖W.pbdwState ρ e₁ - e₁‖ = 1 := by
  extract_lets e₀ e₁ ρ V W
  have hV_eq : V = Submodule.span ℝ {e₀ + e₁} := by simp [V, ρ, Set.range_const]
  have hβ : V.subspaceInfSup W = 1 / √2 := hV_eq ▸ subspaceInfSup_finTwo_oblique_witness.1
  have hβ_pos : 0 < V.subspaceInfSup W := by rw [hβ]; positivity
  have hli : LinearIndependent ℝ ρ := Fintype.linearIndependent_iff.2 fun g hg i ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    simp only [Fin.sum_univ_one, smul_eq_zero] at hg
    exact hg.resolve_right finTwo_e0_add_e1_ne
  have hstate : W.pbdwState ρ e₁ = 0 := by
    rw [← pbdwState_starProjection, show W.starProjection e₁ = 0 by
      rw [finTwo_proj_e0_apply]; simp [e₁], pbdwState_zero]
  have hPV : V.starProjection e₁ = (1 / 2 : ℝ) • (e₀ + e₁) := by
    rw [hV_eq]
    refine (Submodule.span ℝ {e₀ + e₁}).eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))) fun w hw ↦ ?_
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
    rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [e₀, e₁]
  have hPV_orth_norm : ‖Vᗮ.starProjection e₁‖ = 1 / √2 := by
    have hsq : ‖Vᗮ.starProjection e₁‖ ^ 2 = 1 / 2 := by
      rw [starProjection_orthogonal_val, hPV]
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, e₀, e₁]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have herr_norm : ‖W.pbdwState ρ e₁ - e₁‖ = 1 := by
    rw [hstate, zero_sub, norm_neg]; simp [e₁]
  refine ⟨isUnit_projectedGramMatrix_of_subspaceInfSup_pos W hli hβ_pos, hβ_pos, hstate, ?_,
    herr_norm⟩
  rw [herr_norm, hβ, hPV_orth_norm, one_div, inv_inv,
    mul_inv_cancel₀ (Real.sqrt_pos.2 zero_lt_two).ne']

end Witnesses
end Submodule

namespace Matrix
section Witnesses

/-- Non-vacuity and non-tautology witness for `Matrix.IsMassOrthonormal` on `Fin 2`. -/
theorem isMassOrthonormal_finTwo_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ)⁻¹, 1]
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    Nontrivial (Fin 2) ∧ M.PosDef ∧ IsMassOrthonormal M B₁ ∧ ¬ IsMassOrthonormal M B₂ := by
  dsimp only
  refine ⟨inferInstance, PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · rw [isMassOrthonormal_iff]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [isMassOrthonormal_iff]; intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end Witnesses
end Matrix
