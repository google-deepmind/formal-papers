module

public import PaperLib.Analysis.InnerProductSpace.DataWeakProjection

/-!
# Infimum and Supremum Cosine Angles and Oblique Direct-Sum Decompositions

This module develops the infimum cosine angle `Submodule.infCosineAngle` and supremum cosine angle
`Submodule.supCosineAngle` between subspaces of an inner product space (with the conventions
`R(⊥, W) = 1` and `S(⊥, W) = 0`), proves their bounds, coercivity, isometric invariance, and
Pythagorean duality `R(V, W) ^ 2 + S(V, Wᗮ) ^ 2 = 1`, constructs the restricted orthogonal
projection `Submodule.restrictedOrthogonalProj` and its isomorphism
`Submodule.restrictedOrthogonalProjEquiv` under positive mutual cosine angles, establishes the
four-way oblique direct-sum equivalence and symmetry `R(V, W) = R(W, V)`, and provides a concrete
two-dimensional asymmetry witness `R(V, W) ≠ R(W, V)`.

## Main declarations

* `Submodule.infCosineAngle`, `Submodule.infCosineAngle_def`, `Submodule.infCosineAngle_bot_left`,
  `Submodule.infCosineAngle_of_ne_bot`, `Submodule.infCosineAngle_nonneg`,
  `Submodule.infCosineAngle_le_one`, `Submodule.infCosineAngle_self`,
  `Submodule.infCosineAngle_bot_right`, `Submodule.infCosineAngle_mul_norm_le`,
  `Submodule.le_infCosineAngle_iff`, `Submodule.disjoint_orthogonal_of_infCosineAngle_pos`,
  `Submodule.infCosineAngle_pos_iff_disjoint_orthogonal`,
  `Submodule.infCosineAngle_map_linearIsometryEquiv`: infimum cosine angle API.
* `Submodule.supCosineAngle`, `Submodule.supCosineAngle_def`, `Submodule.supCosineAngle_bot_left`,
  `Submodule.supCosineAngle_nonneg`, `Submodule.supCosineAngle_le_one`,
  `Submodule.norm_starProjection_le_supCosineAngle_mul_norm`, `Submodule.supCosineAngle_le_iff`,
  `Submodule.infCosineAngle_sq_add_supCosineAngle_orthogonal_sq`,
  `Submodule.infCosineAngle_eq_sqrt_one_sub_supCosineAngle_orthogonal_sq`: supremum cosine angle
  and Pythagorean duality.
* `Submodule.restrictedOrthogonalProj`, `Submodule.coe_restrictedOrthogonalProj_apply`,
  `Submodule.adjoint_restrictedOrthogonalProj`, `Submodule.bijective_restrictedOrthogonalProj_iff`,
  `Submodule.restrictedOrthogonalProjEquiv`,
  `Submodule.infCosineAngle_eq_inv_norm_restrictedOrthogonalProjEquiv_symm`,
  `Submodule.infCosineAngle_pos_and_pos_iff_sup_orthogonal_eq_top`,
  `Submodule.infCosineAngle_pos_and_pos_tfae`, `Submodule.infCosineAngle_comm_of_pos`: restricted
  orthogonal projection equivalence, oblique direct-sum characterization, and symmetry.
* `Submodule.exists_infCosineAngle_ne_comm_euclideanFinTwo`: concrete asymmetry witness in `ℂ²`.

## References

* Sudipta Sarkar, Niraj K. Shukla, *A characterization of MG Dual frames using infimum cosine
  angle*, arXiv:2301.07448 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace Submodule

/-! ### Infimum and supremum cosine angles -/

section CosineAngles

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (V W : Submodule 𝕜 E) [W.HasOrthogonalProjection]

/-- The infimum cosine angle `R(V, W) = inf {‖P_W v‖ / ‖v‖ | v ∈ V \ {0}}`, equal to `1`
when `V = ⊥`. -/
def infCosineAngle : ℝ :=
  if V = ⊥ then 1 else V.subspaceInfSup W

/-- Definitional unfolding of `Submodule.infCosineAngle`. -/
theorem infCosineAngle_def :
    V.infCosineAngle W = if V = ⊥ then 1 else V.subspaceInfSup W := by rfl

@[simp, grind =]
theorem infCosineAngle_bot_left : (⊥ : Submodule 𝕜 E).infCosineAngle W = 1 := by
  simp [infCosineAngle_def]

/-- For `V ≠ ⊥`, `Submodule.infCosineAngle` agrees with `Submodule.subspaceInfSup`. -/
theorem infCosineAngle_of_ne_bot (hV : V ≠ ⊥) :
    V.infCosineAngle W = V.subspaceInfSup W := by
  simp [infCosineAngle_def, hV]

/-- The infimum cosine angle is nonnegative. -/
theorem infCosineAngle_nonneg : 0 ≤ V.infCosineAngle W := by
  by_cases hV : V = ⊥
  · simp [hV]
  · simp [infCosineAngle_of_ne_bot, hV, subspaceInfSup_nonneg]

/-- The infimum cosine angle is at most `1`. -/
theorem infCosineAngle_le_one : V.infCosineAngle W ≤ 1 := by
  by_cases hV : V = ⊥
  · simp [hV]
  · simp [infCosineAngle_of_ne_bot, hV, subspaceInfSup_le_one]

@[simp, grind =]
theorem infCosineAngle_self [V.HasOrthogonalProjection] : V.infCosineAngle V = 1 := by
  by_cases hV : V = ⊥
  · simp [hV]
  · simp [infCosineAngle_of_ne_bot, hV, subspaceInfSup_self V hV]

/-- The infimum cosine angle into `⊥` is `0` whenever `V ≠ ⊥`. -/
theorem infCosineAngle_bot_right (hV : V ≠ ⊥) :
    V.infCosineAngle (⊥ : Submodule 𝕜 E) = 0 := by
  simp [infCosineAngle_of_ne_bot, hV, subspaceInfSup_bot_right]

/-- Coercivity inequality `R(V, W) * ‖v‖ ≤ ‖P_W v‖` for all `v ∈ V`. -/
theorem infCosineAngle_mul_norm_le {v : E} (hv : v ∈ V) :
    V.infCosineAngle W * ‖v‖ ≤ ‖W.starProjection v‖ := by
  by_cases hV : V = ⊥
  · subst hV
    rw [mem_bot] at hv
    simp [hv]
  · rw [infCosineAngle_of_ne_bot V W hV]
    exact subspaceInfSup_mul_norm_le V W hv

/-- Lower-bound characterization of `Submodule.infCosineAngle` for `V ≠ ⊥`. -/
theorem le_infCosineAngle_iff (hV : V ≠ ⊥) {c : ℝ} :
    c ≤ V.infCosineAngle W ↔ ∀ v ∈ V, c * ‖v‖ ≤ ‖W.starProjection v‖ := by
  rw [infCosineAngle_of_ne_bot V W hV]
  exact le_subspaceInfSup_iff V W hV

/-- Positivity of `R(V, W)` implies `Disjoint V Wᗮ`. -/
theorem disjoint_orthogonal_of_infCosineAngle_pos (h : 0 < V.infCosineAngle W) :
    Disjoint V Wᗮ := by
  by_cases hV : V = ⊥
  · simp [hV]
  · rw [infCosineAngle_of_ne_bot V W hV] at h
    exact disjoint_orthogonal_of_subspaceInfSup_pos V W h

/-- For finite-dimensional `V`, `0 < R(V, W) ↔ Disjoint V Wᗮ`. -/
theorem infCosineAngle_pos_iff_disjoint_orthogonal [FiniteDimensional 𝕜 V] :
    0 < V.infCosineAngle W ↔ Disjoint V Wᗮ := by
  by_cases hV : V = ⊥
  · simp [hV]
  · rw [infCosineAngle_of_ne_bot V W hV]
    exact subspaceInfSup_pos_iff_disjoint_orthogonal V W hV

/-- Isometric invariance of `Submodule.infCosineAngle`. -/
theorem infCosineAngle_map_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] (e : E ≃ₗᵢ[𝕜] E')
    [(W.map (e.toLinearEquiv : E →ₗ[𝕜] E')).HasOrthogonalProjection] :
    (V.map (e.toLinearEquiv : E →ₗ[𝕜] E')).infCosineAngle
        (W.map (e.toLinearEquiv : E →ₗ[𝕜] E')) =
      V.infCosineAngle W := by
  by_cases hV : V = ⊥
  · simp [hV]
  · have hV' : V.map (e.toLinearEquiv : E →ₗ[𝕜] E') ≠ ⊥ := by
      intro h
      apply hV
      rw [eq_bot_iff]
      intro x hx
      have hmem : e x ∈ (⊥ : Submodule 𝕜 E') := h ▸ mem_map_of_mem hx
      rw [mem_bot] at hmem
      exact e.injective (hmem.trans (map_zero e).symm)
    rw [infCosineAngle_of_ne_bot _ _ hV', infCosineAngle_of_ne_bot _ _ hV]
    exact subspaceInfSup_map_linearIsometryEquiv V W e

/-- The supremum cosine angle `S(V, W) = sup {‖P_W v‖ / ‖v‖ | v ∈ V \ {0}}`, equal to `0`
when `V = ⊥`. -/
def supCosineAngle : ℝ :=
  sSup ((fun v : E ↦ ‖W.starProjection v‖ / ‖v‖) '' {v ∈ (V : Set E) | v ≠ 0})

/-- Definitional unfolding of `Submodule.supCosineAngle`. -/
theorem supCosineAngle_def :
    V.supCosineAngle W =
      sSup ((fun v : E ↦ ‖W.starProjection v‖ / ‖v‖) '' {v ∈ (V : Set E) | v ≠ 0}) := by rfl

private lemma bddAbove_supCosineAngle_set :
    BddAbove ((fun v : E ↦ ‖W.starProjection v‖ / ‖v‖) '' {v ∈ (V : Set E) | v ≠ 0}) :=
  ⟨1, by
    rintro _ ⟨v, ⟨_, hv0⟩, rfl⟩
    exact (div_le_one (norm_pos_iff.mpr hv0)).2 (W.norm_starProjection_apply_le v)⟩

@[simp, grind =]
theorem supCosineAngle_bot_left : (⊥ : Submodule 𝕜 E).supCosineAngle W = 0 := by
  have hemp : {v ∈ ((⊥ : Submodule 𝕜 E) : Set E) | v ≠ 0} = ∅ := by ext v; simp
  rw [supCosineAngle_def, hemp, Set.image_empty, Real.sSup_empty]

/-- The supremum cosine angle is nonnegative. -/
theorem supCosineAngle_nonneg : 0 ≤ V.supCosineAngle W := by
  by_cases hV : V = ⊥
  · simp [hV]
  · obtain ⟨v, hv, hv0⟩ := exists_mem_ne_zero_of_ne_bot hV
    exact le_trans (by positivity)
      (le_csSup (bddAbove_supCosineAngle_set V W) ⟨v, ⟨hv, hv0⟩, rfl⟩)

/-- The supremum cosine angle is at most `1`. -/
theorem supCosineAngle_le_one : V.supCosineAngle W ≤ 1 := by
  by_cases hV : V = ⊥
  · rw [hV, supCosineAngle_bot_left]; exact zero_le_one
  · obtain ⟨v₀, hv₀, hv₀_ne⟩ := exists_mem_ne_zero_of_ne_bot hV
    refine csSup_le ⟨_, v₀, ⟨hv₀, hv₀_ne⟩, rfl⟩ ?_
    rintro _ ⟨v, ⟨_, hv0⟩, rfl⟩
    exact (div_le_one (norm_pos_iff.mpr hv0)).2 (W.norm_starProjection_apply_le v)

/-- Upper bound `‖P_W v‖ ≤ S(V, W) * ‖v‖` for all `v ∈ V`. -/
theorem norm_starProjection_le_supCosineAngle_mul_norm {v : E} (hv : v ∈ V) :
    ‖W.starProjection v‖ ≤ V.supCosineAngle W * ‖v‖ := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · exact (div_le_iff₀ (norm_pos_iff.mpr hv0)).1
      (le_csSup (bddAbove_supCosineAngle_set V W) ⟨v, ⟨hv, hv0⟩, rfl⟩)

/-- Upper-bound characterization of `Submodule.supCosineAngle` for `0 ≤ c`. -/
theorem supCosineAngle_le_iff {c : ℝ} (hc : 0 ≤ c) :
    V.supCosineAngle W ≤ c ↔ ∀ v ∈ V, ‖W.starProjection v‖ ≤ c * ‖v‖ := by
  refine ⟨fun h v hv ↦ (norm_starProjection_le_supCosineAngle_mul_norm V W hv).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg v)), fun h ↦ ?_⟩
  by_cases hV : V = ⊥
  · rwa [hV, supCosineAngle_bot_left]
  · obtain ⟨v₀, hv₀, hv₀_ne⟩ := exists_mem_ne_zero_of_ne_bot hV
    refine csSup_le ⟨_, v₀, ⟨hv₀, hv₀_ne⟩, rfl⟩ ?_
    rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hv0)).2 (h v hv)

/-- Pythagorean identity `R(V, W) ^ 2 + S(V, Wᗮ) ^ 2 = 1` for `V ≠ ⊥`. -/
theorem infCosineAngle_sq_add_supCosineAngle_orthogonal_sq (hV : V ≠ ⊥) :
    V.infCosineAngle W ^ 2 + V.supCosineAngle Wᗮ ^ 2 = 1 := by
  set r := V.infCosineAngle W
  set s := V.supCosineAngle Wᗮ
  have hr0 : 0 ≤ r := infCosineAngle_nonneg V W
  have hs0 : 0 ≤ s := supCosineAngle_nonneg V Wᗮ
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [infCosineAngle_le_one V W]
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [supCosineAngle_le_one V Wᗮ]
  have hle : r ^ 2 + s ^ 2 ≤ 1 := by
    have hs_le : s ≤ √(1 - r ^ 2) := (supCosineAngle_le_iff V Wᗮ (Real.sqrt_nonneg _)).2
      fun v hv ↦ (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 <| by
        have hpy := norm_sq_eq_add_norm_sq_starProjection v W
        have hco : (r * ‖v‖) ^ 2 ≤ ‖W.starProjection v‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (infCosineAngle_mul_norm_le V W hv) 2
        rw [mul_pow, Real.sq_sqrt h1r]; rw [mul_pow] at hco; linarith
    have hpow := pow_le_pow_left₀ hs0 hs_le 2
    rw [Real.sq_sqrt h1r] at hpow
    linarith
  have hge : 1 ≤ r ^ 2 + s ^ 2 := by
    have hr_ge : √(1 - s ^ 2) ≤ r := (le_infCosineAngle_iff V W hV).2 fun v hv ↦
      (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 <| by
        have hpy := norm_sq_eq_add_norm_sq_starProjection v W
        have hgap : ‖Wᗮ.starProjection v‖ ^ 2 ≤ (s * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_starProjection_le_supCosineAngle_mul_norm V Wᗮ hv) 2
        rw [mul_pow, Real.sq_sqrt h1s]; rw [mul_pow] at hgap; linarith
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_ge 2
    rw [Real.sq_sqrt h1s] at hpow
    linarith
  exact le_antisymm hle hge

/-- Tang's identity `R(V, W) = √(1 - S(V, Wᗮ) ^ 2)` for `V ≠ ⊥`. -/
theorem infCosineAngle_eq_sqrt_one_sub_supCosineAngle_orthogonal_sq (hV : V ≠ ⊥) :
    V.infCosineAngle W = √(1 - V.supCosineAngle Wᗮ ^ 2) := by
  have hpy := infCosineAngle_sq_add_supCosineAngle_orthogonal_sq V W hV
  have h1 : 1 - V.supCosineAngle Wᗮ ^ 2 = V.infCosineAngle W ^ 2 := by linarith
  rw [h1, Real.sqrt_sq (infCosineAngle_nonneg V W)]

end CosineAngles

/-! ### Restricted orthogonal projections and oblique direct-sum decompositions -/

section DirectSum

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The orthogonal projection onto `W` restricted to `V`, as a bounded linear map `V →L[𝕜] W`. -/
def restrictedOrthogonalProj (V W : Submodule 𝕜 E) [W.HasOrthogonalProjection] : V →L[𝕜] W :=
  W.orthogonalProjectionOnto.comp V.subtypeL

@[simp, grind =]
theorem coe_restrictedOrthogonalProj_apply (V W : Submodule 𝕜 E) [W.HasOrthogonalProjection]
    (v : V) :
    ((restrictedOrthogonalProj V W v : W) : E) = W.starProjection (v : E) := by
  simp [restrictedOrthogonalProj, W.coe_orthogonalProjectionOnto_apply]

variable (V W : Submodule 𝕜 E) [CompleteSpace V] [CompleteSpace W]

/-- The Hilbert-space adjoint of `restrictedOrthogonalProj V W` is `restrictedOrthogonalProj W V`.
-/
theorem adjoint_restrictedOrthogonalProj :
    (restrictedOrthogonalProj V W).adjoint = restrictedOrthogonalProj W V := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun w v ↦ ?_).symm
  change ⟪((restrictedOrthogonalProj W V w : V) : E), (v : E)⟫_𝕜 =
    ⟪(w : E), ((restrictedOrthogonalProj V W v : W) : E)⟫_𝕜
  rw [coe_restrictedOrthogonalProj_apply, coe_restrictedOrthogonalProj_apply,
    inner_starProjection_left_eq_right V, starProjection_eq_self_iff.2 v.property,
    ← inner_starProjection_left_eq_right W, starProjection_eq_self_iff.2 w.property]

private lemma infCosineAngle_eq_opNorm_inv_of_bijective
    (hV : V ≠ ⊥) (hbij : Function.Bijective (restrictedOrthogonalProj V W)) :
    let e := ContinuousLinearEquiv.ofBijective (restrictedOrthogonalProj V W)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    0 < ‖(e.symm : W →L[𝕜] V)‖ ∧ V.infCosineAngle W = ‖(e.symm : W →L[𝕜] V)‖⁻¹ := by
  let P := restrictedOrthogonalProj V W
  let e := ContinuousLinearEquiv.ofBijective P
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hepos : 0 < ‖(e.symm : W →L[𝕜] V)‖ := by
    obtain ⟨v, hv, hv0⟩ := exists_mem_ne_zero_of_ne_bot hV
    have hne : (e.symm : W →L[𝕜] V) ≠ 0 := by
      intro h0
      have h1 : (e.symm : W →L[𝕜] V) (e ⟨v, hv⟩) = 0 := by rw [h0]; rfl
      change e.symm (e ⟨v, hv⟩) = 0 at h1
      rw [e.symm_apply_apply] at h1
      exact hv0 (congrArg Subtype.val h1)
    exact norm_pos_iff.mpr hne
  have hge : ‖(e.symm : W →L[𝕜] V)‖⁻¹ ≤ V.infCosineAngle W := by
    rw [le_infCosineAngle_iff V W hV]
    intro v hv
    have h1 : ‖(⟨v, hv⟩ : V)‖ ≤ ‖(e.symm : W →L[𝕜] V)‖ * ‖P ⟨v, hv⟩‖ := by
      have := (e.symm : W →L[𝕜] V).le_opNorm (P ⟨v, hv⟩)
      simpa [e] using this
    rw [inv_mul_le_iff₀ hepos]
    change ‖v‖ ≤ ‖(e.symm : W →L[𝕜] V)‖ * ‖((P ⟨v, hv⟩ : W) : E)‖ at h1
    rwa [coe_restrictedOrthogonalProj_apply] at h1
  have hpos : 0 < V.infCosineAngle W := (inv_pos.mpr hepos).trans_le hge
  have hle : V.infCosineAngle W ≤ ‖(e.symm : W →L[𝕜] V)‖⁻¹ := by
    refine (le_inv_comm₀ hpos hepos).2 ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun w ↦ ?_
    have hmul := infCosineAngle_mul_norm_le V W (e.symm w).property
    have hPw : W.starProjection ((e.symm w : V) : E) = (w : E) := by
      have h1 : P (e.symm w) = w := e.apply_symm_apply w
      have h2 := congrArg Subtype.val h1
      rwa [coe_restrictedOrthogonalProj_apply] at h2
    rw [hPw] at hmul
    exact (le_inv_mul_iff₀ hpos).2 (by simpa using hmul)
  exact ⟨hepos, le_antisymm hle hge⟩

private lemma bijective_restrictedOrthogonalProj_of_pos
    (hVW : 0 < V.infCosineAngle W) (hWV : 0 < W.infCosineAngle V) :
    Function.Bijective (restrictedOrthogonalProj V W) := by
  let P := restrictedOrthogonalProj V W
  have hinj : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv0 : W.starProjection (v : E) = 0 := by
      have h1 := congrArg Subtype.val hv
      rwa [coe_restrictedOrthogonalProj_apply] at h1
    have hdisj := disjoint_orthogonal_of_infCosineAngle_pos V W hVW
    exact Subtype.ext (disjoint_def.1 hdisj v.val v.property
        ((starProjection_apply_eq_zero_iff W).1 hv0))
  have hanti : AntilipschitzWith ⟨(V.infCosineAngle W)⁻¹, inv_nonneg.mpr
      (infCosineAngle_nonneg V W)⟩ P :=
    AddMonoidHomClass.antilipschitz_of_bound P fun v ↦ by
      have h := infCosineAngle_mul_norm_le V W v.property
      rw [← coe_restrictedOrthogonalProj_apply] at h
      calc ‖v‖ = (V.infCosineAngle W)⁻¹ * (V.infCosineAngle W * ‖v‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hVW.ne', one_mul]
        _ ≤ (V.infCosineAngle W)⁻¹ * ‖P v‖ :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hVW.le)
  have hclosed : IsClosed (Set.range P) := hanti.isClosed_range P.uniformContinuous
  have hsurj : Function.Surjective P := by
    let R : Submodule 𝕜 W := LinearMap.range (P : V →ₗ[𝕜] W)
    have hRclosed : IsClosed (R : Set W) := hclosed
    have _hRcomplete : CompleteSpace R := hRclosed.completeSpace_coe
    have hRtop : R = ⊤ := by
      rw [← R.orthogonal_orthogonal, eq_top_iff']
      intro _w
      suffices Rᗮ = ⊥ by rw [this, bot_orthogonal_eq_top]; trivial
      rw [eq_bot_iff]
      intro u hu
      have huV : (u : E) ∈ Vᗮ := by
        rw [mem_orthogonal]
        intro v hvV
        have hmem : P ⟨v, hvV⟩ ∈ R := ⟨⟨v, hvV⟩, rfl⟩
        have h0 : ⟪P ⟨v, hvV⟩, u⟫_𝕜 = 0 := by
          have := (mem_orthogonal R u).1 hu _ hmem
          simpa [inner_conj_symm] using this
        change ⟪((P ⟨v, hvV⟩ : W) : E), (u : E)⟫_𝕜 = 0 at h0
        rw [coe_restrictedOrthogonalProj_apply, inner_starProjection_left_eq_right W,
          starProjection_eq_self_iff.2 u.property] at h0
        exact h0
      have hdisjW := disjoint_orthogonal_of_infCosineAngle_pos W V hWV
      exact Subtype.ext (disjoint_def.1 hdisjW u.val u.property huV)
    intro w
    have hw : w ∈ R := by rw [hRtop]; trivial
    exact hw
  exact ⟨hinj, hsurj⟩

private lemma bijective_adjoint_of_bijective
    (hbij : Function.Bijective (restrictedOrthogonalProj V W)) :
    Function.Bijective (restrictedOrthogonalProj W V) := by
  let e := ContinuousLinearEquiv.ofBijective (restrictedOrthogonalProj V W)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let Q := (e.symm : W →L[𝕜] V).adjoint
  have hcomp1 : (restrictedOrthogonalProj W V).comp Q = ContinuousLinearMap.id 𝕜 V := by
    rw [← adjoint_restrictedOrthogonalProj V W, ← ContinuousLinearMap.adjoint_comp]
    have h1 : (e.symm : W →L[𝕜] V).comp (restrictedOrthogonalProj V W) =
        ContinuousLinearMap.id 𝕜 V := by
      ext v; exact congrArg Subtype.val (e.symm_apply_apply v)
    rw [h1, ContinuousLinearMap.adjoint_id]
  have hcomp2 : Q.comp (restrictedOrthogonalProj W V) = ContinuousLinearMap.id 𝕜 W := by
    rw [← adjoint_restrictedOrthogonalProj V W, ← ContinuousLinearMap.adjoint_comp]
    have h2 : (restrictedOrthogonalProj V W).comp (e.symm : W →L[𝕜] V) =
        ContinuousLinearMap.id 𝕜 W := by
      ext w; exact congrArg Subtype.val (e.apply_symm_apply w)
    rw [h2, ContinuousLinearMap.adjoint_id]
  exact ⟨fun w₁ w₂ h ↦ by
      have h' := congrArg Q h
      exact (DFunLike.congr_fun hcomp2 w₁).symm.trans
        (h'.trans (DFunLike.congr_fun hcomp2 w₂)),
    fun v ↦ ⟨Q v, DFunLike.congr_fun hcomp1 v⟩⟩

/-- Bijectivity of `restrictedOrthogonalProj V W` is equivalent to `0 < R(V, W) ∧ 0 < R(W, V)`. -/
theorem bijective_restrictedOrthogonalProj_iff :
    Function.Bijective (restrictedOrthogonalProj V W) ↔
      0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V := by
  refine ⟨fun hbij ↦ ?_, fun ⟨hVW, hWV⟩ ↦ bijective_restrictedOrthogonalProj_of_pos V W hVW hWV⟩
  have hbij' := bijective_adjoint_of_bijective V W hbij
  constructor
  · by_cases hV : V = ⊥
    · simp [hV]
    · obtain ⟨hepos, heq⟩ := infCosineAngle_eq_opNorm_inv_of_bijective V W hV hbij
      rw [heq]; exact inv_pos.mpr hepos
  · by_cases hW : W = ⊥
    · simp [hW]
    · obtain ⟨hepos, heq⟩ := infCosineAngle_eq_opNorm_inv_of_bijective W V hW hbij'
      rw [heq]; exact inv_pos.mpr hepos

end DirectSum

section RestrictedProjEquiv

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {V W : Submodule 𝕜 E} [CompleteSpace V] [CompleteSpace W]

/-- Continuous linear isomorphism `V ≃L[𝕜] W` induced by `restrictedOrthogonalProj V W` when
`0 < R(V, W)` and `0 < R(W, V)`. -/
def restrictedOrthogonalProjEquiv
    (hVW : 0 < V.infCosineAngle W) (hWV : 0 < W.infCosineAngle V) : V ≃L[𝕜] W :=
  let hbij := bijective_restrictedOrthogonalProj_of_pos V W hVW hWV
  ContinuousLinearEquiv.ofBijective (restrictedOrthogonalProj V W)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp, grind =]
theorem coe_restrictedOrthogonalProjEquiv_apply
    (hVW : 0 < V.infCosineAngle W) (hWV : 0 < W.infCosineAngle V) (v : V) :
    ((restrictedOrthogonalProjEquiv hVW hWV v : W) : E) = W.starProjection (v : E) := by
  change ((restrictedOrthogonalProj V W v : W) : E) = W.starProjection (v : E)
  exact coe_restrictedOrthogonalProj_apply V W v

@[simp, grind =]
theorem starProjection_restrictedOrthogonalProjEquiv_symm
    (hVW : 0 < V.infCosineAngle W) (hWV : 0 < W.infCosineAngle V) (w : W) :
    W.starProjection (((restrictedOrthogonalProjEquiv hVW hWV).symm w : V) : E) = (w : E) := by
  have h := (restrictedOrthogonalProjEquiv hVW hWV).apply_symm_apply w
  have h' := congrArg Subtype.val h
  rwa [coe_restrictedOrthogonalProjEquiv_apply] at h'

end RestrictedProjEquiv

section DirectSum

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (V W : Submodule 𝕜 E) [CompleteSpace V] [CompleteSpace W]

/-- Norm formula `R(V, W) = ‖(P_{W|_V})⁻¹‖⁻¹` when `V ≠ ⊥` and both cosine angles are positive.
-/
theorem infCosineAngle_eq_inv_norm_restrictedOrthogonalProjEquiv_symm
    (hV : V ≠ ⊥) (hVW : 0 < V.infCosineAngle W) (hWV : 0 < W.infCosineAngle V) :
    V.infCosineAngle W = ‖((restrictedOrthogonalProjEquiv hVW hWV).symm : W →L[𝕜] V)‖⁻¹ :=
  (infCosineAngle_eq_opNorm_inv_of_bijective V W hV
    (bijective_restrictedOrthogonalProj_of_pos V W hVW hWV)).2

/-- Two complete subspaces of an inner product space have strictly positive mutual infimum cosine
angles if and only if `V ⊔ Wᗮ = ⊤` and `Disjoint V Wᗮ` (algebraic direct sum `E = V ⊕ Wᗮ`). -/
theorem infCosineAngle_pos_and_pos_iff_sup_orthogonal_eq_top :
    (0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V) ↔ (V ⊔ Wᗮ = ⊤ ∧ Disjoint V Wᗮ) := by
  constructor
  · rintro ⟨hVW, hWV⟩
    refine ⟨?_, disjoint_orthogonal_of_infCosineAngle_pos V W hVW⟩
    obtain ⟨_, hsurj⟩ := bijective_restrictedOrthogonalProj_of_pos V W hVW hWV
    rw [eq_top_iff']
    intro x
    obtain ⟨v, hv⟩ := hsurj (W.orthogonalProjectionOnto x)
    have hdiff : x - (v : E) ∈ Wᗮ := by
      rw [← starProjection_apply_eq_zero_iff W, map_sub]
      have hv' : W.starProjection (v : E) = W.starProjection x := by
        have h1 := congrArg Subtype.val hv
        rwa [coe_restrictedOrthogonalProj_apply, W.coe_orthogonalProjectionOnto_apply] at h1
      rw [hv', sub_self]
    rw [show x = (v : E) + (x - (v : E)) by abel]
    exact add_mem (mem_sup_left v.property) (mem_sup_right hdiff)
  · rintro ⟨hsup, hdisj⟩
    rw [← bijective_restrictedOrthogonalProj_iff]
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro v hv
      have hv0 : W.starProjection (v : E) = 0 := by
        have h1 := congrArg Subtype.val hv
        rwa [coe_restrictedOrthogonalProj_apply] at h1
      exact Subtype.ext (disjoint_def.1 hdisj v.val v.property
          ((starProjection_apply_eq_zero_iff W).1 hv0))
    · have hw : (w : E) ∈ V ⊔ Wᗮ := hsup.symm ▸ trivial
      obtain ⟨v, hvV, z, hzW, hvz⟩ := mem_sup.1 hw
      refine ⟨⟨v, hvV⟩, Subtype.ext ?_⟩
      have hz0 : W.starProjection z = 0 := (starProjection_apply_eq_zero_iff W).2 hzW
      have hw' : W.starProjection (v + z) = (w : E) := by
        rw [hvz, starProjection_eq_self_iff.2 w.property]
      rw [map_add, hz0, add_zero] at hw'
      rwa [coe_restrictedOrthogonalProj_apply]

/-- Four-way equivalence of simultaneous positive infimum cosine angles, both oblique direct-sum
decompositions `E = V ⊕ Wᗮ` and `E = W ⊕ Vᗮ`, and bijectivity of `restrictedOrthogonalProj V W`. -/
theorem infCosineAngle_pos_and_pos_tfae :
    [0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V,
     V ⊔ Wᗮ = ⊤ ∧ Disjoint V Wᗮ,
     W ⊔ Vᗮ = ⊤ ∧ Disjoint W Vᗮ,
     Function.Bijective (restrictedOrthogonalProj V W)].TFAE := by
  tfae_have 1 ↔ 2 := infCosineAngle_pos_and_pos_iff_sup_orthogonal_eq_top V W
  tfae_have 1 ↔ 3 := by
    rw [and_comm (a := 0 < V.infCosineAngle W)]
    exact infCosineAngle_pos_and_pos_iff_sup_orthogonal_eq_top W V
  tfae_have 4 ↔ 1 := bijective_restrictedOrthogonalProj_iff V W
  tfae_finish

/-- When `R(V, W) > 0` and `R(W, V) > 0`, the two infimum cosine angles coincide:
`R(V, W) = R(W, V)`. -/
theorem infCosineAngle_comm_of_pos (hVW : 0 < V.infCosineAngle W) (hWV : 0 < W.infCosineAngle V) :
    V.infCosineAngle W = W.infCosineAngle V := by
  have hbij := bijective_restrictedOrthogonalProj_of_pos V W hVW hWV
  by_cases hV : V = ⊥
  · have hW : W = ⊥ := by
      by_contra hWne
      have hdisj := disjoint_orthogonal_of_infCosineAngle_pos W V hWV
      rw [hV, bot_orthogonal_eq_top, disjoint_top] at hdisj
      exact hWne hdisj
    subst hV hW; rfl
  · have hW : W ≠ ⊥ := by
      intro hW0
      obtain ⟨v, hv, hv0⟩ := exists_mem_ne_zero_of_ne_bot hV
      have hvw : restrictedOrthogonalProj V W ⟨v, hv⟩ = 0 := by
        apply Subtype.ext
        have hmem : ((restrictedOrthogonalProj V W ⟨v, hv⟩ : W) : E) = 0 := by
          rw [← Submodule.mem_bot (R := 𝕜), ← hW0]
          exact (restrictedOrthogonalProj V W ⟨v, hv⟩).property
        exact hmem
      have := hbij.1 (hvw.trans (map_zero _).symm)
      exact hv0 (congrArg Subtype.val this)
    let e := restrictedOrthogonalProjEquiv hVW hWV
    let e' := restrictedOrthogonalProjEquiv hWV hVW
    have heq1 := infCosineAngle_eq_inv_norm_restrictedOrthogonalProjEquiv_symm V W hV hVW hWV
    have heq2 := infCosineAngle_eq_inv_norm_restrictedOrthogonalProjEquiv_symm W V hW hWV hVW
    have hadj : (e'.symm : V →L[𝕜] W) = (e.symm : W →L[𝕜] V).adjoint := by
      have hcomp : (restrictedOrthogonalProj W V).comp (e.symm : W →L[𝕜] V).adjoint =
          ContinuousLinearMap.id 𝕜 V := by
        rw [← adjoint_restrictedOrthogonalProj V W, ← ContinuousLinearMap.adjoint_comp]
        have h1 : (e.symm : W →L[𝕜] V).comp (restrictedOrthogonalProj V W) =
            ContinuousLinearMap.id 𝕜 V := by
          ext v; exact congrArg Subtype.val (e.symm_apply_apply v)
        rw [h1, ContinuousLinearMap.adjoint_id]
      ext v
      have h2 := congrArg (e'.symm : V →L[𝕜] W) (DFunLike.congr_fun hcomp v)
      have h3 : (e'.symm : V →L[𝕜] W)
          ((restrictedOrthogonalProj W V) ((e.symm : W →L[𝕜] V).adjoint v)) =
          (e.symm : W →L[𝕜] V).adjoint v := e'.symm_apply_apply _
      exact congrArg Subtype.val (h3.symm.trans h2).symm
    rw [heq1, heq2, hadj, LinearIsometryEquiv.norm_map]

end DirectSum

/-! ### Two-dimensional asymmetry witness -/

section Witness

/-- In `EuclideanSpace ℂ (Fin 2)`, the line `V = span {e₀}` and full space `W = ⊤` satisfy
`R(V, W) = 1` and `R(W, V) = 0`, demonstrating that `Submodule.infCosineAngle` is not symmetric
when one of the angles vanishes. -/
theorem exists_infCosineAngle_ne_comm_euclideanFinTwo :
    ∃ V W : Submodule ℂ (EuclideanSpace ℂ (Fin 2)),
      V.infCosineAngle W = 1 ∧ W.infCosineAngle V = 0 ∧
        V.infCosineAngle W ≠ W.infCosineAngle V := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ⊤
  have h1 : V.infCosineAngle W = 1 := by
    have hVne : V ≠ ⊥ := by
      intro hbot
      have hmem : e₀ ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) :=
        hbot ▸ Submodule.mem_span_singleton_self e₀
      rw [Submodule.mem_bot] at hmem
      have hval : (e₀ : Fin 2 → ℂ) 0 = 0 := by rw [hmem]; rfl
      simp [e₀] at hval
    refine le_antisymm (infCosineAngle_le_one V W)
      ((le_infCosineAngle_iff V W hVne).2 fun v _ ↦ ?_)
    rw [one_mul, starProjection_eq_self_iff.2 trivial]
  have h2 : W.infCosineAngle V = 0 := by
    refine le_antisymm ?_ (infCosineAngle_nonneg W V)
    have he₁W : e₁ ∈ W := trivial
    have he₁V : e₁ ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      simp [e₀, e₁, EuclideanSpace.inner_single_right]
    have hmul := infCosineAngle_mul_norm_le W V he₁W
    rw [(starProjection_apply_eq_zero_iff V).2 he₁V, norm_zero] at hmul
    have he₁_pos : 0 < ‖e₁‖ := by
      rw [norm_pos_iff]
      intro h0
      have hval : (e₁ : Fin 2 → ℂ) 1 = 0 := by rw [h0]; rfl
      simp [e₁] at hval
    exact nonpos_of_mul_nonpos_left hmul he₁_pos
  exact ⟨V, W, h1, h2, by rw [h1, h2]; norm_num⟩

end Witness

end Submodule
