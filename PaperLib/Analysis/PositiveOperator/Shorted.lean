module

public import PaperLib.Analysis.PositiveOperator.DouglasSqrt

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Anderson–Duffin–Trapp Shorted Operator and Variational Characterization

This module develops the shorted operator `ContinuousLinearMap.shorted R₀ K` (also known as the
operator-theoretic Schur complement) of a bounded positive operator `0 ≤ R₀` to a closed subspace
`K : Submodule 𝕜 H` on a Hilbert space `H` over an arbitrary `RCLike 𝕜`:

1. **Shorted subspace inside `R₀.sqrtRangeClosure`**:
   - `ContinuousLinearMap.shortedSubspace`: the closed subspace
     `(K.comap ((R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL) : R₀.sqrtRangeClosure →ₗ[𝕜] H))`
     `.topologicalClosure` inside `R₀.sqrtRangeClosure`, which equals the preimage subspace when
     `K` is closed (`ContinuousLinearMap.shortedSubspace_eq_comap_of_isClosed`,
     `ContinuousLinearMap.mem_shortedSubspace_iff`), satisfies `R₀.shortedSubspace ⊥ = ⊥` and
     `R₀.shortedSubspace ⊤ = ⊤`, and is monotone in `K`.
2. **The shorted operator and extremal characterization**:
   - `ContinuousLinearMap.shorted`: `R₀.intrinsicOp (R₀.shortedSubspace K).starProjection`.
   - `ContinuousLinearMap.isGreatest_shorted`: for `0 ≤ R₀` and closed `K`, `R₀.shorted K` is the
     maximum in the Loewner order of `{R : H →L[𝕜] H | 0 ≤ R ∧ R ≤ R₀ ∧ R.range ≤ K}`.
   - Order monotonicity (`ContinuousLinearMap.shorted_mono_left`,
     `ContinuousLinearMap.shorted_mono_right`), boundary values (`shorted_zero`, `shorted_bot`,
     `shorted_top`), range stabilization (`shorted_eq_self_of_range_le`, `shorted_shorted`), and
     the zero-shorted equivalence (`ContinuousLinearMap.shorted_eq_zero_tfae`).
3. **Variational infimum and commuting reduction**:
   - `ContinuousLinearMap.re_inner_shorted_eq_sInf`: the Anderson–Trapp quadratic-form infimum
     `RCLike.re ⟪R₀.shorted K x, x⟫_𝕜 =`
     `sInf ((fun y : Kᗮ ↦ RCLike.re ⟪R₀ (x + y), x + y⟫_𝕜) '' Set.univ)`, with
     `ContinuousLinearMap.bddBelow_re_inner_add_orthogonal`.
   - `ContinuousLinearMap.shorted_le_starProjection_comp_starProjection` and
     `ContinuousLinearMap.shorted_eq_comp_starProjection_of_commute` (and
     `shorted_eq_starProjection_comp_of_commute`): when `R₀` commutes with `K.starProjection`,
     `R₀.shorted K = R₀ ∘L K.starProjection = K.starProjection ∘L R₀`.
4. **Two-dimensional witnesses**: concrete examples on `EuclideanSpace 𝕜 (Fin 2)` exhibiting a
   non-commuting Schur complement with `0 < R₀.shorted K < R₀` and
   `R₀.shorted K ≠ R₀ ∘L K.starProjection`, a commuting witness with
   `R₀.shorted K = R₀ ∘L K.starProjection`, and a nonzero operator whose shorted operator to a
   nontrivial proper subspace vanishes.

## Main declarations

* `ContinuousLinearMap.shortedSubspace`
* `ContinuousLinearMap.mem_shortedSubspace_iff`
* `ContinuousLinearMap.shorted`
* `ContinuousLinearMap.isGreatest_shorted`
* `ContinuousLinearMap.shorted_mono_left`
* `ContinuousLinearMap.shorted_mono_right`
* `ContinuousLinearMap.shorted_eq_zero_tfae`
* `ContinuousLinearMap.re_inner_shorted_eq_sInf`
* `ContinuousLinearMap.shorted_eq_comp_starProjection_of_commute`

## References

* James Tian, *Alternating Weighted Residual Flows and the Non-Commutative Gap*,
  arXiv:2512.06968 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace InnerProduct

namespace ContinuousLinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

section ShortedSubspace

private lemma isClosed_comap_posSqrt (R₀ : H →L[𝕜] H) {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H)) :
    IsClosed
      ((K.comap ((R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL : R₀.sqrtRangeClosure →L[𝕜] H) :
        R₀.sqrtRangeClosure →ₗ[𝕜] H)) : Set R₀.sqrtRangeClosure) := by
  change IsClosed (((R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL :
    R₀.sqrtRangeClosure →L[𝕜] H) ⁻¹' (K : Set H)))
  exact hK.preimage (R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL).continuous

private lemma injective_posSqrt_restrict_sqrtRangeClosure' (R₀ : H →L[𝕜] H) :
    Function.Injective (fun u : R₀.sqrtRangeClosure ↦ R₀.posSqrt u) := by
  intro u v huv
  dsimp only at huv
  have hzero : R₀.posSqrt ((u : H) - v) = 0 := by rw [map_sub, huv, sub_self]
  have hker : (u : H) - v ∈ R₀.posSqrt.ker := hzero
  have horth : (u : H) - v ∈ R₀.posSqrt.kerᗮ := by
    rw [R₀.posSqrt.orthogonal_ker, (isSelfAdjoint_posSqrt R₀).adjoint_eq, ← sqrtRangeClosure_def]
    exact Submodule.sub_mem _ u.property v.property
  have hbot : (u : H) - v ∈ (⊥ : Submodule 𝕜 H) := by
    rw [← R₀.posSqrt.ker.inf_orthogonal_eq_bot]
    exact ⟨hker, horth⟩
  exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp hbot))

/-- The closed Hilbert subspace of `R₀.sqrtRangeClosure` consisting of the closure of the
preimage of `K` under `R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL`. When `K` is closed, this
equals the exact preimage `{u : R₀.sqrtRangeClosure | R₀.posSqrt u ∈ K}`. -/
noncomputable def shortedSubspace (R₀ : H →L[𝕜] H) (K : Submodule 𝕜 H) :
    Submodule 𝕜 R₀.sqrtRangeClosure :=
  (K.comap ((R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL : R₀.sqrtRangeClosure →L[𝕜] H) :
    R₀.sqrtRangeClosure →ₗ[𝕜] H)).topologicalClosure

instance instCompleteSpaceShortedSubspace (R₀ : H →L[𝕜] H) (K : Submodule 𝕜 H) :
    CompleteSpace (R₀.shortedSubspace K) :=
  Submodule.topologicalClosure.completeSpace _

/-- Unfolding characterization of `shortedSubspace`. -/
theorem shortedSubspace_def (R₀ : H →L[𝕜] H) (K : Submodule 𝕜 H) :
    R₀.shortedSubspace K =
      (K.comap ((R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL : R₀.sqrtRangeClosure →L[𝕜] H) :
        R₀.sqrtRangeClosure →ₗ[𝕜] H)).topologicalClosure := by
  rw [shortedSubspace]

/-- `R₀.shortedSubspace K` is closed in `R₀.sqrtRangeClosure`. -/
theorem isClosed_shortedSubspace (R₀ : H →L[𝕜] H) (K : Submodule 𝕜 H) :
    IsClosed (R₀.shortedSubspace K : Set R₀.sqrtRangeClosure) :=
  Submodule.isClosed_topologicalClosure _

/-- When `K` is closed, `R₀.shortedSubspace K` equals the preimage of `K` under
`R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL`. -/
theorem shortedSubspace_eq_comap_of_isClosed {R₀ : H →L[𝕜] H} {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H)) :
    R₀.shortedSubspace K =
      K.comap ((R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL : R₀.sqrtRangeClosure →L[𝕜] H) :
        R₀.sqrtRangeClosure →ₗ[𝕜] H) := by
  rw [shortedSubspace_def]
  exact (isClosed_comap_posSqrt R₀ hK).submodule_topologicalClosure_eq

/-- Membership characterization for `R₀.shortedSubspace K` when `K` is closed:
`u ∈ R₀.shortedSubspace K ↔ R₀.posSqrt u ∈ K`. -/
@[simp]
theorem mem_shortedSubspace_iff {R₀ : H →L[𝕜] H} {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H)) {u : R₀.sqrtRangeClosure} :
    u ∈ R₀.shortedSubspace K ↔ R₀.posSqrt u ∈ K := by
  rw [shortedSubspace_eq_comap_of_isClosed hK, Submodule.mem_comap]
  rfl

/-- If `K` is closed and `u ∈ R₀.shortedSubspace K`, then `R₀.posSqrt u ∈ K`. -/
theorem posSqrt_mem_of_mem_shortedSubspace {R₀ : H →L[𝕜] H} {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H)) {u : R₀.sqrtRangeClosure} (hu : u ∈ R₀.shortedSubspace K) :
    R₀.posSqrt u ∈ K :=
  (mem_shortedSubspace_iff hK).mp hu

/-- The shorted subspace of `⊥` is `⊥`. -/
@[simp]
theorem shortedSubspace_bot (R₀ : H →L[𝕜] H) : R₀.shortedSubspace ⊥ = ⊥ := by
  ext u
  rw [mem_shortedSubspace_iff (isClosed_singleton : IsClosed ((⊥ : Submodule 𝕜 H) : Set H)),
    Submodule.mem_bot, Submodule.mem_bot]
  constructor
  · intro h
    exact injective_posSqrt_restrict_sqrtRangeClosure' R₀ (by simpa using h)
  · rintro rfl
    simp

/-- The shorted subspace of `⊤` is `⊤`. -/
@[simp]
theorem shortedSubspace_top (R₀ : H →L[𝕜] H) : R₀.shortedSubspace ⊤ = ⊤ := by
  have hcl : IsClosed ((⊤ : Submodule 𝕜 R₀.sqrtRangeClosure) : Set R₀.sqrtRangeClosure) :=
    isClosed_univ
  rw [shortedSubspace_def, Submodule.comap_top, hcl.submodule_topologicalClosure_eq]

/-- `R₀.shortedSubspace` is monotone in the target subspace `K`. -/
theorem shortedSubspace_mono {R₀ : H →L[𝕜] H} {K₁ K₂ : Submodule 𝕜 H} (hK : K₁ ≤ K₂) :
    R₀.shortedSubspace K₁ ≤ R₀.shortedSubspace K₂ := by
  rw [shortedSubspace_def, shortedSubspace_def]
  exact Submodule.topologicalClosure_mono (Submodule.comap_mono hK)

end ShortedSubspace

section ShortedOperator

/-- The **Anderson–Duffin–Trapp shorted operator** of `R₀ : H →L[𝕜] H` to a subspace
`K : Submodule 𝕜 H`, defined as the intrinsic pushforward `R₀.intrinsicOp` of the orthogonal
projection onto `R₀.shortedSubspace K`. For `0 ≤ R₀` and closed `K`, this is the Loewner-maximum
positive operator `0 ≤ R ≤ R₀` with `R.range ≤ K`. -/
noncomputable def shorted (R₀ : H →L[𝕜] H) (K : Submodule 𝕜 H) : H →L[𝕜] H :=
  R₀.intrinsicOp (R₀.shortedSubspace K).starProjection

/-- Unfolding characterization of `shorted`. -/
theorem shorted_def (R₀ : H →L[𝕜] H) (K : Submodule 𝕜 H) :
    R₀.shorted K = R₀.intrinsicOp (R₀.shortedSubspace K).starProjection := by
  rw [shorted]

/-- Every shorted operator is nonnegative in the Loewner order. -/
theorem shorted_nonneg (R₀ : H →L[𝕜] H) (K : Submodule 𝕜 H) : 0 ≤ R₀.shorted K := by
  rw [shorted_def]
  exact intrinsicOp_nonneg (nonneg_iff_isPositive.mpr (IsPositive.of_isStarProjection
    isStarProjection_starProjection))

/-- Every shorted operator is positive. -/
theorem isPositive_shorted (R₀ : H →L[𝕜] H) (K : Submodule 𝕜 H) : (R₀.shorted K).IsPositive :=
  nonneg_iff_isPositive.mp (shorted_nonneg R₀ K)

/-- Every shorted operator is self-adjoint. -/
theorem isSelfAdjoint_shorted (R₀ : H →L[𝕜] H) (K : Submodule 𝕜 H) :
    IsSelfAdjoint (R₀.shorted K) :=
  (isPositive_shorted R₀ K).isSelfAdjoint

/-- Every shorted operator equals its own adjoint. -/
@[simp]
theorem adjoint_shorted (R₀ : H →L[𝕜] H) (K : Submodule 𝕜 H) : (R₀.shorted K)† = R₀.shorted K :=
  (isSelfAdjoint_shorted R₀ K).adjoint_eq

/-- For `0 ≤ R₀`, the shorted operator satisfies `R₀.shorted K ≤ R₀`. -/
theorem shorted_le_self {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) (K : Submodule 𝕜 H) :
    R₀.shorted K ≤ R₀ := by
  rw [shorted_def]
  refine intrinsicOp_le_self hR₀ ?_
  calc
    (R₀.shortedSubspace K).starProjection
      ≤ (⊤ : Submodule 𝕜 R₀.sqrtRangeClosure).starProjection :=
        Submodule.starProjection_le_starProjection_iff.mpr le_top
    _ = 1 := Submodule.starProjection_top'

/-- When `K` is closed, the range of `R₀.shorted K` is contained in `K`. -/
theorem range_shorted_le {R₀ : H →L[𝕜] H} {K : Submodule 𝕜 H} (hK : IsClosed (K : Set H)) :
    (R₀.shorted K).range ≤ K := by
  rintro _ ⟨x, rfl⟩
  change R₀.shorted K x ∈ K
  rw [shorted_def, intrinsicOp_apply]
  exact posSqrt_mem_of_mem_shortedSubspace hK (Submodule.starProjection_apply_mem _ _)

/-- **Maximality property**: if `K` is closed and `0 ≤ R ≤ R₀` with `R.range ≤ K`, then
`R ≤ R₀.shorted K`. -/
theorem le_shorted_of_le_of_range_le {R₀ R : H →L[𝕜] H} {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H)) (hR : 0 ≤ R) (hRR₀ : R ≤ R₀) (hR_range : R.range ≤ K) :
    R ≤ R₀.shorted K := by
  set T := R₀.intrinsicPull R
  set U := R₀.shortedSubspace K
  set P := U.starProjection
  set π := R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt
  have hT_eq : R₀.intrinsicOp T = R := intrinsicOp_intrinsicPull hR hRR₀
  have hT1 : T ≤ 1 := intrinsicPull_le_one hR hRR₀
  have h_dense : ∀ w : R₀.sqrtRangeClosure, T w ∈ U := by
    have hsub : Set.range π ⊆ (T ⁻¹' (U : Set R₀.sqrtRangeClosure)) := by
      rintro _ ⟨x, rfl⟩
      change T (π x) ∈ U
      rw [mem_shortedSubspace_iff hK]
      have hx : R₀.posSqrt (T (π x)) = R x := by
        rw [← DFunLike.congr_fun hT_eq x, intrinsicOp_apply]
        rfl
      rw [hx]
      exact hR_range ⟨x, rfl⟩
    have hclosed : IsClosed (T ⁻¹' (U : Set R₀.sqrtRangeClosure)) :=
      (isClosed_shortedSubspace R₀ K).preimage T.continuous
    have huniv : T ⁻¹' (U : Set R₀.sqrtRangeClosure) = Set.univ :=
      Set.eq_univ_of_univ_subset
        ((denseRange_orthogonalProjectionOnto_comp_posSqrt R₀).closure_range ▸
          hclosed.closure_subset_iff.mpr hsub)
    intro w
    change w ∈ T ⁻¹' (U : Set R₀.sqrtRangeClosure)
    rw [huniv]
    trivial
  have hPT : P ∘L T = T := by
    ext w
    exact congrArg Subtype.val (Submodule.starProjection_eq_self_iff.mpr (h_dense w))
  have hT_adj : T† = T := adjoint_intrinsicPull R₀ R
  have hP_adj : P† = P := (isSelfAdjoint_starProjection U).adjoint_eq
  have hTP : T ∘L P = T := by
    have hadj := congrArg adjoint hPT
    simpa only [adjoint_comp, hP_adj, hT_adj] using hadj
  have hPTP : P ∘L T ∘L P = T := by
    rw [← comp_assoc, hPT, hTP]
  have hpos : (P - T).IsPositive := by
    have h1T : (1 - T).IsPositive := le_def.mp hT1
    have hconj := h1T.conj_starProjection U
    have heq : U.starProjection ∘L (1 - T) ∘L U.starProjection = P - T := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      simp only [P, sub_apply, comp_apply, one_def, id_apply, map_sub]
      have hPTP_w : U.starProjection (T (U.starProjection w)) = T w := DFunLike.congr_fun hPTP w
      rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _),
        hPTP_w]
    rwa [heq] at hconj
  have hTP_le : T ≤ P := le_def.mpr hpos
  calc
    R = R₀.intrinsicOp T := hT_eq.symm
    _ ≤ R₀.intrinsicOp P := intrinsicOp_mono hTP_le
    _ = R₀.shorted K := (shorted_def R₀ K).symm

/-- **Anderson–Duffin–Trapp greatest-element characterization**: for `0 ≤ R₀` and closed `K`,
`R₀.shorted K` is the greatest element of `{R : H →L[𝕜] H | 0 ≤ R ∧ R ≤ R₀ ∧ R.range ≤ K}`. -/
theorem isGreatest_shorted {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H)) :
    IsGreatest {R : H →L[𝕜] H | 0 ≤ R ∧ R ≤ R₀ ∧ R.range ≤ K} (R₀.shorted K) :=
  ⟨⟨shorted_nonneg R₀ K, shorted_le_self hR₀ K, range_shorted_le hK⟩,
    fun _ ⟨hR, hRR₀, hR_range⟩ ↦ le_shorted_of_le_of_range_le hK hR hRR₀ hR_range⟩

/-- Uniqueness of the greatest element in `{R : H →L[𝕜] H | 0 ≤ R ∧ R ≤ R₀ ∧ R.range ≤ K}`:
any such greatest element equals `R₀.shorted K`. -/
theorem eq_shorted_of_isGreatest {R₀ S : H →L[𝕜] H} {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H))
    (hS : IsGreatest {R : H →L[𝕜] H | 0 ≤ R ∧ R ≤ R₀ ∧ R.range ≤ K} S) :
    S = R₀.shorted K := by
  have hR₀ : 0 ≤ R₀ := hS.1.1.trans hS.1.2.1
  have hg := isGreatest_shorted hR₀ hK
  exact le_antisymm (hg.2 hS.1) (hS.2 hg.1)

/-- If `0 ≤ R₀`, `K` is closed, and `R₀.range ≤ K`, then `R₀.shorted K = R₀`. -/
theorem shorted_eq_self_of_range_le {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H)) (hR₀_range : R₀.range ≤ K) :
    R₀.shorted K = R₀ :=
  le_antisymm (shorted_le_self hR₀ K)
    (le_shorted_of_le_of_range_le hK hR₀ le_rfl hR₀_range)

/-- Shorting to a closed subspace is idempotent: `(R₀.shorted K).shorted K = R₀.shorted K`. -/
theorem shorted_shorted (R₀ : H →L[𝕜] H) {K : Submodule 𝕜 H} (hK : IsClosed (K : Set H)) :
    (R₀.shorted K).shorted K = R₀.shorted K :=
  shorted_eq_self_of_range_le (shorted_nonneg R₀ K) hK (range_shorted_le hK)

/-- Monotonicity of `shorted` in the operator argument: for `0 ≤ R₁ ≤ R₂` and closed `K`,
`R₁.shorted K ≤ R₂.shorted K`. -/
theorem shorted_mono_left {R₁ R₂ : H →L[𝕜] H} (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    {K : Submodule 𝕜 H} (hK : IsClosed (K : Set H)) :
    R₁.shorted K ≤ R₂.shorted K :=
  le_shorted_of_le_of_range_le hK (shorted_nonneg R₁ K) ((shorted_le_self hR₁ K).trans hR₁₂)
    (range_shorted_le hK)

/-- Monotonicity of `shorted` in the subspace argument: if `K₁ ≤ K₂`, then
`R₀.shorted K₁ ≤ R₀.shorted K₂`. -/
theorem shorted_mono_right (R₀ : H →L[𝕜] H) {K₁ K₂ : Submodule 𝕜 H} (hK : K₁ ≤ K₂) :
    R₀.shorted K₁ ≤ R₀.shorted K₂ := by
  rw [shorted_def, shorted_def]
  exact intrinsicOp_mono
    (Submodule.starProjection_le_starProjection_iff.mpr (shortedSubspace_mono hK))

/-- The shorted operator of `0` is `0`. -/
@[simp]
theorem shorted_zero (K : Submodule 𝕜 H) : (0 : H →L[𝕜] H).shorted K = 0 := by
  rw [shorted_def]
  ext x
  simp [intrinsicOp_apply]

/-- The shorted operator to `⊥` is `0`. -/
@[simp]
theorem shorted_bot (R₀ : H →L[𝕜] H) : R₀.shorted ⊥ = 0 := by
  rw [shorted_def, Submodule.starProjection_inj.mpr (shortedSubspace_bot R₀),
    Submodule.starProjection_bot, intrinsicOp_zero]

/-- For `0 ≤ R₀`, the shorted operator to `⊤` is `R₀`. -/
@[simp]
theorem shorted_top {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) : R₀.shorted ⊤ = R₀ := by
  rw [shorted_def, Submodule.starProjection_inj.mpr (shortedSubspace_top R₀),
    Submodule.starProjection_top', intrinsicOp_one hR₀]

/-- Characterization of when the shorted operator `R₀.shorted K` vanishes for a closed subspace
`K`. -/
theorem shorted_eq_zero_tfae (R₀ : H →L[𝕜] H) {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H)) :
    [ R₀.shorted K = 0,
      R₀.shortedSubspace K = ⊥,
      (R₀.shortedSubspace K).starProjection = 0,
      ∀ u : R₀.sqrtRangeClosure, R₀.posSqrt u ∈ K → u = 0 ].TFAE := by
  tfae_have 1 → 3 := fun h ↦ by
    rw [shorted_def, ← intrinsicOp_zero R₀] at h
    exact intrinsicOp_injective R₀ h
  tfae_have 3 → 2 := fun h ↦ by
    have hbot : (R₀.shortedSubspace K).starProjection =
        (⊥ : Submodule 𝕜 R₀.sqrtRangeClosure).starProjection := by
      simpa [Submodule.starProjection_bot] using h
    exact Submodule.starProjection_inj.mp hbot
  tfae_have 2 → 4 := fun h u hu ↦ by
    have hmem : u ∈ R₀.shortedSubspace K := (mem_shortedSubspace_iff hK).mpr hu
    rwa [h, Submodule.mem_bot] at hmem
  tfae_have 4 → 1 := fun h ↦ by
    have hsub : R₀.shortedSubspace K = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      exact (Submodule.mem_bot 𝕜).mpr (h u (posSqrt_mem_of_mem_shortedSubspace hK hu))
    rw [shorted_def, Submodule.starProjection_inj.mpr hsub, Submodule.starProjection_bot,
      intrinsicOp_zero]
  tfae_finish

end ShortedOperator

section VariationalAndCommuting

omit [CompleteSpace H] in
/-- For `0 ≤ R₀`, the quadratic-form values `RCLike.re ⟪R₀ (x + y), x + y⟫_𝕜` over `y : Kᗮ` are
bounded below. -/
theorem bddBelow_re_inner_add_orthogonal {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) (K : Submodule 𝕜 H)
    (x : H) :
    BddBelow ((fun y : Kᗮ ↦ RCLike.re ⟪R₀ (x + y), x + y⟫_𝕜) '' Set.univ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  exact (nonneg_iff_isPositive.mp hR₀).re_inner_nonneg_left (x + y)

private lemma re_inner_shorted_eq_norm_sq {R₀ : H →L[𝕜] H} (K : Submodule 𝕜 H) (x : H) :
    RCLike.re ⟪R₀.shorted K x, x⟫_𝕜 =
      ‖(R₀.shortedSubspace K).starProjection
        (R₀.sqrtRangeClosure.orthogonalProjectionOnto (R₀.posSqrt x))‖ ^ 2 := by
  set U := R₀.shortedSubspace K
  set u₀ := R₀.sqrtRangeClosure.orthogonalProjectionOnto (R₀.posSqrt x)
  have hinner :
      ⟪R₀.shorted K x, x⟫_𝕜 = ⟪U.starProjection u₀, U.starProjection u₀⟫_𝕜 := by
    calc
      ⟪R₀.shorted K x, x⟫_𝕜
        = ⟪(R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL) (U.starProjection u₀), x⟫_𝕜 := by
            rw [shorted_def, intrinsicOp_apply]
            rfl
      _ = ⟪U.starProjection u₀,
            ((R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL)†) x⟫_𝕜 :=
          (adjoint_inner_right _ _ _).symm
      _ = ⟪U.starProjection u₀, u₀⟫_𝕜 := by
          rw [adjoint_posSqrt_comp_subtypeL]
          rfl
      _ = ⟪U.starProjection (U.starProjection u₀), u₀⟫_𝕜 := by
          rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
      _ = ⟪U.starProjection u₀, U.starProjection u₀⟫_𝕜 := by
          rw [← adjoint_inner_right, (isSelfAdjoint_starProjection U).adjoint_eq]
  rw [hinner, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- **Anderson–Trapp variational infimum formula**: for `0 ≤ R₀` and a closed subspace `K`,
`RCLike.re ⟪R₀.shorted K x, x⟫_𝕜 =`
`sInf ((fun y : Kᗮ ↦ RCLike.re ⟪R₀ (x + y), x + y⟫_𝕜) '' Set.univ)`. -/
theorem re_inner_shorted_eq_sInf {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H)) (x : H) :
    RCLike.re ⟪R₀.shorted K x, x⟫_𝕜 =
      sInf ((fun y : Kᗮ ↦ RCLike.re ⟪R₀ (x + y), x + y⟫_𝕜) '' Set.univ) := by
  set U := R₀.shortedSubspace K
  set π := R₀.sqrtRangeClosure.orthogonalProjectionOnto
  set u₀ : R₀.sqrtRangeClosure := π (R₀.posSqrt x)
  set V : Submodule 𝕜 R₀.sqrtRangeClosure :=
    Kᗮ.map ((π ∘L R₀.posSqrt : H →L[𝕜] R₀.sqrtRangeClosure) : H →ₗ[𝕜] R₀.sqrtRangeClosure)
  have hu₀_coe : (u₀ : H) = R₀.posSqrt x := by
    simp [u₀, π, Submodule.coe_orthogonalProjectionOnto_apply]
  have hV_orth : ∀ y : Kᗮ, π (R₀.posSqrt y) ∈ Uᗮ := by
    intro y w hw
    have hR : R₀.posSqrt w ∈ K := posSqrt_mem_of_mem_shortedSubspace hK hw
    have hinner : ⟪π (R₀.posSqrt y), w⟫_𝕜 = ⟪(y : H), R₀.posSqrt w⟫_𝕜 := by
      change ⟪(π ∘L R₀.posSqrt) (y : H), w⟫_𝕜 =
        ⟪(y : H), (R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL) w⟫_𝕜
      rw [← adjoint_posSqrt_comp_subtypeL, adjoint_inner_left]
    rw [inner_eq_zero_symm, hinner, inner_eq_zero_symm]
    exact y.property _ hR
  have hnorm_split : ∀ y : Kᗮ,
      RCLike.re ⟪R₀ (x + y), x + y⟫_𝕜 =
        ‖U.starProjection u₀‖ ^ 2 + ‖Uᗮ.starProjection u₀ + π (R₀.posSqrt y)‖ ^ 2 := by
    intro y
    rw [← norm_posSqrt_apply_sq hR₀ (x + y)]
    set v := π (R₀.posSqrt y)
    have hv_coe : (v : H) = R₀.posSqrt y := by
      simp [v, π, Submodule.coe_orthogonalProjectionOnto_apply]
    have hnorm_coe : ‖R₀.posSqrt (x + y)‖ = ‖u₀ + v‖ := by
      rw [map_add, ← hu₀_coe, ← hv_coe]
      rfl
    have hU_v : U.starProjection (u₀ + v) = U.starProjection u₀ := by
      rw [map_add, (Submodule.starProjection_apply_eq_zero_iff (K := U)).mpr (hV_orth y),
        add_zero]
    have hU_orth_v : Uᗮ.starProjection (u₀ + v) = Uᗮ.starProjection u₀ + v := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr (hV_orth y)]
    rw [hnorm_coe, Submodule.norm_sq_eq_add_norm_sq_starProjection (u₀ + v) U, hU_v, hU_orth_v]
  have hle : RCLike.re ⟪R₀.shorted K x, x⟫_𝕜 ≤
      sInf ((fun y : Kᗮ ↦ RCLike.re ⟪R₀ (x + y), x + y⟫_𝕜) '' Set.univ) := by
    refine le_csInf ⟨_, ⟨0, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨y, -, rfl⟩
    dsimp only
    rw [re_inner_shorted_eq_norm_sq K x, hnorm_split y]
    linarith [sq_nonneg ‖Uᗮ.starProjection u₀ + π (R₀.posSqrt y)‖]
  have hge : sInf ((fun y : Kᗮ ↦ RCLike.re ⟪R₀ (x + y), x + y⟫_𝕜) '' Set.univ) ≤
      RCLike.re ⟪R₀.shorted K x, x⟫_𝕜 := by
    have hV_cl : Uᗮ ≤ V.topologicalClosure := by
      have : CompleteSpace K := hK.completeSpace_coe
      have hV_sub_orth : V.topologicalClosure ≤ Uᗮ := by
        refine Submodule.topologicalClosure_minimal _ ?_ U.isClosed_orthogonal
        rintro _ ⟨y, hy, rfl⟩
        exact hV_orth ⟨y, hy⟩
      have : CompleteSpace V.topologicalClosure := Submodule.topologicalClosure.completeSpace _
      intro w hw
      set w₁ := V.topologicalClosure.starProjection w
      set w₂ := w - w₁
      have hw₂_orth : w₂ ∈ (V.topologicalClosure)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal w
      have hw₂_V : w₂ ∈ Vᗮ := fun z hz ↦ hw₂_orth z (Submodule.le_topologicalClosure _ hz)
      have hw₂_U : w₂ ∈ U := by
        rw [mem_shortedSubspace_iff hK, ← K.orthogonal_orthogonal]
        intro y hy
        have hy_mem : π (R₀.posSqrt y) ∈ V := ⟨y, hy, rfl⟩
        have hzero : ⟪π (R₀.posSqrt y), w₂⟫_𝕜 = 0 := hw₂_V _ hy_mem
        have hinner : ⟪π (R₀.posSqrt y), w₂⟫_𝕜 = ⟪y, R₀.posSqrt w₂⟫_𝕜 := by
          change ⟪(π ∘L R₀.posSqrt) y, w₂⟫_𝕜 =
            ⟪y, (R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL) w₂⟫_𝕜
          rw [← adjoint_posSqrt_comp_subtypeL, adjoint_inner_left]
        rw [← hinner]
        exact hzero
      have hw₁_Uorth : w₁ ∈ Uᗮ := hV_sub_orth (Submodule.starProjection_apply_mem _ _)
      have hw₂_Uorth : w₂ ∈ Uᗮ := Uᗮ.sub_mem hw hw₁_Uorth
      have hw₂_bot : w₂ ∈ (⊥ : Submodule 𝕜 R₀.sqrtRangeClosure) := by
        rw [← U.inf_orthogonal_eq_bot]
        exact ⟨hw₂_U, hw₂_Uorth⟩
      have hw₂_zero : w₂ = 0 := (Submodule.mem_bot 𝕜).mp hw₂_bot
      have heq : w = w₁ := sub_eq_zero.mp hw₂_zero
      rw [heq]
      exact Submodule.starProjection_apply_mem _ _
    have hneg_mem : -Uᗮ.starProjection u₀ ∈ closure (V : Set R₀.sqrtRangeClosure) := by
      rw [← Submodule.topologicalClosure_coe]
      exact hV_cl (Uᗮ.neg_mem (Submodule.starProjection_apply_mem _ _))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨z, hzV, hdist⟩ := Metric.mem_closure_iff.mp hneg_mem (√ε) (Real.sqrt_pos.mpr hε)
    rcases hzV with ⟨y, hy, rfl⟩
    have hnorm_lt : ‖Uᗮ.starProjection u₀ + π (R₀.posSqrt y)‖ < √ε := by
      rw [dist_eq_norm, ← neg_add', norm_neg] at hdist
      exact hdist
    have hsq_lt : ‖Uᗮ.starProjection u₀ + π (R₀.posSqrt y)‖ ^ 2 < ε := by
      calc
        ‖Uᗮ.starProjection u₀ + π (R₀.posSqrt y)‖ ^ 2
          < (√ε) ^ 2 := pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) two_ne_zero
        _ = ε := Real.sq_sqrt hε.le
    calc
      sInf ((fun y : Kᗮ ↦ RCLike.re ⟪R₀ (x + y), x + y⟫_𝕜) '' Set.univ)
        ≤ RCLike.re ⟪R₀ (x + (⟨y, hy⟩ : Kᗮ)), x + (⟨y, hy⟩ : Kᗮ)⟫_𝕜 :=
          csInf_le (bddBelow_re_inner_add_orthogonal hR₀ K x) ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩
      _ = ‖U.starProjection u₀‖ ^ 2 + ‖Uᗮ.starProjection u₀ + π (R₀.posSqrt y)‖ ^ 2 :=
          hnorm_split ⟨y, hy⟩
      _ ≤ RCLike.re ⟪R₀.shorted K x, x⟫_𝕜 + ε := by
          rw [re_inner_shorted_eq_norm_sq K x]
          linarith
  exact le_antisymm hle hge

/-- For `0 ≤ R₀` and any closed subspace `K`, `R₀.shorted K` is bounded above by the compression
`K.starProjection ∘L R₀ ∘L K.starProjection`. -/
theorem shorted_le_starProjection_comp_starProjection {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀)
    (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] :
    R₀.shorted K ≤ K.starProjection ∘L R₀ ∘L K.starProjection := by
  have : CompleteSpace K := K.orthogonal_orthogonal ▸ Kᗮ.isClosed_orthogonal.completeSpace_coe
  have hK : IsClosed (K : Set H) := K.orthogonal_orthogonal ▸ Kᗮ.isClosed_orthogonal
  set S := R₀.shorted K
  have hPS : K.starProjection ∘L S = S := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (range_shorted_le hK ⟨x, rfl⟩)
  have hS_adj : S† = S := adjoint_shorted R₀ K
  have hSP : S ∘L K.starProjection = S := by
    have hadj := congrArg adjoint hPS
    simpa only [adjoint_comp, (isSelfAdjoint_starProjection K).adjoint_eq, hS_adj] using hadj
  have hPSP : K.starProjection ∘L S ∘L K.starProjection = S := by
    rw [← comp_assoc, hPS, hSP]
  have hpos : (K.starProjection ∘L R₀ ∘L K.starProjection - S).IsPositive := by
    have hR₀S : (R₀ - S).IsPositive := le_def.mp (shorted_le_self hR₀ K)
    have hconj := hR₀S.conj_starProjection K
    have heq : K.starProjection ∘L (R₀ - S) ∘L K.starProjection =
        K.starProjection ∘L R₀ ∘L K.starProjection - S := by
      ext x
      simp only [sub_apply, comp_apply, map_sub]
      rw [show K.starProjection (S (K.starProjection x)) = S x from
        DFunLike.congr_fun hPSP x]
    rwa [heq] at hconj
  exact le_def.mpr hpos

/-- If `0 ≤ R₀` commutes with `K.starProjection`, then `R₀.shorted K = R₀ ∘L K.starProjection`. -/
theorem shorted_eq_comp_starProjection_of_commute {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀)
    {K : Submodule 𝕜 H} [K.HasOrthogonalProjection] (hcomm : Commute R₀ K.starProjection) :
    R₀.shorted K = R₀ ∘L K.starProjection := by
  have hK : IsClosed (K : Set H) := K.orthogonal_orthogonal ▸ Kᗮ.isClosed_orthogonal
  have hcomm_comp : R₀ ∘L K.starProjection = K.starProjection ∘L R₀ := hcomm.eq
  have hP_idem : K.starProjection ∘L K.starProjection = K.starProjection :=
    (Submodule.isIdempotentElem_starProjection (K := K)).eq
  have h_eq : R₀ ∘L K.starProjection = K.starProjection ∘L R₀ ∘L K.starProjection := by
    calc
      R₀ ∘L K.starProjection = R₀ ∘L (K.starProjection ∘L K.starProjection) := by rw [hP_idem]
      _ = (R₀ ∘L K.starProjection) ∘L K.starProjection := by rw [comp_assoc]
      _ = (K.starProjection ∘L R₀) ∘L K.starProjection := by rw [hcomm_comp]
      _ = K.starProjection ∘L R₀ ∘L K.starProjection := by rw [comp_assoc]
  have hR_nonneg : 0 ≤ R₀ ∘L K.starProjection := by
    rw [h_eq, nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hR₀).conj_starProjection K
  have hR_le : R₀ ∘L K.starProjection ≤ R₀ := by
    have hQ : 1 - K.starProjection = Kᗮ.starProjection := by
      ext x
      rw [sub_apply, one_def, id_apply, sub_eq_iff_eq_add', eq_comm]
      exact K.starProjection_add_starProjection_orthogonal x
    have hcommQ : Commute R₀ Kᗮ.starProjection := by
      rw [← hQ]
      exact Commute.sub_right (Commute.one_right R₀) hcomm
    have hcommQ_comp : R₀ ∘L Kᗮ.starProjection = Kᗮ.starProjection ∘L R₀ := hcommQ.eq
    have hQ_idem : Kᗮ.starProjection ∘L Kᗮ.starProjection = Kᗮ.starProjection :=
      (Submodule.isIdempotentElem_starProjection (K := Kᗮ)).eq
    have hsub : R₀ - R₀ ∘L K.starProjection =
        Kᗮ.starProjection ∘L R₀ ∘L Kᗮ.starProjection := by
      calc
        R₀ - R₀ ∘L K.starProjection = R₀ ∘L (1 - K.starProjection) := by
          ext x
          simp
        _ = R₀ ∘L Kᗮ.starProjection := by rw [hQ]
        _ = R₀ ∘L (Kᗮ.starProjection ∘L Kᗮ.starProjection) := by rw [hQ_idem]
        _ = (R₀ ∘L Kᗮ.starProjection) ∘L Kᗮ.starProjection := by rw [comp_assoc]
        _ = (Kᗮ.starProjection ∘L R₀) ∘L Kᗮ.starProjection := by rw [hcommQ_comp]
        _ = Kᗮ.starProjection ∘L R₀ ∘L Kᗮ.starProjection := by rw [comp_assoc]
    rw [← sub_nonneg, hsub, nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hR₀).conj_starProjection Kᗮ
  have hR_range : (R₀ ∘L K.starProjection).range ≤ K := by
    rintro _ ⟨x, rfl⟩
    change (R₀ ∘L K.starProjection) x ∈ K
    rw [DFunLike.congr_fun hcomm_comp x]
    exact Submodule.starProjection_apply_mem _ _
  refine le_antisymm ?_ (le_shorted_of_le_of_range_le hK hR_nonneg hR_le hR_range)
  calc
    R₀.shorted K ≤ K.starProjection ∘L R₀ ∘L K.starProjection :=
      shorted_le_starProjection_comp_starProjection hR₀ K
    _ = R₀ ∘L K.starProjection := h_eq.symm

/-- If `0 ≤ R₀` commutes with `K.starProjection`, then `R₀.shorted K = K.starProjection ∘L R₀`. -/
theorem shorted_eq_starProjection_comp_of_commute {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀)
    {K : Submodule 𝕜 H} [K.HasOrthogonalProjection] (hcomm : Commute R₀ K.starProjection) :
    R₀.shorted K = K.starProjection ∘L R₀ :=
  (shorted_eq_comp_starProjection_of_commute hR₀ hcomm).trans hcomm.eq

end VariationalAndCommuting

section Witnesses

private noncomputable def finTwoBasis (i : Fin 2) : EuclideanSpace 𝕜 (Fin 2) :=
  EuclideanSpace.single i 1

private lemma finTwoBasis_norm (i : Fin 2) : ‖finTwoBasis (𝕜 := 𝕜) i‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin 2)).1 i

private lemma finTwoBasis_inner_self (i : Fin 2) :
    ⟪finTwoBasis (𝕜 := 𝕜) i, finTwoBasis i⟫_𝕜 = 1 := by
  simp [inner_self_eq_norm_sq_to_K, finTwoBasis_norm]

private lemma finTwoBasis_inner_ne {i j : Fin 2} (hij : i ≠ j) :
    ⟪finTwoBasis (𝕜 := 𝕜) i, finTwoBasis j⟫_𝕜 = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin 2)).2 hij

private lemma finTwoBasis_props :
    ‖finTwoBasis (𝕜 := 𝕜) 0‖ = 1 ∧ ‖finTwoBasis (𝕜 := 𝕜) 1‖ = 1 ∧
      ⟪finTwoBasis (𝕜 := 𝕜) 0, finTwoBasis 0⟫_𝕜 = 1 ∧
      ⟪finTwoBasis (𝕜 := 𝕜) 1, finTwoBasis 1⟫_𝕜 = 1 ∧
      ⟪finTwoBasis (𝕜 := 𝕜) 0, finTwoBasis 1⟫_𝕜 = 0 ∧
      ⟪finTwoBasis (𝕜 := 𝕜) 1, finTwoBasis 0⟫_𝕜 = 0 :=
  ⟨finTwoBasis_norm 0, finTwoBasis_norm 1, finTwoBasis_inner_self 0, finTwoBasis_inner_self 1,
    finTwoBasis_inner_ne (by decide), finTwoBasis_inner_ne (by decide)⟩

private lemma finTwo_eq_sum (x : EuclideanSpace 𝕜 (Fin 2)) :
    x = x 0 • finTwoBasis 0 + x 1 • finTwoBasis 1 := by
  ext i
  fin_cases i <;> simp [finTwoBasis]

private lemma finTwo_ext_basis {A B : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)}
    (h0 : A (finTwoBasis 0) = B (finTwoBasis 0))
    (h1 : A (finTwoBasis 1) = B (finTwoBasis 1)) : A = B := by
  ext x i
  have hx := finTwo_eq_sum (𝕜 := 𝕜) x
  conv_lhs => rw [hx, map_add, map_smul, map_smul, h0, h1]
  conv_rhs => rw [hx, map_add, map_smul, map_smul]

/-- Concrete non-commuting Schur-complement witness on `EuclideanSpace 𝕜 (Fin 2)`:
for `R₀ = [[2, 1], [1, 1]]` and `K = 𝕜 ∙ e₁`, `R₀.shorted K = [[0, 0], [0, 1/2]]`, satisfying
`0 < R₀.shorted K < R₀` and `R₀.shorted K ≠ R₀ ∘L K.starProjection`. -/
theorem exists_shorted_noncommute_finTwo :
    ∃ (R₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (K : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2))),
      IsClosed (K : Set (EuclideanSpace 𝕜 (Fin 2))) ∧ 0 < R₀.shorted K ∧ R₀.shorted K < R₀ ∧
        R₀.shorted K ≠ R₀ ∘L K.starProjection := by
  rcases finTwoBasis_props (𝕜 := 𝕜) with ⟨hn0, hn1, h00, h11, h01, h10⟩
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := finTwoBasis 0
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := finTwoBasis 1
  let K : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := 𝕜 ∙ e₁
  let P₀ := InnerProductSpace.rankOne 𝕜 e₀ e₀
  let P₁ := InnerProductSpace.rankOne 𝕜 e₁ e₁
  let w := e₀ + e₁
  let R₀ := P₀ + InnerProductSpace.rankOne 𝕜 w w
  let S := (2 : 𝕜)⁻¹ • P₁
  have hK_closed : IsClosed (K : Set (EuclideanSpace 𝕜 (Fin 2))) :=
    K.isClosed_of_finiteDimensional
  have hS_nonneg : 0 ≤ S := by
    rw [nonneg_iff_isPositive]
    have hhalf_pos := (RCLike.ofReal_nonneg (K := 𝕜)).mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [RCLike.ofReal_inv, RCLike.ofReal_ofNat] at hhalf_pos
    exact (InnerProductSpace.isPositive_rankOne_self e₁).smul_of_nonneg hhalf_pos
  have hhalf_two : (2 : 𝕜)⁻¹ * (2 : 𝕜) = 1 := inv_mul_cancel₀ two_ne_zero
  have hone_sub_half : (1 : 𝕜) - (2 : 𝕜)⁻¹ = (2 : 𝕜)⁻¹ := by norm_num
  have hR₀_sub_S : R₀ - S =
      (2 : 𝕜)⁻¹ • InnerProductSpace.rankOne 𝕜 ((2 : 𝕜) • e₀ + e₁) ((2 : 𝕜) • e₀ + e₁) := by
    refine finTwo_ext_basis ?_ ?_
    · change (R₀ - S) e₀ =
        ((2 : 𝕜)⁻¹ • InnerProductSpace.rankOne 𝕜 ((2 : 𝕜) • e₀ + e₁) ((2 : 𝕜) • e₀ + e₁)) e₀
      have hwe0 : ⟪w, e₀⟫_𝕜 = 1 := by rw [inner_add_left, h00, h10, add_zero]
      have hu0 : ⟪(2 : 𝕜) • e₀ + e₁, e₀⟫_𝕜 = 2 := by
        rw [inner_add_left, inner_smul_left, h00, h10, mul_one, add_zero,
          ← RCLike.ofReal_ofNat 2, RCLike.conj_ofReal]
      dsimp only [R₀, S, P₀, P₁]
      rw [sub_apply, add_apply, smul_apply, smul_apply,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        h00, hwe0, h10, hu0, one_smul, one_smul, zero_smul, smul_zero, sub_zero,
        smul_smul, hhalf_two, one_smul]
      dsimp only [w]
      module
    · change (R₀ - S) e₁ =
        ((2 : 𝕜)⁻¹ • InnerProductSpace.rankOne 𝕜 ((2 : 𝕜) • e₀ + e₁) ((2 : 𝕜) • e₀ + e₁)) e₁
      have hwe1 : ⟪w, e₁⟫_𝕜 = 1 := by rw [inner_add_left, h01, h11, zero_add]
      have hu1 : ⟪(2 : 𝕜) • e₀ + e₁, e₁⟫_𝕜 = 1 := by
        rw [inner_add_left, inner_smul_left, h01, h11, mul_zero, zero_add]
      dsimp only [R₀, S, P₀, P₁]
      rw [sub_apply, add_apply, smul_apply, smul_apply,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        h01, hwe1, h11, hu1, zero_smul, zero_add, one_smul, one_smul, one_smul,
        smul_add, smul_smul, hhalf_two, one_smul]
      dsimp only [w]
      rw [add_sub_assoc]
      congr 1
      calc
        e₁ - (2 : 𝕜)⁻¹ • e₁ = ((1 : 𝕜) - (2 : 𝕜)⁻¹) • e₁ := by rw [sub_smul, one_smul]
        _ = (2 : 𝕜)⁻¹ • e₁ := by rw [hone_sub_half]
  have hSR₀ : S ≤ R₀ := by
    rw [← sub_nonneg, hR₀_sub_S, nonneg_iff_isPositive]
    have hhalf_pos := (RCLike.ofReal_nonneg (K := 𝕜)).mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [RCLike.ofReal_inv, RCLike.ofReal_ofNat] at hhalf_pos
    exact (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg hhalf_pos
  have hS_range : S.range ≤ K := by
    rintro _ ⟨x, rfl⟩
    change S x ∈ 𝕜 ∙ e₁
    rw [Submodule.mem_span_singleton]
    refine ⟨(2 : 𝕜)⁻¹ * ⟪e₁, x⟫_𝕜, ?_⟩
    simp [S, P₁, InnerProductSpace.rankOne_apply, mul_smul]
  have hgreatest :
      IsGreatest {R : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) |
        0 ≤ R ∧ R ≤ R₀ ∧ R.range ≤ K} S := by
    refine ⟨⟨hS_nonneg, hSR₀, hS_range⟩, ?_⟩
    rintro R ⟨hR0, hRR₀, hR_range⟩
    have hR_pos := nonneg_iff_isPositive.mp hR0
    have hRe0 : R e₀ = 0 := by
      refine ext_inner_right 𝕜 fun y ↦ ?_
      rw [hR_pos.inner_left_eq_inner_right, inner_zero_left]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hR_range ⟨y, rfl⟩)
      change ⟪e₀, (R : _ →ₗ[𝕜] _) y⟫_𝕜 = 0
      rw [← hc, inner_smul_right, h01, mul_zero]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hR_range ⟨e₁, rfl⟩)
    have hRe1 : R e₁ = a • e₁ := ha.symm
    have ha_real : (RCLike.re a : 𝕜) = a := by
      have hs : ⟪R e₁, e₁⟫_𝕜 = ⟪e₁, R e₁⟫_𝕜 := hR_pos.inner_left_eq_inner_right e₁ e₁
      rw [hRe1, inner_smul_left, inner_smul_right, h11, mul_one, mul_one] at hs
      exact RCLike.conj_eq_iff_re.mp hs
    let z : EuclideanSpace 𝕜 (Fin 2) := e₀ - (2 : 𝕜) • e₁
    have hR₀z : R₀ z = -e₁ := by
      have hwz : ⟪w, z⟫_𝕜 = -1 := by
        rw [inner_sub_right, inner_smul_right]
        have hwe0 : ⟪w, e₀⟫_𝕜 = 1 := by rw [inner_add_left, h00, h10, add_zero]
        have hwe1 : ⟪w, e₁⟫_𝕜 = 1 := by rw [inner_add_left, h01, h11, zero_add]
        rw [hwe0, hwe1]
        ring
      have h0z : ⟪e₀, z⟫_𝕜 = 1 := by
        rw [inner_sub_right, inner_smul_right, h00, h01, mul_zero, sub_zero]
      dsimp only [R₀, P₀]
      rw [add_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        h0z, hwz, one_smul]
      dsimp only [w]
      module
    have hRz : R z = -((2 : 𝕜) * a) • e₁ := by
      simp [z, map_sub, map_smul, hRe0, hRe1, smul_smul]
    have hle_z : RCLike.re ⟪R z, z⟫_𝕜 ≤ RCLike.re ⟪R₀ z, z⟫_𝕜 := by
      have hpos := (le_def.mp hRR₀).re_inner_nonneg_left z
      simp only [sub_apply, inner_sub_left, map_sub] at hpos
      linarith
    have hinner_Rz : RCLike.re ⟪R z, z⟫_𝕜 = 4 * RCLike.re a := by
      have h2a_conj : starRingEnd 𝕜 (-((2 : 𝕜) * a)) = -((2 : 𝕜) * a) := by
        rw [← ha_real, ← RCLike.ofReal_ofNat 2, ← RCLike.ofReal_mul, ← RCLike.ofReal_neg,
          RCLike.conj_ofReal]
      have hcalc : ⟪R z, z⟫_𝕜 = ((4 : ℝ) : 𝕜) * a := by
        rw [hRz, inner_smul_left, h2a_conj, inner_sub_right, inner_smul_right,
          h10, h11, mul_one, zero_sub]
        rw [← ha_real]
        norm_cast
        norm_num
        ring
      conv_lhs => rw [hcalc, ← ha_real, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    have hinner_R₀z : RCLike.re ⟪R₀ z, z⟫_𝕜 = 2 := by
      have hcalc : ⟪R₀ z, z⟫_𝕜 = (2 : ℝ) := by
        rw [hR₀z, inner_neg_left, inner_sub_right, inner_smul_right,
          h10, h11, mul_one, zero_sub, neg_neg, RCLike.ofReal_ofNat]
      rw [hcalc, RCLike.ofReal_re]
    have ha_le : RCLike.re a ≤ (2 : ℝ)⁻¹ := by linarith
    have hR_eq : R = a • P₁ := by
      refine finTwo_ext_basis ?_ ?_
      · dsimp only [P₁]
        rw [hRe0, smul_apply, InnerProductSpace.rankOne_apply, h10, zero_smul, smul_zero]
      · dsimp only [P₁]
        rw [hRe1, smul_apply, InnerProductSpace.rankOne_apply, h11, one_smul]
    have hsub_eq : S - R = (((2 : ℝ)⁻¹ - RCLike.re a : ℝ) : 𝕜) • P₁ := by
      conv_lhs => rw [hR_eq, ← ha_real]
      dsimp only [S]
      rw [RCLike.ofReal_sub, RCLike.ofReal_inv, RCLike.ofReal_ofNat, sub_smul]
    rw [← sub_nonneg, hsub_eq, nonneg_iff_isPositive]
    exact (InnerProductSpace.isPositive_rankOne_self e₁).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := 𝕜)).mpr (sub_nonneg.mpr ha_le))
  have hshort_eq : R₀.shorted K = S := (eq_shorted_of_isGreatest hK_closed hgreatest).symm
  have hS_ne0 : S ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : _ →L[𝕜] _ ↦ f e₁) h
    dsimp only [S, P₁] at h1
    rw [smul_apply, InnerProductSpace.rankOne_apply, h11, one_smul, zero_apply] at h1
    have hhalf : (2 : 𝕜)⁻¹ ≠ 0 := inv_ne_zero two_ne_zero
    have he1_0 : e₁ = 0 := (smul_eq_zero.mp h1).resolve_left hhalf
    have hnorm0 : ‖e₁‖ = 0 := by rw [he1_0, norm_zero]
    linarith
  have hS_neR₀ : S ≠ R₀ := fun h ↦ by
    have h0 := congrArg (fun f : _ →L[𝕜] _ ↦ f e₀) h
    have hSe0 : S e₀ = 0 := by
      dsimp only [S, P₁]
      rw [smul_apply, InnerProductSpace.rankOne_apply, h10, zero_smul, smul_zero]
    have hR₀e0 : R₀ e₀ = (2 : 𝕜) • e₀ + e₁ := by
      have hwe0 : ⟪w, e₀⟫_𝕜 = 1 := by rw [inner_add_left, h00, h10, add_zero]
      dsimp only [R₀, P₀]
      rw [add_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        h00, hwe0, one_smul, one_smul]
      dsimp only [w]
      module
    rw [hSe0, hR₀e0] at h0
    have hinner := congrArg (fun v ↦ ⟪e₀, v⟫_𝕜) h0
    rw [inner_zero_right, inner_add_right, inner_smul_right, h00, h01, mul_one,
      add_zero] at hinner
    exact two_ne_zero hinner.symm
  have hne_comp : R₀.shorted K ≠ R₀ ∘L K.starProjection := fun h ↦ by
    rw [hshort_eq] at h
    have h1 := congrArg (fun f : _ →L[𝕜] _ ↦ f e₁) h
    have hPe1 : K.starProjection e₁ = e₁ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self e₁)
    have hR₀e1 : R₀ e₁ = e₀ + e₁ := by
      have hwe1 : ⟪w, e₁⟫_𝕜 = 1 := by rw [inner_add_left, h01, h11, zero_add]
      dsimp only [R₀, P₀]
      rw [add_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        h01, hwe1, zero_smul, zero_add, one_smul]
    have hSe1 : S e₁ = (2 : 𝕜)⁻¹ • e₁ := by
      dsimp only [S, P₁]
      rw [smul_apply, InnerProductSpace.rankOne_apply, h11, one_smul]
    rw [comp_apply, hPe1, hR₀e1, hSe1] at h1
    have hinner := congrArg (fun v ↦ ⟪e₀, v⟫_𝕜) h1
    rw [inner_smul_right, inner_add_right, h00, h01, mul_zero, add_zero] at hinner
    exact zero_ne_one hinner
  exact ⟨R₀, K, hK_closed, hshort_eq ▸ lt_of_le_of_ne hS_nonneg hS_ne0.symm,
    hshort_eq ▸ lt_of_le_of_ne hSR₀ hS_neR₀, hne_comp⟩

/-- Concrete commuting witness on `EuclideanSpace 𝕜 (Fin 2)`: for `R₀ = 2 • P₀ + P₁` and
`K = 𝕜 ∙ e₀`, `Commute R₀ K.starProjection`, `R₀.shorted K = R₀ ∘L K.starProjection = 2 • P₀`, and
`0 < R₀.shorted K < R₀`. -/
theorem exists_shorted_commute_finTwo :
    ∃ (R₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (K : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2))),
      0 < R₀.shorted K ∧ R₀.shorted K < R₀ ∧ Commute R₀ K.starProjection ∧
        R₀.shorted K = R₀ ∘L K.starProjection := by
  rcases finTwoBasis_props (𝕜 := 𝕜) with ⟨hn0, hn1, h00, h11, h01, h10⟩
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := finTwoBasis 0
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := finTwoBasis 1
  let K : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := 𝕜 ∙ e₀
  let P₀ := InnerProductSpace.rankOne 𝕜 e₀ e₀
  let P₁ := InnerProductSpace.rankOne 𝕜 e₁ e₁
  let R₀ := (2 : 𝕜) • P₀ + P₁
  have hP0_nonneg : 0 ≤ P₀ :=
    nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP1_nonneg : 0 ≤ P₁ :=
    nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₁)
  have h2P0_nonneg : 0 ≤ (2 : 𝕜) • P₀ := by
    rw [nonneg_iff_isPositive]
    have h2_nonneg := (RCLike.ofReal_nonneg (K := 𝕜)).mpr (by norm_num : (0 : ℝ) ≤ 2)
    rw [RCLike.ofReal_ofNat] at h2_nonneg
    exact (InnerProductSpace.isPositive_rankOne_self e₀).smul_of_nonneg h2_nonneg
  have hR₀_nonneg : 0 ≤ R₀ := add_nonneg h2P0_nonneg hP1_nonneg
  have hK_proj : K.starProjection = P₀ := by
    have hs0 : IsStarProjection P₀ := InnerProductSpace.isStarProjection_rankOne_self hn0
    obtain ⟨_, hP0_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hs0
    have hrange : P₀.range = K := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨⟪e₀, x⟫_𝕜, rfl⟩
      · intro y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        refine ⟨c • e₀, ?_⟩
        dsimp only [P₀, e₀]
        simp [InnerProductSpace.rankOne_apply, hn0]
    rw [hP0_eq, Submodule.starProjection_inj.mpr hrange]
  have hcomm : Commute R₀ K.starProjection := by
    change R₀ ∘L K.starProjection = K.starProjection ∘L R₀
    rw [hK_proj]
    refine finTwo_ext_basis ?_ ?_
    · change (R₀ ∘L P₀) e₀ = (P₀ ∘L R₀) e₀
      dsimp only [R₀, P₀, P₁, e₀, e₁]
      simp only [comp_apply, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
        inner_smul_right, h00, h10, one_smul, zero_smul, add_zero, mul_one]
    · change (R₀ ∘L P₀) e₁ = (P₀ ∘L R₀) e₁
      dsimp only [R₀, P₀, P₁, e₀, e₁]
      simp only [comp_apply, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
        h01, h11, one_smul, zero_smul, smul_zero, zero_add, map_zero]
  have hshort : R₀.shorted K = R₀ ∘L K.starProjection :=
    shorted_eq_comp_starProjection_of_commute hR₀_nonneg hcomm
  have hcomp_eq : R₀ ∘L K.starProjection = (2 : 𝕜) • P₀ := by
    rw [hK_proj]
    refine finTwo_ext_basis ?_ ?_
    · dsimp only [R₀, P₀, P₁]
      rw [comp_apply, smul_apply, InnerProductSpace.rankOne_apply, h00, one_smul,
        add_apply, smul_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        h00, h10, one_smul, zero_smul, add_zero]
    · dsimp only [R₀, P₀, P₁]
      rw [comp_apply, smul_apply, InnerProductSpace.rankOne_apply, h01, zero_smul,
        map_zero, smul_zero]
  have hne0 : (2 : 𝕜) • P₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : _ →L[𝕜] _ ↦ f e₀) h
    dsimp only [P₀] at h0
    rw [smul_apply, InnerProductSpace.rankOne_apply, h00, one_smul, zero_apply] at h0
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    have he0_0 : e₀ = 0 := (smul_eq_zero.mp h0).resolve_left h2
    have hnorm0 : ‖e₀‖ = 0 := by rw [he0_0, norm_zero]
    linarith
  have hneR₀ : (2 : 𝕜) • P₀ ≠ R₀ := fun h ↦ by
    have h1 := congrArg (fun f : _ →L[𝕜] _ ↦ f e₁) h
    dsimp only [R₀, P₀, P₁] at h1
    rw [smul_apply, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, h01, h11, zero_smul, smul_zero, zero_add,
      one_smul] at h1
    have hnorm0 : ‖e₁‖ = 0 := by rw [← h1, norm_zero]
    linarith
  have hltR₀ : (2 : 𝕜) • P₀ < R₀ := by
    refine lt_of_le_of_ne ?_ hneR₀
    rw [← sub_nonneg]
    simpa [R₀] using hP1_nonneg
  exact ⟨R₀, K, hshort ▸ hcomp_eq ▸ lt_of_le_of_ne h2P0_nonneg hne0.symm,
    hshort ▸ hcomp_eq ▸ hltR₀, hcomm, hshort⟩

/-- Concrete zero-shorted witness on `EuclideanSpace 𝕜 (Fin 2)`: for the rank-one positive
operator `R₀ = rankOne 𝕜 (e₀ + e₁) (e₀ + e₁)` and `K = 𝕜 ∙ e₀`, one has `0 < R₀`, `K ≠ ⊥`,
`K ≠ ⊤`, and `R₀.shorted K = 0`. -/
theorem exists_shorted_eq_zero_finTwo :
    ∃ (R₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (K : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2))),
      0 < R₀ ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ R₀.shorted K = 0 := by
  rcases finTwoBasis_props (𝕜 := 𝕜) with ⟨hn0, hn1, h00, h11, h01, h10⟩
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := finTwoBasis 0
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := finTwoBasis 1
  let K : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := 𝕜 ∙ e₀
  let w := e₀ + e₁
  let R₀ := InnerProductSpace.rankOne 𝕜 w w
  have hR₀_nonneg : 0 ≤ R₀ :=
    nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self w)
  have hR₀_ne0 : R₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : _ →L[𝕜] _ ↦ f e₀) h
    have hwe0 : ⟪w, e₀⟫_𝕜 = 1 := by rw [inner_add_left, h00, h10, add_zero]
    rw [InnerProductSpace.rankOne_apply, hwe0, one_smul, zero_apply] at h0
    have hinner := congrArg (fun v ↦ ⟪e₀, v⟫_𝕜) h0
    rw [inner_add_right, inner_zero_right, h00, h01, add_zero] at hinner
    exact one_ne_zero hinner
  have hK_ne_bot : K ≠ ⊥ := fun h ↦ by
    have he0 : e₀ ∈ (⊥ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2))) :=
      h ▸ Submodule.mem_span_singleton_self e₀
    rw [Submodule.mem_bot] at he0
    have hnorm0 : ‖e₀‖ = 0 := by rw [he0, norm_zero]
    linarith
  have hK_ne_top : K ≠ ⊤ := fun h ↦ by
    have he1 : e₁ ∈ K := h ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he1
    have hinner := congrArg (fun v ↦ ⟪e₁, v⟫_𝕜) hc
    rw [inner_smul_right, h10, h11, mul_zero] at hinner
    exact zero_ne_one hinner
  have hK_closed : IsClosed (K : Set (EuclideanSpace 𝕜 (Fin 2))) := K.isClosed_of_finiteDimensional
  have hgreatest :
      IsGreatest {R : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) |
        0 ≤ R ∧ R ≤ R₀ ∧ R.range ≤ K} 0 := by
    refine ⟨⟨le_rfl, hR₀_nonneg, by simp⟩, ?_⟩
    rintro R ⟨hR0, hRR₀, hR_range⟩
    have hR_pos := nonneg_iff_isPositive.mp hR0
    have hRe1 : R e₁ = 0 := by
      refine ext_inner_right 𝕜 fun y ↦ ?_
      rw [hR_pos.inner_left_eq_inner_right, inner_zero_left]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hR_range ⟨y, rfl⟩)
      change ⟪e₁, (R : _ →ₗ[𝕜] _) y⟫_𝕜 = 0
      rw [← hc, inner_smul_right, h10, mul_zero]
    let z : EuclideanSpace 𝕜 (Fin 2) := e₀ - e₁
    have hR₀z : R₀ z = 0 := by
      have hwz : ⟪w, z⟫_𝕜 = 0 := by
        rw [inner_sub_right, inner_add_left, inner_add_left, h00, h10, h01, h11]
        ring
      rw [InnerProductSpace.rankOne_apply, hwz, zero_smul]
    have hRz : R z = 0 := by
      have hre : RCLike.re ⟪R z, z⟫_𝕜 ≤ RCLike.re ⟪R₀ z, z⟫_𝕜 := by
        have hpos := (le_def.mp hRR₀).re_inner_nonneg_left z
        simp only [sub_apply, inner_sub_left, map_sub] at hpos
        linarith
      have hsq : ‖R.posSqrt z‖ ^ 2 = 0 := by
        refine le_antisymm ?_ (sq_nonneg _)
        rw [norm_posSqrt_apply_sq hR0 z]
        simpa [hR₀z] using hre
      have hsqrt0 : R.posSqrt z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [← posSqrt_posSqrt_apply hR0 z, hsqrt0, map_zero]
    have hRe0 : R e₀ = 0 := by
      have hsub : R e₀ - R e₁ = 0 := by simpa [z, map_sub] using hRz
      rwa [hRe1, sub_zero] at hsub
    have hR_eq : R = 0 := finTwo_ext_basis (by rw [hRe0, zero_apply]) (by rw [hRe1, zero_apply])
    rw [hR_eq]
  exact ⟨R₀, K, lt_of_le_of_ne hR₀_nonneg hR₀_ne0.symm, hK_ne_bot, hK_ne_top,
    (eq_shorted_of_isGreatest hK_closed hgreatest).symm⟩

end Witnesses

end ContinuousLinearMap
