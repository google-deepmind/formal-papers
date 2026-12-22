module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Normal-Frame Affine `k`-Plane Geometry and Tilt Lemma

This file develops the linear-algebraic and geometric primitives for affine `k`-planes in `ℝ^d`
represented by a basepoint `p` and an orthonormal `(d - k)`-frame `w` of unit normals:

- Orthogonal projections `normalProjCLM`, `tangentProjCLM`, and affine projection `affinePlaneProj`
  with idempotence, self-adjointness, Pythagoras, and quadratic projection-interaction bounds.
- Existence of an orthonormal tangent isometry (`exists_orthonormal_tangent_isometry`).
- The Gram–Schmidt **`k`-plane Tilt Lemma** (`plane_tilt_of_separated_points`).
- Euclidean volume packing bound for separated finite sets (`card_separated_in_ball_le`).
-/

open scoped InnerProductSpace BigOperators
open Metric Set MeasureTheory

public section

/-- Orthogonal projection onto the normal `(d - k)`-space spanned by `w`. -/
noncomputable def normalProjCLM {d k : ℕ}
    (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ a : Fin (d - k), (innerSL ℝ (w a)).smulRight (w a)

/-- Orthogonal projection onto the tangent `k`-space orthogonal to `w`. -/
noncomputable def tangentProjCLM {d k : ℕ}
    (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - normalProjCLM w

/-- Affine orthogonal projection onto the `k`-plane through `p` with normal frame `w`. -/
noncomputable def affinePlaneProj {d k : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  y - normalProjCLM w (y - p)

@[simp]
theorem normalProjCLM_apply {d k : ℕ} (w : Fin (d - k) → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    normalProjCLM w v = ∑ a : Fin (d - k), ⟪w a, v⟫_ℝ • w a := by
  simp [normalProjCLM, ContinuousLinearMap.smulRight_apply]

@[simp]
theorem tangentProjCLM_apply {d k : ℕ} (w : Fin (d - k) → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    tangentProjCLM w v = v - normalProjCLM w v := by
  simp [tangentProjCLM]

@[simp]
theorem affinePlaneProj_apply {d k : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    affinePlaneProj p w y = y - normalProjCLM w (y - p) := by
  unfold affinePlaneProj; rfl

theorem normalProjCLM_sub_eq_neg_tangentProjCLM_sub {d k : ℕ}
    (w₁ w₂ : Fin (d - k) → EuclideanSpace ℝ (Fin d)) :
    normalProjCLM w₁ - normalProjCLM w₂ = -(tangentProjCLM w₁ - tangentProjCLM w₂) := by
  ext v
  simp

theorem norm_normalProjCLM_sub_eq {d k : ℕ}
    (w₁ w₂ : Fin (d - k) → EuclideanSpace ℝ (Fin d)) :
    ‖normalProjCLM w₁ - normalProjCLM w₂‖ =
      ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ := by
  rw [normalProjCLM_sub_eq_neg_tangentProjCLM_sub, norm_neg]

theorem normalProjCLM_idem {d k : ℕ} {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (v : EuclideanSpace ℝ (Fin d)) :
    normalProjCLM w (normalProjCLM w v) = normalProjCLM w v := by
  simp only [normalProjCLM_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single a]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw.1 a, one_pow, mul_one]
  · intro b _ hba
    rw [real_inner_smul_right, hw.2 hba.symm, mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem tangentProjCLM_normalProjCLM {d k : ℕ} {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (v : EuclideanSpace ℝ (Fin d)) :
    tangentProjCLM w (normalProjCLM w v) = 0 := by
  rw [tangentProjCLM_apply, normalProjCLM_idem hw, sub_self]

theorem normalProjCLM_tangentProjCLM {d k : ℕ} {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (v : EuclideanSpace ℝ (Fin d)) :
    normalProjCLM w (tangentProjCLM w v) = 0 := by
  rw [tangentProjCLM_apply, map_sub, normalProjCLM_idem hw, sub_self]

theorem tangentProjCLM_idem {d k : ℕ} {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (v : EuclideanSpace ℝ (Fin d)) :
    tangentProjCLM w (tangentProjCLM w v) = tangentProjCLM w v := by
  rw [tangentProjCLM_apply, normalProjCLM_tangentProjCLM hw, sub_zero]

theorem normalProjCLM_selfAdjoint {d k : ℕ} (w : Fin (d - k) → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪normalProjCLM w u, v⟫_ℝ = ⟪u, normalProjCLM w v⟫_ℝ := by
  simp only [normalProjCLM_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [real_inner_comm u (w a), mul_comm]

theorem inner_tangentProjCLM_normalProjCLM {d k : ℕ}
    {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)} (hw : Orthonormal ℝ w)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪tangentProjCLM w u, normalProjCLM w v⟫_ℝ = 0 := by
  rw [← normalProjCLM_selfAdjoint, normalProjCLM_tangentProjCLM hw, inner_zero_left]

theorem norm_sq_normalProjCLM {d k : ℕ} {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (v : EuclideanSpace ℝ (Fin d)) :
    ‖normalProjCLM w v‖ ^ 2 = ∑ a : Fin (d - k), ⟪w a, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, normalProjCLM_selfAdjoint, normalProjCLM_idem hw,
    normalProjCLM_apply, inner_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm v (w a), sq]

theorem norm_sq_eq_tangent_add_normal {d k : ℕ} {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ‖tangentProjCLM w v‖ ^ 2 + ‖normalProjCLM w v‖ ^ 2 := by
  have hsum : v = tangentProjCLM w v + normalProjCLM w v := by simp
  conv_lhs => rw [hsum]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_tangentProjCLM_normalProjCLM hw,
    real_inner_comm (tangentProjCLM w v) (normalProjCLM w v),
    inner_tangentProjCLM_normalProjCLM hw, add_zero, zero_add,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem norm_normalProjCLM_le {d k : ℕ} {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (v : EuclideanSpace ℝ (Fin d)) :
    ‖normalProjCLM w v‖ ≤ ‖v‖ := by
  have h := norm_sq_eq_tangent_add_normal hw v
  nlinarith [norm_nonneg (normalProjCLM w v), norm_nonneg v, sq_nonneg ‖tangentProjCLM w v‖]

theorem norm_tangentProjCLM_le {d k : ℕ} {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (v : EuclideanSpace ℝ (Fin d)) :
    ‖tangentProjCLM w v‖ ≤ ‖v‖ := by
  have h := norm_sq_eq_tangent_add_normal hw v
  nlinarith [norm_nonneg (tangentProjCLM w v), norm_nonneg v, sq_nonneg ‖normalProjCLM w v‖]

theorem norm_tangentProjCLM_normalProjCLM_le {d k : ℕ}
    {w₀ w₁ : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw₀ : Orthonormal ℝ w₀) (hw₁ : Orthonormal ℝ w₁) (v : EuclideanSpace ℝ (Fin d)) :
    ‖tangentProjCLM w₀ (normalProjCLM w₁ v)‖ ≤
      ‖tangentProjCLM w₁ - tangentProjCLM w₀‖ * ‖normalProjCLM w₁ v‖ := by
  have hrew : tangentProjCLM w₀ (normalProjCLM w₁ v) =
      tangentProjCLM w₀ ((normalProjCLM w₁ - normalProjCLM w₀) (normalProjCLM w₁ v)) := by
    rw [sub_apply, map_sub, normalProjCLM_idem hw₁,
      tangentProjCLM_normalProjCLM hw₀, sub_zero]
  rw [hrew, ← norm_normalProjCLM_sub_eq]
  calc ‖tangentProjCLM w₀ ((normalProjCLM w₁ - normalProjCLM w₀) (normalProjCLM w₁ v))‖
      ≤ ‖(normalProjCLM w₁ - normalProjCLM w₀) (normalProjCLM w₁ v)‖ :=
        norm_tangentProjCLM_le hw₀ _
    _ ≤ ‖normalProjCLM w₁ - normalProjCLM w₀‖ * ‖normalProjCLM w₁ v‖ :=
        ContinuousLinearMap.le_opNorm _ _

theorem affinePlaneProj_sub_eq {d k : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    affinePlaneProj p w y₁ - affinePlaneProj p w y₂ = tangentProjCLM w (y₁ - y₂) := by
  simp only [affinePlaneProj_apply, tangentProjCLM_apply]
  have h : normalProjCLM w (y₁ - p) - normalProjCLM w (y₂ - p) =
      normalProjCLM w (y₁ - y₂) := by
    rw [← map_sub]; congr 1; abel
  calc (y₁ - normalProjCLM w (y₁ - p)) - (y₂ - normalProjCLM w (y₂ - p))
      = (y₁ - y₂) - (normalProjCLM w (y₁ - p) - normalProjCLM w (y₂ - p)) := by abel
    _ = (y₁ - y₂) - normalProjCLM w (y₁ - y₂) := by rw [h]

theorem normalProjCLM_affinePlaneProj_sub {d k : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)} (hw : Orthonormal ℝ w)
    (y : EuclideanSpace ℝ (Fin d)) :
    normalProjCLM w (affinePlaneProj p w y - p) = 0 := by
  have h : affinePlaneProj p w y - p = tangentProjCLM w (y - p) := by
    simp only [affinePlaneProj_apply, tangentProjCLM_apply]; abel
  rw [h, normalProjCLM_tangentProjCLM hw]

theorem affinePlaneProj_eq_self_of_normalProjCLM_eq_zero {d k : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (w : Fin (d - k) → EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : normalProjCLM w (y - p) = 0) :
    affinePlaneProj p w y = y := by
  rw [affinePlaneProj_apply, hy, sub_zero]

theorem exists_orthonormal_tangent_isometry {d k : ℕ} (hk : k ≤ d)
    {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)} (hw : Orthonormal ℝ w) :
    ∃ ι : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ u, normalProjCLM w (ι u) = 0) ∧
      (∀ v, normalProjCLM w v = 0 → ∃ u, ι u = v) := by
  let E := EuclideanSpace ℝ (Fin d)
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range w)
  have hW_dim : Module.finrank ℝ W = d - k := by
    rw [finrank_span_eq_card hw.linearIndependent, Fintype.card_fin]
  have hK_dim : Module.finrank ℝ Wᗮ = k := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin, hW_dim] at hadd
    omega
  let bK : OrthonormalBasis (Fin k) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (Fintype.equivOfCardEq (by simp [hK_dim]))
  let ι : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E :=
    Wᗮ.subtypeₗᵢ.comp bK.repr.symm.toLinearIsometry
  have hmem_iff : ∀ v : E, v ∈ Wᗮ ↔ normalProjCLM w v = 0 := fun v ↦ by
    constructor
    · intro hv
      rw [normalProjCLM_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hwa : w a ∈ W := Submodule.subset_span ⟨a, rfl⟩
      rw [hv (w a) hwa, zero_smul]
    · intro hv
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ ↦ ⟪u, v⟫_ℝ = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨a, rfl⟩
        have hsq : ∑ b : Fin (d - k), ⟪w b, v⟫_ℝ ^ 2 = 0 := by
          rw [← norm_sq_normalProjCLM hw, hv, norm_zero, zero_pow two_ne_zero]
        have hsingle := Finset.single_le_sum
          (fun b _ ↦ sq_nonneg ⟪w b, v⟫_ℝ) (Finset.mem_univ a)
        have hterm : ⟪w a, v⟫_ℝ ^ 2 = 0 := le_antisymm (hsingle.trans hsq.le) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hterm
      · exact inner_zero_left v
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [real_inner_smul_left, hx, mul_zero]
  refine ⟨ι, fun u ↦ (hmem_iff _).mp (bK.repr.symm u).property, fun v hv ↦ ?_⟩
  refine ⟨bK.repr ⟨v, (hmem_iff v).mpr hv⟩, ?_⟩
  simp [ι]

private noncomputable def frameProjCLM {d k : ℕ}
    (e : Fin k → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin k, (innerSL ℝ (e j)).smulRight (e j)

private lemma frameProjCLM_apply {d k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    frameProjCLM e v = ∑ j : Fin k, ⟪e j, v⟫_ℝ • e j := by
  simp [frameProjCLM, ContinuousLinearMap.smulRight_apply]

private lemma norm_sq_frameProjCLM {d k : ℕ} {e : Fin k → EuclideanSpace ℝ (Fin d)}
    (he : Orthonormal ℝ e) (v : EuclideanSpace ℝ (Fin d)) :
    ‖frameProjCLM e v‖ ^ 2 = ∑ j : Fin k, ⟪e j, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frameProjCLM_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he.1 j, one_pow, mul_one, sq]
  · intro j' _ hne; rw [real_inner_smul_right, he.2 hne.symm, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma norm_tangentProjCLM_sub_frameProjCLM_le {d k : ℕ} (hk : k ≤ d)
    {w : Fin (d - k) → EuclideanSpace ℝ (Fin d)} (hw : Orthonormal ℝ w)
    {e : Fin k → EuclideanSpace ℝ (Fin d)} (he : Orthonormal ℝ e) :
    ‖tangentProjCLM w - frameProjCLM e‖ ≤
      Real.sqrt (2 * ∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2) := by
  obtain ⟨ι, hι_ker, hι_surj⟩ := exists_orthonormal_tangent_isometry hk hw
  let b : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ ι (EuclideanSpace.basisFun (Fin k) ℝ i)
  have hb_orth : Orthonormal ℝ b := by
    refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
    · dsimp only [b]; rw [ι.norm_map]; exact (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.1 i
    · dsimp only [b]; rw [ι.inner_map_map]
      exact (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.2 hne
  have htan_eq : ∀ v, tangentProjCLM w v = ∑ i : Fin k, ⟪b i, v⟫_ℝ • b i := fun v ↦ by
    obtain ⟨u, hu⟩ := hι_surj (tangentProjCLM w v) (normalProjCLM_tangentProjCLM hw v)
    have hu_exp : u = ∑ i : Fin k, ⟪EuclideanSpace.basisFun (Fin k) ℝ i, u⟫_ℝ •
        EuclideanSpace.basisFun (Fin k) ℝ i :=
      ((EuclideanSpace.basisFun (Fin k) ℝ).sum_repr' u).symm
    have hmap : ι u = ∑ i : Fin k, ⟪b i, ι u⟫_ℝ • b i := by
      conv_lhs => rw [hu_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ι.inner_map_map]
    rw [← hu, hmap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi_eq : ⟪b i, tangentProjCLM w v⟫_ℝ = ⟪b i, v⟫_ℝ := by
      rw [tangentProjCLM_apply, inner_sub_right, ← normalProjCLM_selfAdjoint,
        hι_ker, inner_zero_left, sub_zero]
    rw [hu, hbi_eq]
  have hdual_sum : ∑ i : Fin k, ‖b i - frameProjCLM e (b i)‖ ^ 2 =
      ∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2 := by
    have h1 : ∀ i, ‖b i - frameProjCLM e (b i)‖ ^ 2 =
        1 - ∑ j : Fin k, ⟪b i, e j⟫_ℝ ^ 2 := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, hb_orth.1 i, one_pow,
        real_inner_self_eq_norm_sq, norm_sq_frameProjCLM he]
      have hcross : ⟪b i, frameProjCLM e (b i)⟫_ℝ =
          ∑ j : Fin k, ⟪e j, b i⟫_ℝ ^ 2 := by
        rw [frameProjCLM_apply, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right, real_inner_comm (b i) (e j), sq]
      rw [real_inner_comm (b i) (frameProjCLM e (b i)), hcross]
      have hcomm : ∑ j : Fin k, ⟪e j, b i⟫_ℝ ^ 2 =
          ∑ j : Fin k, ⟪b i, e j⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
      linarith
    have h2 : ∀ j, ‖normalProjCLM w (e j)‖ ^ 2 =
        1 - ∑ i : Fin k, ⟪b i, e j⟫_ℝ ^ 2 := fun j ↦ by
      have hpyth := norm_sq_eq_tangent_add_normal hw (e j)
      rw [he.1 j, one_pow] at hpyth
      have htan_sq : ‖tangentProjCLM w (e j)‖ ^ 2 =
          ∑ i : Fin k, ⟪b i, e j⟫_ℝ ^ 2 := by
        rw [htan_eq (e j), ← frameProjCLM_apply b (e j), norm_sq_frameProjCLM hb_orth]
      linarith
    simp_rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_comm]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hdecomp : (tangentProjCLM w - frameProjCLM e) v =
      -(normalProjCLM w (frameProjCLM e v)) + tangentProjCLM w (v - frameProjCLM e v) := by
    rw [sub_apply, map_sub, tangentProjCLM_apply w (frameProjCLM e v)]
    abel
  have horth_terms :
      ⟪-(normalProjCLM w (frameProjCLM e v)),
        tangentProjCLM w (v - frameProjCLM e v)⟫_ℝ = 0 := by
    rw [inner_neg_left, real_inner_comm, inner_tangentProjCLM_normalProjCLM hw, neg_zero]
  have hnorm_sq : ‖(tangentProjCLM w - frameProjCLM e) v‖ ^ 2 =
      ‖normalProjCLM w (frameProjCLM e v)‖ ^ 2 +
        ‖tangentProjCLM w (v - frameProjCLM e v)‖ ^ 2 := by
    rw [hdecomp, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth_terms,
      real_inner_comm (-(normalProjCLM w (frameProjCLM e v)))
        (tangentProjCLM w (v - frameProjCLM e v)),
      horth_terms, add_zero, zero_add,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_neg]
  have hterm1 : ‖normalProjCLM w (frameProjCLM e v)‖ ^ 2 ≤
      (∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [frameProjCLM_apply, map_sum]
    have htri : ‖∑ j : Fin k, normalProjCLM w (⟪e j, v⟫_ℝ • e j)‖ ≤
        ∑ j : Fin k, |⟪e j, v⟫_ℝ| * ‖normalProjCLM w (e j)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [map_smul, norm_smul, Real.norm_eq_abs]
    have hcs : (∑ j : Fin k, |⟪e j, v⟫_ℝ| * ‖normalProjCLM w (e j)‖) ^ 2 ≤
        (∑ j : Fin k, ⟪e j, v⟫_ℝ ^ 2) *
          (∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2) := by
      simpa only [sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j : Fin k ↦ |⟪e j, v⟫_ℝ|) (fun j : Fin k ↦ ‖normalProjCLM w (e j)‖)
    have hbes : ∑ j : Fin k, ⟪e j, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← norm_sq_frameProjCLM he v]
      have hsub_orth : ⟪frameProjCLM e v, v - frameProjCLM e v⟫_ℝ = 0 := by
        rw [frameProjCLM_apply, sum_inner]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [real_inner_smul_left, inner_sub_right, inner_sum, Finset.sum_eq_single j]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he.1 j, one_pow, mul_one,
            sub_self, mul_zero]
        · intro j' _ hne; rw [real_inner_smul_right, he.2 hne.symm, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hv_eq : v = frameProjCLM e v + (v - frameProjCLM e v) := by abel
      have hpyth : ‖v‖ ^ 2 = ‖frameProjCLM e v‖ ^ 2 + ‖v - frameProjCLM e v‖ ^ 2 := by
        conv_lhs => rw [hv_eq]
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          hsub_orth, real_inner_comm (frameProjCLM e v) (v - frameProjCLM e v), hsub_orth,
          add_zero, zero_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖v - frameProjCLM e v‖]
    have hsq1 : ‖∑ j : Fin k, normalProjCLM w (⟪e j, v⟫_ℝ • e j)‖ ^ 2 ≤
        (∑ j : Fin k, |⟪e j, v⟫_ℝ| * ‖normalProjCLM w (e j)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      sq_nonneg ‖normalProjCLM w (e j)‖]
  have hterm2 : ‖tangentProjCLM w (v - frameProjCLM e v)‖ ^ 2 ≤
      (∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [htan_eq, ← frameProjCLM_apply b, norm_sq_frameProjCLM hb_orth, ← hdual_sum]
    have hself : ∀ i, ⟪b i, v - frameProjCLM e v⟫_ℝ =
        ⟪b i - frameProjCLM e (b i), v⟫_ℝ := fun i ↦ by
      rw [inner_sub_right, inner_sub_left]
      congr 1
      simp only [frameProjCLM_apply, inner_sum, sum_inner, real_inner_smul_left,
        real_inner_smul_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (b i) (e j), mul_comm]
    calc ∑ i : Fin k, ⟪b i, v - frameProjCLM e v⟫_ℝ ^ 2
        = ∑ i : Fin k, ⟪b i - frameProjCLM e (b i), v⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hself i]
      _ ≤ ∑ i : Fin k, (‖b i - frameProjCLM e (b i)‖ * ‖v‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = (∑ i : Fin k, ‖b i - frameProjCLM e (b i)‖ ^ 2) * ‖v‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
  have htot : ‖(tangentProjCLM w - frameProjCLM e) v‖ ^ 2 ≤
      (2 * ∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2) * ‖v‖ ^ 2 := by linarith
  have hsum_nn : 0 ≤ 2 * ∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2 :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hsq_rhs : (Real.sqrt (2 * ∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2) * ‖v‖) ^ 2 =
      (2 * ∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum_nn]
  have hrhs_nn : 0 ≤ Real.sqrt (2 * ∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2) * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)
  nlinarith [norm_nonneg ((tangentProjCLM w - frameProjCLM e) v)]

private lemma gramSchmidt_exists {d k : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {u : Fin k → EuclideanSpace ℝ (Fin d)}
    (hu_le : ∀ j : Fin k, ‖u j‖ ≤ 2)
    (hu_sep : ∀ j : Fin k, ∀ v ∈ Submodule.span ℝ
      (Set.range fun i : Fin j.val ↦ u ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩), γ ≤ ‖u j - v‖) :
    ∃ e : Fin k → EuclideanSpace ℝ (Fin d), Orthonormal ℝ e ∧
      (∀ (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (M : ℝ),
        0 ≤ M → (∀ j, ‖T (u j)‖ ≤ M) →
        ∀ j : Fin k, ‖T (e j)‖ ≤ γ⁻¹ * (1 + 2 / γ) ^ j.val * M) := by
  suffices hrec : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ e : Fin m → EuclideanSpace ℝ (Fin d), Orthonormal ℝ e ∧
        (∀ i : Fin m, e i ∈ Submodule.span ℝ
          (Set.range fun a : Fin m ↦ u ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩)) ∧
        (∀ (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (M : ℝ),
          0 ≤ M → (∀ j, ‖T (u j)‖ ≤ M) →
          ∀ i : Fin m, ‖T (e i)‖ ≤ γ⁻¹ * (1 + 2 / γ) ^ i.val * M) by
    obtain ⟨e, he, _, hbound⟩ := hrec k le_rfl
    exact ⟨e, he, hbound⟩
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      fun i ↦ Fin.elim0 i, fun _ _ _ _ i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro hmk
    obtain ⟨e, he_orth, he_span, he_bound⟩ := ih (Nat.le_of_succ_le hmk)
    let uj := u ⟨m, hmk⟩
    let proj : EuclideanSpace ℝ (Fin d) := ∑ i : Fin m, ⟪u ⟨m, hmk⟩, e i⟫_ℝ • e i
    let w : EuclideanSpace ℝ (Fin d) := uj - proj
    have hproj_mem : proj ∈ Submodule.span ℝ
        (Set.range fun i : Fin m ↦ u ⟨i.val, Nat.lt_trans i.isLt hmk⟩) := by
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      have hsub : Submodule.span ℝ
          (Set.range fun a : Fin m ↦
            u ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_succ_le hmk)⟩) =
          Submodule.span ℝ (Set.range fun a : Fin m ↦ u ⟨a.val, Nat.lt_trans a.isLt hmk⟩) := rfl
      exact hsub ▸ he_span i
    have hw_ge : γ ≤ ‖w‖ := hu_sep ⟨m, hmk⟩ proj hproj_mem
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hγ hw_ge
    let e_new : EuclideanSpace ℝ (Fin d) := (‖w‖⁻¹) • w
    let e' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc e e_new
    have he'_orth : Orthonormal ℝ e' := by
      refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simp only [e', Fin.snoc_last, e_new, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
        · simp only [e', Fin.snoc_castSucc]; exact he_orth.1 i
      · have horth_last : ∀ i : Fin m, ⟪e i, e_new⟫_ℝ = 0 := fun i ↦ by
          rw [real_inner_smul_right]
          suffices h0 : ⟪e i, w⟫_ℝ = 0 by rw [h0, mul_zero]
          simp only [w, uj, proj, inner_sub_right, inner_sum]
          rw [Finset.sum_eq_single i]
          · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he_orth.1 i, one_pow, mul_one,
              real_inner_comm (e i), sub_self]
          · intro j _ hji; rw [real_inner_smul_right, he_orth.2 hji.symm, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        revert hne
        refine Fin.lastCases ?_ (fun i₁ ↦ ?_) i₁
        · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun i₂ _ ↦ ?_) i₂
          simp only [e', Fin.snoc_last, Fin.snoc_castSucc]
          rw [real_inner_comm, horth_last i₂]
        · refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ hne' ↦ ?_) i₂
          · simp only [e', Fin.snoc_last, Fin.snoc_castSucc]; exact horth_last i₁
          · simp only [e', Fin.snoc_castSucc]
            exact he_orth.2 fun h ↦ hne' (congrArg Fin.castSucc h)
    have he'_span : ∀ i : Fin (m + 1), e' i ∈ Submodule.span ℝ
        (Set.range fun a : Fin (m + 1) ↦ u ⟨a.val, Nat.lt_of_lt_of_le a.isLt hmk⟩) := by
      have hmono : Submodule.span ℝ
          (Set.range fun a : Fin m ↦ u ⟨a.val, Nat.lt_trans a.isLt hmk⟩) ≤
          Submodule.span ℝ
            (Set.range fun a : Fin (m + 1) ↦ u ⟨a.val, Nat.lt_of_lt_of_le a.isLt hmk⟩) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨a.castSucc, rfl⟩
      intro i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp only [e', Fin.snoc_last, e_new]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (hmono hproj_mem))
        exact Submodule.subset_span ⟨Fin.last m, rfl⟩
      · simp only [e', Fin.snoc_castSucc]
        exact hmono (he_span i)
    refine ⟨e', he'_orth, he'_span, fun T M hM hTu i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [e', Fin.snoc_last, Fin.val_last, e_new, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hw_pos)]
      have hTw : ‖T w‖ ≤ (1 + 2 / γ) ^ m * M := by
        have htri : ‖T w‖ ≤
            ‖T uj‖ + ∑ j : Fin m, |⟪uj, e j⟫_ℝ| * ‖T (e j)‖ := by
          have hw_eq : T w = T uj - ∑ j : Fin m, ⟪uj, e j⟫_ℝ • T (e j) := by
            simp only [w, uj, proj, map_sub, map_sum, map_smul]
          rw [hw_eq]
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
        have hsum_le : ∑ j : Fin m, |⟪uj, e j⟫_ℝ| * ‖T (e j)‖ ≤
            ∑ j : Fin m, (2 / γ) * (1 + 2 / γ) ^ j.val * M := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hinn : |⟪uj, e j⟫_ℝ| ≤ 2 := by
            calc |⟪uj, e j⟫_ℝ| ≤ ‖uj‖ * ‖e j‖ := abs_real_inner_le_norm _ _
              _ ≤ 2 * 1 := by
                  rw [he_orth.1 j]
                  exact mul_le_mul_of_nonneg_right (hu_le _) zero_le_one
              _ = 2 := mul_one 2
          calc |⟪uj, e j⟫_ℝ| * ‖T (e j)‖
              ≤ 2 * (γ⁻¹ * (1 + 2 / γ) ^ j.val * M) :=
                mul_le_mul hinn (he_bound T M hM hTu j) (norm_nonneg _) zero_le_two
            _ = (2 / γ) * (1 + 2 / γ) ^ j.val * M := by ring
        have hgeom : 1 + ∑ j : Fin m, (2 / γ) * (1 + 2 / γ) ^ j.val = (1 + 2 / γ) ^ m := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a ↦ (1 + 2 / γ) ^ a)]
          have h1 : (1 + 2 / γ) - 1 = 2 / γ := by ring
          have hg := geom_sum_mul (1 + 2 / γ) m
          rw [h1] at hg
          linarith
        calc ‖T w‖
            ≤ M + ∑ j : Fin m, (2 / γ) * (1 + 2 / γ) ^ j.val * M :=
              htri.trans (add_le_add (hTu ⟨m, hmk⟩) hsum_le)
          _ = (1 + ∑ j : Fin m, (2 / γ) * (1 + 2 / γ) ^ j.val) * M := by
              rw [add_mul, one_mul, Finset.sum_mul]
          _ = (1 + 2 / γ) ^ m * M := by rw [hgeom]
      have hinv : ‖w‖⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ hw_ge
      calc ‖w‖⁻¹ * ‖T w‖
          ≤ γ⁻¹ * ((1 + 2 / γ) ^ m * M) :=
            mul_le_mul hinv hTw (norm_nonneg _) (inv_nonneg.mpr hγ.le)
        _ = γ⁻¹ * (1 + 2 / γ) ^ m * M := by ring
    · simp only [e', Fin.snoc_castSucc, Fin.val_castSucc]
      exact he_bound T M hM hTu i

/-- Explicit constant in the Gram–Schmidt `k`-plane tilt lemma. -/
noncomputable def tiltConst (k : ℕ) (γ : ℝ) : ℝ :=
  2 * Real.sqrt (2 * (k : ℝ)) * (2 / γ) * (1 + 2 / γ) ^ k + 2

theorem tiltConst_pos (k : ℕ) {γ : ℝ} (hγ : 0 < γ) : 0 < tiltConst k γ := by
  have h1 : 0 ≤ 2 * Real.sqrt (2 * (k : ℝ)) * (2 / γ) * (1 + 2 / γ) ^ k :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (div_nonneg zero_le_two hγ.le)) (pow_nonneg (by positivity) k)
  unfold tiltConst
  linarith

/-- **Gram–Schmidt `k`-plane Tilt Lemma**: if `k + 1` points in a ball of radius `r` are
`γ r`-affinely independent and all lie within `M r` of two affine `k`-planes, then the planes
are within `tiltConst k γ * M` in angle and offset. -/
theorem plane_tilt_of_separated_points {d k : ℕ} (hk : k ≤ d)
    {γ r M : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hM : 0 ≤ M)
    {q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)}
    (hq_rad : ∀ j : Fin k, ‖q j.succ - q 0‖ ≤ 2 * r)
    (hq_sep : ∀ j : Fin k, ∀ v ∈ Submodule.span ℝ
      (Set.range fun i : Fin j.val ↦ q ⟨i.val + 1, by omega⟩ - q 0),
      γ * r ≤ ‖(q j.succ - q 0) - v‖)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    {w₁ w₂ : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw₁ : Orthonormal ℝ w₁) (hw₂ : Orthonormal ℝ w₂)
    (hdist₁ : ∀ j : Fin (k + 1), ‖normalProjCLM w₁ (q j - p₁)‖ ≤ M * r)
    (hdist₂ : ∀ j : Fin (k + 1), ‖normalProjCLM w₂ (q j - p₂)‖ ≤ M * r) :
    ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ ≤ tiltConst k γ * M ∧
    ∀ y : EuclideanSpace ℝ (Fin d),
      ‖affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y‖ ≤
        tiltConst k γ * M * (‖y - q 0‖ + r) := by
  let u : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦ r⁻¹ • (q j.succ - q 0)
  have hu_le : ∀ j : Fin k, ‖u j‖ ≤ 2 := fun j ↦ by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc r⁻¹ * ‖q j.succ - q 0‖ ≤ r⁻¹ * (2 * r) :=
          mul_le_mul_of_nonneg_left (hq_rad j) (inv_nonneg.mpr hr.le)
      _ = 2 := by field_simp [hr.ne']
  have hu_sep : ∀ j : Fin k, ∀ v ∈ Submodule.span ℝ
      (Set.range fun i : Fin j.val ↦ u ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩), γ ≤ ‖u j - v‖ := by
    intro j v hv
    have hrv : r • v ∈ Submodule.span ℝ
        (Set.range fun i : Fin j.val ↦ q ⟨i.val + 1, by omega⟩ - q 0) := by
      have hspan : Submodule.span ℝ
          (Set.range fun i : Fin j.val ↦ u ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) ≤
          Submodule.span ℝ (Set.range fun i : Fin j.val ↦ q ⟨i.val + 1, by omega⟩ - q 0) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact Submodule.smul_mem _ r (hspan hv)
    have hsep := hq_sep j (r • v) hrv
    have hrew : (q j.succ - q 0) - r • v = r • (u j - v) := by
      simp only [u, smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hsep
    nlinarith
  obtain ⟨e, he_orth, he_bound⟩ := gramSchmidt_exists hγ hu_le hu_sep
  have hone : ∀ (p : EuclideanSpace ℝ (Fin d)) (w : Fin (d - k) → EuclideanSpace ℝ (Fin d)),
      Orthonormal ℝ w → (∀ j : Fin (k + 1), ‖normalProjCLM w (q j - p)‖ ≤ M * r) →
      ‖tangentProjCLM w - frameProjCLM e‖ ≤
        Real.sqrt (2 * (k : ℝ)) * (2 / γ) * (1 + 2 / γ) ^ k * M := by
    intro p w hw hdist
    have hTu : ∀ j : Fin k, ‖normalProjCLM w (u j)‖ ≤ 2 * M := fun j ↦ by
      have hsub : normalProjCLM w (q j.succ - q 0) =
          normalProjCLM w (q j.succ - p) - normalProjCLM w (q 0 - p) := by
        rw [← map_sub]; congr 1; abel
      simp only [u, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hsub]
      calc r⁻¹ * ‖normalProjCLM w (q j.succ - p) - normalProjCLM w (q 0 - p)‖
          ≤ r⁻¹ * (‖normalProjCLM w (q j.succ - p)‖ + ‖normalProjCLM w (q 0 - p)‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hr.le)
        _ ≤ r⁻¹ * (M * r + M * r) :=
            mul_le_mul_of_nonneg_left (add_le_add (hdist j.succ) (hdist 0)) (inv_nonneg.mpr hr.le)
        _ = 2 * M := by field_simp [hr.ne']; ring
    have hpow_le : ∀ j : Fin k, (1 + 2 / γ) ^ j.val ≤ (1 + 2 / γ) ^ k := fun j ↦
      pow_le_pow_right₀ (by linarith [div_pos zero_lt_two hγ]) (Nat.le_of_lt j.isLt)
    have he_j : ∀ j : Fin k,
        ‖normalProjCLM w (e j)‖ ≤ (2 / γ) * (1 + 2 / γ) ^ k * M := fun j ↦ by
      have hb := he_bound (normalProjCLM w) (2 * M) (by positivity) hTu j
      have hstep : γ⁻¹ * (1 + 2 / γ) ^ j.val * (2 * M) ≤
          γ⁻¹ * (1 + 2 / γ) ^ k * (2 * M) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpow_le j) (inv_nonneg.mpr hγ.le)) (by positivity)
      calc ‖normalProjCLM w (e j)‖
          ≤ γ⁻¹ * (1 + 2 / γ) ^ j.val * (2 * M) := hb
        _ ≤ γ⁻¹ * (1 + 2 / γ) ^ k * (2 * M) := hstep
        _ = (2 / γ) * (1 + 2 / γ) ^ k * M := by ring
    have hsum_le : 2 * ∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2 ≤
        (2 * (k : ℝ)) * ((2 / γ) * (1 + 2 / γ) ^ k * M) ^ 2 := by
      have h1 : ∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2 ≤
          ∑ _j : Fin k, ((2 / γ) * (1 + 2 / γ) ^ k * M) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (he_j j) 2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    calc ‖tangentProjCLM w - frameProjCLM e‖
        ≤ Real.sqrt (2 * ∑ j : Fin k, ‖normalProjCLM w (e j)‖ ^ 2) :=
          norm_tangentProjCLM_sub_frameProjCLM_le hk hw he_orth
      _ ≤ Real.sqrt ((2 * (k : ℝ)) * ((2 / γ) * (1 + 2 / γ) ^ k * M) ^ 2) :=
          Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (2 * (k : ℝ)) * ((2 / γ) * (1 + 2 / γ) ^ k * M) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (2 * (k : ℝ)) * (2 / γ) * (1 + 2 / γ) ^ k * M := by ring
  have hangle_tight : ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ ≤
      2 * Real.sqrt (2 * (k : ℝ)) * (2 / γ) * (1 + 2 / γ) ^ k * M := by
    have htri : tangentProjCLM w₁ - tangentProjCLM w₂ =
        (tangentProjCLM w₁ - frameProjCLM e) - (tangentProjCLM w₂ - frameProjCLM e) := by abel
    rw [htri]
    have h12 := add_le_add (hone p₁ w₁ hw₁ hdist₁) (hone p₂ w₂ hw₂ hdist₂)
    calc ‖(tangentProjCLM w₁ - frameProjCLM e) - (tangentProjCLM w₂ - frameProjCLM e)‖
        ≤ ‖tangentProjCLM w₁ - frameProjCLM e‖ +
            ‖tangentProjCLM w₂ - frameProjCLM e‖ := norm_sub_le _ _
      _ ≤ _ := h12
      _ = 2 * Real.sqrt (2 * (k : ℝ)) * (2 / γ) * (1 + 2 / γ) ^ k * M := by ring
  have hangle : ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ ≤ tiltConst k γ * M := by
    unfold tiltConst; nlinarith
  refine ⟨hangle, fun y ↦ ?_⟩
  have hrew : affinePlaneProj p₁ w₁ y - affinePlaneProj p₂ w₂ y =
      (tangentProjCLM w₁ - tangentProjCLM w₂) (y - q 0) -
        normalProjCLM w₁ (q 0 - p₁) + normalProjCLM w₂ (q 0 - p₂) := by
    simp only [affinePlaneProj_apply, sub_apply, tangentProjCLM_apply]
    have h1 : normalProjCLM w₁ (y - p₁) =
        normalProjCLM w₁ (y - q 0) + normalProjCLM w₁ (q 0 - p₁) := by
      rw [← map_add]; congr 1; abel
    have h2 : normalProjCLM w₂ (y - p₂) =
        normalProjCLM w₂ (y - q 0) + normalProjCLM w₂ (q 0 - p₂) := by
      rw [← map_add]; congr 1; abel
    rw [h1, h2]
    abel
  rw [hrew]
  calc ‖(tangentProjCLM w₁ - tangentProjCLM w₂) (y - q 0) -
          normalProjCLM w₁ (q 0 - p₁) + normalProjCLM w₂ (q 0 - p₂)‖
      ≤ ‖(tangentProjCLM w₁ - tangentProjCLM w₂) (y - q 0) -
          normalProjCLM w₁ (q 0 - p₁)‖ +
          ‖normalProjCLM w₂ (q 0 - p₂)‖ := norm_add_le _ _
    _ ≤ ‖(tangentProjCLM w₁ - tangentProjCLM w₂) (y - q 0)‖ +
          ‖normalProjCLM w₁ (q 0 - p₁)‖ + ‖normalProjCLM w₂ (q 0 - p₂)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ‖tangentProjCLM w₁ - tangentProjCLM w₂‖ * ‖y - q 0‖ + M * r + M * r := by
        gcongr
        · exact ContinuousLinearMap.le_opNorm _ _
        · exact hdist₁ 0
        · exact hdist₂ 0
    _ ≤ (tiltConst k γ * M) * ‖y - q 0‖ + (2 * M) * r := by
        have := mul_le_mul_of_nonneg_right hangle (norm_nonneg (y - q 0))
        linarith
    _ ≤ tiltConst k γ * M * (‖y - q 0‖ + r) := by
        have h2le : 2 ≤ tiltConst k γ := by
          unfold tiltConst
          have hnn : 0 ≤ 2 * Real.sqrt (2 * (k : ℝ)) * (2 / γ) * (1 + 2 / γ) ^ k :=
            mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
              (div_nonneg zero_le_two hγ.le)) (pow_nonneg (by positivity) k)
          linarith
        nlinarith [mul_nonneg hM hr.le]

/-- Volume packing bound: an `r`-separated finite subset of `ball y R` in `ℝ^d` has at most
`(2 R / r + 1)^d` elements. -/
theorem card_separated_in_ball_le {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    (hin : ∀ z ∈ Z, ‖y - z‖ < R) :
    (Z.card : ℝ) ≤ (2 * R / r + 1) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pow_zero]
    have hcard : Z.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
    exact_mod_cast hcard
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let E := EuclideanSpace ℝ (Fin d)
    have hdisj : Set.PairwiseDisjoint (Z : Set E) (fun z ↦ ball z (r / 2)) := by
      intro z₁ hz₁ z₂ hz₂ hne
      refine Metric.ball_disjoint_ball ?_
      have h := hsep z₁ hz₁ z₂ hz₂ hne
      rw [dist_eq_norm]; linarith
    have hsub : (⋃ z ∈ (Z : Set E), ball z (r / 2)) ⊆ ball y (R + r / 2) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨z, hz, hxz⟩
      rw [mem_ball, dist_eq_norm] at hxz ⊢
      have hzy : ‖z - y‖ < R := by rw [norm_sub_rev]; exact hin z hz
      calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by congr 1; abel
        _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
        _ < r / 2 + R := add_lt_add hxz hzy
        _ = R + r / 2 := add_comm _ _
    have hmeas_sum : ∑ z ∈ Z, volume (ball z (r / 2)) ≤ volume (ball y (R + r / 2)) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
      exact measure_mono hsub
    have hvol_small : ∀ z : E, volume (ball z (r / 2)) =
        ENNReal.ofReal ((r / 2) ^ d) * volume (ball (0 : E) 1) := fun z ↦ by
      rw [Measure.addHaar_ball _ _ (by positivity), finrank_euclideanSpace_fin]
    have hvol_big : volume (ball y (R + r / 2)) =
        ENNReal.ofReal ((R + r / 2) ^ d) * volume (ball (0 : E) 1) := by
      rw [Measure.addHaar_ball _ _ (by positivity), finrank_euclideanSpace_fin]
    simp_rw [hvol_small] at hmeas_sum
    rw [hvol_big, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas_sum
    have hunit_pos : 0 < (volume (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
    have hbig_fin : ENNReal.ofReal ((R + r / 2) ^ d) * volume (ball (0 : E) 1) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    have htoReal := ENNReal.toReal_mono hbig_fin hmeas_sum
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at htoReal
    have hreal : (Z.card : ℝ) * (r / 2) ^ d ≤ (R + r / 2) ^ d :=
      (mul_le_mul_iff_left₀ hunit_pos).mp htoReal
    have hr2_pos : 0 < (r / 2) ^ d := by positivity
    calc (Z.card : ℝ) ≤ (R + r / 2) ^ d / (r / 2) ^ d := (le_div_iff₀ hr2_pos).mpr hreal
      _ = ((R + r / 2) / (r / 2)) ^ d := (div_pow _ _ _).symm
      _ = (2 * R / r + 1) ^ d := by congr 1; field_simp [hr.ne']

end
