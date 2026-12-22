module

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle

/-!
# Vector-to-Subspace Principal Angles and Nested Minimal-Residual Sine Recurrence

Develops the vector-to-subspace principal sine and angle on real and complex inner product spaces
together with the Eiermann–Ernst (2001) nested orthogonal minimal-residual sine recurrence:

1. **Vector-to-subspace principal sine and angle (`Submodule.vecSubspaceSin`,
   `Submodule.vecSubspaceAngle`)**: orthogonal projection quotient `‖x - Y.starProjection x‖ / ‖x‖`
   (with `0` at `x = 0`) and `arcsin (Y.vecSubspaceSin x) ∈ [0, π / 2]`, unconditional residual norm
   identity `‖x - Y.starProjection x‖ = Y.vecSubspaceSin x * ‖x‖`, scaling invariance, exact
   vanishing equivalence `x ∈ Y`, and bridges to `Submodule.directedProjectionGap` and
   `Submodule.vecAngle`.
2. **Eiermann–Ernst nested minimal-residual sine recurrence**: nested orthogonal-complement
   idempotence `(r₀ - U.starProjection r₀) - V.starProjection (r₀ - U.starProjection r₀) =
   r₀ - V.starProjection r₀` for `U ≤ V`, one-step residual sine recurrence
   `‖r (j + 1)‖ = (W (j + 1)).vecSubspaceSin (r j) * ‖r j‖`, and product formula along any
   monotone subspace tower starting from `⊥`.

## Main declarations

* `Submodule.vecSubspaceSin`, `Submodule.vecSubspaceSin_def`, `Submodule.vecSubspaceSin_zero`,
  `Submodule.vecSubspaceSin_of_ne_zero`, `Submodule.vecSubspaceSin_nonneg`,
  `Submodule.vecSubspaceSin_le_one`, `Submodule.vecSubspaceSin_eq_zero_iff`,
  `Submodule.vecSubspaceSin_smul`, `Submodule.norm_sub_starProjection_eq_vecSubspaceSin_mul_norm`,
  `Submodule.vecSubspaceSin_eq_directedProjectionGap`, `Submodule.vecSubspaceSin_span_singleton`.
* `Submodule.vecSubspaceAngle`, `Submodule.vecSubspaceAngle_def`, `Submodule.vecSubspaceAngle_zero`,
  `Submodule.sin_vecSubspaceAngle`, `Submodule.vecSubspaceAngle_nonneg`,
  `Submodule.vecSubspaceAngle_le_pi_div_two`, `Submodule.vecSubspaceAngle_eq_zero_iff`,
  `Submodule.vecSubspaceAngle_smul`.
* `Submodule.sub_starProjection_sub_starProjection_eq_sub`,
  `Submodule.orthogonal_starProjection_sub_starProjection`,
  `Submodule.norm_sub_starProjection_succ_eq_vecSubspaceSin_mul`,
  `Submodule.norm_sub_starProjection_eq_prod_vecSubspaceSin`.

## References

* Nunzio Dimola, Alessandro Coclite, Paolo Zunino, *Neural Preconditioning via Krylov Subspace
  Geometry*, arXiv:2507.15452 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Submodule

section VecSubspaceAngle

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The sine of the principal angle between a vector `x : E` and a subspace `Y : Submodule 𝕜 E`
admitting an orthogonal projection, defined as `‖x - Y.starProjection x‖ / ‖x‖` when `x ≠ 0`
and `0` when `x = 0`. -/
noncomputable def vecSubspaceSin (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) : ℝ := by
  classical exact if x = 0 then 0 else ‖x - Y.starProjection x‖ / ‖x‖

/-- Definitional formula for `Submodule.vecSubspaceSin`. -/
theorem vecSubspaceSin_def (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) :
    Y.vecSubspaceSin x =
      @ite ℝ (x = 0) (Classical.propDecidable _) 0 (‖x - Y.starProjection x‖ / ‖x‖) := rfl

@[simp, grind =]
theorem vecSubspaceSin_zero (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] :
    Y.vecSubspaceSin 0 = 0 := by
  classical
  simp [vecSubspaceSin_def]

/-- Explicit quotient formula for `Submodule.vecSubspaceSin` at a nonzero vector `x ≠ 0`. -/
theorem vecSubspaceSin_of_ne_zero (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] {x : E}
    (hx : x ≠ 0) :
    Y.vecSubspaceSin x = ‖x - Y.starProjection x‖ / ‖x‖ := by
  classical
  simp [vecSubspaceSin_def, hx]

/-- `Submodule.vecSubspaceSin` is unconditionally nonnegative. -/
theorem vecSubspaceSin_nonneg (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) :
    0 ≤ Y.vecSubspaceSin x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [vecSubspaceSin_of_ne_zero Y hx]
    positivity

/-- `Submodule.vecSubspaceSin` is unconditionally at most `1`. -/
theorem vecSubspaceSin_le_one (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) :
    Y.vecSubspaceSin x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [vecSubspaceSin_of_ne_zero Y hx, div_le_one (norm_pos_iff.mpr hx),
      ← starProjection_orthogonal_val]
    exact Yᗮ.norm_starProjection_apply_le x

/-- The vector-to-subspace principal sine vanishes if and only if `x ∈ Y`. -/
@[simp, grind =]
theorem vecSubspaceSin_eq_zero_iff (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) :
    Y.vecSubspaceSin x = 0 ↔ x ∈ Y := by
  by_cases hx : x = 0
  · subst hx; simp [Y.zero_mem]
  · rw [vecSubspaceSin_of_ne_zero Y hx, div_eq_zero_iff, norm_eq_zero, sub_eq_zero,
      norm_eq_zero, or_iff_left hx, eq_comm, starProjection_eq_self_iff]

/-- Scaling invariance of `Submodule.vecSubspaceSin` for nonzero scalars `c ≠ 0`. -/
theorem vecSubspaceSin_smul (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] {c : 𝕜} (hc : c ≠ 0)
    (x : E) :
    Y.vecSubspaceSin (c • x) = Y.vecSubspaceSin x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hcx : c • x ≠ 0 := smul_ne_zero hc hx
    rw [vecSubspaceSin_of_ne_zero Y hcx, vecSubspaceSin_of_ne_zero Y hx, map_smul, ← smul_sub,
      norm_smul, norm_smul]
    have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    field_simp [hcn]

/-- **Unconditional residual norm identity**: `‖x - Y.starProjection x‖ = Y.vecSubspaceSin x * ‖x‖`
holds for every `x : E` (including `x = 0`). -/
theorem norm_sub_starProjection_eq_vecSubspaceSin_mul_norm (Y : Submodule 𝕜 E)
    [Y.HasOrthogonalProjection] (x : E) :
    ‖x - Y.starProjection x‖ = Y.vecSubspaceSin x * ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [vecSubspaceSin_of_ne_zero Y hx, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

/-- **Bridge to directed projection gap**: for every `x ≠ 0`, `Y.vecSubspaceSin x` equals the
directed projection gap from `Submodule.span 𝕜 {x}` to `Y`. -/
theorem vecSubspaceSin_eq_directedProjectionGap (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection]
    {x : E} (hx : x ≠ 0) :
    Y.vecSubspaceSin x = (Submodule.span 𝕜 {x}).directedProjectionGap Y := by
  refine le_antisymm ?_ ?_
  · rw [vecSubspaceSin_of_ne_zero Y hx, div_le_iff₀ (norm_pos_iff.mpr hx)]
    have h := (directedProjectionGap_le_iff (Submodule.span 𝕜 {x}) Y
      (directedProjectionGap_nonneg _ _)).1 le_rfl x (subset_span (Set.mem_singleton x))
    rwa [starProjection_orthogonal_val] at h
  · refine (directedProjectionGap_le_iff _ _ (Y.vecSubspaceSin_nonneg x)).2 fun y hy ↦ ?_
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
    rw [starProjection_orthogonal_val, map_smul, ← smul_sub, norm_smul, norm_smul,
      Y.norm_sub_starProjection_eq_vecSubspaceSin_mul_norm x]
    ring_nf; rfl

/-- The vector-to-subspace principal angle `Real.arcsin (Y.vecSubspaceSin x) ∈ [0, π / 2]`. -/
noncomputable def vecSubspaceAngle (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) : ℝ :=
  Real.arcsin (Y.vecSubspaceSin x)

/-- Definitional formula for `Submodule.vecSubspaceAngle`. -/
theorem vecSubspaceAngle_def (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) :
    Y.vecSubspaceAngle x = Real.arcsin (Y.vecSubspaceSin x) := rfl

@[simp, grind =]
theorem vecSubspaceAngle_zero (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] :
    Y.vecSubspaceAngle 0 = 0 := by
  simp [vecSubspaceAngle_def]

/-- `Real.sin (Y.vecSubspaceAngle x) = Y.vecSubspaceSin x` unconditionally. -/
@[simp, grind =]
theorem sin_vecSubspaceAngle (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) :
    Real.sin (Y.vecSubspaceAngle x) = Y.vecSubspaceSin x :=
  Real.sin_arcsin (by linarith [Y.vecSubspaceSin_nonneg x]) (Y.vecSubspaceSin_le_one x)

/-- `Submodule.vecSubspaceAngle` is unconditionally nonnegative. -/
theorem vecSubspaceAngle_nonneg (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) :
    0 ≤ Y.vecSubspaceAngle x :=
  Real.arcsin_nonneg.2 (Y.vecSubspaceSin_nonneg x)

/-- `Submodule.vecSubspaceAngle` is unconditionally at most `π / 2`. -/
theorem vecSubspaceAngle_le_pi_div_two (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) :
    Y.vecSubspaceAngle x ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

/-- The vector-to-subspace principal angle vanishes if and only if `x ∈ Y`. -/
@[simp, grind =]
theorem vecSubspaceAngle_eq_zero_iff (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] (x : E) :
    Y.vecSubspaceAngle x = 0 ↔ x ∈ Y := by
  rw [vecSubspaceAngle_def, Real.arcsin_eq_zero_iff, vecSubspaceSin_eq_zero_iff]

/-- Scaling invariance of `Submodule.vecSubspaceAngle` for nonzero scalars `c ≠ 0`. -/
theorem vecSubspaceAngle_smul (Y : Submodule 𝕜 E) [Y.HasOrthogonalProjection] {c : 𝕜}
    (hc : c ≠ 0) (x : E) :
    Y.vecSubspaceAngle (c • x) = Y.vecSubspaceAngle x := by
  rw [vecSubspaceAngle_def, vecSubspaceSin_smul Y hc x, ← vecSubspaceAngle_def]

/-- For nonzero `x` and `u`, `vecSubspaceSin` against `𝕜 ∙ u` equals `Real.sin (vecAngle 𝕜 x u)`. -/
theorem vecSubspaceSin_span_singleton {x u : E} (hx : x ≠ 0) (hu : u ≠ 0) :
    (Submodule.span 𝕜 {u}).vecSubspaceSin x = Real.sin (vecAngle 𝕜 x u) := by
  rw [sin_vecAngle_eq 𝕜 hx hu, vecSubspaceSin_of_ne_zero _ hx]

end VecSubspaceAngle

section NestedRecurrence

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Two-level nested orthogonal residual identity**: if `U ≤ V` admit orthogonal projections and
`r₀ : E`, then projecting `r₀ - U.starProjection r₀` onto `Vᗮ` gives `r₀ - V.starProjection r₀`. -/
theorem sub_starProjection_sub_starProjection_eq_sub {U V : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (hUV : U ≤ V) (r₀ : E) :
    (r₀ - U.starProjection r₀) - V.starProjection (r₀ - U.starProjection r₀) =
      r₀ - V.starProjection r₀ := by
  have hmem : U.starProjection r₀ ∈ V := hUV (U.starProjection_apply_mem r₀)
  rw [map_sub, starProjection_eq_self_iff.2 hmem]
  abel

/-- Orthogonal-complement form of nested residual idempotence for `U ≤ V`. -/
theorem orthogonal_starProjection_sub_starProjection {U V : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (hUV : U ≤ V) (r₀ : E) :
    Vᗮ.starProjection (r₀ - U.starProjection r₀) = r₀ - V.starProjection r₀ := by
  rw [starProjection_orthogonal_val]
  exact sub_starProjection_sub_starProjection_eq_sub hUV r₀

/-- **Eiermann–Ernst one-step sine recurrence**: for a monotone sequence of subspaces
`W : ℕ → Submodule 𝕜 E` admitting orthogonal projections, the minimal residuals
`r j := r₀ - (W j).starProjection r₀` satisfy
`‖r (j + 1)‖ = (W (j + 1)).vecSubspaceSin (r j) * ‖r j‖`. -/
theorem norm_sub_starProjection_succ_eq_vecSubspaceSin_mul (W : ℕ → Submodule 𝕜 E)
    (hW : Monotone W) [∀ j, (W j).HasOrthogonalProjection] (r₀ : E) (j : ℕ) :
    ‖r₀ - (W (j + 1)).starProjection r₀‖ =
      (W (j + 1)).vecSubspaceSin (r₀ - (W j).starProjection r₀) *
        ‖r₀ - (W j).starProjection r₀‖ := by
  rw [← sub_starProjection_sub_starProjection_eq_sub (hW (Nat.le_succ j)) r₀,
    norm_sub_starProjection_eq_vecSubspaceSin_mul_norm]

/-- **Eiermann–Ernst product formula**: for a monotone sequence `W : ℕ → Submodule 𝕜 E` with
`W 0 = ⊥` and orthogonal projections, the `j`-th orthogonal residual satisfies
`‖r₀ - (W j).starProjection r₀‖ = (∏ i : Fin j, (W (i.1 + 1)).vecSubspaceSin (r i.1)) * ‖r₀‖`. -/
theorem norm_sub_starProjection_eq_prod_vecSubspaceSin (W : ℕ → Submodule 𝕜 E)
    (hW : Monotone W) (hW0 : W 0 = ⊥) [∀ j, (W j).HasOrthogonalProjection] (r₀ : E) (j : ℕ) :
    ‖r₀ - (W j).starProjection r₀‖ =
      (∏ i : Fin j, (W (i.val + 1)).vecSubspaceSin (r₀ - (W i.val).starProjection r₀)) * ‖r₀‖ := by
  induction j with
  | zero => simp [hW0]
  | succ j ih =>
    rw [norm_sub_starProjection_succ_eq_vecSubspaceSin_mul W hW r₀ j, ih,
      Fin.prod_univ_castSucc, ← mul_assoc]
    congr 1
    rw [mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last]

end NestedRecurrence

end Submodule
