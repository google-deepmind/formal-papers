/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Variational Lower Singular Values on Hilbert Spaces

For a bounded linear operator `T : E →L[𝕜] F` between inner product spaces over `𝕜` (`ℝ` or `ℂ`),
this module defines the ascending (lower) variational singular values
`ContinuousLinearMap.lowerSingularValue T r` and establishes their core properties:

1. **Variational definition and characterization** (`ContinuousLinearMap.lowerSingularValue`):
   defined as the infimum of nonnegative `c` such that `‖T x‖ ≤ c * ‖x‖` on some
   `(r + 1)`-dimensional subspace `V ≤ E` (defaulting to `0` when `dim E ≤ r`).
2. **Finite-dimensional correspondence** (`ContinuousLinearMap.lowerSingularValue_finiteDim`):
   when `FiniteDimensional 𝕜 E` and `FiniteDimensional 𝕜 F` with `r < finrank 𝕜 E`,
   `T.lowerSingularValue r = (T : E →ₗ[𝕜] F).singularValues (finrank 𝕜 E - 1 - r)`.
3. **Kernel nullity and closed-range positivity**
   (`ContinuousLinearMap.lowerSingularValue_eq_zero_of_lt_finrank_ker`,
   `ContinuousLinearMap.lowerSingularValue_pos_of_coercive_on_orthogonal`):
   vanishing for `r < finrank 𝕜 (ker T)`, and strict positivity for `finrank 𝕜 (ker T) ≤ r`
   when `T` is coercive on `(ker T)ᗮ`.
4. **Finite-dimensional quadratic-form perturbation bound**
   (`ContinuousLinearMap.abs_norm_sq_sub_norm_sq_le`):
   control of `|‖T z‖ ^ 2 - ‖S z‖ ^ 2|` in terms of Gram matrix deviations on an orthonormal basis.

## Main declarations

* `ContinuousLinearMap.lowerSingularValue`,
  `ContinuousLinearMap.lowerSingularValue_finiteDim`,
  `ContinuousLinearMap.lowerSingularValue_eq_zero_of_lt_finrank_ker`,
  `ContinuousLinearMap.lowerSingularValue_pos_of_coercive_on_orthogonal`,
  `ContinuousLinearMap.abs_norm_sq_sub_norm_sq_le`.

## References

* K. Monkman, J. Sirker, *Hidden zero modes and topology of multiband non-Hermitian systems*,
  arXiv:2405.09728 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module Set
open scoped BigOperators InnerProductSpace

namespace ContinuousLinearMap

section LowerSingularValue

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The `r`-th ascending (lower) variational singular value of `T : E →L[𝕜] F`: the infimum of
nonnegative `c` for which there exists an `(r + 1)`-dimensional subspace `V ≤ E` satisfying
`‖T x‖ ≤ c * ‖x‖` for all `x ∈ V` (taking value `0` via `sInf ∅` when `dim E ≤ r`). -/
@[expose] def lowerSingularValue (T : E →L[𝕜] F) (r : ℕ) : ℝ :=
  sInf { c : ℝ | 0 ≤ c ∧ ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧
    Module.finrank 𝕜 V = r + 1 ∧ ∀ x ∈ V, ‖T x‖ ≤ c * ‖x‖ }

theorem lowerSingularValue_def (T : E →L[𝕜] F) (r : ℕ) :
    lowerSingularValue T r =
      sInf { c : ℝ | 0 ≤ c ∧ ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧
        Module.finrank 𝕜 V = r + 1 ∧ ∀ x ∈ V, ‖T x‖ ≤ c * ‖x‖ } := rfl

theorem lowerSingularValue_nonneg (T : E →L[𝕜] F) (r : ℕ) :
    0 ≤ lowerSingularValue T r :=
  Real.sInf_nonneg fun _ hc ↦ hc.1

theorem lowerSingularValue_le_of_exists (T : E →L[𝕜] F) {r : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {V : Submodule 𝕜 E} (hV_fin : FiniteDimensional 𝕜 V) (hV_dim : Module.finrank 𝕜 V = r + 1)
    (hbound : ∀ x ∈ V, ‖T x‖ ≤ c * ‖x‖) :
    lowerSingularValue T r ≤ c :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, V, hV_fin, hV_dim, hbound⟩

theorem exists_finrank_norm_le_of_lowerSingularValue_lt (T : E →L[𝕜] F) {r : ℕ}
    (hex : ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V = r + 1)
    {c : ℝ} (hc : lowerSingularValue T r < c) :
    ∃ (c' : ℝ) (V : Submodule 𝕜 E), 0 ≤ c' ∧ c' < c ∧ FiniteDimensional 𝕜 V ∧
      Module.finrank 𝕜 V = r + 1 ∧ ∀ x ∈ V, ‖T x‖ ≤ c' * ‖x‖ := by
  obtain ⟨V₀, hV₀_fin, hV₀_dim⟩ := hex
  have hne : { c : ℝ | 0 ≤ c ∧ ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧
      Module.finrank 𝕜 V = r + 1 ∧ ∀ x ∈ V, ‖T x‖ ≤ c * ‖x‖ }.Nonempty :=
    ⟨‖T‖, norm_nonneg T, V₀, hV₀_fin, hV₀_dim, fun x _ ↦ T.le_opNorm x⟩
  obtain ⟨c', ⟨hc'_nn, V, hV_fin, hV_dim, hb⟩, hc'_lt⟩ := exists_lt_of_csInf_lt hne hc
  exact ⟨c', V, hc'_nn, hc'_lt, hV_fin, hV_dim, hb⟩

theorem le_lowerSingularValue_of_forall (T : E →L[𝕜] F) {r : ℕ} {a : ℝ}
    (hex : ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V = r + 1)
    (ha : ∀ (c : ℝ) (V : Submodule 𝕜 E), 0 ≤ c → FiniteDimensional 𝕜 V →
      Module.finrank 𝕜 V = r + 1 → (∀ x ∈ V, ‖T x‖ ≤ c * ‖x‖) → a ≤ c) :
    a ≤ lowerSingularValue T r := by
  obtain ⟨V₀, hV₀_fin, hV₀_dim⟩ := hex
  have hne : { c : ℝ | 0 ≤ c ∧ ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧
      Module.finrank 𝕜 V = r + 1 ∧ ∀ x ∈ V, ‖T x‖ ≤ c * ‖x‖ }.Nonempty :=
    ⟨‖T‖, norm_nonneg T, V₀, hV₀_fin, hV₀_dim, fun x _ ↦ T.le_opNorm x⟩
  exact le_csInf hne fun c ⟨hc, V, hV_fin, hV_dim, hb⟩ ↦ ha c V hc hV_fin hV_dim hb

private lemma exists_mem_ne_zero_of_finrank_lt_add {V W : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 E] (h : Module.finrank 𝕜 E < Module.finrank 𝕜 V + Module.finrank 𝕜 W) :
    ∃ x ∈ V ⊓ W, x ≠ 0 := by
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : Module.finrank 𝕜 ↥(V ⊔ W) ≤ Module.finrank 𝕜 E := Submodule.finrank_le (V ⊔ W)
  have hinf_pos : 0 < Module.finrank 𝕜 ↥(V ⊓ W) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
  exact ⟨x.val, x.property, fun h0 ↦ hx (Subtype.ext h0)⟩

/-- On a finite-dimensional inner product space `E`, `T.lowerSingularValue r` equals the
descending singular value `(T : E →ₗ[𝕜] F).singularValues (finrank 𝕜 E - 1 - r)` whenever
`r < finrank 𝕜 E`. -/
theorem lowerSingularValue_finiteDim [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →L[𝕜] F) {r : ℕ} (hr : r < Module.finrank 𝕜 E) :
    lowerSingularValue T r =
      (T : E →ₗ[𝕜] F).singularValues (Module.finrank 𝕜 E - 1 - r) := by
  let M := Module.finrank 𝕜 E
  let A : E →ₗ[𝕜] F := (T : E →ₗ[𝕜] F)
  let k : ℕ := M - 1 - r
  let b := A.rightSingularBasis
  let sTop : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ k ≤ (i : ℕ)
  let sBot : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ (i : ℕ) ≤ k
  let Vtop : Submodule 𝕜 E := b.spanIndices (sTop : Set (Fin M))
  let Wbot : Submodule 𝕜 E := b.spanIndices (sBot : Set (Fin M))
  have hsTop_card : sTop.card = r + 1 := by
    have hbij :
        sTop = Finset.image (fun j : Fin (r + 1) ↦ ⟨k + j.val, by omega⟩) Finset.univ := by
      ext i; simp only [sTop, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        refine ⟨⟨i.val - k, by omega⟩, Fin.ext ?_⟩
        dsimp only; omega
      · rintro ⟨j, rfl⟩; dsimp only; omega
    rw [hbij, Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by
      have := congrArg Fin.val h; exact Fin.ext (by dsimp at this; omega), Finset.card_fin]
  have hsBot_card : sBot.card = k + 1 := by
    have hbij : sBot = Finset.image (fun j : Fin (k + 1) ↦ ⟨j.val, by omega⟩) Finset.univ := by
      ext i; simp only [sBot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact Nat.le_of_lt_succ j.isLt
    rw [hbij, Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by
      have := congrArg Fin.val h; exact Fin.ext this, Finset.card_fin]
  have hVtop_dim : Module.finrank 𝕜 Vtop = r + 1 := by
    simpa [Vtop, hsTop_card] using b.finrank_spanIndices sTop
  have hWbot_dim : Module.finrank 𝕜 Wbot = k + 1 := by
    simpa [Wbot, hsBot_card] using b.finrank_spanIndices sBot
  have hle : lowerSingularValue T r ≤ A.singularValues k := by
    refine lowerSingularValue_le_of_exists T (A.singularValues_nonneg k) inferInstance hVtop_dim
      fun x hx ↦ ?_
    have hx' : x ∈ b.spanIndices { i | k ≤ (i : ℕ) } := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      intro i hi
      exact b.repr_eq_zero_of_mem_spanIndices hx (by
        simp only [Finset.mem_coe, sTop, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi)
    exact A.norm_apply_le_singularValues_mul_norm hx'
  have hge : A.singularValues k ≤ lowerSingularValue T r := by
    refine le_lowerSingularValue_of_forall T ⟨Vtop, inferInstance, hVtop_dim⟩
      fun c V _ _ hV_dim hb ↦ ?_
    have hsum : M < Module.finrank 𝕜 V + Module.finrank 𝕜 Wbot := by
      rw [hV_dim, hWbot_dim]; dsimp [k, M] at *; omega
    obtain ⟨x, ⟨hxV, hxW⟩, hx0⟩ := exists_mem_ne_zero_of_finrank_lt_add hsum
    have hxW' : x ∈ b.spanIndices { i | (i : ℕ) ≤ k } := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      intro i hi
      exact b.repr_eq_zero_of_mem_spanIndices hxW (by
        simp only [Finset.mem_coe, sBot, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi)
    have hlow := A.singularValues_mul_norm_le_norm_apply hxW'
    have hupp := hb x hxV
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    exact le_of_mul_le_mul_right (hlow.trans hupp) hnorm
  exact le_antisymm hle hge

theorem lowerSingularValue_eq_zero_of_lt_finrank_ker (T : E →L[𝕜] F) {r : ℕ}
    (hfin : FiniteDimensional 𝕜 T.ker) (hr : r < Module.finrank 𝕜 T.ker) :
    lowerSingularValue T r = 0 := by
  refine le_antisymm ?_ (lowerSingularValue_nonneg T r)
  let b := Module.finBasis 𝕜 T.ker
  let e : Fin (r + 1) → E := fun i ↦ (b ⟨i.val, i.isLt.trans_le hr⟩).val
  have he_li : LinearIndependent 𝕜 e := by
    have hsub : LinearIndependent 𝕜 fun i : Fin (r + 1) ↦ b ⟨i.val, i.isLt.trans_le hr⟩ :=
      b.linearIndependent.comp _ fun i j h ↦ Fin.ext (by
        have := congrArg Fin.val h; exact this)
    exact hsub.map' T.ker.subtype (Submodule.ker_subtype T.ker)
  let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range e)
  have hV_fin : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range e)
  have hV_dim : Module.finrank 𝕜 V = r + 1 := by
    rw [finrank_span_eq_card he_li, Fintype.card_fin]
  have hV_ker : V ≤ T.ker := Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; exact (b ⟨i.val, i.isLt.trans_le hr⟩).property
  exact lowerSingularValue_le_of_exists T le_rfl hV_fin hV_dim fun x hx ↦ by
    have hx0 : T x = 0 := LinearMap.mem_ker.mp (hV_ker hx)
    simp [hx0]

theorem lowerSingularValue_pos_of_coercive_on_orthogonal [CompleteSpace E] (T : E →L[𝕜] F)
    {r : ℕ} (hfin : FiniteDimensional 𝕜 T.ker) (hr : Module.finrank 𝕜 T.ker ≤ r)
    (hex : ∃ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V = r + 1)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀ : ∀ x ∈ (T.ker : Submodule 𝕜 E)ᗮ, c₀ * ‖x‖ ≤ ‖T x‖) :
    0 < lowerSingularValue T r := by
  have hproj : (T.ker : Submodule 𝕜 E).HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed (U := T.ker)).mpr T.isClosed_ker
  refine lt_of_lt_of_le hc₀_pos
    (le_lowerSingularValue_of_forall T hex fun c V _ hV_fin hV_dim hb ↦ ?_)
  let proj : V →ₗ[𝕜] T.ker :=
    (T.ker : Submodule 𝕜 E).orthogonalProjectionOnto.toLinearMap.comp V.subtype
  have hnot_inj : ¬ Function.Injective proj := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨x, hx0, hpx⟩ : ∃ x : V, x ≠ 0 ∧ proj x = 0 := by
    by_contra! h
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hxne
    exact h x hxne (LinearMap.mem_ker.mp hx)
  have hx_orth : x.val ∈ (T.ker : Submodule 𝕜 E)ᗮ :=
    (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := T.ker)).mp hpx
  have hx1_ne : x.val ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
  have hnorm_pos : 0 < ‖x.val‖ := norm_pos_iff.mpr hx1_ne
  exact le_of_mul_le_mul_right ((hc₀ x.val hx_orth).trans (hb x.val x.property)) hnorm_pos

end LowerSingularValue

section GramPerturbation

private lemma abs_bilin_error_le {k : ℕ} (c : Fin k → ℂ) (G : Fin k → Fin k → ℂ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ i j, ‖G i j‖ ≤ M) :
    ‖∑ i : Fin k, ∑ j : Fin k, star (c i) * c j * G i j‖ ≤
      (k : ℝ) * M * ∑ i : Fin k, ‖c i‖ ^ 2 := by
  calc ‖∑ i : Fin k, ∑ j : Fin k, star (c i) * c j * G i j‖
      ≤ ∑ i : Fin k, ∑ j : Fin k, ‖star (c i) * c j * G i j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖c i‖ * ‖c j‖ * M := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left (hM i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = M * (∑ i : Fin k, ‖c i‖) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have heq : ∑ j : Fin k, ‖c i‖ * ‖c j‖ * M =
              M * (‖c i‖ * ∑ j : Fin k, ‖c j‖) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          exact heq.trans (by ring)
    _ ≤ M * ((k : ℝ) * ∑ i : Fin k, ‖c i‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hM_nn
          simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
            (f := fun i ↦ ‖c i‖)
    _ = (k : ℝ) * M * ∑ i : Fin k, ‖c i‖ ^ 2 := by ring

private lemma norm_sq_eq_bilin_sum {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} (e : OrthonormalBasis (Fin k) ℂ E) (L : E →L[ℂ] H) (z : E) :
    ((‖L z‖ : ℂ) ^ 2) =
      ∑ i : Fin k, ∑ j : Fin k, star (e.repr z i) * e.repr z j * ⟪L (e i), L (e j)⟫_ℂ := by
  have hz_eq : z = ∑ i : Fin k, e.repr z i • e i := by
    simpa [e.repr_apply_apply] using (e.sum_repr' z).symm
  have h0 : (‖L z‖ : ℂ) ^ 2 = ⟪L z, L z⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (L z)).symm
  conv_lhs => rw [h0, hz_eq, map_sum]
  simp_rw [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic-form norm-squared deviation between two bounded operators `T : E →L[ℂ] F` and
`S : E →L[ℂ] G` in terms of their Gram-matrix discrepancy on an orthonormal basis of `E`. -/
theorem abs_norm_sq_sub_norm_sq_le {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {k : ℕ} (e : OrthonormalBasis (Fin k) ℂ E) (T : E →L[ℂ] F) (S : E →L[ℂ] G)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ i j, ‖⟪T (e i), T (e j)⟫_ℂ - ⟪S (e i), S (e j)⟫_ℂ‖ ≤ M)
    (z : E) :
    |‖T z‖ ^ 2 - ‖S z‖ ^ 2| ≤ (k : ℝ) * M * ‖z‖ ^ 2 := by
  let c : Fin k → ℂ := fun i ↦ e.repr z i
  have hnorm_c : ∑ i : Fin k, ‖c i‖ ^ 2 = ‖z‖ ^ 2 := by
    have hp := PiLp.norm_sq_eq_of_L2 (fun _ : Fin k ↦ ℂ) (e.repr z)
    rw [e.repr.norm_map] at hp
    simpa [c] using hp.symm
  have hdiff : ((‖T z‖ ^ 2 - ‖S z‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin k, ∑ j : Fin k,
        star (c i) * c j * (⟪T (e i), T (e j)⟫_ℂ - ⟪S (e i), S (e j)⟫_ℂ) := by
    push_cast
    rw [norm_sq_eq_bilin_sum e T z, norm_sq_eq_bilin_sum e S z, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; ring
  have hre : ‖T z‖ ^ 2 - ‖S z‖ ^ 2 =
      (∑ i : Fin k, ∑ j : Fin k,
        star (c i) * c j * (⟪T (e i), T (e j)⟫_ℂ - ⟪S (e i), S (e j)⟫_ℂ)).re := by
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re] using
      congrArg Complex.re hdiff
  rw [hre, ← hnorm_c]
  exact (Complex.abs_re_le_norm _).trans
    (abs_bilin_error_le c (fun i j ↦ ⟪T (e i), T (e j)⟫_ℂ - ⟪S (e i), S (e j)⟫_ℂ) hM_nn hM)

end GramPerturbation

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: a diagonal map `diag(3, 5)` has lower
singular values `3` and `5`. -/
theorem exists_lowerSingularValue_finTwo_witness :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T.lowerSingularValue 0 = 3 ∧ T.lowerSingularValue 1 = 5 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let d : Fin 2 → ℂ := ![5, 3]
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal d
  let L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toLin b.toBasis b.toBasis M
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := L.toContinuousLinearMap
  have hd_anti : Antitone fun k : Fin 2 ↦ ‖d k‖ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢ ; norm_num
  have hsv0 :
      (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).singularValues 0 = 5 := by
    simpa [T, L, M, d] using Matrix.singularValues_toLin_diagonal b d (Equiv.refl _) hd_anti 0
  have hsv1 :
      (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).singularValues 1 = 3 := by
    simpa [T, L, M, d] using Matrix.singularValues_toLin_diagonal b d (Equiv.refl _) hd_anti 1
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
    rw [finrank_euclideanSpace_fin]
  refine ⟨T, ?_, ?_⟩
  · rw [lowerSingularValue_finiteDim T (by omega), hfin]; simpa using hsv1
  · rw [lowerSingularValue_finiteDim T (by omega), hfin]; simpa using hsv0

end Witnesses

end ContinuousLinearMap

end
end
