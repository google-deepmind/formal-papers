module

public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Maximal Projection Constants and Universal $\ell_\infty$ Embeddings

This module establishes the $1$-injectivity (metric extension property) of the sequence spaces
`lp (fun _ : α ↦ 𝕜) ∞` over `𝕜 ∈ {ℝ, ℂ}`, the universal linear isometric embedding of every
finite-dimensional normed space into `lp (fun _ : ℕ ↦ 𝕜) ∞` via separability of the unit ball of
`StrongDual 𝕜 E` and Hahn–Banach norming functionals, the resulting representation
`λ(E) = λ(T(E), ℓ_∞(ℕ, ℝ))` and cross-universe isometric invariance for finite-dimensional real
normed spaces, and the monotone approximation theory of the maximal relative and absolute
projection constants `NormedSpace.maxRelProjConst` ($\lambda(r, n)$) and
`NormedSpace.maxProjConst` ($\lambda(r)$).

## Main declarations

- `Submodule.exists_extension_lp_top`, `Submodule.exists_retraction_range_lp_top`,
  `NormedSpace.projectionConstant_lp_top`: metric extension property ($1$-injectivity) of
  `lp (fun _ : α ↦ 𝕜) ∞`, norm-one retractions onto isometric copies, and exact evaluation
  `λ_𝕜(ℓ_∞(α, 𝕜)) = 1` for nonempty `α`.
- `FiniteDimensional.exists_linearIsometry_lp_nat_top`: every finite-dimensional normed space
  over `𝕜 ∈ {ℝ, ℂ}` embeds linearly and isometrically into `lp (fun _ : ℕ ↦ 𝕜) ∞`.
- `NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_nat_top`,
  `LinearIsometryEquiv.projectionConstant_eq_of_finiteDimensional`: exact identification
  `λ_ℝ(E) = λ_ℝ(T(E), ℓ_∞(ℕ, ℝ))` for every linear isometry `T : E →ₗᵢ[ℝ] ℓ_∞(ℕ, ℝ)` and
  cross-universe isometric invariance of `NormedSpace.projectionConstant`.
- `NormedSpace.maxRelProjConst`, `NormedSpace.maxRelProjConst_def`,
  `NormedSpace.maxProjConst`, `NormedSpace.maxProjConst_def`,
  `NormedSpace.maxProjConst_eq_sSup_of_one_le`: maximal relative projection constant `λ(r, n)`
  over `r`-dimensional subspaces of `PiLp ∞ (fun _ : Fin n ↦ ℝ)` and maximal absolute projection
  constant `λ(r)` over `r`-dimensional finite-dimensional real normed spaces.
- `Submodule.relativeProjectionConstant_toReal_le_maxRelProjConst`,
  `NormedSpace.projectionConstant_toReal_le_maxProjConst`,
  `NormedSpace.projectionConstant_toReal_le_maxProjConst_of_one_le`,
  `NormedSpace.maxRelProjConst_le_maxProjConst`, `NormedSpace.maxRelProjConst_mono`,
  `NormedSpace.isLUB_maxRelProjConst`, `NormedSpace.iSup_maxRelProjConst_eq_maxProjConst`:
  domination, monotonicity in `n`, and supremum-limit identity `⨆ n ≥ r, λ(r, n) = λ(r)`.
- `NormedSpace.maxProjConst_le_sqrt`, `NormedSpace.maxRelProjConst_self`,
  `NormedSpace.one_le_maxRelProjConst`, `NormedSpace.one_le_maxProjConst`,
  `NormedSpace.maxRelProjConst_one`, `NormedSpace.maxProjConst_one`,
  `NormedSpace.maxRelProjConst_one_two`, `NormedSpace.exists_subspace_piLp_top_fin_three_one_lt`:
  Kadec–Snobar upper bound `λ(r) ≤ √r`, unit lower bounds, exact evaluations `λ(r, r) = 1`,
  `λ(1, n) = 1`, `λ(1) = 1`, and concrete planar witnesses (`λ(1, 2) = 1` and a `2`-dimensional
  hyperplane in `PiLp ∞ (fun _ : Fin 3 ↦ ℝ)` with relative projection constant `≥ 4 / 3 > 1`).

## References

* Hitesh Kumar, Bojan Mohar, Seyed Ahmad Mojallal, Shivaramakrishna Pragada, *Stability of
  maximal relative projection constants*, arXiv:2609.03200 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Module Set
open scoped ENNReal NNReal

universe u v w

/-! ### Metric extension ($1$-injectivity) and projection constant of `ℓ_∞(α, 𝕜)` -/

section LInftySeq

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Metric extension property ($1$-injectivity) of `lp (fun _ : α ↦ 𝕜) ∞`.** For every index
type `α`, every seminormed `𝕜`-vector space `X`, every subspace `M ⊆ X`, and every continuous
`𝕜`-linear operator `T : M →L[𝕜] lp (fun _ : α ↦ 𝕜) ∞`, there exists a continuous `𝕜`-linear
operator `T' : X →L[𝕜] lp (fun _ : α ↦ 𝕜) ∞` extending `T` (`T' y = T y` for all `y : M`) with
exact operator norm preservation `‖T'‖ = ‖T‖`. -/
theorem Submodule.exists_extension_lp_top {α : Type*} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X)
    (T : M →L[𝕜] lp (fun _ : α ↦ 𝕜) ∞) :
    ∃ T' : X →L[𝕜] lp (fun _ : α ↦ 𝕜) ∞, (∀ y : M, T' y = T y) ∧ ‖T'‖ = ‖T‖ := by
  let π : α → StrongDual 𝕜 (lp (fun _ : α ↦ 𝕜) ∞) :=
    fun i ↦ lp.evalCLM 𝕜 (fun _ : α ↦ 𝕜) ∞ i
  have hπ : ∀ (i : α) (u : lp (fun _ : α ↦ 𝕜) ∞), ‖π i u‖ ≤ ‖u‖ :=
    fun i u ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero u i
  choose g hg hgnorm using fun i ↦ exists_extension_norm_eq M ((π i).comp T)
  have hg_le : ∀ i, ‖g i‖ ≤ ‖T‖ := by
    intro i
    rw [hgnorm i]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
    exact (hπ i (T y)).trans (T.le_opNorm y)
  have hmem : ∀ x : X, Memℓp (fun i ↦ g i x) ∞ := by
    intro x
    refine memℓp_infty ⟨‖T‖ * ‖x‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ((g i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hg_le i) (norm_nonneg x))
  let T'_lin : X →ₗ[𝕜] lp (fun _ : α ↦ 𝕜) ∞ :=
    { toFun := fun x ↦ ⟨fun i ↦ g i x, hmem x⟩
      map_add' := fun x y ↦ lp.ext (funext fun i ↦ (g i).map_add x y)
      map_smul' := fun c x ↦ lp.ext (funext fun i ↦ (g i).map_smul c x) }
  have hT'_bound : ∀ x : X, ‖T'_lin x‖ ≤ ‖T‖ * ‖x‖ := by
    intro x
    refine lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg T) (norm_nonneg x)) fun i ↦ ?_
    exact ((g i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hg_le i) (norm_nonneg x))
  let T' : X →L[𝕜] lp (fun _ : α ↦ 𝕜) ∞ := T'_lin.mkContinuous ‖T‖ hT'_bound
  have hT'_ext : ∀ y : M, T' y = T y := by
    intro y
    refine lp.ext (funext fun i ↦ ?_)
    exact hg i y
  refine ⟨T', hT'_ext, le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T') fun y ↦ ?_
  rw [← hT'_ext y]
  exact T'.le_opNorm y

/-- **Norm-one retraction onto isometric copies of `lp (fun _ : α ↦ 𝕜) ∞`.** Every isometric
image of `lp (fun _ : α ↦ 𝕜) ∞` in a normed `𝕜`-vector space `X` admits a continuous linear
retraction of operator norm at most `1`. -/
theorem Submodule.exists_retraction_range_lp_top {α : Type*} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (j : lp (fun _ : α ↦ 𝕜) ∞ →ₗᵢ[𝕜] X) :
    ∃ P : X →L[𝕜] LinearMap.range j.toLinearMap,
      (∀ y : LinearMap.range j.toLinearMap, P y = y) ∧ ‖P‖ ≤ 1 := by
  let M : Submodule 𝕜 X := LinearMap.range j.toLinearMap
  let e : lp (fun _ : α ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] M := j.equivRange
  obtain ⟨T', hT', hT'norm⟩ := M.exists_extension_lp_top
    e.symm.toLinearIsometry.toContinuousLinearMap
  let P : X →L[𝕜] M := e.toLinearIsometry.toContinuousLinearMap.comp T'
  refine ⟨P, fun y ↦ ?_, ?_⟩
  · change e (T' y) = y
    rw [hT' y]
    exact e.apply_symm_apply y
  · calc ‖P‖ ≤ ‖e.toLinearIsometry.toContinuousLinearMap‖ * ‖T'‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact e.toLinearIsometry.norm_toContinuousLinearMap_le
          · rw [hT'norm]
            exact e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      _ = 1 := one_mul 1

/-- **Exact absolute projection constant of `lp (fun _ : α ↦ 𝕜) ∞`.** For every nonempty index
type `α` and `𝕜 ∈ {ℝ, ℂ}`, `NormedSpace.projectionConstant 𝕜 (lp (fun _ : α ↦ 𝕜) ∞) = 1`. -/
@[simp]
theorem NormedSpace.projectionConstant_lp_top {α : Type*} [Nonempty α] :
    projectionConstant 𝕜 (lp (fun _ : α ↦ 𝕜) ∞) = 1 := by
  have hnt : Nontrivial (lp (fun _ : α ↦ 𝕜) ∞) := by
    let i₀ : α := Classical.arbitrary α
    let ones : lp (fun _ : α ↦ 𝕜) ∞ :=
      ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
    refine ⟨0, ones, fun h ↦ ?_⟩
    have hi := congrArg (fun u : lp (fun _ : α ↦ 𝕜) ∞ ↦ u i₀) h
    exact zero_ne_one hi
  refine le_antisymm ?_ one_le_projectionConstant
  rw [projectionConstant_le_iff]
  intro X _ _ j
  obtain ⟨P, hP, hPnorm⟩ := Submodule.exists_retraction_range_lp_top j
  refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 hPnorm

end LInftySeq

/-! ### Universal isometric embedding of finite-dimensional spaces into `ℓ_∞(ℕ, 𝕜)` -/

namespace FiniteDimensional

/-- Every finite-dimensional normed space `E` over `𝕜 ∈ {ℝ, ℂ}` admits a `𝕜`-linear isometric
embedding `T : E →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞`. -/
theorem exists_linearIsometry_lp_nat_top {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    Nonempty (E →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  have hprop_k : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hsc_k : SecondCountableTopology 𝕜 := inferInstance
  have hsc_dual : SecondCountableTopology (StrongDual 𝕜 E) := inferInstance
  let B : Set (StrongDual 𝕜 E) := Metric.closedBall 0 1
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hsep_B : TopologicalSpace.SeparableSpace B :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense B
  have hD_ne : D.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hB_ne
    obtain ⟨d, hd, _⟩ := hD_dense.exists_dist_lt ⟨b₀, hb₀⟩ one_pos
    exact ⟨d, hd⟩
  have hc_D : Countable D := hD_count.to_subtype
  have hne_D : Nonempty D := hD_ne.to_subtype
  obtain ⟨φ, hφ_surj⟩ := exists_surjective_nat D
  let f : ℕ → StrongDual 𝕜 E := fun n ↦ ((φ n).val : StrongDual 𝕜 E)
  have hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 1 :=
    fun n ↦ mem_closedBall_zero_iff.1 (φ n).val.property
  have hmem : ∀ x : E, Memℓp (fun n ↦ f n x) ∞ := by
    intro x
    refine memℓp_infty ⟨‖x‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ((f n).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hf_norm n))
  let T_lin : E →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    { toFun := fun x ↦ ⟨fun n ↦ f n x, hmem x⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ (f n).map_add x y)
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ (f n).map_smul c x) }
  refine ⟨⟨T_lin, fun x ↦ le_antisymm ?_ ?_⟩⟩
  · refine lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦ ?_
    exact ((f n).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hf_norm n))
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.2 hx)
    let gB : B := ⟨g, mem_closedBall_zero_iff.2 hg_norm.le⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    set ε : ℝ := δ / (‖x‖ + 1)
    have hε : 0 < ε := div_pos hδ (by positivity)
    obtain ⟨d, hd, hdg⟩ := hD_dense.exists_dist_lt gB hε
    obtain ⟨n, hn⟩ := hφ_surj ⟨d, hd⟩
    have hdist : ‖g - f n‖ < ε := by
      have hfn_eq : f n = (d : StrongDual 𝕜 E) :=
        congrArg (fun z : D ↦ (z.val : StrongDual 𝕜 E)) hn
      rw [hfn_eq, ← dist_eq_norm]
      exact hdg
    have hgx_norm : ‖g x‖ = ‖x‖ := by
      rw [hg_val, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
    have hfn_le : ‖f n x‖ ≤ ‖T_lin x‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero (T_lin x) n
    have hdiff_lt : ‖g - f n‖ * ‖x‖ < δ := by
      calc ‖g - f n‖ * ‖x‖ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hdist.le (norm_nonneg x)
        _ < ε * (‖x‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖x‖) hε
        _ = δ := div_mul_cancel₀ δ (by positivity)
    calc ‖x‖ = ‖(g - f n) x + f n x‖ := by rw [← hgx_norm]; simp
      _ ≤ ‖(g - f n) x‖ + ‖f n x‖ := norm_add_le _ _
      _ ≤ ‖g - f n‖ * ‖x‖ + ‖T_lin x‖ := add_le_add ((g - f n).le_opNorm x) hfn_le
      _ < ‖T_lin x‖ + δ := by linarith

end FiniteDimensional

/-! ### Real `ℓ_∞(ℕ, ℝ)` representation and cross-universe isometric invariance -/

namespace NormedSpace

/-- **Canonical `ℓ_∞(ℕ, ℝ)` representation of the absolute projection constant.** For every real
normed space `E : Type v` and every linear isometry `T : E →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞`, the
absolute projection constant `projectionConstant ℝ E` equals
`(LinearMap.range T.toLinearMap).relativeProjectionConstant`. -/
theorem projectionConstant_eq_relativeProjectionConstant_lp_nat_top {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞) :
    projectionConstant ℝ E = (LinearMap.range T.toLinearMap).relativeProjectionConstant := by
  let M : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := LinearMap.range T.toLinearMap
  have hle : projectionConstant ℝ E ≤ M.relativeProjectionConstant := by
    rw [projectionConstant_le_iff]
    intro X _ _ j
    let Mj : Submodule ℝ X := LinearMap.range j.toLinearMap
    let eT : E ≃ₗᵢ[ℝ] M := T.equivRange
    let ej : E ≃ₗᵢ[ℝ] Mj := j.equivRange
    rw [Submodule.le_relativeProjectionConstant_iff]
    intro R hR
    let Φ : Mj →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
      T.toContinuousLinearMap.comp ej.symm.toLinearIsometry.toContinuousLinearMap
    obtain ⟨Φ', hΦ'_ext, hΦ'_norm⟩ := Mj.exists_extension_lp_top Φ
    have hΦ_le : ‖Φ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      rw [one_mul]
      change ‖T (ej.symm z)‖ ≤ ‖z‖
      rw [T.norm_map, ej.symm.norm_map]
    let P : X →L[ℝ] Mj :=
      ej.toLinearIsometry.toContinuousLinearMap.comp
        (eT.symm.toLinearIsometry.toContinuousLinearMap.comp (R.comp Φ'))
    have hP : ∀ z : Mj, P z = z := by
      intro z
      obtain ⟨e, he⟩ := ej.surjective z
      rw [← he]
      apply Subtype.ext
      change j (eT.symm (R (Φ' (ej e)))) = j e
      have hΦ'_e : Φ' (ej e) = T e := by
        rw [hΦ'_ext (ej e)]
        change T (ej.symm (ej e)) = T e
        rw [ej.symm_apply_apply]
      have hRe : R (T e) = eT e := hR (eT e)
      rw [hΦ'_e, hRe, eT.symm_apply_apply]
    refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun x ↦ ?_
    calc ‖P x‖ = ‖ej (eT.symm (R (Φ' x)))‖ := rfl
      _ = ‖R (Φ' x)‖ := by rw [ej.norm_map, eT.symm.norm_map]
      _ ≤ ‖R‖ * ‖Φ' x‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖Φ'‖ * ‖x‖) := by gcongr; exact Φ'.le_opNorm x
      _ ≤ ‖R‖ * (1 * ‖x‖) := by gcongr; exact hΦ'_norm.le.trans hΦ_le
      _ = ‖R‖ * ‖x‖ := by rw [one_mul]
  have hge : M.relativeProjectionConstant ≤ projectionConstant ℝ E := by
    let U : lp (fun _ : ℕ ↦ ℝ) ∞ ≃ₗᵢ[ℝ] ULift.{v} (lp (fun _ : ℕ ↦ ℝ) ∞) :=
      (LinearIsometryEquiv.ulift ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)).symm
    let j : E →ₗᵢ[ℝ] ULift.{v} (lp (fun _ : ℕ ↦ ℝ) ∞) := U.toLinearIsometry.comp T
    have hrange : LinearMap.range j.toLinearMap = M.map U.toLinearEquiv.toLinearMap := by
      ext x
      simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, Submodule.mem_map,
        LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, M]
      constructor
      · rintro ⟨e, rfl⟩
        exact ⟨T e, ⟨e, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
        exact ⟨e, rfl⟩
    calc M.relativeProjectionConstant
        = (M.map U.toLinearEquiv.toLinearMap).relativeProjectionConstant :=
          (Submodule.relativeProjectionConstant_map_linearIsometryEquiv M U).symm
      _ = (LinearMap.range j.toLinearMap).relativeProjectionConstant := by rw [hrange]
      _ ≤ projectionConstant ℝ E := relativeProjectionConstant_range_le_projectionConstant j
  exact le_antisymm hle hge

end NormedSpace

namespace LinearIsometryEquiv

/-- **Cross-universe isometric invariance of the absolute projection constant for finite-dimensional
real normed spaces.** Any linear isometric equivalence `U : E ≃ₗᵢ[ℝ] F` between normed real spaces
with `FiniteDimensional ℝ E` preserves `NormedSpace.projectionConstant` across arbitrary universes
`v` and `w`. -/
theorem projectionConstant_eq_of_finiteDimensional {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) :
    NormedSpace.projectionConstant ℝ E = NormedSpace.projectionConstant ℝ F := by
  have : FiniteDimensional ℝ F := U.toLinearEquiv.finiteDimensional
  obtain ⟨T⟩ := FiniteDimensional.exists_linearIsometry_lp_nat_top (𝕜 := ℝ) (E := F)
  have hrange : LinearMap.range (T.comp U.toLinearIsometry).toLinearMap =
      LinearMap.range T.toLinearMap := by
    ext x
    simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, LinearIsometry.coe_comp,
      Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
    exact ⟨fun ⟨e, he⟩ ↦ ⟨U e, he⟩, fun ⟨f, hf⟩ ↦ ⟨U.symm f, by simpa using hf⟩⟩
  rw [NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_nat_top
      (T.comp U.toLinearIsometry),
    NormedSpace.projectionConstant_eq_relativeProjectionConstant_lp_nat_top T, hrange]

end LinearIsometryEquiv

/-! ### Maximal relative and absolute projection constants -/

namespace NormedSpace

/-- The **maximal relative projection constant** `λ(r, n)` of `r`-dimensional subspaces of the
`n`-dimensional real `ℓ_∞` space `PiLp ∞ (fun _ : Fin n ↦ ℝ)`. -/
noncomputable def maxRelProjConst (r n : ℕ) : ℝ :=
  sSup ((fun Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ↦
    Y.relativeProjectionConstant.toReal) '' {Y | Module.finrank ℝ Y = r})

/-- Defining formula for `NormedSpace.maxRelProjConst`. -/
theorem maxRelProjConst_def (r n : ℕ) :
    maxRelProjConst r n =
      sSup ((fun Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ↦
        Y.relativeProjectionConstant.toReal) '' {Y | Module.finrank ℝ Y = r}) :=
  (rfl)

/-- The **maximal absolute projection constant** `λ(r)` over all `r`-dimensional finite-dimensional
real normed spaces `E : Type`. -/
noncomputable def maxProjConst (r : ℕ) : ℝ :=
  sSup {c : ℝ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E), Module.finrank ℝ E = r ∧ c = (projectionConstant ℝ E).toReal}

/-- Defining formula for `NormedSpace.maxProjConst`. -/
theorem maxProjConst_def (r : ℕ) :
    maxProjConst r =
      sSup {c : ℝ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
        (_ : FiniteDimensional ℝ E),
        Module.finrank ℝ E = r ∧ c = (projectionConstant ℝ E).toReal} :=
  (rfl)

/-- When `1 ≤ r`, `Module.finrank ℝ E = r` implies `FiniteDimensional ℝ E`, so `maxProjConst r`
coincides with the supremum taken without an explicit `FiniteDimensional` binder. -/
theorem maxProjConst_eq_sSup_of_one_le {r : ℕ} (hr : 1 ≤ r) :
    maxProjConst r =
      sSup {c : ℝ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
        Module.finrank ℝ E = r ∧ c = (projectionConstant ℝ E).toReal} := by
  rw [maxProjConst_def]
  congr 1
  ext c
  constructor
  · rintro ⟨E, _, _, _, hdim, hc⟩
    exact ⟨E, inferInstance, inferInstance, hdim, hc⟩
  · rintro ⟨E, _, _, hdim, hc⟩
    have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hr.trans_eq hdim.symm)
    exact ⟨E, inferInstance, inferInstance, hfin, hdim, hc⟩

private theorem exists_submodule_piLp_top_finrank_eq {r n : ℕ} (hrn : r ≤ n) :
    ∃ Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)), Module.finrank ℝ Y = r := by
  let b := PiLp.basisFun ∞ ℝ (Fin n)
  let v : Fin r → PiLp ∞ (fun _ : Fin n ↦ ℝ) := fun i ↦ b (Fin.castLE hrn i)
  have hv : LinearIndependent ℝ v :=
    b.linearIndependent.comp (Fin.castLE hrn) (Fin.castLE_injective hrn)
  refine ⟨Submodule.span ℝ (Set.range v), ?_⟩
  rw [finrank_span_eq_card hv, Fintype.card_fin]

private theorem bddAbove_relProjConst (r n : ℕ) :
    BddAbove ((fun Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) ↦
      Y.relativeProjectionConstant.toReal) '' {Y | Module.finrank ℝ Y = r}) := by
  refine ⟨√r, ?_⟩
  rintro _ ⟨Y, (hY : Module.finrank ℝ Y = r), rfl⟩
  have hle : Y.relativeProjectionConstant ≤ ENNReal.ofReal √r := by
    simpa [hY] using Y.relativeProjectionConstant_le_sqrt_finrank
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg r) hle

private theorem bddAbove_projConst (r : ℕ) :
    BddAbove {c : ℝ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E),
      Module.finrank ℝ E = r ∧ c = (projectionConstant ℝ E).toReal} := by
  refine ⟨√r, ?_⟩
  rintro c ⟨E, _, _, _, hE, rfl⟩
  have hle : projectionConstant ℝ E ≤ ENNReal.ofReal √r := by
    simpa [hE] using projectionConstant_le_sqrt_finrank (𝕜 := ℝ) E
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg r) hle

private theorem nonempty_projConst (r : ℕ) :
    {c : ℝ | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E), Module.finrank ℝ E = r ∧
      c = (projectionConstant ℝ E).toReal}.Nonempty := by
  refine ⟨(projectionConstant ℝ (PiLp ∞ (fun _ : Fin r ↦ ℝ))).toReal,
    PiLp ∞ (fun _ : Fin r ↦ ℝ), inferInstance, inferInstance, inferInstance, ?_, rfl⟩
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ ℝ (Fin r → ℝ)), Module.finrank_fin_fun]

end NormedSpace

namespace Submodule

/-- Every `r`-dimensional subspace `Y ⊆ PiLp ∞ (fun _ : Fin n ↦ ℝ)` satisfies
`Y.relativeProjectionConstant.toReal ≤ NormedSpace.maxRelProjConst r n`. -/
theorem relativeProjectionConstant_toReal_le_maxRelProjConst {r n : ℕ}
    (Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))) (hY : Module.finrank ℝ Y = r) :
    Y.relativeProjectionConstant.toReal ≤ NormedSpace.maxRelProjConst r n := by
  rw [NormedSpace.maxRelProjConst_def]
  exact le_csSup (NormedSpace.bddAbove_relProjConst r n) ⟨Y, hY, rfl⟩

end Submodule

namespace NormedSpace

/-- Every finite-dimensional real normed space `E : Type v` of dimension `r` (in any universe `v`)
satisfies `(projectionConstant ℝ E).toReal ≤ maxProjConst r`. -/
theorem projectionConstant_toReal_le_maxProjConst {r : ℕ} {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = r) :
    (projectionConstant ℝ E).toReal ≤ maxProjConst r := by
  obtain ⟨T⟩ := FiniteDimensional.exists_linearIsometry_lp_nat_top (𝕜 := ℝ) (E := E)
  let E₀ : Type := LinearMap.range T.toLinearMap
  let e : E ≃ₗᵢ[ℝ] E₀ := T.equivRange
  have hfin₀ : FiniteDimensional ℝ E₀ := e.toLinearEquiv.finiteDimensional
  have hdim₀ : Module.finrank ℝ E₀ = r := by
    rw [← hE]
    exact e.symm.toLinearEquiv.finrank_eq
  have heq : projectionConstant ℝ E = projectionConstant ℝ E₀ :=
    e.projectionConstant_eq_of_finiteDimensional
  rw [heq, maxProjConst_def]
  exact le_csSup (bddAbove_projConst r) ⟨E₀, inferInstance, inferInstance, hfin₀, hdim₀, rfl⟩

/-- When `1 ≤ r`, `(projectionConstant ℝ E).toReal ≤ maxProjConst r` holds for every real normed
space `E : Type v` with `Module.finrank ℝ E = r` without an explicit `FiniteDimensional`
assumption. -/
theorem projectionConstant_toReal_le_maxProjConst_of_one_le {r : ℕ} (hr : 1 ≤ r) {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = r) :
    (projectionConstant ℝ E).toReal ≤ maxProjConst r :=
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hr.trans_eq hE.symm)
  projectionConstant_toReal_le_maxProjConst hE

/-- For `r ≤ n`, the maximal relative projection constant is bounded above by the maximal absolute
projection constant: `maxRelProjConst r n ≤ maxProjConst r`. -/
theorem maxRelProjConst_le_maxProjConst {r n : ℕ} (hrn : r ≤ n) :
    maxRelProjConst r n ≤ maxProjConst r := by
  obtain ⟨Y₀, hY₀⟩ := exists_submodule_piLp_top_finrank_eq hrn
  rw [maxRelProjConst_def]
  refine csSup_le ⟨Y₀.relativeProjectionConstant.toReal, Y₀, hY₀, rfl⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩
  have hle : Y.relativeProjectionConstant ≤ projectionConstant ℝ Y :=
    Y.relativeProjectionConstant_le_projectionConstant
  have hfin : projectionConstant ℝ Y ≠ ⊤ :=
    (projectionConstant_lt_top_of_finiteDimensional (𝕜 := ℝ) Y).ne
  exact (ENNReal.toReal_mono hfin hle).trans (projectionConstant_toReal_le_maxProjConst hY)

/-- Monotonicity of `maxRelProjConst r n` in the ambient dimension `n`: if `r ≤ n` and `n ≤ m`,
then `maxRelProjConst r n ≤ maxRelProjConst r m`. -/
theorem maxRelProjConst_mono {r n m : ℕ} (hrn : r ≤ n) (hnm : n ≤ m) :
    maxRelProjConst r n ≤ maxRelProjConst r m := by
  obtain ⟨Y₀, hY₀⟩ := exists_submodule_piLp_top_finrank_eq hrn
  rw [maxRelProjConst_def]
  refine csSup_le ⟨Y₀.relativeProjectionConstant.toReal, Y₀, hY₀, rfl⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩
  let ι : PiLp ∞ (fun _ : Fin n ↦ ℝ) →ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin m ↦ ℝ) :=
    LinearIsometry.piLpExtendByZero ∞ ℝ ℝ (Fin.castLEEmb hnm)
  let Y' : Submodule ℝ (PiLp ∞ (fun _ : Fin m ↦ ℝ)) := Y.map ι.toLinearMap
  let eY : Y ≃ₗᵢ[ℝ] Y' :=
    { toLinearEquiv := Y.equivMapOfInjective ι.toLinearMap ι.injective
      norm_map' := fun y ↦ ι.norm_map y }
  have hdim' : Module.finrank ℝ Y' = r := by
    rw [← hY]
    exact eY.symm.toLinearEquiv.finrank_eq
  have hrel_le : Y.relativeProjectionConstant ≤ Y'.relativeProjectionConstant := by
    rw [Submodule.le_relativeProjectionConstant_iff]
    intro Q hQ
    let P : PiLp ∞ (fun _ : Fin n ↦ ℝ) →L[ℝ] Y :=
      eY.symm.toLinearIsometry.toContinuousLinearMap.comp (Q.comp ι.toContinuousLinearMap)
    have hP : ∀ y : Y, P y = y := by
      intro y
      change eY.symm (Q (ι y)) = y
      have hQy : Q (eY y : PiLp ∞ (fun _ : Fin m ↦ ℝ)) = eY y := hQ (eY y)
      have hιy : ι (y : PiLp ∞ (fun _ : Fin n ↦ ℝ)) = (eY y : PiLp ∞ (fun _ : Fin m ↦ ℝ)) := rfl
      rw [hιy, hQy, eY.symm_apply_apply]
    refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun x ↦ ?_
    calc ‖P x‖ = ‖eY.symm (Q (ι x))‖ := rfl
      _ = ‖Q (ι x)‖ := eY.symm.norm_map _
      _ ≤ ‖Q‖ * ‖ι x‖ := Q.le_opNorm _
      _ = ‖Q‖ * ‖x‖ := by rw [ι.norm_map]
  have hfin' : Y'.relativeProjectionConstant ≠ ⊤ :=
    (Y'.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top).ne
  exact (ENNReal.toReal_mono hfin' hrel_le).trans
    (Y'.relativeProjectionConstant_toReal_le_maxRelProjConst hdim')

private theorem exists_fin_coord_truncation_distortion (r : ℕ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞) {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ (n : ℕ) (πL : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ)),
      r ≤ n ∧ ‖πL‖ ≤ 1 ∧
      (∀ x : E, ‖πL (T x)‖ ≤ ‖x‖) ∧
      (∀ x : E, (1 - δ) * ‖x‖ ≤ ‖πL (T x)‖) := by
  have hProp : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  let U : ℕ → Set E := fun k ↦ {y : E | 1 - δ < ‖T y k‖}
  have hU_open : ∀ k : ℕ, IsOpen (U k) := by
    intro k
    have hcont : Continuous fun y : E ↦ ‖T y k‖ :=
      ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ k).comp T.toContinuousLinearMap).continuous.norm
    exact isOpen_lt continuous_const hcont
  have hU_cover : Metric.sphere (0 : E) 1 ⊆ ⋃ k : ℕ, U k := by
    intro y hy
    have hy_norm : ‖T y‖ = 1 := by
      rw [T.norm_map]
      exact mem_sphere_zero_iff_norm.1 hy
    have hlt : 1 - δ < ⨆ k : ℕ, ‖T y k‖ := by
      rw [← lp.norm_eq_ciSup, hy_norm]
      linarith
    obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hlt
    exact mem_iUnion.2 ⟨k, hk⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU_open hU_cover
  let n : ℕ := max r (F.sup id + 1)
  have hrn : r ≤ n := le_max_left _ _
  let π : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) :=
    { toFun := fun u ↦ WithLp.toLp ∞ (fun i : Fin n ↦ u i.val)
      map_add' := fun u v ↦ by ext i; rfl
      map_smul' := fun c u ↦ by ext i; rfl }
  have hπ_norm : ∀ u : lp (fun _ : ℕ ↦ ℝ) ∞, ‖π u‖ ≤ ‖u‖ := by
    intro u
    rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty (Fin n) with _ | _
    · simp [norm_nonneg u]
    · exact ciSup_le fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero u i.val
  let πL : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) :=
    π.mkContinuous 1 fun u ↦ by simpa using hπ_norm u
  have hπL_norm : ‖πL‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hTn_upper : ∀ x : E, ‖πL (T x)‖ ≤ ‖x‖ := fun x ↦
    (hπ_norm (T x)).trans_eq (T.norm_map x)
  have hTn_lower : ∀ x : E, (1 - δ) * ‖x‖ ≤ ‖πL (T x)‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    let y : E := ‖x‖⁻¹ • x
    have hy_sphere : y ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
    have hy_mem := hF hy_sphere
    simp only [mem_iUnion, exists_prop] at hy_mem
    obtain ⟨k, hkF, hkU⟩ := hy_mem
    have hk_lt : k < n :=
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hkF)).trans_le (le_max_right _ _)
    have hk_le : 1 - δ < ‖πL (T y)‖ := by
      have h1 : 1 - δ < ‖T y k‖ := hkU
      have h2 : ‖T y k‖ = ‖πL (T y) ⟨k, hk_lt⟩‖ := rfl
      have h3 : ‖πL (T y) ⟨k, hk_lt⟩‖ ≤ ‖πL (T y)‖ := PiLp.norm_apply_le (πL (T y)) ⟨k, hk_lt⟩
      exact h1.trans_le (h2.symm ▸ h3)
    have hTn_y : ‖πL (T y)‖ = ‖x‖⁻¹ * ‖πL (T x)‖ := by
      change ‖πL (T (‖x‖⁻¹ • x))‖ = ‖x‖⁻¹ * ‖πL (T x)‖
      rw [T.map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hx_pos.le)]
    rw [hTn_y, lt_inv_mul_iff₀ hx_pos, mul_comm] at hk_le
    exact hk_le.le
  exact ⟨n, πL, hrn, hπL_norm, hTn_upper, hTn_lower⟩

private theorem exists_submodule_piLp_top_projectionConstant_le_add {r : ℕ}
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))),
      r ≤ n ∧ Module.finrank ℝ Y = r ∧
      (projectionConstant ℝ E).toReal ≤ Y.relativeProjectionConstant.toReal + ε := by
  obtain ⟨T⟩ := FiniteDimensional.exists_linearIsometry_lp_nat_top (𝕜 := ℝ) (E := E)
  have hpc_eq : projectionConstant ℝ E =
      (LinearMap.range T.toLinearMap).relativeProjectionConstant :=
    projectionConstant_eq_relativeProjectionConstant_lp_nat_top T
  set δ : ℝ := min (1 / 2) (ε / (2 * √r + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_one : δ < 1 := hδ_half.trans_lt (by norm_num)
  have hone_sub_pos : 0 < 1 - δ := sub_pos.2 hδ_lt_one
  obtain ⟨n, πL, hrn, hπL_norm, hTn_upper, hTn_lower⟩ :=
    exists_fin_coord_truncation_distortion r E T hδ_pos
  let Tn : E →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) := πL.comp T.toContinuousLinearMap
  have hTn_inj : Function.Injective Tn := by
    refine (injective_iff_map_eq_zero Tn).2 fun x hx ↦ norm_eq_zero.1 ?_
    have h1 := hTn_lower x
    change (1 - δ) * ‖x‖ ≤ ‖Tn x‖ at h1
    rw [hx, norm_zero] at h1
    nlinarith [norm_nonneg x]
  let Y : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) := LinearMap.range Tn.toLinearMap
  let e0 : E ≃ₗ[ℝ] Y := LinearEquiv.ofInjective Tn.toLinearMap hTn_inj
  have he0_norm : ∀ x : E, ‖e0 x‖ = ‖Tn x‖ := fun x ↦ rfl
  let e : E ≃L[ℝ] Y := e0.toContinuousLinearEquivOfBounds 1 (1 - δ)⁻¹
    (fun x ↦ by rw [he0_norm, one_mul]; exact hTn_upper x)
    (fun y ↦ by
      obtain ⟨x, rfl⟩ := e0.surjective y
      rw [e0.symm_apply_apply, he0_norm, le_inv_mul_iff₀ hone_sub_pos]
      exact hTn_lower x)
  have he_symm_norm : ‖(e.symm : Y →L[ℝ] E)‖ ≤ (1 - δ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hone_sub_pos.le) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := e0.surjective y
    change ‖e0.symm (e0 x)‖ ≤ (1 - δ)⁻¹ * ‖Tn x‖
    rw [e0.symm_apply_apply, le_inv_mul_iff₀ hone_sub_pos]
    exact hTn_lower x
  have hdimY : Module.finrank ℝ Y = r := by
    rw [← hE]
    exact e0.symm.finrank_eq
  have hpc_le : (LinearMap.range T.toLinearMap).relativeProjectionConstant ≤
      ENNReal.ofReal (1 - δ)⁻¹ * Y.relativeProjectionConstant := by
    have hprod_ne_zero : ENNReal.ofReal (1 - δ)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.2 (inv_pos.2 hone_sub_pos)).ne'
    have hprod_ne_top : ENNReal.ofReal (1 - δ)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hprod_ne_zero) (Or.inl hprod_ne_top),
      Submodule.le_relativeProjectionConstant_iff]
    intro Q hQ
    rw [ENNReal.div_le_iff_le_mul (Or.inl hprod_ne_zero) (Or.inl hprod_ne_top), mul_comm]
    let eT : E ≃ₗᵢ[ℝ] LinearMap.range T.toLinearMap := T.equivRange
    let P : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] LinearMap.range T.toLinearMap :=
      eT.toLinearIsometry.toContinuousLinearMap.comp
        ((e.symm : Y →L[ℝ] E).comp (Q.comp πL))
    have hP : ∀ z : LinearMap.range T.toLinearMap, P z = z := by
      rintro z
      obtain ⟨x, hx⟩ := eT.surjective z
      rw [← hx]
      apply Subtype.ext
      change T (e.symm (Q (πL (T x)))) = T x
      have hπTx : πL (T x) = (e x : PiLp ∞ (fun _ : Fin n ↦ ℝ)) := rfl
      have hQe : Q (e x : PiLp ∞ (fun _ : Fin n ↦ ℝ)) = e x := hQ (e x)
      rw [hπTx, hQe, e.symm_apply_apply]
    refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.2 hone_sub_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    calc ‖P u‖ = ‖eT (e.symm (Q (πL u)))‖ := rfl
      _ = ‖e.symm (Q (πL u))‖ := eT.norm_map _
      _ ≤ ‖(e.symm : Y →L[ℝ] E)‖ * ‖Q (πL u)‖ := (e.symm : Y →L[ℝ] E).le_opNorm _
      _ ≤ (1 - δ)⁻¹ * (‖Q‖ * ‖πL u‖) := by
        gcongr
        exact Q.le_opNorm _
      _ ≤ (1 - δ)⁻¹ * (‖Q‖ * (1 * ‖u‖)) := by
        gcongr
        exact (πL.le_opNorm u).trans (mul_le_mul_of_nonneg_right hπL_norm (norm_nonneg u))
      _ = (1 - δ)⁻¹ * ‖Q‖ * ‖u‖ := by ring
  have hY_fin : Y.relativeProjectionConstant ≠ ⊤ :=
    (Y.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top).ne
  have hY_le_sqrt : Y.relativeProjectionConstant.toReal ≤ √r := by
    have hle : Y.relativeProjectionConstant ≤ ENNReal.ofReal √r := by
      simpa [hdimY] using Y.relativeProjectionConstant_le_sqrt_finrank
    exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg r) hle
  have hpc_real : (projectionConstant ℝ E).toReal ≤
      (1 - δ)⁻¹ * Y.relativeProjectionConstant.toReal := by
    rw [hpc_eq]
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY_fin) hpc_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hone_sub_pos.le)] at htoReal
  have hgap : (1 - δ)⁻¹ * Y.relativeProjectionConstant.toReal ≤
      Y.relativeProjectionConstant.toReal + ε := by
    have h1 : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by field_simp [hone_sub_pos.ne']; ring
    have h2 : δ / (1 - δ) ≤ 2 * δ := by
      rw [div_le_iff₀ hone_sub_pos]
      nlinarith [hδ_pos, hδ_half]
    have h3 : 2 * δ * √r ≤ ε := by
      have hle : δ ≤ ε / (2 * √r + 1) := min_le_right _ _
      calc 2 * δ * √r ≤ 2 * (ε / (2 * √r + 1)) * √r := by gcongr
        _ = ε * ((2 * √r) / (2 * √r + 1)) := by ring
        _ ≤ ε * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
        _ = ε := mul_one ε
    have hinv_ge : 1 ≤ (1 - δ)⁻¹ :=
      one_le_inv_iff₀.2 ⟨hone_sub_pos, sub_le_self 1 hδ_pos.le⟩
    have hY_nn : 0 ≤ Y.relativeProjectionConstant.toReal := ENNReal.toReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hY_le_sqrt (sub_nonneg.2 hinv_ge)]
  exact ⟨n, Y, hrn, hdimY, hpc_real.trans hgap⟩

/-- **Monotone limit characterization of `maxProjConst`.** For every `r ≥ 1`, `maxProjConst r` is
the least upper bound of `{maxRelProjConst r n | n ≥ r}`. -/
theorem isLUB_maxRelProjConst {r : ℕ} (hr : 1 ≤ r) :
    IsLUB ((fun n : {n : ℕ // r ≤ n} ↦ maxRelProjConst r n.val) '' Set.univ) (maxProjConst r) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨n, hn⟩, -, rfl⟩
    exact maxRelProjConst_le_maxProjConst hn
  · intro b hb
    rw [maxProjConst_eq_sSup_of_one_le hr]
    refine csSup_le ?_ ?_
    · obtain ⟨c, E, _, _, _, hdim, rfl⟩ := nonempty_projConst r
      exact ⟨_, E, inferInstance, inferInstance, hdim, rfl⟩
    · rintro _ ⟨E, _, _, hE, rfl⟩
      have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hr.trans_eq hE.symm)
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨n, Y, hrn, hdimY, hle⟩ :=
        exists_submodule_piLp_top_projectionConstant_le_add E hE (half_pos hε)
      have hY_le_b : Y.relativeProjectionConstant.toReal ≤ b :=
        (Y.relativeProjectionConstant_toReal_le_maxRelProjConst hdimY).trans
          (hb ⟨⟨n, hrn⟩, mem_univ _, rfl⟩)
      linarith

/-- For every `r ≥ 1`, `maxProjConst r` is the supremum of `maxRelProjConst r n` over `n ≥ r`. -/
theorem iSup_maxRelProjConst_eq_maxProjConst {r : ℕ} (hr : 1 ≤ r) :
    (⨆ n : {n : ℕ // r ≤ n}, maxRelProjConst r n.val) = maxProjConst r := by
  have hLUB := isLUB_maxRelProjConst hr
  rw [Set.image_univ] at hLUB
  exact hLUB.iSup_eq

/-- **Kadec–Snobar universal bound on `maxProjConst`.** For every `r : ℕ`, `maxProjConst r ≤ √r`. -/
theorem maxProjConst_le_sqrt (r : ℕ) : maxProjConst r ≤ √r := by
  rw [maxProjConst_def]
  refine csSup_le (nonempty_projConst r) ?_
  rintro c ⟨E, _, _, _, hE, rfl⟩
  have hle : projectionConstant ℝ E ≤ ENNReal.ofReal √r := by
    simpa [hE] using projectionConstant_le_sqrt_finrank (𝕜 := ℝ) E
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg r) hle

/-- Every `r`-dimensional subspace of `PiLp ∞ (fun _ : Fin r ↦ ℝ)` is the whole space, so
`maxRelProjConst r r = 1` for `r ≥ 1`. -/
theorem maxRelProjConst_self {r : ℕ} (hr : 1 ≤ r) : maxRelProjConst r r = 1 := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.1 hr
  have hnt : Nontrivial (PiLp ∞ (fun _ : Fin r ↦ ℝ)) := by
    refine ⟨0, WithLp.toLp ∞ (fun _ ↦ 1), fun h ↦ ?_⟩
    have hi := congrArg (fun u : PiLp ∞ (fun _ : Fin r ↦ ℝ) ↦ u ⟨0, hr⟩) h
    exact zero_ne_one hi
  have hdim_amb : Module.finrank ℝ (PiLp ∞ (fun _ : Fin r ↦ ℝ)) = r := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ ℝ (Fin r → ℝ)), Module.finrank_fin_fun]
  rw [maxRelProjConst_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le
        ⟨(⊤ : Submodule ℝ (PiLp ∞ (fun _ : Fin r ↦ ℝ))).relativeProjectionConstant.toReal,
          ⊤, by simp [hdim_amb], rfl⟩ ?_
    rintro _ ⟨Y, (hY : Module.finrank ℝ Y = r), rfl⟩
    have htop : Y = ⊤ := Submodule.eq_top_of_finrank_eq (hY.trans hdim_amb.symm)
    dsimp only
    rw [htop, Submodule.relativeProjectionConstant_top]
    simp
  · refine le_csSup (bddAbove_relProjConst r r) ⟨⊤, by simp [hdim_amb], ?_⟩
    dsimp only
    rw [Submodule.relativeProjectionConstant_top]
    simp

/-- Unit lower bound `1 ≤ maxRelProjConst r n` for `1 ≤ r ≤ n`. -/
theorem one_le_maxRelProjConst {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    1 ≤ maxRelProjConst r n := by
  calc (1 : ℝ) = maxRelProjConst r r := (maxRelProjConst_self hr).symm
    _ ≤ maxRelProjConst r n := maxRelProjConst_mono le_rfl hrn

/-- Unit lower bound `1 ≤ maxProjConst r` for `1 ≤ r`. -/
theorem one_le_maxProjConst {r : ℕ} (hr : 1 ≤ r) : 1 ≤ maxProjConst r :=
  (one_le_maxRelProjConst hr le_rfl).trans (maxRelProjConst_le_maxProjConst le_rfl)

/-- Exact evaluation `maxRelProjConst 1 n = 1` for every `n ≥ 1`. -/
@[simp]
theorem maxRelProjConst_one {n : ℕ} (hn : 1 ≤ n) : maxRelProjConst 1 n = 1 := by
  refine le_antisymm ?_ (one_le_maxRelProjConst le_rfl hn)
  exact (maxRelProjConst_le_maxProjConst hn).trans
    ((maxProjConst_le_sqrt 1).trans_eq (by simp))

/-- Exact evaluation `maxProjConst 1 = 1`. -/
@[simp]
theorem maxProjConst_one : maxProjConst 1 = 1 :=
  le_antisymm ((maxProjConst_le_sqrt 1).trans_eq (by simp)) (one_le_maxProjConst le_rfl)

/-- Concrete positive witness: `maxRelProjConst 1 2 = 1`. -/
theorem maxRelProjConst_one_two : maxRelProjConst 1 2 = 1 :=
  maxRelProjConst_one (by decide : 1 ≤ 2)

/-- Concrete negative witness (`> 1`): in `PiLp ∞ (fun _ : Fin 3 ↦ ℝ)`, the two-dimensional
zero-sum hyperplane `Y = ker (x₀ + x₁ + x₂)` has `Module.finrank ℝ Y = 2` and relative
projection constant strictly greater than `1` (at least `4 / 3`). -/
theorem exists_subspace_piLp_top_fin_three_one_lt :
    ∃ Y : Submodule ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)),
      Module.finrank ℝ Y = 2 ∧ 1 < Y.relativeProjectionConstant.toReal := by
  let φ_base : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0 + x 1 + x 2
      map_add' := fun x y ↦ by dsimp; ring
      map_smul' := fun r x ↦ by dsimp; ring }
  let φ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) →ₗ[ℝ] ℝ :=
    φ_base.comp (WithLp.linearEquiv ∞ ℝ (Fin 3 → ℝ)).toLinearMap
  let Y : Submodule ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) := LinearMap.ker φ
  have hmem (u : PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) : u ∈ Y ↔ u.ofLp 0 + u.ofLp 1 + u.ofLp 2 = 0 :=
    Iff.rfl
  have hrange_top : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨WithLp.toLp ∞ ![r, 0, 0], ?_⟩
    change r + 0 + 0 = r
    ring
  have hdimY : Module.finrank ℝ Y = 2 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    have hdim_amb : Module.finrank ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) = 3 := by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ ℝ (Fin 3 → ℝ)), Module.finrank_fin_fun]
    rw [hrange_top, finrank_top, Module.finrank_self, hdim_amb] at hrank
    change Module.finrank ℝ (LinearMap.ker φ) = 2
    omega
  have hge_enorm : ENNReal.ofReal (4 / 3 : ℝ) ≤ Y.relativeProjectionConstant := by
    rw [Submodule.le_relativeProjectionConstant_iff]
    intro P hP
    let v₀ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ ![1, 1, -1]
    let v₁ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ ![1, -1, 1]
    let v₂ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ ![-1, 1, 1]
    have hv₀ : ‖v₀‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num [v₀]) ?_
      exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (by norm_num [v₀])
    have hv₁ : ‖v₁‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num [v₁]) ?_
      exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (by norm_num [v₁])
    have hv₂ : ‖v₂‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num [v₂]) ?_
      exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (by norm_num [v₂])
    have hdiff01 : v₀ - v₁ ∈ Y := by rw [hmem]; norm_num [v₀, v₁]
    have hdiff02 : v₀ - v₂ ∈ Y := by rw [hmem]; norm_num [v₀, v₂]
    have hP01 : (P v₀).val - (P v₁).val = v₀ - v₁ := by
      have h := congrArg Subtype.val (hP ⟨v₀ - v₁, hdiff01⟩)
      rwa [map_sub, Submodule.coe_sub] at h
    have hP02 : (P v₀).val - (P v₂).val = v₀ - v₂ := by
      have h := congrArg Subtype.val (hP ⟨v₀ - v₂, hdiff02⟩)
      rwa [map_sub, Submodule.coe_sub] at h
    set u₀ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := (P v₀).val
    set u₁ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := (P v₁).val
    set u₂ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := (P v₂).val
    set a := u₀.ofLp 0; set b := u₀.ofLp 1; set c := u₀.ofLp 2
    have habc : a + b + c = 0 := (hmem u₀).1 (P v₀).property
    have hu₁1 : u₁.ofLp 1 = b - 2 := by
      have h := congrArg (fun z : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 1) hP01
      change b - u₁.ofLp 1 = 1 - (-1) at h
      linarith
    have hu₂0 : u₂.ofLp 0 = a - 2 := by
      have h := congrArg (fun z : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hP02
      change a - u₂.ofLp 0 = 1 - (-1) at h
      linarith
    have hc_le : -c ≤ ‖u₀‖ := by
      have h := PiLp.norm_apply_le u₀ 2
      rw [Real.norm_eq_abs] at h
      exact (neg_le_abs c).trans h
    have hb_le : 2 - b ≤ ‖u₁‖ := by
      have h := PiLp.norm_apply_le u₁ 1
      rw [hu₁1, Real.norm_eq_abs] at h
      linarith [neg_le_abs (b - 2)]
    have ha_le : 2 - a ≤ ‖u₂‖ := by
      have h := PiLp.norm_apply_le u₂ 0
      rw [hu₂0, Real.norm_eq_abs] at h
      linarith [neg_le_abs (a - 2)]
    have h0 : ‖u₀‖ ≤ ‖P‖ := by simpa [u₀, hv₀, Submodule.norm_coe] using P.le_opNorm v₀
    have h1 : ‖u₁‖ ≤ ‖P‖ := by simpa [u₁, hv₁, Submodule.norm_coe] using P.le_opNorm v₁
    have h2 : ‖u₂‖ ≤ ‖P‖ := by simpa [u₂, hv₂, Submodule.norm_coe] using P.le_opNorm v₂
    have hP_ge : (4 / 3 : ℝ) ≤ ‖P‖ := by linarith
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hP_ge
  have hY_fin : Y.relativeProjectionConstant ≠ ⊤ :=
    (Y.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top).ne
  have hge_real : (4 / 3 : ℝ) ≤ Y.relativeProjectionConstant.toReal := by
    have h := ENNReal.toReal_mono hY_fin hge_enorm
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  exact ⟨Y, hdimY, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4 / 3) hge_real⟩

end NormedSpace
