module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Closed-Range Coercivity and Hilding–Casazza–Christensen Perturbation Invertibility

This module develops Banach-space closed-range lower-norm coercivity and the asymmetric operator
perturbation theorem of Hilding (1947) and Casazza–Christensen (1997) over `RCLike` scalar fields
(`ℝ` and `ℂ`) under standard Lean axioms:

1. **Closed-range injectivity and lower norm coercivity**: for a continuous linear map
   `T : E →L[𝕜] F` between Banach spaces, `Function.Injective T ∧ IsClosed (Set.range T)` is
   equivalent both to uniform linear coercivity `∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖T x‖` and to uniform
   quadratic coercivity `∃ c > 0, ∀ x, c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2`.
2. **Unbundled Hilding–Casazza–Christensen automatic continuity and invertibility**: a (not a
   priori continuous) linear map `T : E →ₗ[𝕜] E` on a Banach space satisfying
   `‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖` with `α, β ∈ [0, 1)` is automatically continuous
   (`LinearMap.mkContinuousOfNearId`) and lifts to a continuous linear equivalence
   (`LinearMap.continuousLinearEquivOfNearId`,
   `LinearMap.exists_continuousLinearEquiv_of_norm_sub_le`) with sharp two-sided forward bounds
   `((1 - α) / (1 + β)) * ‖x‖ ≤ ‖T x‖ ≤ ((1 + α) / (1 - β)) * ‖x‖` and inverse bounds
   `((1 - β) / (1 + α)) * ‖y‖ ≤ ‖T⁻¹ y‖ ≤ ((1 + β) / (1 - α)) * ‖y‖`, proved by propagating
   Neumann-series invertibility along the convex homotopy `T_s = (1 - s) • 1 + s • T` using the
   uniform lower bound `((1 - max α β) / (1 + β)) * ‖x‖ ≤ ‖T_s x‖`.
3. **Bundled unit criterion and two-operator relative perturbation**: unit criterion in `E →L[𝕜] E`
   (`ContinuousLinearMap.isUnit_of_norm_sub_id_le`) and continuous linear equivalence construction
   (`ContinuousLinearEquiv.ofNormSubLe`) for `S : E ≃L[𝕜] F` and `M : E →L[𝕜] F` satisfying
   `‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖`, with pointwise and operator-norm bounds on `M ∘L S.symm`
   and `S ∘L M⁻¹`.
4. **Sharpness and boundary counterexample on `EuclideanSpace 𝕜 (Fin 2)`**: simultaneous exact
   attainment of all four forward and inverse pointwise and operator-norm bounds for every
   `α, β ∈ [0, 1)` (`ContinuousLinearMap.exists_euclideanFinTwo_casazzaChristensen_sharp`) and
   failure of invertibility at the boundary `(α, β) = (1, 0)`
   (`ContinuousLinearMap.not_isUnit_zero_euclideanFinTwo_at_alpha_one`).

## Main declarations

- `ContinuousLinearMap.injective_and_isClosed_range_iff_exists_le_norm`,
  `ContinuousLinearMap.injective_and_isClosed_range_iff_exists_le_norm_sq`
- `LinearMap.norm_le_of_norm_sub_le`, `LinearMap.le_norm_of_norm_sub_le`,
  `LinearMap.mkContinuousOfNearId`, `LinearMap.mkContinuousOfNearId_def`,
  `LinearMap.mkContinuousOfNearId_apply`, `LinearMap.toLinearMap_mkContinuousOfNearId`,
  `LinearMap.norm_mkContinuousOfNearId_le`
- `ContinuousLinearMap.isUnit_of_norm_sub_id_le`,
  `ContinuousLinearMap.norm_le_of_norm_sub_id_le`,
  `ContinuousLinearMap.norm_inverse_le_of_norm_sub_id_le`
- `LinearMap.continuousLinearEquivOfNearId`, `LinearMap.continuousLinearEquivOfNearId_def`,
  `LinearMap.continuousLinearEquivOfNearId_apply`,
  `LinearMap.toContinuousLinearMap_continuousLinearEquivOfNearId`,
  `LinearMap.toLinearMap_continuousLinearEquivOfNearId`,
  `LinearMap.le_norm_continuousLinearEquivOfNearId`,
  `LinearMap.norm_continuousLinearEquivOfNearId_le`,
  `LinearMap.le_norm_continuousLinearEquivOfNearId_symm`,
  `LinearMap.norm_continuousLinearEquivOfNearId_symm_le`,
  `LinearMap.norm_continuousLinearEquivOfNearId_symm_opNorm_le`,
  `LinearMap.exists_continuousLinearEquiv_of_norm_sub_le`
- `ContinuousLinearEquiv.ofNormSubLe`, `ContinuousLinearEquiv.ofNormSubLe_def`,
  `ContinuousLinearEquiv.ofNormSubLe_apply`,
  `ContinuousLinearEquiv.toContinuousLinearMap_ofNormSubLe`,
  `ContinuousLinearEquiv.le_norm_comp_symm_of_norm_sub_le`,
  `ContinuousLinearEquiv.norm_comp_symm_le_of_norm_sub_le`,
  `ContinuousLinearEquiv.le_norm_comp_ofNormSubLe_symm`,
  `ContinuousLinearEquiv.norm_comp_ofNormSubLe_symm_le`,
  `ContinuousLinearEquiv.norm_comp_symm_opNorm_le_of_norm_sub_le`,
  `ContinuousLinearEquiv.le_norm_comp_symm_opNorm_of_norm_sub_le`,
  `ContinuousLinearEquiv.norm_comp_ofNormSubLe_symm_opNorm_le`,
  `ContinuousLinearEquiv.le_norm_comp_ofNormSubLe_symm_opNorm`
- `ContinuousLinearMap.exists_euclideanFinTwo_casazzaChristensen_sharp`,
  `ContinuousLinearMap.not_isUnit_zero_euclideanFinTwo_at_alpha_one`

## References

* Abdelilah Karara, Mohamed Rossafi, *K-bi-g-frames in Hilbert spaces*, arXiv:2403.05560 (2024)
  (source licensed under CC BY 4.0).
-/

open scoped NNReal

/-! ### Closed-Range Injectivity and Lower Norm Coercivity -/

namespace ContinuousLinearMap

section ClosedRangeCoercivity

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- A continuous linear map `T : E →L[𝕜] F` between Banach spaces over `𝕜` (`[RCLike 𝕜]`) is
injective and has closed range if and only if it is bounded below by a positive linear constant,
i.e., there exists `c > 0` such that `c * ‖x‖ ≤ ‖T x‖` for all `x : E`. -/
public theorem injective_and_isClosed_range_iff_exists_le_norm (T : E →L[𝕜] F) :
    Function.Injective T ∧ IsClosed (Set.range T) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖T x‖ := by
  constructor
  · rintro ⟨hinj, hclosed⟩
    obtain ⟨K, hK⟩ := T.antilipschitz_of_injective_of_isClosed_range hinj hclosed
    let M : ℝ := max (K : ℝ) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right (K : ℝ) 1)
    refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun x ↦ ?_⟩
    have hx : ‖x‖ ≤ M * ‖T x‖ :=
      (T.bound_of_antilipschitz hK x).trans
        (mul_le_mul_of_nonneg_right (le_max_left (K : ℝ) 1) (norm_nonneg (T x)))
    exact (inv_mul_le_iff₀ hM_pos).mpr hx
  · rintro ⟨c, hc, hbound⟩
    let K : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
    have hK : AntilipschitzWith K T :=
      T.antilipschitz_of_bound fun x ↦ (le_inv_mul_iff₀ hc).mpr (hbound x)
    exact ⟨hK.injective, hK.isClosed_range T.uniformContinuous⟩

/-- A continuous linear map `T : E →L[𝕜] F` between Banach spaces over `𝕜` (`[RCLike 𝕜]`) is
injective and has closed range if and only if it satisfies a positive quadratic lower norm bound
`∃ c > 0, ∀ x : E, c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2`. -/
public theorem injective_and_isClosed_range_iff_exists_le_norm_sq (T : E →L[𝕜] F) :
    Function.Injective T ∧ IsClosed (Set.range T) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  rw [T.injective_and_isClosed_range_iff_exists_le_norm]
  constructor
  · rintro ⟨c, hc, hbound⟩
    refine ⟨c ^ 2, sq_pos_of_pos hc, fun x ↦ ?_⟩
    calc c ^ 2 * ‖x‖ ^ 2
        = (c * ‖x‖) ^ 2 := (mul_pow c ‖x‖ 2).symm
      _ ≤ ‖T x‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg x)) (hbound x) 2
  · rintro ⟨c, hc, hbound⟩
    refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, fun x ↦ ?_⟩
    have hsq : (Real.sqrt c * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      exact hbound x
    exact le_of_sq_le_sq hsq (norm_nonneg (T x))

end ClosedRangeCoercivity

end ContinuousLinearMap

/-! ### Pointwise Bounds and Automatic Continuity of Near-Identity Linear Maps -/

namespace LinearMap

section NearIdBounds

variable {𝕜 E : Type*} [Ring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]

/-- Upper pointwise norm bound for a linear map `T : E →ₗ[𝕜] E` satisfying
`‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖` with `β < 1`: for every `x : E`,
`‖T x‖ ≤ ((1 + α) / (1 - β)) * ‖x‖`. -/
public theorem norm_le_of_norm_sub_le (T : E →ₗ[𝕜] E) {α β : ℝ} (hβ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) (x : E) :
    ‖T x‖ ≤ ((1 + α) / (1 - β)) * ‖x‖ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have htri : ‖T x‖ - ‖x‖ ≤ α * ‖x‖ + β * ‖T x‖ :=
    (norm_sub_norm_le (T x) x).trans (hT x)
  rw [div_mul_eq_mul_div, le_div_iff₀ h1β]
  linarith

/-- Lower pointwise norm bound for a linear map `T : E →ₗ[𝕜] E` satisfying
`‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖` with `0 ≤ β`: for every `x : E`,
`((1 - α) / (1 + β)) * ‖x‖ ≤ ‖T x‖`. -/
public theorem le_norm_of_norm_sub_le (T : E →ₗ[𝕜] E) {α β : ℝ} (hβ : 0 ≤ β)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) (x : E) :
    ((1 - α) / (1 + β)) * ‖x‖ ≤ ‖T x‖ := by
  have h1β : 0 < 1 + β := by linarith
  have htri : ‖x‖ - ‖T x‖ ≤ α * ‖x‖ + β * ‖T x‖ := by
    calc ‖x‖ - ‖T x‖
        ≤ ‖x - T x‖ := norm_sub_norm_le x (T x)
      _ = ‖T x - x‖ := norm_sub_rev x (T x)
      _ ≤ α * ‖x‖ + β * ‖T x‖ := hT x
  rw [div_mul_eq_mul_div, div_le_iff₀ h1β]
  linarith

/-- Upgrade a (not a priori continuous) linear map `T : E →ₗ[𝕜] E` satisfying
`‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖` with `β < 1` to a continuous linear map `E →L[𝕜] E` via the
pointwise upper bound `‖T x‖ ≤ ((1 + α) / (1 - β)) * ‖x‖`. -/
@[expose]
public noncomputable def mkContinuousOfNearId (T : E →ₗ[𝕜] E) {α β : ℝ} (hβ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) : E →L[𝕜] E :=
  T.mkContinuous ((1 + α) / (1 - β)) (T.norm_le_of_norm_sub_le hβ hT)

/-- Definitional unfolding of `LinearMap.mkContinuousOfNearId`. -/
public theorem mkContinuousOfNearId_def (T : E →ₗ[𝕜] E) {α β : ℝ} (hβ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) :
    T.mkContinuousOfNearId hβ hT =
      T.mkContinuous ((1 + α) / (1 - β)) (T.norm_le_of_norm_sub_le hβ hT) :=
  rfl

@[simp, grind =]
public theorem mkContinuousOfNearId_apply (T : E →ₗ[𝕜] E) {α β : ℝ} (hβ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) (x : E) :
    T.mkContinuousOfNearId hβ hT x = T x :=
  rfl

@[simp]
public theorem toLinearMap_mkContinuousOfNearId (T : E →ₗ[𝕜] E) {α β : ℝ} (hβ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) :
    (T.mkContinuousOfNearId hβ hT : E →ₗ[𝕜] E) = T :=
  rfl

end NearIdBounds

section NormMkContinuousOfNearId

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Operator-norm bound for `LinearMap.mkContinuousOfNearId`: when `0 ≤ α` and `β < 1`,
`‖T.mkContinuousOfNearId hβ hT‖ ≤ (1 + α) / (1 - β)`. -/
public theorem norm_mkContinuousOfNearId_le (T : E →ₗ[𝕜] E) {α β : ℝ} (hα : 0 ≤ α) (hβ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) :
    ‖T.mkContinuousOfNearId hβ hT‖ ≤ (1 + α) / (1 - β) := by
  have hpos : 0 ≤ (1 + α) / (1 - β) := div_nonneg (by linarith) (sub_pos.mpr hβ).le
  exact LinearMap.mkContinuous_norm_le T hpos _

end NormMkContinuousOfNearId

end LinearMap

/-! ### Bundled Casazza–Christensen Unit Criterion on Banach Spaces -/

namespace ContinuousLinearMap

section NearIdUnit

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma homotopyNearId_lower_bound (A : E →L[𝕜] E) {α β : ℝ} (hβ₀ : 0 ≤ β)
    (hA : ∀ x : E, ‖A x - x‖ ≤ α * ‖x‖ + β * ‖A x‖) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (x : E) :
    ((1 - max α β) / (1 + β)) * ‖x‖ ≤
      ‖(((1 - s : ℝ) : 𝕜) • (1 : E →L[𝕜] E) + (s : 𝕜) • A) x‖ := by
  rcases hs with ⟨hs₀, hs₁⟩
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs₁
  have h1β : 0 < 1 + β := by linarith
  set y : E := (((1 - s : ℝ) : 𝕜) • (1 : E →L[𝕜] E) + (s : 𝕜) • A) x
  have hy_eq : y = ((1 - s : ℝ) : 𝕜) • x + (s : 𝕜) • A x := by simp [y]
  have hy_sub : y - x = (s : 𝕜) • (A x - x) := by
    rw [hy_eq, smul_sub]
    have hsum : ((1 - s : ℝ) : 𝕜) • x + (s : 𝕜) • x = x := by rw [← add_smul]; norm_cast; simp
    calc ((1 - s : ℝ) : 𝕜) • x + (s : 𝕜) • A x - x
        = ((1 - s : ℝ) : 𝕜) • x + (s : 𝕜) • A x - (((1 - s : ℝ) : 𝕜) • x + (s : 𝕜) • x) := by
          rw [hsum]
      _ = (s : 𝕜) • A x - (s : 𝕜) • x := by abel
  have hnorm_sub : ‖y - x‖ = s * ‖A x - x‖ := by
    rw [hy_sub, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hs₀]
  have hsAx : s * ‖A x‖ ≤ ‖y‖ + (1 - s) * ‖x‖ := by
    have hEq : (s : 𝕜) • A x = y - ((1 - s : ℝ) : 𝕜) • x := by rw [hy_eq]; abel
    calc s * ‖A x‖ = ‖(s : 𝕜) • A x‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hs₀]
      _ = ‖y - ((1 - s : ℝ) : 𝕜) • x‖ := by rw [hEq]
      _ ≤ ‖y‖ + ‖((1 - s : ℝ) : 𝕜) • x‖ := norm_sub_le y _
      _ = ‖y‖ + (1 - s) * ‖x‖ := by rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg h1s]
  have hconv : s * α + (1 - s) * β ≤ max α β := by
    have hα_le : s * α ≤ s * max α β := mul_le_mul_of_nonneg_left (le_max_left α β) hs₀
    have hβ_le : (1 - s) * β ≤ (1 - s) * max α β :=
      mul_le_mul_of_nonneg_left (le_max_right α β) h1s
    linarith
  have htri : ‖x‖ - ‖y‖ ≤ max α β * ‖x‖ + β * ‖y‖ := by
    calc ‖x‖ - ‖y‖
        ≤ ‖x - y‖ := norm_sub_norm_le x y
      _ = ‖y - x‖ := norm_sub_rev x y
      _ = s * ‖A x - x‖ := hnorm_sub
      _ ≤ s * (α * ‖x‖ + β * ‖A x‖) := mul_le_mul_of_nonneg_left (hA x) hs₀
      _ = s * α * ‖x‖ + β * (s * ‖A x‖) := by ring
      _ ≤ s * α * ‖x‖ + β * (‖y‖ + (1 - s) * ‖x‖) := by
          linarith [mul_le_mul_of_nonneg_left hsAx hβ₀]
      _ = (s * α + (1 - s) * β) * ‖x‖ + β * ‖y‖ := by ring
      _ ≤ max α β * ‖x‖ + β * ‖y‖ := by
          linarith [mul_le_mul_of_nonneg_right hconv (norm_nonneg x)]
  rw [div_mul_eq_mul_div, div_le_iff₀ h1β]
  linarith

private lemma homotopyNearId_unit_inv_norm_le (A : E →L[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hA : ∀ x : E, ‖A x - x‖ ≤ α * ‖x‖ + β * ‖A x‖)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : (E →L[𝕜] E)ˣ)
    (hu : u.val = ((1 - s : ℝ) : 𝕜) • (1 : E →L[𝕜] E) + (s : 𝕜) • A) :
    ‖u.inv‖ ≤ ((1 - max α β) / (1 + β))⁻¹ := by
  set μ : ℝ := (1 - max α β) / (1 + β)
  have hμ_pos : 0 < μ :=
    div_pos (sub_pos.mpr (max_lt hα hβ₁)) (by linarith)
  refine opNorm_le_bound u.inv (inv_nonneg.mpr hμ_pos.le) fun y ↦ ?_
  have hlow := homotopyNearId_lower_bound A hβ₀ hA hs (u.inv y)
  have happ : (((1 - s : ℝ) : 𝕜) • (1 : E →L[𝕜] E) + (s : 𝕜) • A) (u.inv y) = y := by
    rw [← hu]
    exact DFunLike.congr_fun u.val_inv y
  rw [happ] at hlow
  exact (le_inv_mul_iff₀ hμ_pos).mpr hlow

variable [CompleteSpace E]

/-- **Bundled Hilding–Casazza–Christensen unit criterion.** If `A : E →L[𝕜] E` on a Banach space
`E` over `𝕜` (`[RCLike 𝕜]`) satisfies `‖A x - x‖ ≤ α * ‖x‖ + β * ‖A x‖` for all `x : E` with
`α < 1` and `0 ≤ β < 1`, then `A` is a unit in `E →L[𝕜] E`. -/
public theorem isUnit_of_norm_sub_id_le (A : E →L[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hA : ∀ x : E, ‖A x - x‖ ≤ α * ‖x‖ + β * ‖A x‖) :
    IsUnit A := by
  let H : ℝ → E →L[𝕜] E := fun s ↦ ((1 - s : ℝ) : 𝕜) • (1 : E →L[𝕜] E) + (s : 𝕜) • A
  set μ : ℝ := (1 - max α β) / (1 + β)
  have hμ_pos : 0 < μ := div_pos (sub_pos.mpr (max_lt hα hβ₁)) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (‖A - 1‖ / μ)
  let N : ℕ := n + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hstep_lt : ‖A - 1‖ / (N : ℝ) < μ := by
    have hN_gt : ‖A - 1‖ / μ < (N : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
    rw [div_lt_iff₀ hN_pos]
    have hmul := (div_lt_iff₀ hμ_pos).mp hN_gt
    linarith
  have hind : ∀ k : ℕ, k ≤ N → IsUnit (H ((k : ℝ) / (N : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : H ((0 : ℕ) / (N : ℝ)) = 1 := by simp [H]
      exact h0 ▸ isUnit_one
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨u, hu⟩ := ih hk_le
      have hsk_mem : (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le,
          (div_le_one hN_pos).mpr (by exact_mod_cast hk_le)⟩
      have hu_inv : ‖u.inv‖ ≤ μ⁻¹ := homotopyNearId_unit_inv_norm_le A hα hβ₀ hβ₁ hA hsk_mem u hu
      set Δ : E →L[𝕜] E := H (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - H ((k : ℝ) / (N : ℝ))
      have hΔ_eq : Δ = (((N : ℝ)⁻¹ : ℝ) : 𝕜) • (A - 1) := by
        have hdiff : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
          push_cast; field_simp; ring
        ext x
        simp only [Δ, H, sub_apply, add_apply, smul_apply]
        rw [← hdiff]; push_cast; module
      have hΔ_norm : ‖Δ‖ = ‖A - 1‖ / (N : ℝ) := by
        rw [hΔ_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hN_pos), inv_mul_eq_div]
      have hprod_lt : ‖-u.inv * Δ‖ < 1 := by
        rw [neg_mul, norm_neg]
        calc ‖u.inv * Δ‖ ≤ ‖u.inv‖ * ‖Δ‖ := norm_mul_le _ _
          _ ≤ μ⁻¹ * (‖A - 1‖ / (N : ℝ)) :=
              mul_le_mul hu_inv hΔ_norm.le (norm_nonneg Δ) (inv_nonneg.mpr hμ_pos.le)
          _ < μ⁻¹ * μ := mul_lt_mul_of_pos_left hstep_lt (inv_pos.mpr hμ_pos)
          _ = 1 := inv_mul_cancel₀ hμ_pos.ne'
      have hfac : H (((k + 1 : ℕ) : ℝ) / (N : ℝ)) = u.val * (1 - (-u.inv * Δ)) := by
        have hsum : H (((k + 1 : ℕ) : ℝ) / (N : ℝ)) = u.val + Δ := by rw [hu]; simp [Δ]
        rw [hsum, neg_mul, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, u.val_inv, one_mul]
      exact hfac ▸ u.isUnit.mul (isUnit_one_sub_of_norm_lt_one hprod_lt)
  have hH1 : H ((N : ℝ) / (N : ℝ)) = A := by rw [div_self hN_pos.ne']; simp [H]
  exact hH1 ▸ hind N le_rfl

end NearIdUnit

section NearIdNormBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Operator-norm upper bound `‖A‖ ≤ (1 + α) / (1 - β)` for `A : E →L[𝕜] E` satisfying
`‖A x - x‖ ≤ α * ‖x‖ + β * ‖A x‖` with `0 ≤ α` and `β < 1`. -/
public theorem norm_le_of_norm_sub_id_le (A : E →L[𝕜] E) {α β : ℝ} (hα : 0 ≤ α) (hβ : β < 1)
    (hA : ∀ x : E, ‖A x - x‖ ≤ α * ‖x‖ + β * ‖A x‖) :
    ‖A‖ ≤ (1 + α) / (1 - β) := by
  refine A.opNorm_le_bound (div_nonneg (by linarith) (sub_pos.mpr hβ).le) fun x ↦ ?_
  exact A.toLinearMap.norm_le_of_norm_sub_le hβ hA x

/-- Operator-norm upper bound `‖Ring.inverse A‖ ≤ (1 + β) / (1 - α)` for `A : E →L[𝕜] E` on a
Banach space satisfying `‖A x - x‖ ≤ α * ‖x‖ + β * ‖A x‖` with `α < 1` and `0 ≤ β < 1`. -/
public theorem norm_inverse_le_of_norm_sub_id_le [CompleteSpace E] (A : E →L[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hA : ∀ x : E, ‖A x - x‖ ≤ α * ‖x‖ + β * ‖A x‖) :
    ‖Ring.inverse A‖ ≤ (1 + β) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hpos : 0 ≤ (1 + β) / (1 - α) := div_nonneg (by linarith) h1α.le
  obtain ⟨u, rfl⟩ := A.isUnit_of_norm_sub_id_le hα hβ₀ hβ₁ hA
  rw [Ring.inverse_unit]
  change ‖u.inv‖ ≤ (1 + β) / (1 - α)
  refine u.inv.opNorm_le_bound hpos fun y ↦ ?_
  have hlow := u.val.toLinearMap.le_norm_of_norm_sub_le hβ₀ hA (u.inv y)
  have happ : u.val (u.inv y) = y := DFunLike.congr_fun u.val_inv y
  rw [coe_coe, happ] at hlow
  have h1β : 0 < 1 + β := by linarith
  have hmul : (1 - α) * ‖u.inv y‖ ≤ (1 + β) * ‖y‖ := by
    rw [div_mul_eq_mul_div] at hlow
    have h := (div_le_iff₀ h1β).mp hlow
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1α]
  linarith

end NearIdNormBounds

end ContinuousLinearMap

/-! ### Unbundled Hilding–Casazza–Christensen Continuous Linear Equivalence -/

namespace LinearMap

section ContinuousLinearEquivOfNearId

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Unbundled Hilding–Casazza–Christensen perturbation equivalence.** A (not a priori continuous)
linear map `T : E →ₗ[𝕜] E` on a Banach space `E` over `𝕜` (`[RCLike 𝕜]`) satisfying
`‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖` for all `x : E` with `α < 1` and `0 ≤ β < 1` lifts canonically
to a continuous linear equivalence `E ≃L[𝕜] E`. -/
noncomputable def continuousLinearEquivOfNearId (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) : E ≃L[𝕜] E :=
  have hbij : Function.Bijective (T.mkContinuousOfNearId hβ₁ hT) :=
    (T.mkContinuousOfNearId hβ₁ hT).isUnit_iff_bijective.mp
      ((T.mkContinuousOfNearId hβ₁ hT).isUnit_of_norm_sub_id_le hα hβ₀ hβ₁ hT)
  ContinuousLinearEquiv.ofBijective (T.mkContinuousOfNearId hβ₁ hT)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

/-- Definitional unfolding of `LinearMap.continuousLinearEquivOfNearId`. -/
theorem continuousLinearEquivOfNearId_def (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) :
    T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT =
      ContinuousLinearEquiv.ofBijective (T.mkContinuousOfNearId hβ₁ hT)
        (LinearMap.ker_eq_bot.mpr
          (((T.mkContinuousOfNearId hβ₁ hT).isUnit_iff_bijective.mp
            ((T.mkContinuousOfNearId hβ₁ hT).isUnit_of_norm_sub_id_le hα hβ₀ hβ₁ hT)).1))
        (LinearMap.range_eq_top.mpr
          (((T.mkContinuousOfNearId hβ₁ hT).isUnit_iff_bijective.mp
            ((T.mkContinuousOfNearId hβ₁ hT).isUnit_of_norm_sub_id_le hα hβ₀ hβ₁ hT)).2)) :=
  rfl

@[simp, grind =]
theorem continuousLinearEquivOfNearId_apply (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) (x : E) :
    T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT x = T x :=
  rfl

@[simp]
theorem toContinuousLinearMap_continuousLinearEquivOfNearId (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) :
    (T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT : E →L[𝕜] E) =
      T.mkContinuousOfNearId hβ₁ hT :=
  rfl

/-- Coercing `T.continuousLinearEquivOfNearId` to `E →ₗ[𝕜] E` recovers `T`. -/
theorem toLinearMap_continuousLinearEquivOfNearId (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) :
    (T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT : E →ₗ[𝕜] E) = T :=
  rfl

/-- Forward lower norm bound for `LinearMap.continuousLinearEquivOfNearId`:
`((1 - α) / (1 + β)) * ‖x‖ ≤ ‖T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT x‖`. -/
theorem le_norm_continuousLinearEquivOfNearId (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) (x : E) :
    ((1 - α) / (1 + β)) * ‖x‖ ≤ ‖T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT x‖ :=
  T.le_norm_of_norm_sub_le hβ₀ hT x

/-- Forward upper norm bound for `LinearMap.continuousLinearEquivOfNearId`:
`‖T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT x‖ ≤ ((1 + α) / (1 - β)) * ‖x‖`. -/
theorem norm_continuousLinearEquivOfNearId_le (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) (x : E) :
    ‖T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT x‖ ≤ ((1 + α) / (1 - β)) * ‖x‖ :=
  T.norm_le_of_norm_sub_le hβ₁ hT x

/-- Inverse lower norm bound for `LinearMap.continuousLinearEquivOfNearId`: when `0 ≤ α`,
`((1 - β) / (1 + α)) * ‖y‖ ≤ ‖(T.continuousLinearEquivOfNearId hα₁ hβ₀ hβ₁ hT).symm y‖`. -/
theorem le_norm_continuousLinearEquivOfNearId_symm (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) (y : E) :
    ((1 - β) / (1 + α)) * ‖y‖ ≤ ‖(T.continuousLinearEquivOfNearId hα₁ hβ₀ hβ₁ hT).symm y‖ := by
  let e := T.continuousLinearEquivOfNearId hα₁ hβ₀ hβ₁ hT
  have h1α : 0 < 1 + α := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hup := T.norm_le_of_norm_sub_le hβ₁ hT (e.symm y)
  have heq : T (e.symm y) = y := by
    change e (e.symm y) = y
    exact e.apply_symm_apply y
  rw [heq, div_mul_eq_mul_div, le_div_iff₀ h1β] at hup
  rw [div_mul_eq_mul_div, div_le_iff₀ h1α]
  linarith

/-- Inverse upper norm bound for `LinearMap.continuousLinearEquivOfNearId`:
`‖(T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT).symm y‖ ≤ ((1 + β) / (1 - α)) * ‖y‖`. -/
theorem norm_continuousLinearEquivOfNearId_symm_le (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) (y : E) :
    ‖(T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT).symm y‖ ≤ ((1 + β) / (1 - α)) * ‖y‖ := by
  let e := T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have h1β : 0 < 1 + β := by linarith
  have hlow := T.le_norm_of_norm_sub_le hβ₀ hT (e.symm y)
  have heq : T (e.symm y) = y := by
    change e (e.symm y) = y
    exact e.apply_symm_apply y
  rw [heq, div_mul_eq_mul_div, div_le_iff₀ h1β] at hlow
  rw [div_mul_eq_mul_div, le_div_iff₀ h1α]
  linarith

/-- Operator-norm upper bound for the inverse of `LinearMap.continuousLinearEquivOfNearId`:
`‖((T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT).symm : E →L[𝕜] E)‖ ≤ (1 + β) / (1 - α)`. -/
theorem norm_continuousLinearEquivOfNearId_symm_opNorm_le (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) :
    ‖((T.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hT).symm : E →L[𝕜] E)‖ ≤
      (1 + β) / (1 - α) := by
  have hpos : 0 ≤ (1 + β) / (1 - α) := div_nonneg (by linarith) (sub_pos.mpr hα).le
  exact ContinuousLinearMap.opNorm_le_bound _ hpos
    (T.norm_continuousLinearEquivOfNearId_symm_le hα hβ₀ hβ₁ hT)

/-- **Hilding–Casazza–Christensen perturbation invertibility theorem.** If `T : E →ₗ[𝕜] E` is a
(not a priori continuous) linear map on a Banach space `E` over `𝕜` (`[RCLike 𝕜]`) satisfying
`‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖` for all `x : E` with `0 ≤ α < 1` and `0 ≤ β < 1`, then `T`
extends to a continuous linear equivalence `e : E ≃L[𝕜] E` with `(e : E →ₗ[𝕜] E) = T` satisfying
the two-sided forward and inverse norm bounds for every `x : E`. -/
theorem exists_continuousLinearEquiv_of_norm_sub_le (T : E →ₗ[𝕜] E) {α β : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ x : E, ‖T x - x‖ ≤ α * ‖x‖ + β * ‖T x‖) :
    ∃ e : E ≃L[𝕜] E, (e : E →ₗ[𝕜] E) = T ∧
      ∀ x : E,
        (((1 - α) / (1 + β)) * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ ((1 + α) / (1 - β)) * ‖x‖) ∧
        (((1 - β) / (1 + α)) * ‖x‖ ≤ ‖e.symm x‖ ∧
          ‖e.symm x‖ ≤ ((1 + β) / (1 - α)) * ‖x‖) :=
  ⟨T.continuousLinearEquivOfNearId hα₁ hβ₀ hβ₁ hT, rfl, fun x ↦
    ⟨⟨T.le_norm_continuousLinearEquivOfNearId hα₁ hβ₀ hβ₁ hT x,
      T.norm_continuousLinearEquivOfNearId_le hα₁ hβ₀ hβ₁ hT x⟩,
     ⟨T.le_norm_continuousLinearEquivOfNearId_symm hα₀ hα₁ hβ₀ hβ₁ hT x,
      T.norm_continuousLinearEquivOfNearId_symm_le hα₁ hβ₀ hβ₁ hT x⟩⟩⟩

end ContinuousLinearEquivOfNearId

end LinearMap

/-! ### Relative Two-Operator Perturbation Equivalence -/

namespace ContinuousLinearEquiv

section RelativePerturbation

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma comp_symm_norm_sub_le (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) (y : F) :
    ‖(M.comp (S.symm : F →L[𝕜] E)) y - y‖ ≤
      α * ‖y‖ + β * ‖(M.comp (S.symm : F →L[𝕜] E)) y‖ := by
  have h := hSM (S.symm y)
  simp only [sub_apply, coe_coe, apply_symm_apply, ContinuousLinearMap.comp_apply] at h ⊢
  rwa [norm_sub_rev]

/-- Pointwise lower bound `((1 - α) / (1 + β)) * ‖y‖ ≤ ‖(M ∘L S.symm) y‖` under the relative
perturbation inequality `‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖` with `0 ≤ β`. -/
theorem le_norm_comp_symm_of_norm_sub_le (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hβ₀ : 0 ≤ β)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) (y : F) :
    ((1 - α) / (1 + β)) * ‖y‖ ≤ ‖(M.comp (S.symm : F →L[𝕜] E)) y‖ :=
  (M.comp (S.symm : F →L[𝕜] E)).toLinearMap.le_norm_of_norm_sub_le hβ₀
    (comp_symm_norm_sub_le S M hSM) y

/-- Pointwise upper bound `‖(M ∘L S.symm) y‖ ≤ ((1 + α) / (1 - β)) * ‖y‖` under the relative
perturbation inequality `‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖` with `β < 1`. -/
theorem norm_comp_symm_le_of_norm_sub_le (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) (y : F) :
    ‖(M.comp (S.symm : F →L[𝕜] E)) y‖ ≤ ((1 + α) / (1 - β)) * ‖y‖ :=
  (M.comp (S.symm : F →L[𝕜] E)).toLinearMap.norm_le_of_norm_sub_le hβ₁
    (comp_symm_norm_sub_le S M hSM) y

/-- Operator-norm upper bound `‖M ∘L S.symm‖ ≤ (1 + α) / (1 - β)` when `0 ≤ α` and `β < 1`. -/
theorem norm_comp_symm_opNorm_le_of_norm_sub_le (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hα : 0 ≤ α) (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) :
    ‖M.comp (S.symm : F →L[𝕜] E)‖ ≤ (1 + α) / (1 - β) :=
  (M.comp (S.symm : F →L[𝕜] E)).norm_le_of_norm_sub_id_le hα hβ₁ (comp_symm_norm_sub_le S M hSM)

/-- Operator-norm lower bound `(1 - α) / (1 + β) ≤ ‖M ∘L S.symm‖` on a nontrivial space `F` when
`0 ≤ β`. -/
theorem le_norm_comp_symm_opNorm_of_norm_sub_le [Nontrivial F] (S : E ≃L[𝕜] F) (M : E →L[𝕜] F)
    {α β : ℝ} (hβ₀ : 0 ≤ β)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) :
    (1 - α) / (1 + β) ≤ ‖M.comp (S.symm : F →L[𝕜] E)‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hle : ((1 - α) / (1 + β)) * ‖y‖ ≤ ‖M.comp (S.symm : F →L[𝕜] E)‖ * ‖y‖ :=
    (le_norm_comp_symm_of_norm_sub_le S M hβ₀ hSM y).trans
      ((M.comp (S.symm : F →L[𝕜] E)).le_opNorm y)
  exact le_of_mul_le_mul_right hle hy_pos

variable [CompleteSpace F]

/-- **Relative Casazza–Christensen perturbation equivalence.** Given a continuous linear
equivalence `S : E ≃L[𝕜] F` into a Banach space `F` over `𝕜` (`[RCLike 𝕜]`) and a continuous linear
map `M : E →L[𝕜] F` satisfying `‖(S - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖` for all `x : E` with `α < 1`
and `0 ≤ β < 1`, `M` upgrades to a continuous linear equivalence `E ≃L[𝕜] F`. -/
noncomputable def ofNormSubLe (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) :
    E ≃L[𝕜] F :=
  have hA : ∀ y : F,
      ‖(M.comp (S.symm : F →L[𝕜] E)) y - y‖ ≤
        α * ‖y‖ + β * ‖(M.comp (S.symm : F →L[𝕜] E)) y‖ := by
    intro y
    have h := hSM (S.symm y)
    simp only [sub_apply, coe_coe, apply_symm_apply, ContinuousLinearMap.comp_apply] at h ⊢
    rwa [norm_sub_rev]
  let eA : F ≃L[𝕜] F :=
    (M.comp (S.symm : F →L[𝕜] E)).toLinearMap.continuousLinearEquivOfNearId hα hβ₀ hβ₁ hA
  ofContinuousLinearMap M ((S.symm : F →L[𝕜] E).comp (eA.symm : F →L[𝕜] F))
    (ContinuousLinearMap.ext fun y ↦ by
      change (M.comp (S.symm : F →L[𝕜] E)) (eA.symm y) = y
      exact eA.apply_symm_apply y)
    (ContinuousLinearMap.ext fun x ↦ by
      have hx : eA (S x) = M x := by
        change M (S.symm (S x)) = M x
        rw [S.symm_apply_apply]
      simp only [ContinuousLinearMap.comp_apply, coe_coe, ← hx, eA.symm_apply_apply,
        S.symm_apply_apply, ContinuousLinearMap.id_apply])

/-- Definitional unfolding of `ContinuousLinearEquiv.ofNormSubLe`. -/
theorem ofNormSubLe_def (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) :
    S.ofNormSubLe M hα hβ₀ hβ₁ hSM =
      let eA : F ≃L[𝕜] F :=
        (M.comp (S.symm : F →L[𝕜] E)).toLinearMap.continuousLinearEquivOfNearId hα hβ₀ hβ₁
          (by
            intro y
            have h := hSM (S.symm y)
            simp only [sub_apply, coe_coe, apply_symm_apply] at h
            change ‖M (S.symm y) - y‖ ≤ α * ‖y‖ + β * ‖M (S.symm y)‖
            rwa [norm_sub_rev])
      ofContinuousLinearMap M ((S.symm : F →L[𝕜] E).comp (eA.symm : F →L[𝕜] F))
        (ContinuousLinearMap.ext fun y ↦ by
          change (M.comp (S.symm : F →L[𝕜] E)) (eA.symm y) = y
          exact eA.apply_symm_apply y)
        (ContinuousLinearMap.ext fun x ↦ by
          have hx : eA (S x) = M x := by change M (S.symm (S x)) = M x; rw [S.symm_apply_apply]
          simp only [ContinuousLinearMap.comp_apply, coe_coe, ← hx, eA.symm_apply_apply,
            S.symm_apply_apply, ContinuousLinearMap.id_apply]) :=
  rfl

@[simp, grind =]
theorem ofNormSubLe_apply (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) (x : E) :
    S.ofNormSubLe M hα hβ₀ hβ₁ hSM x = M x :=
  rfl

@[simp]
theorem toContinuousLinearMap_ofNormSubLe (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) :
    (S.ofNormSubLe M hα hβ₀ hβ₁ hSM : E →L[𝕜] F) = M :=
  rfl

private lemma comp_ofNormSubLe_symm_apply (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) (y : F) :
    ((S : E →L[𝕜] F).comp ((S.ofNormSubLe M hα hβ₀ hβ₁ hSM).symm : F →L[𝕜] E)) y =
      ((M.comp (S.symm : F →L[𝕜] E)).toLinearMap.continuousLinearEquivOfNearId hα hβ₀ hβ₁
        (comp_symm_norm_sub_le S M hSM)).symm y := by
  simp [ofNormSubLe]

/-- Pointwise lower bound `((1 - β) / (1 + α)) * ‖y‖ ≤ ‖(S ∘L (S.ofNormSubLe ...).symm) y‖` when
`0 ≤ α < 1` and `0 ≤ β < 1`. -/
theorem le_norm_comp_ofNormSubLe_symm (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) (y : F) :
    ((1 - β) / (1 + α)) * ‖y‖ ≤
      ‖((S : E →L[𝕜] F).comp ((S.ofNormSubLe M hα₁ hβ₀ hβ₁ hSM).symm : F →L[𝕜] E)) y‖ := by
  rw [comp_ofNormSubLe_symm_apply]
  exact LinearMap.le_norm_continuousLinearEquivOfNearId_symm _ hα₀ hα₁ hβ₀ hβ₁
    (comp_symm_norm_sub_le S M hSM) y

/-- Pointwise upper bound `‖(S ∘L (S.ofNormSubLe ...).symm) y‖ ≤ ((1 + β) / (1 - α)) * ‖y‖` when
`α < 1` and `0 ≤ β < 1`. -/
theorem norm_comp_ofNormSubLe_symm_le (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) (y : F) :
    ‖((S : E →L[𝕜] F).comp ((S.ofNormSubLe M hα hβ₀ hβ₁ hSM).symm : F →L[𝕜] E)) y‖ ≤
      ((1 + β) / (1 - α)) * ‖y‖ := by
  rw [comp_ofNormSubLe_symm_apply]
  exact LinearMap.norm_continuousLinearEquivOfNearId_symm_le _ hα hβ₀ hβ₁
    (comp_symm_norm_sub_le S M hSM) y

/-- Operator-norm upper bound `‖S ∘L (S.ofNormSubLe ...).symm‖ ≤ (1 + β) / (1 - α)` when `α < 1`
and `0 ≤ β < 1`. -/
theorem norm_comp_ofNormSubLe_symm_opNorm_le (S : E ≃L[𝕜] F) (M : E →L[𝕜] F) {α β : ℝ}
    (hα : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) :
    ‖(S : E →L[𝕜] F).comp ((S.ofNormSubLe M hα hβ₀ hβ₁ hSM).symm : F →L[𝕜] E)‖ ≤
      (1 + β) / (1 - α) := by
  have hpos : 0 ≤ (1 + β) / (1 - α) := div_nonneg (by linarith) (sub_pos.mpr hα).le
  exact ContinuousLinearMap.opNorm_le_bound _ hpos
    (norm_comp_ofNormSubLe_symm_le S M hα hβ₀ hβ₁ hSM)

/-- Operator-norm lower bound `(1 - β) / (1 + α) ≤ ‖S ∘L (S.ofNormSubLe ...).symm‖` on a
nontrivial space `F` when `0 ≤ α < 1` and `0 ≤ β < 1`. -/
theorem le_norm_comp_ofNormSubLe_symm_opNorm [Nontrivial F] (S : E ≃L[𝕜] F) (M : E →L[𝕜] F)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hSM : ∀ x : E, ‖((S : E →L[𝕜] F) - M) x‖ ≤ α * ‖S x‖ + β * ‖M x‖) :
    (1 - β) / (1 + α) ≤
      ‖(S : E →L[𝕜] F).comp ((S.ofNormSubLe M hα₁ hβ₀ hβ₁ hSM).symm : F →L[𝕜] E)‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hle : ((1 - β) / (1 + α)) * ‖y‖ ≤
      ‖(S : E →L[𝕜] F).comp ((S.ofNormSubLe M hα₁ hβ₀ hβ₁ hSM).symm : F →L[𝕜] E)‖ * ‖y‖ :=
    (le_norm_comp_ofNormSubLe_symm S M hα₀ hα₁ hβ₀ hβ₁ hSM y).trans
      (((S : E →L[𝕜] F).comp ((S.ofNormSubLe M hα₁ hβ₀ hβ₁ hSM).symm : F →L[𝕜] E)).le_opNorm y)
  exact le_of_mul_le_mul_right hle hy_pos

end RelativePerturbation

end ContinuousLinearEquiv

/-! ### Simultaneous Sharpness and Boundary Counterexample on `EuclideanSpace 𝕜 (Fin 2)` -/

namespace ContinuousLinearMap

section Sharpness

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def diagCLMFinTwo (d₀ d₁ : ℝ) :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then (d₀ : 𝕜) * z.ofLp 0 else (d₁ : 𝕜) * z.ofLp 1)
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp [mul_left_comm] }
    (max |d₀| |d₁|)
    (fun z ↦ by
      let M : ℝ := max |d₀| |d₁|
      have hM0 : 0 ≤ M := (abs_nonneg d₀).trans (le_max_left _ _)
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg z)),
        mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ↓reduceIte, h10, norm_mul,
        RCLike.norm_ofReal, mul_pow, sq_abs]
      have hd₀ : d₀ ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hM0]; exact le_max_left _ _)
      have hd₁ : d₁ ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hM0]; exact le_max_right _ _)
      nlinarith [sq_nonneg ‖z.ofLp 0‖, sq_nonneg ‖z.ofLp 1‖])

private lemma norm_diagCLMFinTwo_le (d₀ d₁ : ℝ) :
    ‖diagCLMFinTwo (𝕜 := 𝕜) d₀ d₁‖ ≤ max |d₀| |d₁| :=
  LinearMap.mkContinuous_norm_le _ ((abs_nonneg d₀).trans (le_max_left _ _)) _

private lemma diagCLMFinTwo_apply_zero (d₀ d₁ : ℝ) (z : EuclideanSpace 𝕜 (Fin 2)) :
    (diagCLMFinTwo (𝕜 := 𝕜) d₀ d₁ z).ofLp 0 = (d₀ : 𝕜) * z.ofLp 0 := by
  simp [diagCLMFinTwo]

private lemma diagCLMFinTwo_apply_one (d₀ d₁ : ℝ) (z : EuclideanSpace 𝕜 (Fin 2)) :
    (diagCLMFinTwo (𝕜 := 𝕜) d₀ d₁ z).ofLp 1 = (d₁ : 𝕜) * z.ofLp 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [diagCLMFinTwo, h10]

private noncomputable def diagEquivFinTwo {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    EuclideanSpace 𝕜 (Fin 2) ≃L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (diagCLMFinTwo (𝕜 := 𝕜) d₀ d₁)
    (diagCLMFinTwo (𝕜 := 𝕜) d₀⁻¹ d₁⁻¹)
    (ContinuousLinearMap.ext fun z ↦ by
      ext i
      fin_cases i
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Fin.zero_eta,
          diagCLMFinTwo_apply_zero, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hd₀,
          RCLike.ofReal_one, one_mul]
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Fin.mk_one,
          diagCLMFinTwo_apply_one, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hd₁,
          RCLike.ofReal_one, one_mul])
    (ContinuousLinearMap.ext fun z ↦ by
      ext i
      fin_cases i
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Fin.zero_eta,
          diagCLMFinTwo_apply_zero, ← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hd₀,
          RCLike.ofReal_one, one_mul]
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Fin.mk_one,
          diagCLMFinTwo_apply_one, ← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hd₁,
          RCLike.ofReal_one, one_mul])

private lemma toCLM_diagEquivFinTwo {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    (diagEquivFinTwo (𝕜 := 𝕜) hd₀ hd₁ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] _) =
      diagCLMFinTwo (𝕜 := 𝕜) d₀ d₁ := rfl

private lemma toCLM_diagEquivFinTwo_symm {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    ((diagEquivFinTwo (𝕜 := 𝕜) hd₀ hd₁).symm : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] _) =
      diagCLMFinTwo (𝕜 := 𝕜) d₀⁻¹ d₁⁻¹ := rfl

private lemma diagEquivFinTwo_apply_zero {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0)
    (z : EuclideanSpace 𝕜 (Fin 2)) :
    (diagEquivFinTwo (𝕜 := 𝕜) hd₀ hd₁ z).ofLp 0 = (d₀ : 𝕜) * z.ofLp 0 :=
  diagCLMFinTwo_apply_zero d₀ d₁ z

private lemma diagEquivFinTwo_apply_one {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0)
    (z : EuclideanSpace 𝕜 (Fin 2)) :
    (diagEquivFinTwo (𝕜 := 𝕜) hd₀ hd₁ z).ofLp 1 = (d₁ : 𝕜) * z.ofLp 1 :=
  diagCLMFinTwo_apply_one d₀ d₁ z

private lemma diagEquivFinTwo_symm_apply_zero {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0)
    (z : EuclideanSpace 𝕜 (Fin 2)) :
    ((diagEquivFinTwo (𝕜 := 𝕜) hd₀ hd₁).symm z).ofLp 0 = ((d₀⁻¹ : ℝ) : 𝕜) * z.ofLp 0 :=
  diagCLMFinTwo_apply_zero d₀⁻¹ d₁⁻¹ z

private lemma diagEquivFinTwo_symm_apply_one {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0)
    (z : EuclideanSpace 𝕜 (Fin 2)) :
    ((diagEquivFinTwo (𝕜 := 𝕜) hd₀ hd₁).symm z).ofLp 1 = ((d₁⁻¹ : ℝ) : 𝕜) * z.ofLp 1 :=
  diagCLMFinTwo_apply_one d₀⁻¹ d₁⁻¹ z

private lemma norm_unit_zero_finTwo :
    ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace 𝕜 (Fin 2))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma norm_unit_one_finTwo :
    ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace 𝕜 (Fin 2))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

variable (𝕜) in
/-- **Simultaneous sharpness of the Hilding–Casazza–Christensen forward and inverse bounds.**
On `EuclideanSpace 𝕜 (Fin 2)` over `𝕜` (`[RCLike 𝕜]`), for every `α, β ∈ [0, 1)`, there exist a
continuous linear equivalence `e : EuclideanSpace 𝕜 (Fin 2) ≃L[𝕜] EuclideanSpace 𝕜 (Fin 2)` and
unit vectors `u₀, u₁ : EuclideanSpace 𝕜 (Fin 2)` such that `e` satisfies
`‖e z - z‖ ≤ α * ‖z‖ + β * ‖e z‖` for all `z` and simultaneously attains all four pointwise and
operator-norm bounds `(1 - α) / (1 + β)`, `(1 + α) / (1 - β)`, `(1 - β) / (1 + α)`, and
`(1 + β) / (1 - α)`. -/
theorem exists_euclideanFinTwo_casazzaChristensen_sharp {α β : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ (e : EuclideanSpace 𝕜 (Fin 2) ≃L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (u₀ u₁ : EuclideanSpace 𝕜 (Fin 2)),
      ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧
      (∀ z : EuclideanSpace 𝕜 (Fin 2), ‖e z - z‖ ≤ α * ‖z‖ + β * ‖e z‖) ∧
      ‖e u₀‖ = (1 - α) / (1 + β) ∧
      ‖e u₁‖ = (1 + α) / (1 - β) ∧
      ‖(e : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))‖ = (1 + α) / (1 - β) ∧
      ‖e.symm u₁‖ = (1 - β) / (1 + α) ∧
      ‖e.symm u₀‖ = (1 + β) / (1 - α) ∧
      ‖(e.symm : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))‖ =
        (1 + β) / (1 - α) := by
  set d₀ : ℝ := (1 - α) / (1 + β)
  set d₁ : ℝ := (1 + α) / (1 - β)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have h1α_add : 0 < 1 + α := by linarith
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1β_add : 0 < 1 + β := by linarith
  have hd₀_pos : 0 < d₀ := div_pos h1α_pos h1β_add
  have hd₁_pos : 0 < d₁ := div_pos h1α_add h1β_pos
  have hd₀_le : d₀ ≤ 1 := (div_le_one h1β_add).mpr (by linarith)
  have hd₁_ge : 1 ≤ d₁ := (le_div_iff₀ h1β_pos).mpr (by linarith)
  have hd₀_le_d₁ : d₀ ≤ d₁ := hd₀_le.trans hd₁_ge
  let u₀ : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₁ : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu₀_norm : ‖u₀‖ = 1 := norm_unit_zero_finTwo (𝕜 := 𝕜)
  have hu₁_norm : ‖u₁‖ = 1 := norm_unit_one_finTwo (𝕜 := 𝕜)
  have hpert : ∀ z : EuclideanSpace 𝕜 (Fin 2),
      ‖diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' z - z‖ ≤
        α * ‖z‖ + β * ‖diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' z‖ := by
    intro z
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![‖z.ofLp 0‖, ‖z.ofLp 1‖]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d₀ * ‖z.ofLp 0‖, d₁ * ‖z.ofLp 1‖]
    have hp_norm : ‖p‖ = ‖z‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [p]
    have hq_norm : ‖q‖ = ‖diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' z‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        diagEquivFinTwo_apply_zero, diagEquivFinTwo_apply_one, norm_mul, RCLike.norm_ofReal,
        mul_pow]
    have habs₀ : |d₀ - 1| = α + β * d₀ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hd₀_le)]; simp only [d₀]; field_simp; ring
    have habs₁ : |d₁ - 1| = α + β * d₁ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hd₁_ge)]; simp only [d₁]; field_simp; ring
    have hsub_eq :
        ‖diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' z - z‖ = ‖α • p + β • q‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : (diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' z - z).ofLp 0 =
          ((d₀ - 1 : ℝ) : 𝕜) * z.ofLp 0 := by
        simp only [WithLp.ofLp_sub, Pi.sub_apply, diagEquivFinTwo_apply_zero]; push_cast; ring
      have h1 : (diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' z - z).ofLp 1 =
          ((d₁ - 1 : ℝ) : 𝕜) * z.ofLp 1 := by
        simp only [WithLp.ofLp_sub, Pi.sub_apply, diagEquivFinTwo_apply_one]; push_cast; ring
      rw [h0, h1]
      simp only [norm_mul, RCLike.norm_ofReal, habs₀, habs₁, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, q, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    calc ‖diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' z - z‖
        = ‖α • p + β • q‖ := hsub_eq
      _ ≤ ‖α • p‖ + ‖β • q‖ := norm_add_le _ _
      _ = α * ‖z‖ + β * ‖diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα₀, Real.norm_of_nonneg hβ₀,
            hp_norm, hq_norm]
  have he_u₀ : ‖diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' u₀‖ = d₀ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hd₀_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [u₀, diagEquivFinTwo_apply_zero, diagEquivFinTwo_apply_one, sq_abs]
  have he_u₁ : ‖diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' u₁‖ = d₁ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hd₁_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [u₁, diagEquivFinTwo_apply_zero, diagEquivFinTwo_apply_one, sq_abs]
  have hsymm_u₁ : ‖(diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne').symm u₁‖ =
      (1 - β) / (1 + α) := by
    have hinv₁ : d₁⁻¹ = (1 - β) / (1 + α) := inv_div (1 + α) (1 - β)
    rw [← hinv₁, ← sq_eq_sq₀ (norm_nonneg _) (inv_pos.mpr hd₁_pos).le, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [u₁, diagEquivFinTwo_symm_apply_zero, diagEquivFinTwo_symm_apply_one, sq_abs]
  have hsymm_u₀ : ‖(diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne').symm u₀‖ =
      (1 + β) / (1 - α) := by
    have hinv₀ : d₀⁻¹ = (1 + β) / (1 - α) := inv_div (1 - α) (1 + β)
    rw [← hinv₀, ← sq_eq_sq₀ (norm_nonneg _) (inv_pos.mpr hd₀_pos).le, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [u₀, diagEquivFinTwo_symm_apply_zero, diagEquivFinTwo_symm_apply_one, sq_abs]
  have hop_e :
      ‖(diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' :
        EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))‖ = d₁ := by
    rw [toCLM_diagEquivFinTwo]
    refine le_antisymm ?_ ?_
    · refine (norm_diagCLMFinTwo_le (𝕜 := 𝕜) d₀ d₁).trans ?_
      rw [abs_of_pos hd₀_pos, abs_of_pos hd₁_pos, max_eq_right hd₀_le_d₁]
    · have hle := (diagCLMFinTwo (𝕜 := 𝕜) d₀ d₁).le_opNorm u₁
      change ‖diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne' u₁‖ ≤ _ at hle
      rwa [hu₁_norm, mul_one, he_u₁] at hle
  have hop_symm :
      ‖((diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne').symm :
        EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))‖ =
        (1 + β) / (1 - α) := by
    rw [toCLM_diagEquivFinTwo_symm]
    refine le_antisymm ?_ ?_
    · refine (norm_diagCLMFinTwo_le (𝕜 := 𝕜) d₀⁻¹ d₁⁻¹).trans ?_
      have hinv_le : d₁⁻¹ ≤ d₀⁻¹ := inv_anti₀ hd₀_pos hd₀_le_d₁
      rw [abs_of_pos (inv_pos.mpr hd₀_pos), abs_of_pos (inv_pos.mpr hd₁_pos),
        max_eq_left hinv_le, inv_div]
    · have hle := (diagCLMFinTwo (𝕜 := 𝕜) d₀⁻¹ d₁⁻¹).le_opNorm u₀
      change ‖(diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne').symm u₀‖ ≤ _ at hle
      rwa [hu₀_norm, mul_one, hsymm_u₀] at hle
  exact ⟨diagEquivFinTwo (𝕜 := 𝕜) hd₀_pos.ne' hd₁_pos.ne', u₀, u₁, hu₀_norm, hu₁_norm, hpert,
    he_u₀, he_u₁, hop_e, hsymm_u₁, hsymm_u₀, hop_symm⟩

variable (𝕜) in
/-- **Boundary failure at `(α, β) = (1, 0)`.** On `EuclideanSpace 𝕜 (Fin 2)` over `𝕜`
(`[RCLike 𝕜]`), the zero operator satisfies `‖0 x - x‖ ≤ 1 * ‖x‖ + 0 * ‖0 x‖` for all `x`, yet is
not a unit in `EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)`. -/
theorem not_isUnit_zero_euclideanFinTwo_at_alpha_one :
    (∀ x : EuclideanSpace 𝕜 (Fin 2),
      ‖(0 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) x - x‖ ≤
        1 * ‖x‖ + 0 * ‖(0 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) x‖) ∧
      ¬ IsUnit (0 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) := by
  refine ⟨fun x ↦ by simp, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := h
  have h1 : (u.val * u.inv) (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![1, 0] := by
    rw [u.val_inv]
    rfl
  rw [hu, zero_mul, zero_apply] at h1
  have h0 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 0) h1
  simp at h0

end Sharpness

end ContinuousLinearMap

