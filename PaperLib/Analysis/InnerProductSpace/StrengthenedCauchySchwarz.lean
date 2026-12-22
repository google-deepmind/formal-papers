module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Perturbed

/-!
# Strengthened Cauchy–Schwarz Inequality for Real Inner Product Spaces

This module defines the **strengthened Cauchy–Schwarz constant**
`Submodule.strengthenedCauchySchwarzConst U V` between two linear subspaces `U, V : Submodule ℝ H`
of a real inner product space `H`, establishes its complete variational and order-theoretic API,
proves the strict contraction bound `U.strengthenedCauchySchwarzConst V < 1` when `U` is closed,
`V` is finite-dimensional, and `U ⊓ V = ⊥`, derives the induced two-subspace energy norm
equivalences and orthogonal-projection contraction bounds, and constructs explicit separation and
sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` and `ℓ²(ℕ)` under standard Lean axioms.

## Main declarations

* `Submodule.strengthenedCauchySchwarzConst`, `Submodule.strengthenedCauchySchwarzConst_def`:
  supremum of normalized inner-product ratios `⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)` over nonzero `u ∈ U` and
  `v ∈ V`.
* `Submodule.strengthenedCauchySchwarzConst_comm`,
  `Submodule.strengthenedCauchySchwarzConst_nonneg`,
  `Submodule.strengthenedCauchySchwarzConst_le_one`,
  `Submodule.strengthenedCauchySchwarzConst_bot_left`,
  `Submodule.strengthenedCauchySchwarzConst_bot_right`,
  `Submodule.strengthenedCauchySchwarzConst_eq_sSup_abs`,
  `Submodule.abs_inner_le_strengthenedCauchySchwarzConst_mul`,
  `Submodule.strengthenedCauchySchwarzConst_le_iff`,
  `Submodule.strengthenedCauchySchwarzConst_mono`,
  `Submodule.strengthenedCauchySchwarzConst_eq_one_of_inf_ne_bot`,
  `Submodule.strengthenedCauchySchwarzConst_self`,
  `Submodule.inf_eq_bot_of_strengthenedCauchySchwarzConst_lt_one`,
  `Submodule.strengthenedCauchySchwarzConst_eq_zero_of_le_orthogonal`,
  `Submodule.strengthenedCauchySchwarzConst_eq_zero_iff`:
  symmetry, `[0, 1]` range bounds, absolute-value supremum identity, bilinear inequality, and
  extremal characterizations at `0` and `1`.
* `Submodule.strengthenedCauchySchwarzConst_lt_one`,
  `Submodule.strengthenedCauchySchwarzConst_lt_one_of_isClosed_right`,
  `Submodule.strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional`,
  `Submodule.strengthenedCauchySchwarzConst_lt_one_iff`:
  strict contraction `< 1` for disjoint closed and finite-dimensional subspaces (and symmetric
  finite-dimensional corollaries).
* `Submodule.one_sub_strengthenedCauchySchwarzConst_mul_le_norm_add_sq`,
  `Submodule.norm_add_sq_le_one_add_strengthenedCauchySchwarzConst_mul`,
  `Submodule.one_sub_strengthenedCauchySchwarzConst_mul_le_norm_sub_sq`,
  `Submodule.norm_sub_sq_le_one_add_strengthenedCauchySchwarzConst_mul`,
  `Submodule.one_sub_strengthenedCauchySchwarzConst_sq_mul_le_norm_add_sq`,
  `Submodule.norm_starProjection_le_strengthenedCauchySchwarzConst_mul`,
  `Submodule.one_sub_strengthenedCauchySchwarzConst_sq_mul_le_norm_sub_starProjection_sq`:
  two-subspace energy norm equivalences and orthogonal-projection contraction bounds.
* `Submodule.strengthenedCauchySchwarzConst_finTwo_axis_diag_eq`,
  `Submodule.strengthenedCauchySchwarzConst_finTwo_axes_eq_zero`,
  `Submodule.strengthenedCauchySchwarzConst_finTwo_axis_self_eq_one`,
  `Submodule.exists_isClosed_inf_eq_bot_strengthenedCauchySchwarzConst_eq_one`:
  sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` and `ℓ²(ℕ)`.

## References

* Yalchin Efendiev, Wing Tat Leung, Wenyuan Li, Zecheng Zhang, *Hybrid explicit-implicit
  learning for multiscale problems with time dependent source*, arXiv:2208.06790 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace Submodule

/-! ### 1. Definition and Basic Variational Properties -/

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def scsRatioSet (U V : Submodule ℝ H) : Set ℝ :=
  {r : ℝ | ∃ u ∈ U, ∃ v ∈ V, u ≠ 0 ∧ v ≠ 0 ∧ ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) = r}

private def scsAbsRatioSet (U V : Submodule ℝ H) : Set ℝ :=
  {r : ℝ | ∃ u ∈ U, ∃ v ∈ V, u ≠ 0 ∧ v ≠ 0 ∧ |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) = r}

/-- The **strengthened Cauchy–Schwarz constant** of two submodules `U` and `V` of a real inner
product space `H`, defined as `sSup {⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) | u ∈ U, v ∈ V, u ≠ 0, v ≠ 0}` (and
evaluating to `0` when either `U = ⊥` or `V = ⊥`). -/
noncomputable def strengthenedCauchySchwarzConst (U V : Submodule ℝ H) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ U, ∃ v ∈ V, u ≠ 0 ∧ v ≠ 0 ∧ ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) = r}

/-- Definitional unfolding of `Submodule.strengthenedCauchySchwarzConst`. -/
theorem strengthenedCauchySchwarzConst_def (U V : Submodule ℝ H) :
    U.strengthenedCauchySchwarzConst V =
      sSup {r : ℝ | ∃ u ∈ U, ∃ v ∈ V, u ≠ 0 ∧ v ≠ 0 ∧ ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) = r} := by
  rfl

private lemma scsRatioSet_bddAbove (U V : Submodule ℝ H) : BddAbove (scsRatioSet U V) := by
  refine ⟨1, ?_⟩
  rintro r ⟨u, -, v, -, hu, hv, rfl⟩
  have hden : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  rw [div_le_one hden]
  exact real_inner_le_norm u v

private lemma scsAbsRatioSet_bddAbove (U V : Submodule ℝ H) : BddAbove (scsAbsRatioSet U V) := by
  refine ⟨1, ?_⟩
  rintro r ⟨u, -, v, -, hu, hv, rfl⟩
  have hden : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  rw [div_le_one hden]
  exact abs_real_inner_le_norm u v

private lemma neg_mem_scsRatioSet {U V : Submodule ℝ H} {r : ℝ} (hr : r ∈ scsRatioSet U V) :
    -r ∈ scsRatioSet U V := by
  rcases hr with ⟨u, huU, v, hvV, hu0, hv0, rfl⟩
  refine ⟨-u, U.neg_mem huU, v, hvV, neg_ne_zero.mpr hu0, hv0, ?_⟩
  rw [inner_neg_left, norm_neg, neg_div]

private lemma abs_mem_scsRatioSet {U V : Submodule ℝ H} {r : ℝ} (hr : r ∈ scsRatioSet U V) :
    |r| ∈ scsRatioSet U V := by
  rcases le_total 0 r with hr_pos | hr_neg
  · rwa [abs_of_nonneg hr_pos]
  · rw [abs_of_nonpos hr_neg]
    exact neg_mem_scsRatioSet hr

/-- Symmetry of `Submodule.strengthenedCauchySchwarzConst` in its two subspace arguments. -/
theorem strengthenedCauchySchwarzConst_comm (U V : Submodule ℝ H) :
    U.strengthenedCauchySchwarzConst V = V.strengthenedCauchySchwarzConst U := by
  simp only [strengthenedCauchySchwarzConst_def]
  congr 1
  ext r
  constructor
  · rintro ⟨u, hu, v, hv, hu0, hv0, rfl⟩
    exact ⟨v, hv, u, hu, hv0, hu0, by rw [real_inner_comm, mul_comm]⟩
  · rintro ⟨v, hv, u, hu, hv0, hu0, rfl⟩
    exact ⟨u, hu, v, hv, hu0, hv0, by rw [real_inner_comm, mul_comm]⟩

/-- The strengthened Cauchy–Schwarz constant is nonnegative. -/
theorem strengthenedCauchySchwarzConst_nonneg (U V : Submodule ℝ H) :
    0 ≤ U.strengthenedCauchySchwarzConst V := by
  rw [strengthenedCauchySchwarzConst_def]
  change 0 ≤ sSup (scsRatioSet U V)
  by_cases hne : (scsRatioSet U V).Nonempty
  · obtain ⟨r, hr⟩ := hne
    exact (abs_nonneg r).trans (le_csSup (scsRatioSet_bddAbove U V) (abs_mem_scsRatioSet hr))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- The strengthened Cauchy–Schwarz constant is at most `1`. -/
theorem strengthenedCauchySchwarzConst_le_one (U V : Submodule ℝ H) :
    U.strengthenedCauchySchwarzConst V ≤ 1 := by
  rw [strengthenedCauchySchwarzConst_def]
  change sSup (scsRatioSet U V) ≤ 1
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨u, -, v, -, hu, hv, rfl⟩
  have hden : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  rw [div_le_one hden]
  exact real_inner_le_norm u v

/-- The strengthened Cauchy–Schwarz constant vanishes when the left subspace is `⊥`. -/
@[simp, grind =]
theorem strengthenedCauchySchwarzConst_bot_left (V : Submodule ℝ H) :
    (⊥ : Submodule ℝ H).strengthenedCauchySchwarzConst V = 0 := by
  rw [strengthenedCauchySchwarzConst_def]
  change sSup (scsRatioSet (⊥ : Submodule ℝ H) V) = 0
  have hempty : scsRatioSet (⊥ : Submodule ℝ H) V = ∅ := by
    ext r
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, -, -, hu0, -⟩
    rw [mem_bot] at hu
    exact hu0 hu
  rw [hempty, Real.sSup_empty]

/-- The strengthened Cauchy–Schwarz constant vanishes when the right subspace is `⊥`. -/
@[simp, grind =]
theorem strengthenedCauchySchwarzConst_bot_right (U : Submodule ℝ H) :
    U.strengthenedCauchySchwarzConst ⊥ = 0 := by
  rw [strengthenedCauchySchwarzConst_comm, strengthenedCauchySchwarzConst_bot_left]

/-- The strengthened Cauchy–Schwarz constant equals the supremum of `|⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖)`
over nonzero `u ∈ U` and `v ∈ V`. -/
theorem strengthenedCauchySchwarzConst_eq_sSup_abs (U V : Submodule ℝ H) :
    U.strengthenedCauchySchwarzConst V =
      sSup {r : ℝ | ∃ u ∈ U, ∃ v ∈ V, u ≠ 0 ∧ v ≠ 0 ∧ |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) = r} := by
  rw [strengthenedCauchySchwarzConst_def]
  change sSup (scsRatioSet U V) = sSup (scsAbsRatioSet U V)
  by_cases hne : (scsRatioSet U V).Nonempty
  · have hne_abs : (scsAbsRatioSet U V).Nonempty := by
      obtain ⟨r, u, hu, v, hv, hu0, hv0, rfl⟩ := hne
      exact ⟨_, u, hu, v, hv, hu0, hv0, rfl⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le hne fun r hr ↦ ?_
      rcases hr with ⟨u, hu, v, hv, hu0, hv0, rfl⟩
      have hden : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
      exact (div_le_div_of_nonneg_right (le_abs_self _) hden).trans
        (le_csSup (scsAbsRatioSet_bddAbove U V) ⟨u, hu, v, hv, hu0, hv0, rfl⟩)
    · refine csSup_le hne_abs fun r hr ↦ ?_
      rcases hr with ⟨u, hu, v, hv, hu0, hv0, rfl⟩
      have hden : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)
      have habs : |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) = |⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)| := by
        rw [abs_div, abs_of_pos hden]
      rw [habs]
      exact le_csSup (scsRatioSet_bddAbove U V)
        (abs_mem_scsRatioSet ⟨u, hu, v, hv, hu0, hv0, rfl⟩)
  · have hempty : scsRatioSet U V = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hempty_abs : scsAbsRatioSet U V = ∅ := by
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, hu, v, hv, hu0, hv0, -⟩
      exact hne ⟨_, u, hu, v, hv, hu0, hv0, rfl⟩
    rw [hempty, hempty_abs]

/-- **Strengthened Cauchy–Schwarz Inequality.** For all `u ∈ U` and `v ∈ V`,
`|⟪u, v⟫_ℝ| ≤ U.strengthenedCauchySchwarzConst V * ‖u‖ * ‖v‖`. -/
theorem abs_inner_le_strengthenedCauchySchwarzConst_mul (U V : Submodule ℝ H)
    {u v : H} (hu : u ∈ U) (hv : v ∈ V) :
    |⟪u, v⟫_ℝ| ≤ U.strengthenedCauchySchwarzConst V * ‖u‖ * ‖v‖ := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hv0 : v = 0
  · simp [hv0]
  have hden : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)
  have hle : |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) ≤ U.strengthenedCauchySchwarzConst V := by
    rw [strengthenedCauchySchwarzConst_eq_sSup_abs]
    exact le_csSup (scsAbsRatioSet_bddAbove U V) ⟨u, hu, v, hv, hu0, hv0, rfl⟩
  calc
    |⟪u, v⟫_ℝ| = (|⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖)) * (‖u‖ * ‖v‖) := (div_mul_cancel₀ _ hden.ne').symm
    _ ≤ U.strengthenedCauchySchwarzConst V * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right hle hden.le
    _ = U.strengthenedCauchySchwarzConst V * ‖u‖ * ‖v‖ := (mul_assoc _ _ _).symm

/-- Variational upper-bound characterization of `Submodule.strengthenedCauchySchwarzConst`: for
`c ≥ 0`, `U.strengthenedCauchySchwarzConst V ≤ c` if and only if `|⟪u, v⟫_ℝ| ≤ c * ‖u‖ * ‖v‖`
for all `u ∈ U` and `v ∈ V`. -/
theorem strengthenedCauchySchwarzConst_le_iff (U V : Submodule ℝ H) {c : ℝ} (hc : 0 ≤ c) :
    U.strengthenedCauchySchwarzConst V ≤ c ↔
      ∀ u ∈ U, ∀ v ∈ V, |⟪u, v⟫_ℝ| ≤ c * ‖u‖ * ‖v‖ := by
  refine ⟨fun hle u hu v hv ↦ ?_, fun hbound ↦ ?_⟩
  · exact (abs_inner_le_strengthenedCauchySchwarzConst_mul U V hu hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg u))
        (norm_nonneg v))
  · rw [strengthenedCauchySchwarzConst_def]
    refine Real.sSup_le ?_ hc
    rintro r ⟨u, hu, v, hv, hu0, hv0, rfl⟩
    have hden : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)
    rw [div_le_iff₀ hden]
    calc
      ⟪u, v⟫_ℝ ≤ |⟪u, v⟫_ℝ| := le_abs_self _
      _ ≤ c * ‖u‖ * ‖v‖ := hbound u hu v hv
      _ = c * (‖u‖ * ‖v‖) := mul_assoc _ _ _

/-- Monotonicity of `Submodule.strengthenedCauchySchwarzConst` under subspace inclusion. -/
theorem strengthenedCauchySchwarzConst_mono {U₁ U₂ V₁ V₂ : Submodule ℝ H}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    U₁.strengthenedCauchySchwarzConst V₁ ≤ U₂.strengthenedCauchySchwarzConst V₂ :=
  (strengthenedCauchySchwarzConst_le_iff U₁ V₁
    (strengthenedCauchySchwarzConst_nonneg U₂ V₂)).2 fun _ hu _ hv ↦
      abs_inner_le_strengthenedCauchySchwarzConst_mul U₂ V₂ (hU hu) (hV hv)

/-- If two subspaces have nontrivial intersection (`U ⊓ V ≠ ⊥`), then their strengthened
Cauchy–Schwarz constant equals `1`. -/
theorem strengthenedCauchySchwarzConst_eq_one_of_inf_ne_bot {U V : Submodule ℝ H}
    (hUV : U ⊓ V ≠ ⊥) :
    U.strengthenedCauchySchwarzConst V = 1 := by
  refine le_antisymm (strengthenedCauchySchwarzConst_le_one U V) ?_
  obtain ⟨w, hw_mem, hw0⟩ := exists_mem_ne_zero_of_ne_bot hUV
  have hratio : (1 : ℝ) ∈ scsRatioSet U V := by
    refine ⟨w, hw_mem.1, w, hw_mem.2, hw0, hw0, ?_⟩
    rw [real_inner_self_eq_norm_sq, sq, div_self (mul_self_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))]
  rw [strengthenedCauchySchwarzConst_def]
  exact le_csSup (scsRatioSet_bddAbove U V) hratio

/-- Any nontrivial subspace has strengthened Cauchy–Schwarz constant `1` with itself. -/
theorem strengthenedCauchySchwarzConst_self {U : Submodule ℝ H} (hU : U ≠ ⊥) :
    U.strengthenedCauchySchwarzConst U = 1 :=
  strengthenedCauchySchwarzConst_eq_one_of_inf_ne_bot (by simpa using hU)

/-- If `U.strengthenedCauchySchwarzConst V < 1`, then `U` and `V` have trivial intersection. -/
theorem inf_eq_bot_of_strengthenedCauchySchwarzConst_lt_one {U V : Submodule ℝ H}
    (h : U.strengthenedCauchySchwarzConst V < 1) :
    U ⊓ V = ⊥ := by
  by_contra hne
  exact h.ne (strengthenedCauchySchwarzConst_eq_one_of_inf_ne_bot hne)

/-- If `U` and `V` are orthogonal (`U ≤ Vᗮ`), then `U.strengthenedCauchySchwarzConst V = 0`. -/
theorem strengthenedCauchySchwarzConst_eq_zero_of_le_orthogonal (U V : Submodule ℝ H)
    (h : U ≤ Vᗮ) :
    U.strengthenedCauchySchwarzConst V = 0 := by
  refine le_antisymm ?_ (strengthenedCauchySchwarzConst_nonneg U V)
  refine (strengthenedCauchySchwarzConst_le_iff U V le_rfl).2 fun u hu v hv ↦ ?_
  rw [inner_left_of_mem_orthogonal hv (h hu), abs_zero, zero_mul, zero_mul]

/-- The strengthened Cauchy–Schwarz constant vanishes if and only if `U` and `V` are orthogonal
(`U ≤ Vᗮ`). -/
@[simp, grind =]
theorem strengthenedCauchySchwarzConst_eq_zero_iff (U V : Submodule ℝ H) :
    U.strengthenedCauchySchwarzConst V = 0 ↔ U ≤ Vᗮ := by
  refine ⟨fun hzero u hu v hv ↦ ?_, strengthenedCauchySchwarzConst_eq_zero_of_le_orthogonal U V⟩
  have hle := abs_inner_le_strengthenedCauchySchwarzConst_mul U V hu hv
  rw [hzero, zero_mul, zero_mul, abs_nonpos_iff] at hle
  rw [real_inner_comm]
  exact hle

end Basic

/-! ### 2. Strict Contraction Below `1` for Disjoint Closed and Finite-Dimensional Subspaces -/

section StrictContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Strict Strengthened Cauchy–Schwarz Theorem.** If `U` is a closed subspace and `V` is a
finite-dimensional subspace of a real inner product space `H` with `U ⊓ V = ⊥`, then
`U.strengthenedCauchySchwarzConst V < 1`. -/
theorem strengthenedCauchySchwarzConst_lt_one (U V : Submodule ℝ H)
    (hU : IsClosed (U : Set H)) [FiniteDimensional ℝ V] (hUV : U ⊓ V = ⊥) :
    U.strengthenedCauchySchwarzConst V < 1 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨ξ, hξ_pos, hξ_le, hξ_bound⟩ :=
    ContinuousLinearMap.exists_norm_sub_starProjection_ge U V hU hUV
  let γ₀ : ℝ := Real.sqrt (1 - ξ ^ 2)
  have hγ₀_sq_nonneg : 0 ≤ 1 - ξ ^ 2 := sub_nonneg.mpr (by nlinarith)
  have hγ₀_nonneg : 0 ≤ γ₀ := Real.sqrt_nonneg _
  have hγ₀_lt_one : γ₀ < 1 := by
    refine (Real.sqrt_lt' zero_lt_one).2 ?_
    nlinarith [sq_pos_of_pos hξ_pos]
  have hle : U.strengthenedCauchySchwarzConst V ≤ γ₀ := by
    refine (strengthenedCauchySchwarzConst_le_iff U V hγ₀_nonneg).2 fun u hu v hv ↦ ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let v₀ : H := ‖v‖⁻¹ • v
    have hv₀_mem : v₀ ∈ V := V.smul_mem _ hv
    have hv₀_norm : ‖v₀‖ = 1 := by
      simp [v₀, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hproj_min : ‖u - V.starProjection u‖ ≤ ‖u - ⟪u, v₀⟫_ℝ • v₀‖ := by
      rw [V.starProjection_minimal u]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
        (⟨⟪u, v₀⟫_ℝ • v₀, V.smul_mem _ hv₀_mem⟩ : V)
    have hsub_sq : ‖u - ⟪u, v₀⟫_ℝ • v₀‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, v₀⟫_ℝ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one,
        sq_abs]
      ring
    have hξ_sq : ξ ^ 2 * ‖u‖ ^ 2 ≤ ‖u - V.starProjection u‖ ^ 2 := by
      have h := sq_le_sq₀ (mul_nonneg hξ_pos.le (norm_nonneg u)) (norm_nonneg _) |>.2
        (hξ_bound u hu)
      simpa [mul_pow] using h
    have hproj_sq : ‖u - V.starProjection u‖ ^ 2 ≤ ‖u‖ ^ 2 - ⟪u, v₀⟫_ℝ ^ 2 := by
      rw [← hsub_sq]
      exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hproj_min
    have hinner_sq : ⟪u, v₀⟫_ℝ ^ 2 ≤ (γ₀ * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hγ₀_sq_nonneg]
      linarith
    have hinner_abs : |⟪u, v₀⟫_ℝ| ≤ γ₀ * ‖u‖ :=
      abs_le.mpr (abs_le_of_sq_le_sq' hinner_sq (mul_nonneg hγ₀_nonneg (norm_nonneg u)))
    have hscale : |⟪u, v⟫_ℝ| = ‖v‖ * |⟪u, v₀⟫_ℝ| := by
      have hv_eq : v = ‖v‖ • v₀ := by
        simp [v₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      conv_lhs => rw [hv_eq, real_inner_smul_right, abs_mul, abs_of_pos hv_pos]
    calc
      |⟪u, v⟫_ℝ| = ‖v‖ * |⟪u, v₀⟫_ℝ| := hscale
      _ ≤ ‖v‖ * (γ₀ * ‖u‖) := mul_le_mul_of_nonneg_left hinner_abs hv_pos.le
      _ = γ₀ * ‖u‖ * ‖v‖ := by ring
  exact hle.trans_lt hγ₀_lt_one

/-- Symmetric form of `Submodule.strengthenedCauchySchwarzConst_lt_one` when `U` is
finite-dimensional and `V` is closed. -/
theorem strengthenedCauchySchwarzConst_lt_one_of_isClosed_right (U V : Submodule ℝ H)
    [FiniteDimensional ℝ U] (hV : IsClosed (V : Set H)) (hUV : U ⊓ V = ⊥) :
    U.strengthenedCauchySchwarzConst V < 1 := by
  rw [strengthenedCauchySchwarzConst_comm]
  exact strengthenedCauchySchwarzConst_lt_one V U hV (by rwa [inf_comm])

/-- Finite-dimensional strengthened Cauchy–Schwarz inequality: any two finite-dimensional
subspaces `U` and `V` with `U ⊓ V = ⊥` satisfy `U.strengthenedCauchySchwarzConst V < 1`. -/
theorem strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional (U V : Submodule ℝ H)
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (hUV : U ⊓ V = ⊥) :
    U.strengthenedCauchySchwarzConst V < 1 :=
  strengthenedCauchySchwarzConst_lt_one U V U.isClosed_of_finiteDimensional hUV

/-- Equivalence characterization of strict contraction `< 1` when `U` is closed and `V` is
finite-dimensional: `U.strengthenedCauchySchwarzConst V < 1 ↔ U ⊓ V = ⊥`. -/
theorem strengthenedCauchySchwarzConst_lt_one_iff (U V : Submodule ℝ H)
    (hU : IsClosed (U : Set H)) [FiniteDimensional ℝ V] :
    U.strengthenedCauchySchwarzConst V < 1 ↔ U ⊓ V = ⊥ :=
  ⟨inf_eq_bot_of_strengthenedCauchySchwarzConst_lt_one,
    strengthenedCauchySchwarzConst_lt_one U V hU⟩

end StrictContraction

/-! ### 3. Energy Norm Equivalences and Projection Contraction Bounds -/

section NormEquivalences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma two_mul_abs_inner_le_const_mul_sum_sq (U V : Submodule ℝ H)
    {u v : H} (hu : u ∈ U) (hv : v ∈ V) :
    2 * |⟪u, v⟫_ℝ| ≤ U.strengthenedCauchySchwarzConst V * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hcs := abs_inner_le_strengthenedCauchySchwarzConst_mul U V hu hv
  have hγ : 0 ≤ U.strengthenedCauchySchwarzConst V := strengthenedCauchySchwarzConst_nonneg U V
  have ham : 2 * ‖u‖ * ‖v‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  calc
    2 * |⟪u, v⟫_ℝ| ≤ 2 * (U.strengthenedCauchySchwarzConst V * ‖u‖ * ‖v‖) := by gcongr
    _ = U.strengthenedCauchySchwarzConst V * (2 * ‖u‖ * ‖v‖) := by ring
    _ ≤ U.strengthenedCauchySchwarzConst V * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left ham hγ

/-- Lower two-subspace energy norm equivalence: for all `u ∈ U` and `v ∈ V`,
`(1 - U.strengthenedCauchySchwarzConst V) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ ‖u + v‖ ^ 2`. -/
theorem one_sub_strengthenedCauchySchwarzConst_mul_le_norm_add_sq (U V : Submodule ℝ H)
    {u v : H} (hu : u ∈ U) (hv : v ∈ V) :
    (1 - U.strengthenedCauchySchwarzConst V) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ ‖u + v‖ ^ 2 := by
  have hbound := two_mul_abs_inner_le_const_mul_sum_sq U V hu hv
  have hneg : -(U.strengthenedCauchySchwarzConst V * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ≤ 2 * ⟪u, v⟫_ℝ := by
    linarith [neg_abs_le ⟪u, v⟫_ℝ]
  rw [norm_add_sq_real]
  linarith

/-- Upper two-subspace energy norm equivalence: for all `u ∈ U` and `v ∈ V`,
`‖u + v‖ ^ 2 ≤ (1 + U.strengthenedCauchySchwarzConst V) * (‖u‖ ^ 2 + ‖v‖ ^ 2)`. -/
theorem norm_add_sq_le_one_add_strengthenedCauchySchwarzConst_mul (U V : Submodule ℝ H)
    {u v : H} (hu : u ∈ U) (hv : v ∈ V) :
    ‖u + v‖ ^ 2 ≤ (1 + U.strengthenedCauchySchwarzConst V) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hbound := two_mul_abs_inner_le_const_mul_sum_sq U V hu hv
  have hpos : 2 * ⟪u, v⟫_ℝ ≤ U.strengthenedCauchySchwarzConst V * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    linarith [le_abs_self ⟪u, v⟫_ℝ]
  rw [norm_add_sq_real]
  linarith

/-- Lower energy norm equivalence for differences `u - v` with `u ∈ U` and `v ∈ V`. -/
theorem one_sub_strengthenedCauchySchwarzConst_mul_le_norm_sub_sq (U V : Submodule ℝ H)
    {u v : H} (hu : u ∈ U) (hv : v ∈ V) :
    (1 - U.strengthenedCauchySchwarzConst V) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ ‖u - v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using
    one_sub_strengthenedCauchySchwarzConst_mul_le_norm_add_sq U V hu (V.neg_mem hv)

/-- Upper energy norm equivalence for differences `u - v` with `u ∈ U` and `v ∈ V`. -/
theorem norm_sub_sq_le_one_add_strengthenedCauchySchwarzConst_mul (U V : Submodule ℝ H)
    {u v : H} (hu : u ∈ U) (hv : v ∈ V) :
    ‖u - v‖ ^ 2 ≤ (1 + U.strengthenedCauchySchwarzConst V) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simpa [sub_eq_add_neg, norm_neg] using
    norm_add_sq_le_one_add_strengthenedCauchySchwarzConst_mul U V hu (V.neg_mem hv)

/-- Sharp single-component energy lower bound: for all `u ∈ U` and `v ∈ V`,
`(1 - U.strengthenedCauchySchwarzConst V ^ 2) * ‖u‖ ^ 2 ≤ ‖u + v‖ ^ 2`. -/
theorem one_sub_strengthenedCauchySchwarzConst_sq_mul_le_norm_add_sq (U V : Submodule ℝ H)
    {u v : H} (hu : u ∈ U) (hv : v ∈ V) :
    (1 - U.strengthenedCauchySchwarzConst V ^ 2) * ‖u‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
  have hcs := abs_inner_le_strengthenedCauchySchwarzConst_mul U V hu hv
  have hneg : -(U.strengthenedCauchySchwarzConst V * ‖u‖ * ‖v‖) ≤ ⟪u, v⟫_ℝ := by
    linarith [neg_abs_le ⟪u, v⟫_ℝ]
  rw [norm_add_sq_real]
  nlinarith [sq_nonneg (U.strengthenedCauchySchwarzConst V * ‖u‖ - ‖v‖)]

/-- When `V` admits an orthogonal projection, `V.starProjection` contracts vectors `u ∈ U` by at
most `U.strengthenedCauchySchwarzConst V`: `‖V.starProjection u‖ ≤ γ * ‖u‖`. -/
theorem norm_starProjection_le_strengthenedCauchySchwarzConst_mul (U V : Submodule ℝ H)
    [V.HasOrthogonalProjection] {u : H} (hu : u ∈ U) :
    ‖V.starProjection u‖ ≤ U.strengthenedCauchySchwarzConst V * ‖u‖ := by
  by_cases hp : V.starProjection u = 0
  · rw [hp, norm_zero]
    exact mul_nonneg (strengthenedCauchySchwarzConst_nonneg U V) (norm_nonneg u)
  have hp_pos : 0 < ‖V.starProjection u‖ := norm_pos_iff.mpr hp
  have hinner : ⟪u, V.starProjection u⟫_ℝ = ‖V.starProjection u‖ * ‖V.starProjection u‖ := by
    have hsymm := V.inner_starProjection_left_eq_right u (V.starProjection u)
    rw [V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem u),
      real_inner_self_eq_norm_mul_norm] at hsymm
    exact hsymm.symm
  refine le_of_mul_le_mul_right ?_ hp_pos
  calc
    ‖V.starProjection u‖ * ‖V.starProjection u‖
        = |⟪u, V.starProjection u⟫_ℝ| := by
          rw [hinner, abs_of_nonneg (mul_nonneg hp_pos.le hp_pos.le)]
    _ ≤ U.strengthenedCauchySchwarzConst V * ‖u‖ * ‖V.starProjection u‖ :=
        abs_inner_le_strengthenedCauchySchwarzConst_mul U V hu (V.starProjection_apply_mem u)

/-- Residual lower bound for orthogonal projection: for `u ∈ U`,
`(1 - γ ^ 2) * ‖u‖ ^ 2 ≤ ‖u - V.starProjection u‖ ^ 2`. -/
theorem one_sub_strengthenedCauchySchwarzConst_sq_mul_le_norm_sub_starProjection_sq
    (U V : Submodule ℝ H) [V.HasOrthogonalProjection] {u : H} (hu : u ∈ U) :
    (1 - U.strengthenedCauchySchwarzConst V ^ 2) * ‖u‖ ^ 2 ≤ ‖u - V.starProjection u‖ ^ 2 := by
  have hpyth := V.norm_sq_eq_add_norm_sq_starProjection u
  rw [V.starProjection_orthogonal_val] at hpyth
  have hproj := norm_starProjection_le_strengthenedCauchySchwarzConst_mul U V hu
  have hsq : ‖V.starProjection u‖ ^ 2 ≤ (U.strengthenedCauchySchwarzConst V * ‖u‖) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (strengthenedCauchySchwarzConst_nonneg U V) (norm_nonneg u)) |>.2 hproj
  rw [mul_pow] at hsq
  linarith

end NormEquivalences

/-! ### 4. Concrete Euclidean and Infinite-Dimensional Sharpness Witnesses -/

section Witnesses

private lemma inner_finTwo_single_zero (x y : ℝ) :
    ⟪EuclideanSpace.single (0 : Fin 2) x, EuclideanSpace.single (0 : Fin 2) y⟫_ℝ = x * y := by
  simp [EuclideanSpace.inner_single_left]

private lemma inner_finTwo_single_zero_one (x y : ℝ) :
    ⟪EuclideanSpace.single (0 : Fin 2) x, EuclideanSpace.single (1 : Fin 2) y⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_single_left]

private lemma norm_finTwo_single_zero_one :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private lemma norm_finTwo_diag :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = Real.sqrt 2 := by
  have hsq :
      ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [EuclideanSpace.single]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Positive interior witness on `EuclideanSpace ℝ (Fin 2)`: `U = span {(1, 0)}` and
`V = span {(1, 1)}` satisfy `U ⊓ V = ⊥` and
`U.strengthenedCauchySchwarzConst V = 1 / √2 ∈ (0, 1)`. -/
theorem strengthenedCauchySchwarzConst_finTwo_axis_diag_eq :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀ + e₁}
    U ⊓ V = ⊥ ∧
      U.strengthenedCauchySchwarzConst V = 1 / Real.sqrt 2 ∧
      0 < U.strengthenedCauchySchwarzConst V ∧
      U.strengthenedCauchySchwarzConst V < 1 := by
  intro e₀ e₁ U V
  have he₀_norm : ‖e₀‖ = 1 := norm_finTwo_single_zero_one
  have hv_norm : ‖e₀ + e₁‖ = Real.sqrt 2 := norm_finTwo_diag
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he₀_norm
    exact zero_ne_one he₀_norm
  have hv_ne : e₀ + e₁ ≠ 0 := by
    intro h0
    have hcoord := congr($h0 0)
    simp [e₀, e₁] at hcoord
  have hUV : U ⊓ V = ⊥ := eq_bot_iff.mpr fun x ⟨hxU, hxV⟩ ↦ by
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hxU
    obtain ⟨b, hb⟩ := mem_span_singleton.mp hxV
    have h1 : b = 0 := by
      have hcoord := congr($hb 1)
      simpa [e₀, e₁] using hcoord
    rw [h1, zero_smul] at hb
    rw [← hb, mem_bot]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hinner_e : ⟪e₀, e₀ + e₁⟫_ℝ = 1 := by
    rw [inner_add_right, inner_finTwo_single_zero, inner_finTwo_single_zero_one, mul_one, add_zero]
  have hval : U.strengthenedCauchySchwarzConst V = 1 / Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · refine (strengthenedCauchySchwarzConst_le_iff U V (by positivity)).2 fun u hu v hv ↦ ?_
      obtain ⟨a, rfl⟩ := mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := mem_span_singleton.mp hv
      rw [real_inner_smul_left, real_inner_smul_right, hinner_e, mul_one, norm_smul, norm_smul,
        he₀_norm, hv_norm, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hcalc : |a| * |b| = 1 / Real.sqrt 2 * |a| * (|b| * Real.sqrt 2) := by
        field_simp [hsqrt_pos.ne']
      exact hcalc.le
    · rw [strengthenedCauchySchwarzConst_def]
      refine le_csSup (scsRatioSet_bddAbove U V)
        ⟨e₀, subset_span (Set.mem_singleton e₀), e₀ + e₁,
          subset_span (Set.mem_singleton (e₀ + e₁)), he₀_ne, hv_ne, ?_⟩
      rw [hinner_e, he₀_norm, hv_norm, one_mul]
  refine ⟨hUV, hval, ?_, ?_⟩
  · rw [hval]
    positivity
  · rw [hval, div_lt_one hsqrt_pos]
    exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)

/-- Orthogonal nontrivial disjoint witness on `EuclideanSpace ℝ (Fin 2)`: `U = span {(1, 0)}` and
`V = span {(0, 1)}` satisfy `U ≠ ⊥`, `V ≠ ⊥`, `U ⊓ V = ⊥`, and
`U.strengthenedCauchySchwarzConst V = 0`, showing `0 < γ` can fail even for nontrivial disjoint
finite-dimensional subspaces. -/
theorem strengthenedCauchySchwarzConst_finTwo_axes_eq_zero :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
    U ≠ ⊥ ∧ V ≠ ⊥ ∧ U ⊓ V = ⊥ ∧ U.strengthenedCauchySchwarzConst V = 0 := by
  intro e₀ e₁ U V
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by have h := congr($h0 0); simp [e₀] at h
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by have h := congr($h0 1); simp [e₁] at h
  have hU_ne : U ≠ ⊥ := fun hbot ↦ by
    have hmem : e₀ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      hbot ▸ subset_span (Set.mem_singleton e₀)
    rw [mem_bot] at hmem
    exact he₀_ne hmem
  have hV_ne : V ≠ ⊥ := fun hbot ↦ by
    have hmem : e₁ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      hbot ▸ subset_span (Set.mem_singleton e₁)
    rw [mem_bot] at hmem
    exact he₁_ne hmem
  have hle : U ≤ Vᗮ := fun u hu v hv ↦ by
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := mem_span_singleton.mp hv
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm,
      inner_finTwo_single_zero_one, mul_zero, mul_zero]
  have hUV : U ⊓ V = ⊥ := eq_bot_iff.mpr fun x ⟨hxU, hxV⟩ ↦ by
    have horth := hle hxU x hxV
    rw [mem_bot]
    exact inner_self_eq_zero.mp horth
  exact ⟨hU_ne, hV_ne, hUV, strengthenedCauchySchwarzConst_eq_zero_of_le_orthogonal U V hle⟩

/-- Non-disjoint sharpness witness on `EuclideanSpace ℝ (Fin 2)`: for `U = span {(1, 0)}`,
`U ≠ ⊥` and `U.strengthenedCauchySchwarzConst U = 1`. -/
theorem strengthenedCauchySchwarzConst_finTwo_axis_self_eq_one :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    U ≠ ⊥ ∧ U.strengthenedCauchySchwarzConst U = 1 := by
  intro e₀ U
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by have h := congr($h0 0); simp [e₀] at h
  have hU_ne : U ≠ ⊥ := fun hbot ↦ by
    have hmem : e₀ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      hbot ▸ subset_span (Set.mem_singleton e₀)
    rw [mem_bot] at hmem
    exact he₀_ne hmem
  exact ⟨hU_ne, strengthenedCauchySchwarzConst_self hU_ne⟩

/-- Infinite-dimensional sharpness witness on `ℓ²(ℕ)`: there exist closed subspaces `U` and `V` of
`lp (fun _ : ℕ ↦ ℝ) 2` with `U ⊓ V = ⊥` whose strengthened Cauchy–Schwarz constant equals `1`,
showing that the finite-dimensionality assumption in `strengthenedCauchySchwarzConst_lt_one`
cannot be dropped. -/
theorem exists_isClosed_inf_eq_bot_strengthenedCauchySchwarzConst_eq_one :
    ∃ U V : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      IsClosed (U : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
        IsClosed (V : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧ U ⊓ V = ⊥ ∧
        U.strengthenedCauchySchwarzConst V = 1 := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let evalCLM (k : ℕ) : H →L[ℝ] ℝ :=
    ({ toFun := fun x ↦ x k
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : H →ₗ[ℝ] ℝ).mkContinuous 1 fun x ↦ by
      change |x k| ≤ 1 * ‖x‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x k
  let U : Submodule ℝ H := ⨅ n : ℕ, (evalCLM (2 * n + 1)).ker
  let slopeCLM (n : ℕ) : H →L[ℝ] ℝ :=
    evalCLM (2 * n + 1) - ((n + 1 : ℝ)⁻¹) • evalCLM (2 * n)
  let V : Submodule ℝ H := ⨅ n : ℕ, (slopeCLM n).ker
  have hU_closed : IsClosed (U : Set H) := by
    have hcoe : (U : Set H) = ⋂ n : ℕ, ((evalCLM (2 * n + 1)).ker : Set H) := by
      ext x
      simp [U]
    rw [hcoe]
    exact isClosed_iInter fun n ↦ (evalCLM (2 * n + 1)).isClosed_ker
  have hV_closed : IsClosed (V : Set H) := by
    have hcoe : (V : Set H) = ⋂ n : ℕ, ((slopeCLM n).ker : Set H) := by
      ext x
      simp [V]
    rw [hcoe]
    exact isClosed_iInter fun n ↦ (slopeCLM n).isClosed_ker
  have hUV : U ⊓ V = ⊥ := eq_bot_iff.mpr fun x ⟨hxU, hxV⟩ ↦ by
    rw [mem_bot]
    ext k
    have hxU' : ∀ n : ℕ, x (2 * n + 1) = 0 := fun n ↦ (mem_iInf _).mp hxU n
    have hxV' : ∀ n : ℕ, x (2 * n + 1) - (n + 1 : ℝ)⁻¹ * x (2 * n) = 0 := fun n ↦
      (mem_iInf _).mp hxV n
    have hxEven : ∀ n : ℕ, x (2 * n) = 0 := fun n ↦ by
      have h0 := hxV' n
      rw [hxU' n, zero_sub, neg_eq_zero, mul_eq_zero] at h0
      exact h0.resolve_left (inv_ne_zero (by positivity))
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · exact hxEven n
    · exact hxU' n
  refine ⟨U, V, hU_closed, hV_closed, hUV, ?_⟩
  refine le_antisymm (strengthenedCauchySchwarzConst_le_one U V) ?_
  let u (n : ℕ) : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 (2 * n) (1 : ℝ)
  let v (n : ℕ) : H :=
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 (2 * n) (1 : ℝ) +
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 (2 * n + 1) ((n + 1 : ℝ)⁻¹)
  have hu_mem (n : ℕ) : u n ∈ U := (mem_iInf _).mpr fun m ↦ by
    change (u n) (2 * m + 1) = 0
    simp only [u, H, lp.single_apply, Pi.single_apply]
    split_ifs with h
    · omega
    · rfl
  have hv_mem (n : ℕ) : v n ∈ V := (mem_iInf _).mpr fun m ↦ by
    change (v n) (2 * m + 1) - (m + 1 : ℝ)⁻¹ * (v n) (2 * m) = 0
    simp only [v, H, FunLike.coe_add, Pi.add_apply, lp.single_apply]
    by_cases hm : m = n
    · subst hm
      have h1 : 2 * m + 1 ≠ 2 * m := by omega
      have h2 : 2 * m ≠ 2 * m + 1 := by omega
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne h2]
      ring
    · have h1 : 2 * m + 1 ≠ 2 * n := by omega
      have h2 : 2 * m + 1 ≠ 2 * n + 1 := by omega
      have h3 : 2 * m ≠ 2 * n := by omega
      have h4 : 2 * m ≠ 2 * n + 1 := by omega
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
        Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]
      ring
  have hu_norm (n : ℕ) : ‖u n‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (2 * n) (1 : ℝ)‖ = 1
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
    norm_num
  have hu_ne (n : ℕ) : u n ≠ 0 := by
    intro h0
    have := hu_norm n
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hsingle_orth (n : ℕ) :
      ⟪lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ENNReal) (2 * n) (1 : ℝ),
        lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ENNReal) (2 * n + 1) ((n + 1 : ℝ)⁻¹)⟫_ℝ = 0 := by
    rw [lp.inner_eq_tsum]
    have hfun :
        (fun k ↦ ⟪(lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ENNReal) (2 * n) (1 : ℝ)) k,
          (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ENNReal) (2 * n + 1) ((n + 1 : ℝ)⁻¹)) k⟫_ℝ) =
          fun _ ↦ 0 := by
      ext k
      simp only [lp.single_apply, Pi.single_apply]
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    rw [hfun, tsum_zero]
  have hv_norm (n : ℕ) : ‖v n‖ = Real.sqrt (1 + (n + 1 : ℝ)⁻¹ ^ 2) := by
    have hsq : ‖v n‖ ^ 2 = 1 + (n + 1 : ℝ)⁻¹ ^ 2 := by
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ENNReal) (2 * n) (1 : ℝ))
        (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ENNReal) (2 * n + 1) ((n + 1 : ℝ)⁻¹))
        (hsingle_orth n)
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2),
        lp.norm_single (by norm_num : (0 : ENNReal) < 2),
        Real.norm_eq_abs, abs_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity : 0 < (n + 1 : ℝ)))] at hpyth
      change ‖v n‖ ^ 2 = 1 + (n + 1 : ℝ)⁻¹ ^ 2
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (v n)), hsq]
  have hv_ne (n : ℕ) : v n ≠ 0 := by
    intro h0
    have hpos : 0 < Real.sqrt (1 + (n + 1 : ℝ)⁻¹ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [← hv_norm n, h0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hinner_uv (n : ℕ) : ⟪u n, v n⟫_ℝ = 1 := by
    rw [inner_add_right]
    change ⟪lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ENNReal) (2 * n) (1 : ℝ),
      lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ENNReal) (2 * n) (1 : ℝ)⟫_ℝ +
      ⟪lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ENNReal) (2 * n) (1 : ℝ),
      lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ENNReal) (2 * n + 1) ((n + 1 : ℝ)⁻¹)⟫_ℝ = 1
    rw [hsingle_orth n, add_zero, real_inner_self_eq_norm_sq]
    have h1 := hu_norm n
    simp only [u] at h1
    rw [h1, one_pow]
  have hratio_le (n : ℕ) :
      (Real.sqrt (1 + (n + 1 : ℝ)⁻¹ ^ 2))⁻¹ ≤ U.strengthenedCauchySchwarzConst V := by
    have hmem : (Real.sqrt (1 + (n + 1 : ℝ)⁻¹ ^ 2))⁻¹ ∈ scsRatioSet U V := by
      refine ⟨u n, hu_mem n, v n, hv_mem n, hu_ne n, hv_ne n, ?_⟩
      rw [hinner_uv n, hu_norm n, hv_norm n, one_mul, one_div]
    rw [strengthenedCauchySchwarzConst_def]
    exact le_csSup (scsRatioSet_bddAbove U V) hmem
  have htend : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (1 + (n + 1 : ℝ)⁻¹ ^ 2))⁻¹)
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ (one_div ((n : ℝ) + 1))
    have hinner_lim : Filter.Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹ ^ 2)
        Filter.atTop (nhds 1) := by
      simpa only [zero_pow two_ne_zero, add_zero] using tendsto_const_nhds.add (hinv.pow 2)
    have hsqrt_lim : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 + ((n : ℝ) + 1)⁻¹ ^ 2))
        Filter.atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hinner_lim
    simpa only [inv_one] using hsqrt_lim.inv₀ one_ne_zero
  exact le_of_tendsto htend (Filter.Eventually.of_forall hratio_le)

end Witnesses

end Submodule

end
