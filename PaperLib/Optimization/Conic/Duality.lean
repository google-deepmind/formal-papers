module

public import PaperLib.Optimization.Conic.ProperCone

import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Conic Linear Programming, Slater Strong Duality, and Conic Farkas Alternatives

This module develops conic linear programming over complete real Hilbert spaces in extended real
arithmetic (`EReal`), establishing weak duality, conic Karush–Kuhn–Tucker (KKT) optimality,
infinite-dimensional dual Slater strong duality, finite-dimensional primal Slater strong duality
without surjectivity assumptions, coercive cone-image closedness, the exact conic Farkas lemma,
and the conic Stiemke strict feasibility alternative:

1. **Conic primal–dual programs in `EReal`**: `ProperCone.primalFeasible`,
   `ProperCone.dualFeasible`, `ProperCone.primalOptVal`, `ProperCone.dualOptVal`,
   `ProperCone.IsPrimalOptimal`, `ProperCone.IsDualOptimal`, `ProperCone.HasPrimalSlater`, and
   `ProperCone.HasDualSlater`.
2. **Weak duality and conic KKT optimality**: duality gap identity
   `ProperCone.sub_inner_eq_inner_dualSlack`, unconditional `EReal` weak duality
   `ProperCone.dualOptVal_le_primalOptVal`, finiteness under mutual feasibility, and complementary
   slackness characterization `ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff`.
3. **Dual Slater strong duality in Hilbert spaces**: zero duality gap
   `ProperCone.HasDualSlater.dualOptVal_eq_primalOptVal` and primal attainment
   `ProperCone.HasDualSlater.exists_isPrimalOptimal_of_dualOptVal_lt_top`.
4. **Finite-dimensional separation and primal Slater strong duality**: disjoint-zero convex
   separation `Convex.exists_ne_zero_forall_inner_nonneg`, zero duality gap
   `ProperCone.HasPrimalSlater.dualOptVal_eq_primalOptVal`, dual attainment
   `ProperCone.HasPrimalSlater.exists_isDualOptimal_of_bot_lt_primalOptVal`, and combined Slater
   KKT existence `ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater`.
5. **Coercive cone-image closedness, conic Farkas, and conic Stiemke**: uniform coercivity
   `ProperCone.exists_pos_mul_norm_le_inner_of_adjoint_mem_interior`, compact primal feasible
   slices `ProperCone.isCompact_primalFeasible_of_adjoint_mem_interior`, closed cone images
   `ProperCone.isClosed_image_of_adjoint_mem_interior`, the exact conic Farkas lemma
   `ProperCone.conic_farkas_of_adjoint_mem_interior`, and the conic Stiemke alternative
   `ProperCone.IsSolid.exists_mem_interior_apply_eq_zero_iff`, with concrete `ℝ²` orthant
   witnesses separating primal and dual Slater conditions.

## Main declarations

- `ProperCone.primalFeasible`, `ProperCone.dualFeasible`, `ProperCone.primalOptVal`,
  `ProperCone.dualOptVal`, `ProperCone.IsPrimalOptimal`, `ProperCone.IsDualOptimal`,
  `ProperCone.HasPrimalSlater`, `ProperCone.HasDualSlater`,
  `Convex.exists_ne_zero_forall_inner_nonneg`.
- `ProperCone.dualOptVal_le_primalOptVal`,
  `ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff`,
  `ProperCone.HasDualSlater.dualOptVal_eq_primalOptVal`,
  `ProperCone.HasPrimalSlater.dualOptVal_eq_primalOptVal`,
  `ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater`.
- `ProperCone.isCompact_primalFeasible_of_adjoint_mem_interior`,
  `ProperCone.isClosed_image_of_adjoint_mem_interior`,
  `ProperCone.conic_farkas_of_adjoint_mem_interior`,
  `ProperCone.IsSolid.exists_mem_interior_apply_eq_zero_iff`.

## References

* Ali Mohammad-Nezhad, Tamas Terlaky, *On the sensitivity of the optimal partition for
  parametric second-order conic optimization*, arXiv:1910.03684 (2019) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### Finite-dimensional disjoint-zero convex separation -/

private lemma nonneg_of_forall_pos_add_mul_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let t : ℝ := (-a / 2) / (|b| + 1)
  have ht : 0 < t := div_pos (by linarith) hb1
  have hle : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have hlt : t * (|b| + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hb1.ne'
  nlinarith [h t ht, abs_nonneg b]

/-- Every nonempty convex subset `W` of a finite-dimensional real inner product space `H` not
containing `0` admits a nonzero vector `v : H` whose inner product is nonnegative on `W`. -/
theorem Convex.exists_ne_zero_forall_inner_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {W : Set H}
    (hW : Convex ℝ W) (hne : W.Nonempty) (h0 : (0 : H) ∉ W) :
    ∃ v : H, v ≠ 0 ∧ ∀ w ∈ W, 0 ≤ inner ℝ v w := by
  let K₀ : Set H := {z | ∃ t : ℝ, 0 < t ∧ ∃ w ∈ W, z = t • w}
  obtain ⟨w₀, hw₀⟩ := hne
  have hK₀_conv : Convex ℝ K₀ := by
    rintro _ ⟨t₁, ht₁, w₁, hw₁, rfl⟩ _ ⟨t₂, ht₂, w₂, hw₂, rfl⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab
      simp only [zero_smul, one_smul, zero_add]; exact ⟨t₂, ht₂, w₂, hw₂, rfl⟩
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · rw [add_zero] at hab; subst hab
        simp only [one_smul, zero_smul, add_zero]; exact ⟨t₁, ht₁, w₁, hw₁, rfl⟩
      · let s : ℝ := a * t₁ + b * t₂
        have hs : 0 < s := by positivity
        refine ⟨s, hs, (a * t₁ / s) • w₁ + (b * t₂ / s) • w₂,
          hW hw₁ hw₂ (by positivity) (by positivity) (by rw [← add_div, div_self hs.ne']), ?_⟩
        have h₁ : s * (a * t₁ / s) = a * t₁ := by have := hs.ne'; field_simp
        have h₂ : s * (b * t₂ / s) = b * t₂ := by have := hs.ne'; field_simp
        rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul, h₁, h₂]
  have h0_K₀ : (0 : H) ∉ K₀ := fun ⟨t, ht, w, hw, heq⟩ ↦
    h0 ((smul_eq_zero.mp heq.symm).resolve_left ht.ne' ▸ hw)
  by_cases hspan : Submodule.span ℝ K₀ = ⊤
  · have hw₁ : w₀ ∈ K₀ := ⟨1, zero_lt_one, w₀, hw₀, (one_smul ℝ w₀).symm⟩
    have hw₂ : (2 : ℝ) • w₀ ∈ K₀ := ⟨2, zero_lt_two, w₀, hw₀, rfl⟩
    have h0_aff : (0 : H) ∈ affineSpan ℝ K₀ := by
      have hmem := AffineMap.lineMap_mem (Q := affineSpan ℝ K₀) (-1 : ℝ)
        (subset_affineSpan ℝ K₀ hw₁) (subset_affineSpan ℝ K₀ hw₂)
      rwa [AffineMap.lineMap_apply_module,
        show ((1 : ℝ) - -1) • w₀ + (-1 : ℝ) • (2 : ℝ) • w₀ = 0 by module] at hmem
    have haff : affineSpan ℝ K₀ = ⊤ := by rw [affineSpan_eq_span_of_zero_mem h0_aff, hspan]; rfl
    obtain ⟨u₀, hu₀⟩ := hK₀_conv.interior_nonempty_iff_affineSpan_eq_top.mpr haff
    have h0_int : (0 : H) ∉ interior K₀ := fun h ↦ h0_K₀ (interior_subset h)
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK₀_conv.interior isOpen_interior h0_int
    let v : H := (InnerProductSpace.toDual ℝ H).symm f
    have hv_pos : ∀ u ∈ interior K₀, 0 < inner ℝ v u := fun u hu ↦ by
      rw [InnerProductSpace.toDual_symm_apply]; simpa using hf u hu
    have hv0 : v ≠ 0 := fun h ↦ by have hp := hv_pos u₀ hu₀; simp [h] at hp
    refine ⟨v, hv0, fun w hw ↦ nonneg_of_forall_pos_add_mul_nonneg
      (b := inner ℝ v u₀) fun t ht ↦ ?_⟩
    have hwK : w ∈ K₀ := ⟨1, zero_lt_one, w, hw, (one_smul ℝ w).symm⟩
    let s : ℝ := t / (1 + t)
    have hs0 : 0 < s := by positivity
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    have hpos := hv_pos _ (hK₀_conv.combo_self_interior_mem_interior hwK hu₀ hs1 hs0 (by ring))
    rw [inner_add_right, inner_smul_right, inner_smul_right] at hpos
    have hmul : (1 + t) * ((1 - s) * inner ℝ v w + s * inner ℝ v u₀) =
        inner ℝ v w + t * inner ℝ v u₀ := by
      have h1t : (1 : ℝ) + t ≠ 0 := by positivity
      dsimp [s]; field_simp; ring
    nlinarith [show 0 < 1 + t by positivity]
  · let S : Submodule ℝ H := Submodule.span ℝ K₀
    have hS : Sᗮ ≠ ⊥ := by rw [ne_eq, Submodule.orthogonal_eq_bot_iff]; exact hspan
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    refine ⟨v, hv0, fun w hw ↦ le_of_eq ?_⟩
    have hwK : w ∈ K₀ := ⟨1, zero_lt_one, w, hw, (one_smul ℝ w).symm⟩
    exact ((Submodule.mem_orthogonal' S v).mp hvS w (Submodule.subset_span hwK)).symm

namespace ProperCone

/-! ### Conic primal–dual programs, optimal values, optimality, and Slater conditions -/

section ConeInteriorAdd
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma add_smul_mem_interior {K : ProperCone ℝ E} {x u : E} (hx : x ∈ K)
    (hu : u ∈ interior (K : Set E)) {t : ℝ} (ht : 0 < t) :
    x + t • u ∈ interior (K : Set E) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (x + t • u) (mul_pos ht hr)) fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hz' : t⁻¹ • (z - x) ∈ K := hball (by
    have heq : t⁻¹ • (z - x) - u = t⁻¹ • (z - (x + t • u)) := by
      rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ ht.ne', sub_add_eq_sub_sub]
    rw [Metric.mem_ball, dist_eq_norm, heq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht]
    exact hz)
  have hsum : x + t • (t⁻¹ • (z - x)) ∈ K := K.add_mem hx (K.smul_mem hz' ht.le)
  rwa [smul_inv_smul₀ ht.ne', add_sub_cancel] at hsum
end ConeInteriorAdd

section PrimalFeasible
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The primal feasible set `{x ∈ K | A x = b}` of a conic linear program. -/
def primalFeasible (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) : Set E := {x ∈ K | A x = b}

/-- Definitional set equality for `ProperCone.primalFeasible`. -/
lemma primalFeasible_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) :
    K.primalFeasible A b = {x ∈ K | A x = b} := rfl

/-- Membership in `K.primalFeasible A b` means `x ∈ K` and `A x = b`. -/
@[simp, grind =] lemma mem_primalFeasible_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F}
    {x : E} : x ∈ K.primalFeasible A b ↔ x ∈ K ∧ A x = b := .rfl

/-- The primal feasible set of a conic linear program is closed. -/
theorem isClosed_primalFeasible (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) :
    IsClosed (K.primalFeasible A b) :=
  K.isClosed.inter (isClosed_singleton.preimage A.continuous)

/-- The primal feasible set of a conic linear program is convex. -/
theorem convex_primalFeasible (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) :
    Convex ℝ (K.primalFeasible A b) := by
  rintro x ⟨hxK, hxA⟩ y ⟨hyK, hyA⟩ u v hu hv huv
  refine ⟨K.convex hxK hyK hu hv huv, ?_⟩
  rw [map_add, map_smul, map_smul, hxA, hyA, ← add_smul, huv, one_smul]

/-- The *primal Slater condition* holds for `(K, A, b)` if there exists a strictly interior point
`x ∈ interior K` satisfying `A x = b`. -/
def HasPrimalSlater (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) : Prop :=
  ∃ x ∈ interior (K : Set E), A x = b

/-- Definitional equality for `ProperCone.HasPrimalSlater`. -/
lemma hasPrimalSlater_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) :
    K.HasPrimalSlater A b = (∃ x ∈ interior (K : Set E), A x = b) := rfl

/-- Characterization of `ProperCone.HasPrimalSlater` as existence of `x ∈ interior K` with
`A x = b`. -/
@[simp, grind =] lemma hasPrimalSlater_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} :
    K.HasPrimalSlater A b ↔ ∃ x ∈ interior (K : Set E), A x = b := .rfl

/-- Primal Slater strict feasibility implies nonemptiness of the primal feasible set. -/
theorem HasPrimalSlater.primalFeasible_nonempty {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F}
    (h : K.HasPrimalSlater A b) : (K.primalFeasible A b).Nonempty :=
  let ⟨x, hx, hAx⟩ := h; ⟨x, interior_subset hx, hAx⟩

/-- Primal Slater strict feasibility implies solidity of `K`. -/
theorem HasPrimalSlater.isSolid {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F}
    (h : K.HasPrimalSlater A b) : K.IsSolid :=
  let ⟨x, hx, _⟩ := h; isSolid_iff.mpr ⟨x, hx⟩
end PrimalFeasible

section PrimalOptimal
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The primal optimal value `inf_{x ∈ K.primalFeasible A b} ⟨c, x⟩` in `EReal` (`⊤` when the
primal feasible set is empty). -/
noncomputable def primalOptVal (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c : E) : EReal :=
  sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' K.primalFeasible A b)

/-- Definitional `sInf` formula for `ProperCone.primalOptVal`. -/
lemma primalOptVal_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c : E) :
    K.primalOptVal A b c = sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' K.primalFeasible A b) := rfl

/-- When the primal feasible set is empty, the primal optimal value equals `⊤` (`+∞`). -/
theorem primalOptVal_eq_top_of_empty {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (h : K.primalFeasible A b = ∅) : K.primalOptVal A b c = ⊤ := by simp [primalOptVal_def, h]

/-- Universal lower-bound characterization of `ProperCone.primalOptVal` in `EReal`. -/
theorem le_primalOptVal_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E} {v : EReal} :
    v ≤ K.primalOptVal A b c ↔ ∀ x ∈ K.primalFeasible A b, v ≤ (inner ℝ c x : EReal) := by
  rw [primalOptVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every primal feasible point upper-bounds `ProperCone.primalOptVal`. -/
theorem primalOptVal_le_of_mem {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c x : E}
    (hx : x ∈ K.primalFeasible A b) : K.primalOptVal A b c ≤ (inner ℝ c x : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

/-- Nonemptiness of the primal feasible set implies `K.primalOptVal A b c < ⊤`. -/
theorem primalOptVal_lt_top_of_nonempty {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hP : (K.primalFeasible A b).Nonempty) : K.primalOptVal A b c < ⊤ :=
  let ⟨x, hx⟩ := hP; (primalOptVal_le_of_mem hx).trans_lt (EReal.coe_lt_top (inner ℝ c x))

/-- A point `x : E` is *primal optimal* for `(K, A, b, c)` if it is primal feasible and minimizes
`inner ℝ c x` over `K.primalFeasible A b`. -/
def IsPrimalOptimal (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c x : E) : Prop :=
  x ∈ K.primalFeasible A b ∧ ∀ x' ∈ K.primalFeasible A b, inner ℝ c x ≤ inner ℝ c x'

/-- Definitional equality for `ProperCone.IsPrimalOptimal`. -/
lemma isPrimalOptimal_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c x : E) :
    K.IsPrimalOptimal A b c x =
      (x ∈ K.primalFeasible A b ∧ ∀ x' ∈ K.primalFeasible A b, inner ℝ c x ≤ inner ℝ c x') := rfl

/-- Characterization of `ProperCone.IsPrimalOptimal`: primal feasibility and minimality of
`inner ℝ c x`. -/
@[simp, grind =] lemma isPrimalOptimal_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c x : E} :
    K.IsPrimalOptimal A b c x ↔
      x ∈ K.primalFeasible A b ∧ ∀ x' ∈ K.primalFeasible A b, inner ℝ c x ≤ inner ℝ c x' := .rfl

/-- Characterization of primal optimality by attainment of `ProperCone.primalOptVal` in `EReal`. -/
theorem isPrimalOptimal_iff_primalOptVal_eq {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c x : E} :
    K.IsPrimalOptimal A b c x ↔
      x ∈ K.primalFeasible A b ∧ K.primalOptVal A b c = (inner ℝ c x : EReal) := by
  rw [isPrimalOptimal_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm (primalOptVal_le_of_mem hx)
    (le_primalOptVal_iff.mpr fun x' hx' ↦ EReal.coe_le_coe_iff.mpr (hle x' hx'))⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun x' hx' ↦ EReal.coe_le_coe_iff.mp (heq ▸ primalOptVal_le_of_mem hx')⟩⟩
end PrimalOptimal

section DualAndWeakDuality
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The dual feasible set `{y : F | c - A.adjoint y ∈ ProperCone.innerDual K}` of a conic linear
program. -/
def dualFeasible (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c : E) : Set F :=
  {y : F | c - A.adjoint y ∈ ProperCone.innerDual (K : Set E)}

/-- Definitional set equality for `ProperCone.dualFeasible`. -/
lemma dualFeasible_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c : E) :
    K.dualFeasible A c = {y : F | c - A.adjoint y ∈ ProperCone.innerDual (K : Set E)} := rfl

/-- Membership in `K.dualFeasible A c` means `c - A.adjoint y ∈ ProperCone.innerDual K`. -/
@[simp, grind =] lemma mem_dualFeasible_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {c : E} {y : F} :
    y ∈ K.dualFeasible A c ↔ c - A.adjoint y ∈ ProperCone.innerDual (K : Set E) := .rfl

/-- The dual feasible set of a conic linear program is closed. -/
theorem isClosed_dualFeasible (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c : E) :
    IsClosed (K.dualFeasible A c) :=
  (ProperCone.innerDual (K : Set E)).isClosed.preimage (continuous_const.sub A.adjoint.continuous)

/-- The dual feasible set of a conic linear program is convex. -/
theorem convex_dualFeasible (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c : E) :
    Convex ℝ (K.dualFeasible A c) := by
  rintro y₁ hy₁ y₂ hy₂ u v hu hv huv
  rw [mem_dualFeasible_iff] at hy₁ hy₂ ⊢
  have hcomb : c - A.adjoint (u • y₁ + v • y₂) =
      u • (c - A.adjoint y₁) + v • (c - A.adjoint y₂) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    calc c - (u • A.adjoint y₁ + v • A.adjoint y₂)
        = (u + v) • c - (u • A.adjoint y₁ + v • A.adjoint y₂) := by rw [huv, one_smul]
      _ = u • c - u • A.adjoint y₁ + (v • c - v • A.adjoint y₂) := by rw [add_smul]; abel
  rw [hcomb]; exact (ProperCone.innerDual (K : Set E)).convex hy₁ hy₂ hu hv huv

/-- The dual optimal value `sup_{y ∈ K.dualFeasible A c} ⟨b, y⟩` in `EReal` (`⊥` when the dual
feasible set is empty). -/
noncomputable def dualOptVal (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c : E) : EReal :=
  sSup ((fun y : F ↦ (inner ℝ b y : EReal)) '' K.dualFeasible A c)

/-- Definitional `sSup` formula for `ProperCone.dualOptVal`. -/
lemma dualOptVal_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c : E) :
    K.dualOptVal A b c = sSup ((fun y : F ↦ (inner ℝ b y : EReal)) '' K.dualFeasible A c) := rfl

/-- When the dual feasible set is empty, the dual optimal value equals `⊥` (`-∞`). -/
theorem dualOptVal_eq_bot_of_empty {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (h : K.dualFeasible A c = ∅) : K.dualOptVal A b c = ⊥ := by simp [dualOptVal_def, h]

/-- Universal upper-bound characterization of `ProperCone.dualOptVal` in `EReal`. -/
theorem dualOptVal_le_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E} {v : EReal} :
    K.dualOptVal A b c ≤ v ↔ ∀ y ∈ K.dualFeasible A c, (inner ℝ b y : EReal) ≤ v := by
  rw [dualOptVal_def, sSup_le_iff, Set.forall_mem_image]

/-- Every dual feasible point lower-bounds `ProperCone.dualOptVal`. -/
theorem le_dualOptVal_of_mem {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b y : F} {c : E}
    (hy : y ∈ K.dualFeasible A c) : (inner ℝ b y : EReal) ≤ K.dualOptVal A b c :=
  le_sSup ⟨y, hy, rfl⟩

/-- Nonemptiness of the dual feasible set implies `⊥ < K.dualOptVal A b c`. -/
theorem bot_lt_dualOptVal_of_nonempty {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hD : (K.dualFeasible A c).Nonempty) : ⊥ < K.dualOptVal A b c :=
  let ⟨y, hy⟩ := hD; (EReal.bot_lt_coe (inner ℝ b y)).trans_le (le_dualOptVal_of_mem hy)

/-- A point `y : F` is *dual optimal* for `(K, A, b, c)` if it is dual feasible and maximizes
`inner ℝ b y` over `K.dualFeasible A c`. -/
def IsDualOptimal (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c : E) (y : F) : Prop :=
  y ∈ K.dualFeasible A c ∧ ∀ y' ∈ K.dualFeasible A c, inner ℝ b y' ≤ inner ℝ b y

/-- Definitional equality for `ProperCone.IsDualOptimal`. -/
lemma isDualOptimal_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c : E) (y : F) :
    K.IsDualOptimal A b c y =
      (y ∈ K.dualFeasible A c ∧ ∀ y' ∈ K.dualFeasible A c, inner ℝ b y' ≤ inner ℝ b y) := rfl

/-- Characterization of `ProperCone.IsDualOptimal`: dual feasibility and maximality of
`inner ℝ b y`. -/
@[simp, grind =] lemma isDualOptimal_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b y : F} {c : E} :
    K.IsDualOptimal A b c y ↔
      y ∈ K.dualFeasible A c ∧ ∀ y' ∈ K.dualFeasible A c, inner ℝ b y' ≤ inner ℝ b y := .rfl

/-- Characterization of dual optimality by attainment of `ProperCone.dualOptVal` in `EReal`. -/
theorem isDualOptimal_iff_dualOptVal_eq {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b y : F} {c : E} :
    K.IsDualOptimal A b c y ↔
      y ∈ K.dualFeasible A c ∧ K.dualOptVal A b c = (inner ℝ b y : EReal) := by
  rw [isDualOptimal_iff]
  refine ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, le_antisymm
    (dualOptVal_le_iff.mpr fun y' hy' ↦ EReal.coe_le_coe_iff.mpr (hle y' hy'))
    (le_dualOptVal_of_mem hy)⟩,
    fun ⟨hy, heq⟩ ↦ ⟨hy, fun y' hy' ↦ EReal.coe_le_coe_iff.mp (heq ▸ le_dualOptVal_of_mem hy')⟩⟩

/-- The *dual Slater condition* holds for `(K, A, c)` if there exists `y : F` whose dual slack
`c - A.adjoint y` lies in the topological interior of `ProperCone.innerDual K`. -/
def HasDualSlater (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c : E) : Prop :=
  ∃ y : F, c - A.adjoint y ∈ interior (ProperCone.innerDual (K : Set E) : Set E)

/-- Definitional equality for `ProperCone.HasDualSlater`. -/
lemma hasDualSlater_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c : E) :
    K.HasDualSlater A c =
      (∃ y : F, c - A.adjoint y ∈ interior (ProperCone.innerDual (K : Set E) : Set E)) := rfl

/-- Characterization of `ProperCone.HasDualSlater` as existence of `y : F` with
`c - A.adjoint y ∈ interior (ProperCone.innerDual K)`. -/
@[simp, grind =] lemma hasDualSlater_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {c : E} :
    K.HasDualSlater A c ↔
      ∃ y : F, c - A.adjoint y ∈ interior (ProperCone.innerDual (K : Set E) : Set E) := .rfl

/-- Dual Slater strict feasibility implies nonemptiness of the dual feasible set. -/
theorem HasDualSlater.dualFeasible_nonempty {K : ProperCone ℝ E} {A : E →L[ℝ] F} {c : E}
    (h : K.HasDualSlater A c) : (K.dualFeasible A c).Nonempty :=
  let ⟨y, hy⟩ := h; ⟨y, mem_dualFeasible_iff.mpr (interior_subset hy)⟩

/-- Dual Slater strict feasibility implies solidity of `ProperCone.innerDual K`. -/
theorem HasDualSlater.isSolid_innerDual {K : ProperCone ℝ E} {A : E →L[ℝ] F} {c : E}
    (h : K.HasDualSlater A c) : (ProperCone.innerDual (K : Set E)).IsSolid :=
  let ⟨y, hy⟩ := h; isSolid_iff.mpr ⟨c - A.adjoint y, hy⟩

/-! ### Duality gap identity, weak conic duality, and conic KKT optimality -/

/-- Exact conic duality gap identity: for any primal feasible `x` (`A x = b`) and any `y : F`,
`⟨c, x⟩ - ⟨b, y⟩ = ⟨x, c - A* y⟩`. -/
theorem sub_inner_eq_inner_dualSlack {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c x : E}
    {y : F} (hx : x ∈ K.primalFeasible A b) :
    inner ℝ c x - inner ℝ b y = inner ℝ x (c - A.adjoint y) := by
  rw [← hx.2, ← A.adjoint_inner_right, inner_sub_right, real_inner_comm x c]

/-- Nonnegativity of the primal–dual slack pairing `⟨x, c - A* y⟩` for primal feasible `x` and
dual feasible `y`. -/
theorem inner_dualSlack_nonneg {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c x : E} {y : F}
    (hx : x ∈ K.primalFeasible A b) (hy : y ∈ K.dualFeasible A c) :
    0 ≤ inner ℝ x (c - A.adjoint y) := hy hx.1

/-- Pointwise weak conic duality: `⟨b, y⟩ ≤ ⟨c, x⟩` for every primal feasible `x` and dual
feasible `y`. -/
theorem weak_duality_of_mem {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c x : E} {y : F}
    (hx : x ∈ K.primalFeasible A b) (hy : y ∈ K.dualFeasible A c) :
    inner ℝ b y ≤ inner ℝ c x :=
  sub_nonneg.mp ((sub_inner_eq_inner_dualSlack hx).symm ▸ inner_dualSlack_nonneg hx hy)

/-- Unconditional weak conic duality in `EReal`: `K.dualOptVal A b c ≤ K.primalOptVal A b c`. -/
theorem dualOptVal_le_primalOptVal (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c : E) :
    K.dualOptVal A b c ≤ K.primalOptVal A b c :=
  dualOptVal_le_iff.mpr fun _ hy ↦
    le_primalOptVal_iff.mpr fun _ hx ↦ EReal.coe_le_coe_iff.mpr (weak_duality_of_mem hx hy)

/-- Primal feasibility upper-bounds the dual optimal value away from `⊤`. -/
theorem dualOptVal_lt_top_of_primalFeasible_nonempty {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} {c : E} (hP : (K.primalFeasible A b).Nonempty) : K.dualOptVal A b c < ⊤ :=
  (K.dualOptVal_le_primalOptVal A b c).trans_lt (primalOptVal_lt_top_of_nonempty hP)

/-- Dual feasibility lower-bounds the primal optimal value away from `⊥`. -/
theorem bot_lt_primalOptVal_of_dualFeasible_nonempty {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} {c : E} (hD : (K.dualFeasible A c).Nonempty) : ⊥ < K.primalOptVal A b c :=
  (bot_lt_dualOptVal_of_nonempty hD).trans_le (K.dualOptVal_le_primalOptVal A b c)

/-- **Conic KKT complementary slackness theorem**: `x` is primal optimal, `y` is dual optimal, and
zero duality gap `K.primalOptVal A b c = K.dualOptVal A b c` holds if and only if `x` is primal
feasible, `y` is dual feasible, and `⟨x, c - A* y⟩ = 0`. -/
theorem isPrimalOptimal_and_isDualOptimal_and_eq_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} {c x : E} {y : F} :
    (K.IsPrimalOptimal A b c x ∧ K.IsDualOptimal A b c y ∧
        K.primalOptVal A b c = K.dualOptVal A b c) ↔
      (x ∈ K.primalFeasible A b ∧ y ∈ K.dualFeasible A c ∧ inner ℝ x (c - A.adjoint y) = 0) := by
  refine ⟨fun ⟨hxOpt, hyOpt, heq⟩ ↦ ?_, fun ⟨hx, hy, hcompl⟩ ↦ ?_⟩
  · obtain ⟨hx, hp⟩ := isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt
    obtain ⟨hy, hd⟩ := isDualOptimal_iff_dualOptVal_eq.mp hyOpt
    have hval : inner ℝ c x = inner ℝ b y := EReal.coe_eq_coe_iff.mp (hp.symm.trans (heq.trans hd))
    exact ⟨hx, hy, by rw [← sub_inner_eq_inner_dualSlack hx, hval, sub_self]⟩
  · have hval : inner ℝ c x = inner ℝ b y :=
      sub_eq_zero.mp ((sub_inner_eq_inner_dualSlack hx).trans hcompl)
    have hxOpt : K.IsPrimalOptimal A b c x := ⟨hx, fun x' hx' ↦ hval ▸ weak_duality_of_mem hx' hy⟩
    have hyOpt : K.IsDualOptimal A b c y :=
      ⟨hy, fun y' hy' ↦ hval.symm ▸ weak_duality_of_mem hx hy'⟩
    have hp := (isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt).2
    have hd := (isDualOptimal_iff_dualOptVal_eq.mp hyOpt).2
    exact ⟨hxOpt, hyOpt, hp.trans ((congrArg (fun r : ℝ ↦ (r : EReal)) hval).trans hd.symm)⟩

/-! ### Dual Slater strong conic duality and primal attainment in Hilbert spaces -/

private lemma exists_dualSlater_separator {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b ybar : F}
    {c : E} {d : ℝ}
    (hybar : c - A.adjoint ybar ∈ interior (ProperCone.innerDual (K : Set E) : Set E))
    (hd_le : ∀ y ∈ K.dualFeasible A c, inner ℝ b y ≤ d) :
    ∃ (x₀ : E) (μ : ℝ), (x₀ ≠ 0 ∨ μ ≠ 0) ∧
      ∀ (y : F) {s : E}, s ∈ interior (ProperCone.innerDual (K : Set E) : Set E) →
        ∀ {γ : ℝ}, 0 < γ →
          inner ℝ x₀ c + μ * d < inner ℝ x₀ s + inner ℝ (A x₀ + μ • b) y - μ * γ := by
  let m : F →ₗ[ℝ] E × ℝ :=
    { toFun y := (A.adjoint y, inner ℝ b y)
      map_add' y₁ y₂ := Prod.ext (map_add _ _ _) (inner_add_right _ _ _)
      map_smul' r y := Prod.ext (map_smul _ _ _) (by simp [inner_smul_right]) }
  let U : Set (E × ℝ) := interior (ProperCone.innerDual (K : Set E) : Set E) ×ˢ Set.Iio (0 : ℝ)
  let Ω : Set (E × ℝ) := Set.range m + U
  have hΩ_conv : Convex ℝ Ω :=
    (LinearMap.range m).convex.add
      ((ProperCone.innerDual (K : Set E)).convex.interior.prod (convex_Iio 0))
  have hcd_not_mem : (c, d) ∉ Ω := by
    rintro ⟨_, ⟨y, rfl⟩, ⟨s, t⟩, ⟨hs, ht : t < 0⟩, heq⟩
    have hc_eq : A.adjoint y + s = c := congrArg Prod.fst heq
    have hd_eq : inner ℝ b y + t = d := congrArg Prod.snd heq
    have hy_feas : y ∈ K.dualFeasible A c := by
      rw [mem_dualFeasible_iff, show c - A.adjoint y = s by rw [← hc_eq]; abel]
      exact interior_subset hs
    linarith [hd_le y hy_feas]
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hΩ_conv
    (IsOpen.add_left (isOpen_interior.prod isOpen_Iio)) hcd_not_mem
  let x₀ : E := (InnerProductSpace.toDual ℝ E).symm (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
  let μ : ℝ := f (0, 1)
  have hf_apply (u : E) (r : ℝ) : f (u, r) = inner ℝ x₀ u + μ * r := by
    have hdecomp : (u, r) = ContinuousLinearMap.inl ℝ E ℝ u + r • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    have hx₀_u : f (ContinuousLinearMap.inl ℝ E ℝ u) = inner ℝ x₀ u :=
      (InnerProductSpace.toDual_symm_apply (x := u)
        (y := f.comp (ContinuousLinearMap.inl ℝ E ℝ))).symm
    rw [hdecomp, map_add, map_smul, smul_eq_mul, hx₀_u]; ring
  have hsep (y : F) {s : E} (hs : s ∈ interior (ProperCone.innerDual (K : Set E) : Set E))
      {γ : ℝ} (hγ : 0 < γ) :
      inner ℝ x₀ c + μ * d < inner ℝ x₀ s + inner ℝ (A x₀ + μ • b) y - μ * γ := by
    have hmem : (A.adjoint y + s, inner ℝ b y + -γ) ∈ Ω :=
      ⟨m y, ⟨y, rfl⟩, (s, -γ), ⟨hs, neg_lt_zero.mpr hγ⟩, rfl⟩
    have hlt := hf _ hmem
    rw [hf_apply, hf_apply, inner_add_right, A.adjoint_inner_right] at hlt
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]; linarith
  refine ⟨x₀, μ, ?_, hsep⟩
  by_contra h0; push Not at h0
  have hlt := hsep ybar hybar zero_lt_one; simp [h0.1, h0.2] at hlt

/-- **Dual Slater primal attainment in Hilbert spaces**: under `K.HasDualSlater A c`, whenever
`K.dualOptVal A b c < ⊤`, there exists a primal optimal `x*` attaining
`(⟨c, x*⟩ : EReal) = K.dualOptVal A b c`. -/
theorem HasDualSlater.exists_isPrimalOptimal_of_dualOptVal_lt_top {K : ProperCone ℝ E}
    {A : E →L[ℝ] F} {b : F} {c : E} (hD : K.HasDualSlater A c)
    (hfin : K.dualOptVal A b c < ⊤) :
    ∃ x, K.IsPrimalOptimal A b c x ∧ (inner ℝ c x : EReal) = K.dualOptVal A b c := by
  obtain ⟨ybar, hybar⟩ := hD
  set s₀ : E := c - A.adjoint ybar
  have hbot : ⊥ < K.dualOptVal A b c :=
    bot_lt_dualOptVal_of_nonempty ⟨ybar, mem_dualFeasible_iff.mpr (interior_subset hybar)⟩
  let d : ℝ := (K.dualOptVal A b c).toReal
  have hd : K.dualOptVal A b c = (d : EReal) := (EReal.coe_toReal hfin.ne hbot.ne').symm
  have hd_le : ∀ y ∈ K.dualFeasible A c, inner ℝ b y ≤ d := fun y hy ↦
    EReal.coe_le_coe_iff.mp ((le_dualOptVal_of_mem hy).trans_eq hd)
  obtain ⟨x₀, μ, hne, hsep⟩ := exists_dualSlater_separator hybar hd_le
  have hμ_nonpos : μ ≤ 0 := by
    by_contra hμ_pos; push Not at hμ_pos
    let B : ℝ := inner ℝ x₀ s₀ - (inner ℝ x₀ c + μ * d)
    let γ : ℝ := max (B / μ + 1) 1
    have hlt := hsep 0 hybar (lt_of_lt_of_le zero_lt_one (le_max_right (B / μ + 1) 1))
    simp only [inner_zero_right, add_zero] at hlt
    have hle := mul_le_mul_of_nonneg_left (le_max_left (B / μ + 1) 1) hμ_pos.le
    have hcancel : μ * (B / μ) = B := by have := hμ_pos.ne'; field_simp
    linarith
  set lam : ℝ := -μ
  have hlam_nonneg : 0 ≤ lam := neg_nonneg.mpr hμ_nonpos
  have hAx₀ : A x₀ = lam • b := by
    suffices hw : A x₀ + μ • b = 0 by rw [eq_neg_iff_add_eq_zero.mpr hw, neg_smul]
    set w : F := A x₀ + μ • b
    by_contra hw0
    have hwn : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    let B : ℝ := inner ℝ x₀ s₀ - μ - (inner ℝ x₀ c + μ * d)
    let t : ℝ := (|B| + 1) / ‖w‖ ^ 2
    have hlt := hsep ((-t) • w) hybar zero_lt_one
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at hlt
    have hcancel : (-t) * ‖w‖ ^ 2 = -(|B| + 1) := by have := hwn.ne'; dsimp [t]; field_simp
    linarith [le_abs_self B]
  have hx₀_mem : x₀ ∈ K := by
    rw [← K.innerDual_innerDual, mem_innerDual]
    intro u hu; rw [real_inner_comm]
    by_contra hneg; push Not at hneg
    let B : ℝ := inner ℝ x₀ s₀ - μ - (inner ℝ x₀ c + μ * d)
    let t : ℝ := (|B| + 1) / (-inner ℝ x₀ u)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have hs' : s₀ + t • u ∈ interior (ProperCone.innerDual (K : Set E) : Set E) := by
      have hmem := add_smul_mem_interior
        ((ProperCone.innerDual (K : Set E)).smul_mem hu ht.le) hybar zero_lt_one
      rwa [one_smul, add_comm] at hmem
    have hlt := hsep 0 hs' zero_lt_one
    simp only [inner_zero_right, add_zero, inner_add_right, inner_smul_right] at hlt
    have hcancel : t * inner ℝ x₀ u = -(|B| + 1) := by
      have hne_u : inner ℝ x₀ u ≠ 0 := hneg.ne
      dsimp [t]; field_simp
    linarith [le_abs_self B]
  have hval_le : inner ℝ x₀ c + μ * d ≤ 0 := by
    by_contra hpos; push Not at hpos
    let t : ℝ := (inner ℝ x₀ c + μ * d) / (4 * (|inner ℝ x₀ s₀| + 1))
    have ht : 0 < t := div_pos hpos (by positivity)
    let γ : ℝ := (inner ℝ x₀ c + μ * d) / (4 * (lam + 1))
    have hγ : 0 < γ := div_pos hpos (by positivity)
    have hts₀ : t • s₀ ∈ interior (ProperCone.innerDual (K : Set E) : Set E) := by
      simpa using add_smul_mem_interior (ProperCone.innerDual (K : Set E)).zero_mem hybar ht
    have hlt := hsep 0 hts₀ hγ
    simp only [inner_zero_right, add_zero, inner_smul_right] at hlt
    have h₁ : t * inner ℝ x₀ s₀ ≤ (inner ℝ x₀ c + μ * d) / 4 := by
      have hle1 : t * inner ℝ x₀ s₀ ≤ t * (|inner ℝ x₀ s₀| + 1) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) ht.le
      have heq1 : t * (|inner ℝ x₀ s₀| + 1) = (inner ℝ x₀ c + μ * d) / 4 := by
        have hden : |inner ℝ x₀ s₀| + 1 ≠ 0 := by positivity
        dsimp [t]; field_simp
      linarith
    have h₂ : -μ * γ ≤ (inner ℝ x₀ c + μ * d) / 4 := by
      have hle2 : lam * γ ≤ (lam + 1) * γ := mul_le_mul_of_nonneg_right (by linarith) hγ.le
      have heq2 : (lam + 1) * γ = (inner ℝ x₀ c + μ * d) / 4 := by
        have hden : lam + 1 ≠ 0 := by positivity
        dsimp [γ]; field_simp
      dsimp [lam] at hle2; linarith
    linarith
  have hlam_pos : 0 < lam := by
    refine lt_of_le_of_ne hlam_nonneg fun h0 ↦ ?_
    have hμ0 : μ = 0 := by linarith [h0]
    have hx₀_ne : x₀ ≠ 0 := hne.resolve_right (not_not.mpr hμ0)
    have hAx₀_zero : A x₀ = 0 := by rw [hAx₀, ← h0, zero_smul]
    have hx₀_dual : x₀ ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E) := by
      rwa [K.innerDual_innerDual]
    have hs₀_pos : 0 < inner ℝ s₀ x₀ :=
      inner_pos_of_mem_interior_of_mem_innerDual hybar hx₀_dual hx₀_ne
    have hs₀_eq : inner ℝ s₀ x₀ = inner ℝ x₀ c := by
      rw [real_inner_comm, inner_sub_right, A.adjoint_inner_right, hAx₀_zero,
        inner_zero_left, sub_zero]
    rw [hμ0, zero_mul, add_zero] at hval_le; linarith
  let xstar : E := lam⁻¹ • x₀
  have hxstar_feas : xstar ∈ K.primalFeasible A b :=
    ⟨K.smul_mem hx₀_mem (inv_nonneg.mpr hlam_pos.le),
      by rw [map_smul, hAx₀, inv_smul_smul₀ hlam_pos.ne']⟩
  have hcx_le : inner ℝ c xstar ≤ d := by
    rw [inner_smul_right, inv_mul_le_iff₀ hlam_pos, real_inner_comm]; linarith
  have heq_opt : K.primalOptVal A b c = (inner ℝ c xstar : EReal) :=
    le_antisymm (primalOptVal_le_of_mem hxstar_feas)
      (((EReal.coe_le_coe_iff.mpr hcx_le).trans_eq hd.symm).trans
        (K.dualOptVal_le_primalOptVal A b c))
  have heq_dual : (inner ℝ c xstar : EReal) = K.dualOptVal A b c :=
    le_antisymm ((EReal.coe_le_coe_iff.mpr hcx_le).trans_eq hd.symm)
      ((K.dualOptVal_le_primalOptVal A b c).trans_eq heq_opt)
  exact ⟨xstar, isPrimalOptimal_iff_primalOptVal_eq.mpr ⟨hxstar_feas, heq_opt⟩, heq_dual⟩

/-- **Dual Slater strong conic duality**: over arbitrary complete real Hilbert spaces `E` and `F`,
`K.HasDualSlater A c` implies zero conic duality gap `K.dualOptVal A b c = K.primalOptVal A b c` in
`EReal`. -/
theorem HasDualSlater.dualOptVal_eq_primalOptVal {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} {c : E} (hD : K.HasDualSlater A c) :
    K.dualOptVal A b c = K.primalOptVal A b c := by
  rcases eq_top_or_lt_top (K.dualOptVal A b c) with htop | hfin
  · exact le_antisymm (K.dualOptVal_le_primalOptVal A b c) (htop ▸ le_top)
  · obtain ⟨x, hxOpt, hxEq⟩ := hD.exists_isPrimalOptimal_of_dualOptVal_lt_top hfin
    exact hxEq.symm.trans (isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt).2.symm

/-- Under dual Slater strict feasibility and nonempty primal feasible set, a primal optimal
solution exists and attains `K.dualOptVal A b c`. -/
theorem HasDualSlater.exists_isPrimalOptimal_of_primalFeasible_nonempty {K : ProperCone ℝ E}
    {A : E →L[ℝ] F} {b : F} {c : E} (hD : K.HasDualSlater A c)
    (hP : (K.primalFeasible A b).Nonempty) :
    ∃ x, K.IsPrimalOptimal A b c x ∧ (inner ℝ c x : EReal) = K.dualOptVal A b c :=
  hD.exists_isPrimalOptimal_of_dualOptVal_lt_top (dualOptVal_lt_top_of_primalFeasible_nonempty hP)

/-- **Exact conic Farkas lemma**: in arbitrary complete real Hilbert spaces `E` and `F`, if there
exists `ȳ : F` with `A.adjoint ȳ ∈ interior (ProperCone.innerDual K)`, then `∃ x ∈ K, A x = b`
holds iff `0 ≤ inner ℝ b y` for all `y : F` with `A.adjoint y ∈ ProperCone.innerDual K`. -/
theorem conic_farkas_of_adjoint_mem_interior {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    (h : ∃ y : F, A.adjoint y ∈ interior (ProperCone.innerDual (K : Set E) : Set E)) (b : F) :
    (∃ x ∈ K, A x = b) ↔
      ∀ y : F, A.adjoint y ∈ ProperCone.innerDual (K : Set E) → 0 ≤ inner ℝ b y := by
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨x, hxK, rfl⟩ y hy; rw [← A.adjoint_inner_right]; exact hy hxK
  · obtain ⟨ybar, hybar⟩ := h
    have hD : K.HasDualSlater A 0 := ⟨-ybar, by simpa using hybar⟩
    have hle : K.dualOptVal A b 0 ≤ (0 : EReal) := dualOptVal_le_iff.mpr fun w hw ↦ by
      rw [mem_dualFeasible_iff, zero_sub, ← map_neg] at hw
      have hbw : 0 ≤ inner ℝ b (-w) := hb (-w) hw
      rw [inner_neg_right, neg_nonneg] at hbw
      exact EReal.coe_le_coe_iff.mpr hbw
    obtain ⟨x, hxOpt, _⟩ :=
      hD.exists_isPrimalOptimal_of_dualOptVal_lt_top (hle.trans_lt (EReal.coe_lt_top 0))
    exact ⟨x, hxOpt.1.1, hxOpt.1.2⟩
end DualAndWeakDuality

/-! ### Primal Slater strong conic duality, KKT existence, and Conic Stiemke alternative -/

section PrimalSlaterAndStiemke
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Primal Slater dual attainment**: over a complete real Hilbert space `E` and a
finite-dimensional real inner product space `F` (with no surjectivity assumption on `A`),
`K.HasPrimalSlater A b` and `⊥ < K.primalOptVal A b c` imply the existence of a dual optimal `y*`
attaining `(⟨b, y*⟩ : EReal) = K.primalOptVal A b c`. -/
theorem HasPrimalSlater.exists_isDualOptimal_of_bot_lt_primalOptVal {K : ProperCone ℝ E}
    {A : E →L[ℝ] F} {b : F} {c : E} (hP : K.HasPrimalSlater A b)
    (hfin : ⊥ < K.primalOptVal A b c) :
    ∃ y, K.IsDualOptimal A b c y ∧ (inner ℝ b y : EReal) = K.primalOptVal A b c := by
  obtain ⟨xbar, hxbar_int, hxbar_eq⟩ := hP
  have htop : K.primalOptVal A b c < ⊤ :=
    primalOptVal_lt_top_of_nonempty ⟨xbar, interior_subset hxbar_int, hxbar_eq⟩
  let p : ℝ := (K.primalOptVal A b c).toReal
  have hp : K.primalOptVal A b c = (p : EReal) := (EReal.coe_toReal htop.ne hfin.ne').symm
  have hp_le : ∀ x ∈ K.primalFeasible A b, p ≤ inner ℝ c x := fun x hx ↦
    EReal.coe_le_coe_iff.mp (hp ▸ primalOptVal_le_of_mem hx)
  let F₀ : Submodule ℝ F := LinearMap.range A.toLinearMap
  let aMap (x : E) : F₀ := ⟨A (x - xbar), x - xbar, rfl⟩
  have haMap_coe (x : E) : (aMap x : F) = A x - b := by
    change A (x - xbar) = A x - b; rw [map_sub, hxbar_eq]
  let W : Set (WithLp 2 (F₀ × ℝ)) :=
    {z | ∃ x ∈ K, ∃ t : ℝ, 0 < t ∧ z = WithLp.toLp 2 (aMap x, inner ℝ c x - p + t)}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨x₁, hx₁, t₁, ht₁, rfl⟩ _ ⟨x₂, hx₂, t₂, ht₂, rfl⟩ u v hu hv huv
    have hpos : 0 < u * t₁ + v * t₂ := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' ht₁) (mul_nonneg hv ht₂.le)
    refine ⟨u • x₁ + v • x₂, K.convex hx₁ hx₂ hu hv huv, u * t₁ + v * t₂, hpos,
      (WithLp.equiv 2 (F₀ × ℝ)).injective (Prod.ext (Subtype.ext ?_) ?_)⟩
    · change u • (aMap x₁ : F) + v • (aMap x₂ : F) = (aMap (u • x₁ + v • x₂) : F)
      rw [haMap_coe, haMap_coe, haMap_coe, map_add, map_smul, map_smul, smul_sub, smul_sub]
      calc u • A x₁ - u • b + (v • A x₂ - v • b)
          = u • A x₁ + v • A x₂ - (u + v) • b := by rw [add_smul]; abel
        _ = u • A x₁ + v • A x₂ - b := by rw [huv, one_smul]
    · change u * (inner ℝ c x₁ - p + t₁) + v * (inner ℝ c x₂ - p + t₂) =
        inner ℝ c (u • x₁ + v • x₂) - p + (u * t₁ + v * t₂)
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc u * (inner ℝ c x₁ - p + t₁) + v * (inner ℝ c x₂ - p + t₂)
          = u * inner ℝ c x₁ + v * inner ℝ c x₂ - (u + v) * p + (u * t₁ + v * t₂) := by ring
        _ = u * inner ℝ c x₁ + v * inner ℝ c x₂ - p + (u * t₁ + v * t₂) := by rw [huv, one_mul]
  have hW_ne : W.Nonempty :=
    ⟨WithLp.toLp 2 (aMap xbar, inner ℝ c xbar - p + 1),
      xbar, interior_subset hxbar_int, 1, zero_lt_one, rfl⟩
  have h0_not_mem : (0 : WithLp 2 (F₀ × ℝ)) ∉ W := by
    rintro ⟨x, hxK, t, ht, heq⟩
    have hfst : (aMap x : F) = 0 := congrArg Subtype.val (congrArg (fun z ↦ z.fst) heq.symm)
    have hsnd : inner ℝ c x - p + t = 0 := congrArg (fun z ↦ z.snd) heq.symm
    rw [haMap_coe, sub_eq_zero] at hfst
    linarith [hp_le x ⟨hxK, hfst⟩]
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let y₀ : F₀ := v.fst
  let μ : ℝ := v.snd
  have hv_ne : (y₀ : F) ≠ 0 ∨ μ ≠ 0 := by
    by_contra h0; push Not at h0
    exact hv0 ((WithLp.equiv 2 (F₀ × ℝ)).injective (Prod.ext (Subtype.ext h0.1) h0.2))
  have hsep {x : E} (hx : x ∈ K) {t : ℝ} (ht : 0 < t) :
      0 ≤ inner ℝ (y₀ : F) (A x - b) + μ * (inner ℝ c x - p + t) := by
    have hle := hvW _ ⟨x, hx, t, ht, rfl⟩
    rw [WithLp.prod_inner_apply] at hle
    simpa [y₀, μ, Submodule.coe_inner, haMap_coe, RCLike.inner_apply, mul_comm] using hle
  have hμ_nonneg : 0 ≤ μ := by
    by_contra hμ_neg; push Not at hμ_neg
    let t : ℝ := |inner ℝ c xbar - p| + 1
    have hle := hsep (interior_subset hxbar_int) (show 0 < t by positivity)
    rw [hxbar_eq, sub_self, inner_zero_right, zero_add] at hle
    have h1 : 1 ≤ inner ℝ c xbar - p + t := by
      dsimp [t]; linarith [neg_abs_le (inner ℝ c xbar - p)]
    nlinarith
  have hμ_pos : 0 < μ := by
    refine lt_of_le_of_ne hμ_nonneg fun h0 ↦ ?_
    have hμ0 : μ = 0 := h0.symm
    have hy₀_ne : (y₀ : F) ≠ 0 := hv_ne.resolve_right (not_not.mpr hμ0)
    obtain ⟨z₀, hz₀⟩ := y₀.property
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxbar_int)
    let s : ℝ := r / (2 * (‖z₀‖ + 1))
    have hs : 0 < s := div_pos hr (by positivity)
    have hx_mem : xbar - s • z₀ ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hs.le]
      have hle1 : s * ‖z₀‖ ≤ s * (‖z₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hs.le
      have heq1 : s * (‖z₀‖ + 1) = r / 2 := by
        have hden : ‖z₀‖ + 1 ≠ 0 := by positivity
        dsimp [s]; field_simp
      linarith)
    have hle := hsep hx_mem zero_lt_one
    have hAz : A z₀ = (y₀ : F) := hz₀
    rw [hμ0, zero_mul, add_zero, map_sub, hxbar_eq, map_smul, hAz, sub_sub_cancel_left,
      inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hy₀_ne)]
  let ystar : F := (-μ⁻¹) • (y₀ : F)
  have hdiv {x : E} (hx : x ∈ K) :
      0 ≤ inner ℝ x (c - A.adjoint ystar) + inner ℝ b ystar - p := by
    refine nonneg_of_forall_pos_add_mul_nonneg (b := 1) fun t ht ↦ ?_
    rw [mul_one]
    have hle := mul_nonneg (inv_nonneg.mpr hμ_pos.le) (hsep hx ht)
    have hsimp : μ⁻¹ * (inner ℝ (y₀ : F) (A x - b) + μ * (inner ℝ c x - p + t)) =
        inner ℝ x (c - A.adjoint ystar) + inner ℝ b ystar - p + t := by
      have hystar1 : inner ℝ x (A.adjoint ystar) = -μ⁻¹ * inner ℝ (y₀ : F) (A x) := by
        dsimp [ystar]; rw [A.adjoint_inner_right, inner_smul_right, real_inner_comm]
      have hystar2 : inner ℝ b ystar = -μ⁻¹ * inner ℝ (y₀ : F) b := by
        dsimp [ystar]; rw [inner_smul_right, real_inner_comm]
      rw [inner_sub_right, inner_sub_right, hystar1, hystar2, real_inner_comm x c]
      have := hμ_pos.ne'; field_simp; ring
    rwa [hsimp] at hle
  have hystar_feas : ystar ∈ K.dualFeasible A c := by
    rw [mem_dualFeasible_iff, mem_innerDual]; intro u hu
    refine nonneg_of_forall_pos_add_mul_nonneg (b := inner ℝ b ystar - p) fun t ht ↦ ?_
    have hle := hdiv (K.smul_mem hu (inv_nonneg.mpr ht.le))
    rw [inner_smul_left, RCLike.conj_to_real] at hle
    have hmul := mul_nonneg ht.le hle
    have hsimp : t * (t⁻¹ * inner ℝ u (c - A.adjoint ystar) + inner ℝ b ystar - p) =
        inner ℝ u (c - A.adjoint ystar) + t * (inner ℝ b ystar - p) := by field_simp; ring
    rwa [hsimp] at hmul
  have hp_le_by : p ≤ inner ℝ b ystar := by
    have h0 := hdiv K.zero_mem; rw [inner_zero_left, zero_add] at h0; linarith
  have heq_primal : (inner ℝ b ystar : EReal) = K.primalOptVal A b c :=
    le_antisymm ((le_dualOptVal_of_mem hystar_feas).trans (K.dualOptVal_le_primalOptVal A b c))
      (hp ▸ EReal.coe_le_coe_iff.mpr hp_le_by)
  have heq_dual : K.dualOptVal A b c = (inner ℝ b ystar : EReal) :=
    le_antisymm ((K.dualOptVal_le_primalOptVal A b c).trans_eq heq_primal.symm)
      (le_dualOptVal_of_mem hystar_feas)
  exact ⟨ystar, isDualOptimal_iff_dualOptVal_eq.mpr ⟨hystar_feas, heq_dual⟩, heq_primal⟩

/-- **Primal Slater strong conic duality**: over a complete real Hilbert space `E` and a
finite-dimensional real inner product space `F` (with no surjectivity assumption on `A`),
`K.HasPrimalSlater A b` implies zero conic duality gap
`K.dualOptVal A b c = K.primalOptVal A b c` in `EReal`. -/
theorem HasPrimalSlater.dualOptVal_eq_primalOptVal {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} {c : E} (hP : K.HasPrimalSlater A b) :
    K.dualOptVal A b c = K.primalOptVal A b c := by
  rcases eq_bot_or_bot_lt (K.primalOptVal A b c) with hbot | hfin
  · exact le_antisymm (K.dualOptVal_le_primalOptVal A b c) (hbot ▸ bot_le)
  · obtain ⟨y, hyOpt, hyEq⟩ := hP.exists_isDualOptimal_of_bot_lt_primalOptVal hfin
    exact (isDualOptimal_iff_dualOptVal_eq.mp hyOpt).2.trans hyEq

/-- Under primal Slater strict feasibility and nonempty dual feasible set (with `F`
finite-dimensional), a dual optimal solution exists and attains `K.primalOptVal A b c`. -/
theorem HasPrimalSlater.exists_isDualOptimal_of_dualFeasible_nonempty {K : ProperCone ℝ E}
    {A : E →L[ℝ] F} {b : F} {c : E} (hP : K.HasPrimalSlater A b)
    (hD : (K.dualFeasible A c).Nonempty) :
    ∃ y, K.IsDualOptimal A b c y ∧ (inner ℝ b y : EReal) = K.primalOptVal A b c :=
  hP.exists_isDualOptimal_of_bot_lt_primalOptVal (bot_lt_primalOptVal_of_dualFeasible_nonempty hD)

/-- **Combined Slater conic KKT theorem**: when `F` is finite-dimensional and both primal and dual
Slater conditions hold, the common optimal value is finite and there exists a primal–dual optimal
pair `(x, y)` satisfying complementary slackness `⟨x, c - A* y⟩ = 0`. -/
theorem exists_kkt_of_hasPrimalSlater_of_hasDualSlater {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} {c : E} (hP : K.HasPrimalSlater A b) (hD : K.HasDualSlater A c) :
    ⊥ < K.dualOptVal A b c ∧ K.dualOptVal A b c = K.primalOptVal A b c ∧
      K.primalOptVal A b c < ⊤ ∧
      ∃ x y, K.IsPrimalOptimal A b c x ∧ K.IsDualOptimal A b c y ∧
        inner ℝ x (c - A.adjoint y) = 0 := by
  have hbot : ⊥ < K.dualOptVal A b c := bot_lt_dualOptVal_of_nonempty hD.dualFeasible_nonempty
  have heq : K.dualOptVal A b c = K.primalOptVal A b c := hP.dualOptVal_eq_primalOptVal
  have htop : K.primalOptVal A b c < ⊤ := primalOptVal_lt_top_of_nonempty hP.primalFeasible_nonempty
  obtain ⟨x, hxOpt, _⟩ := hD.exists_isPrimalOptimal_of_primalFeasible_nonempty
    hP.primalFeasible_nonempty
  obtain ⟨y, hyOpt, _⟩ := hP.exists_isDualOptimal_of_dualFeasible_nonempty hD.dualFeasible_nonempty
  have hcompl : inner ℝ x (c - A.adjoint y) = 0 :=
    (isPrimalOptimal_and_isDualOptimal_and_eq_iff.mp ⟨hxOpt, hyOpt, heq.symm⟩).2.2
  exact ⟨hbot, heq, htop, x, y, hxOpt, hyOpt, hcompl⟩

/-- **Conic Stiemke strict feasibility alternative**: for a solid proper cone `K` in a complete
real Hilbert space `E` and a continuous linear operator `A : E →L[ℝ] F` into a finite-dimensional
real inner product space `F`, there exists `x ∈ interior K` with `A x = 0` if and only if no `y : F`
satisfies `A.adjoint y ∈ ProperCone.innerDual K` and `A.adjoint y ≠ 0`. -/
theorem IsSolid.exists_mem_interior_apply_eq_zero_iff {K : ProperCone ℝ E} (hK : K.IsSolid)
    (A : E →L[ℝ] F) :
    (∃ x ∈ interior (K : Set E), A x = 0) ↔
      ¬ ∃ y : F, A.adjoint y ∈ ProperCone.innerDual (K : Set E) ∧ A.adjoint y ≠ 0 := by
  refine ⟨?_, fun hno ↦ ?_⟩
  · rintro ⟨x, hx_int, hAx⟩ ⟨y, hyK, hy0⟩
    have hpos := inner_pos_of_mem_interior_of_mem_innerDual hx_int hyK hy0
    rw [A.adjoint_inner_right, hAx, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  · by_contra hno_int
    let F₀ : Submodule ℝ F := LinearMap.range A.toLinearMap
    let aMap : E →ₗ[ℝ] F₀ := A.toLinearMap.rangeRestrict
    let W : Set F₀ := aMap '' interior (K : Set E)
    obtain ⟨u₀, hu₀⟩ := hK.interior_nonempty
    have hW_conv : Convex ℝ W := K.convex.interior.linear_image aMap
    have hW_ne : W.Nonempty := ⟨aMap u₀, u₀, hu₀, rfl⟩
    have h0_not_mem : (0 : F₀) ∉ W := by
      rintro ⟨x, hx_int, hx0⟩; exact hno_int ⟨x, hx_int, congrArg Subtype.val hx0⟩
    obtain ⟨y₀, hy₀_ne, hsep⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
    let y : F := y₀
    have hy_ne : y ≠ 0 := Subtype.coe_ne_coe.mpr hy₀_ne
    obtain ⟨z₀, hz₀⟩ := y₀.property
    have hAz₀ : A z₀ = y := hz₀
    have hadj_ne : A.adjoint y ≠ 0 := fun hadj0 ↦ by
      have hsq : inner ℝ y y = 0 := by
        calc inner ℝ y y = inner ℝ (A z₀) y := by rw [hAz₀]
          _ = inner ℝ z₀ (A.adjoint y) := (A.adjoint_inner_right z₀ y).symm
          _ = 0 := by rw [hadj0, inner_zero_right]
      exact hy_ne (real_inner_self_nonpos.mp hsq.le)
    have hadj_mem : A.adjoint y ∈ ProperCone.innerDual (K : Set E) := by
      rw [mem_innerDual]; intro x hx
      refine nonneg_of_forall_pos_add_mul_nonneg (b := inner ℝ u₀ (A.adjoint y)) fun t ht ↦ ?_
      have hle := hsep _ ⟨x + t • u₀, add_smul_mem_interior hx hu₀ ht, rfl⟩
      have hcoe : inner ℝ y₀ (aMap (x + t • u₀)) = inner ℝ y (A (x + t • u₀)) := rfl
      rwa [hcoe, real_inner_comm, ← A.adjoint_inner_right, inner_add_left,
        inner_smul_left, RCLike.conj_to_real] at hle
    exact hno ⟨y, hadj_mem, hadj_ne⟩
end PrimalSlaterAndStiemke

/-! ### Coercive cone-image closedness and compact primal feasible slices -/

section CoerciveConeImage
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- When `E` is finite-dimensional and `A.adjoint y ∈ interior (ProperCone.innerDual K)`,
unit-sphere compactness yields `δ > 0` with `δ * ‖x‖ ≤ inner ℝ (A x) y` for all `x ∈ K`. -/
theorem exists_pos_mul_norm_le_inner_of_adjoint_mem_interior {K : ProperCone ℝ E}
    {A : E →L[ℝ] F} {y : F}
    (hy : A.adjoint y ∈ interior (ProperCone.innerDual (K : Set E) : Set E)) :
    ∃ δ > 0, ∀ x ∈ K, δ * ‖x‖ ≤ inner ℝ (A x) y := by
  have hpos : ∀ z ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E),
      z ≠ 0 → 0 < inner ℝ (A.adjoint y) z :=
    fun _ hz hz0 ↦ inner_pos_of_mem_interior_of_mem_innerDual hy hz hz0
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hpos
  rw [K.innerDual_innerDual] at hbound
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rw [← A.adjoint_inner_right, real_inner_comm]; exact hbound x hx

/-- When `E` is finite-dimensional and some `y : F` satisfies
`A.adjoint y ∈ interior (ProperCone.innerDual K)`, every primal feasible slice
`K.primalFeasible A b` is compact. -/
theorem isCompact_primalFeasible_of_adjoint_mem_interior {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    (h : ∃ y : F, A.adjoint y ∈ interior (ProperCone.innerDual (K : Set E) : Set E)) (b : F) :
    IsCompact (K.primalFeasible A b) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_norm_le_inner_of_adjoint_mem_interior hy
  refine Metric.isCompact_of_isClosed_isBounded (K.isClosed_primalFeasible A b) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨δ⁻¹ * inner ℝ b y, fun x hx ↦ (le_inv_mul_iff₀' hδ).mpr ?_⟩
  rw [mul_comm, ← hx.2]; exact hbound x hx.1

/-- When `E` is finite-dimensional and some `y : F` satisfies
`A.adjoint y ∈ interior (ProperCone.innerDual K)`, the linear cone image `A '' K` is closed in
`F`. -/
theorem isClosed_image_of_adjoint_mem_interior {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    (h : ∃ y : F, A.adjoint y ∈ interior (ProperCone.innerDual (K : Set E) : Set E)) :
    IsClosed (A '' (K : Set E)) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_norm_le_inner_of_adjoint_mem_interior hy
  rw [← closure_subset_iff_isClosed]; intro b hb
  let R : ℝ := δ⁻¹ * ((‖b‖ + 1) * ‖y‖)
  let C : Set E := (K : Set E) ∩ Metric.closedBall 0 R
  have hC_closed : IsClosed (A '' C) :=
    ((isCompact_closedBall (0 : E) R).inter_left K.isClosed |>.image A.continuous).isClosed
  suffices hbC : b ∈ closure (A '' C) by
    exact Set.image_mono Set.inter_subset_left (hC_closed.closure_eq ▸ hbC)
  rw [mem_closure_iff_nhds]; intro V hV
  obtain ⟨w, ⟨hwV, hwb⟩, x, hxK, rfl⟩ :=
    mem_closure_iff_nhds.mp hb (V ∩ Metric.ball b 1)
      (Filter.inter_mem hV (Metric.ball_mem_nhds b zero_lt_one))
  refine ⟨A x, hwV, x, ⟨hxK, ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  rw [Metric.mem_ball, dist_eq_norm] at hwb
  have hAx_norm : ‖A x‖ ≤ ‖b‖ + 1 := by linarith [norm_sub_norm_le (A x) b]
  refine (le_inv_mul_iff₀' hδ).mpr ?_
  rw [mul_comm]
  calc δ * ‖x‖ ≤ inner ℝ (A x) y := hbound x hxK
    _ ≤ ‖A x‖ * ‖y‖ := real_inner_le_norm (A x) y
    _ ≤ (‖b‖ + 1) * ‖y‖ := mul_le_mul_of_nonneg_right hAx_norm (norm_nonneg y)
end CoerciveConeImage

/-! ### Concrete orthant witnesses separating Slater conditions and exhibiting KKT optima -/

section OrthantWitnesses

/-- Rank-one orthogonal projection `x ↦ (x₀, 0)` onto the horizontal axis of `ℝ²`. -/
noncomputable def planarCoordZeroProj :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).smulRight (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))

/-- Definitional formula for `ProperCone.planarCoordZeroProj`. -/
lemma planarCoordZeroProj_def : planarCoordZeroProj =
    (innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).smulRight !₂[1, 0] := rfl

/-- Evaluation formula `planarCoordZeroProj x = x.ofLp 0 • !₂[1, 0]`. -/
@[simp, grind =] lemma planarCoordZeroProj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarCoordZeroProj x = x.ofLp 0 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  simp [planarCoordZeroProj_def, PiLp.inner_apply, Fin.sum_univ_two]

/-- `ProperCone.planarCoordZeroProj` is self-adjoint. -/
@[simp] lemma adjoint_planarCoordZeroProj :
    planarCoordZeroProj.adjoint = planarCoordZeroProj := by
  apply ContinuousLinearMap.ext; intro y
  apply ext_inner_left ℝ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [planarCoordZeroProj_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Explicit `ℝ²` nonnegative-orthant program satisfying both primal and dual Slater conditions and
attaining a nontrivial complementary-slackness KKT pair `(x*, y*) = ((1, 0), (1, 0))` with dual
slack `s* = (0, 1)`. -/
theorem hasPrimalSlater_and_hasDualSlater_and_kkt_nonnegOrthant :
    (nonnegOrthant (Fin 2)).HasPrimalSlater planarCoordZeroProj !₂[1, 0] ∧
      (nonnegOrthant (Fin 2)).HasDualSlater planarCoordZeroProj !₂[1, 1] ∧
      (nonnegOrthant (Fin 2)).IsPrimalOptimal planarCoordZeroProj !₂[1, 0] !₂[1, 1] !₂[1, 0] ∧
      (nonnegOrthant (Fin 2)).IsDualOptimal planarCoordZeroProj !₂[1, 0] !₂[1, 1] !₂[1, 0] ∧
      ¬ (nonnegOrthant (Fin 2)).IsPrimalOptimal planarCoordZeroProj !₂[1, 0] !₂[1, 1] !₂[1, 1] ∧
      ¬ (nonnegOrthant (Fin 2)).IsDualOptimal planarCoordZeroProj !₂[1, 0] !₂[1, 1] 0 := by
  have hP : (nonnegOrthant (Fin 2)).HasPrimalSlater planarCoordZeroProj !₂[1, 0] := by
    refine ⟨!₂[1, 1], ?_, ?_⟩
    · rw [mem_interior_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num
    · ext i; fin_cases i <;> simp [planarCoordZeroProj_apply]
  have hD : (nonnegOrthant (Fin 2)).HasDualSlater planarCoordZeroProj !₂[1, 1] := by
    refine ⟨0, ?_⟩
    rw [(isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, map_zero, sub_zero,
      mem_interior_nonnegOrthant_iff, Fin.forall_fin_two]
    norm_num
  have hx_feas : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      (nonnegOrthant (Fin 2)).primalFeasible planarCoordZeroProj !₂[1, 0] := by
    refine ⟨?_, ?_⟩
    · rw [mem_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num
    · ext i; fin_cases i <;> simp [planarCoordZeroProj_apply]
  have hy_feas : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      (nonnegOrthant (Fin 2)).dualFeasible planarCoordZeroProj !₂[1, 1] := by
    rw [mem_dualFeasible_iff, (isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
      adjoint_planarCoordZeroProj, mem_nonnegOrthant_iff, Fin.forall_fin_two]
    simp [planarCoordZeroProj_apply]
  have hcompl : inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
      ((!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) - planarCoordZeroProj.adjoint !₂[1, 0]) = 0 := by
    rw [adjoint_planarCoordZeroProj]
    simp [planarCoordZeroProj_apply, PiLp.inner_apply, Fin.sum_univ_two]
  obtain ⟨hxOpt, hyOpt, _⟩ :=
    isPrimalOptimal_and_isDualOptimal_and_eq_iff.mpr ⟨hx_feas, hy_feas, hcompl⟩
  have hnotP :
      ¬ (nonnegOrthant (Fin 2)).IsPrimalOptimal planarCoordZeroProj !₂[1, 0] !₂[1, 1] !₂[1, 1] := by
    intro hopt
    have hle := hopt.2 !₂[1, 0] hx_feas
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    norm_num at hle
  have hnotD :
      ¬ (nonnegOrthant (Fin 2)).IsDualOptimal planarCoordZeroProj !₂[1, 0] !₂[1, 1] 0 := by
    intro hopt
    have hle := hopt.2 !₂[1, 0] hy_feas
    rw [inner_zero_right, PiLp.inner_apply, Fin.sum_univ_two] at hle
    norm_num at hle
  exact ⟨hP, hD, hxOpt, hyOpt, hnotP, hnotD⟩

/-- Nontrivial negative witness for `ProperCone.IsDualOptimal`: on `nonnegOrthant (Fin 2)` with
`(A, b, c) = (planarCoordZeroProj, !₂[1, 0], !₂[1, 1])`, the strictly dual-feasible vector `0`
fails to be dual optimal because `!₂[1, 0]` achieves a strictly larger dual objective value. -/
theorem not_isDualOptimal_nonnegOrthant_zero :
    ¬ (nonnegOrthant (Fin 2)).IsDualOptimal planarCoordZeroProj !₂[1, 0] !₂[1, 1] 0 :=
  hasPrimalSlater_and_hasDualSlater_and_kkt_nonnegOrthant.2.2.2.2.2

/-- Separating witness on `ProperCone.nonnegOrthant (Fin 2)`: primal Slater holds whereas dual
Slater fails (with both primal and dual feasible sets nonempty). -/
theorem hasPrimalSlater_and_not_hasDualSlater_nonnegOrthant :
    (nonnegOrthant (Fin 2)).HasPrimalSlater planarCoordZeroProj !₂[1, 0] ∧
      ¬ (nonnegOrthant (Fin 2)).HasDualSlater planarCoordZeroProj !₂[1, 0] := by
  refine ⟨hasPrimalSlater_and_hasDualSlater_and_kkt_nonnegOrthant.1, ?_⟩
  rintro ⟨y, hy⟩
  rw [(isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, adjoint_planarCoordZeroProj,
    mem_interior_nonnegOrthant_iff] at hy
  have h₁ := hy 1; simp [planarCoordZeroProj_apply] at h₁

/-- Separating witness on `ProperCone.nonnegOrthant (Fin 2)`: dual Slater holds whereas primal
Slater fails (with both primal and dual feasible sets nonempty). -/
theorem hasDualSlater_and_not_hasPrimalSlater_nonnegOrthant :
    (nonnegOrthant (Fin 2)).HasDualSlater planarCoordZeroProj !₂[1, 1] ∧
      ¬ (nonnegOrthant (Fin 2)).HasPrimalSlater planarCoordZeroProj 0 := by
  refine ⟨hasPrimalSlater_and_hasDualSlater_and_kkt_nonnegOrthant.2.1, ?_⟩
  rintro ⟨x, hx_int, hxA⟩
  have hx0 : 0 < x.ofLp 0 := (mem_interior_nonnegOrthant_iff.mp hx_int) 0
  have hA0 : x.ofLp 0 = 0 := by
    simpa [planarCoordZeroProj_apply] using
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hxA
  linarith
end OrthantWitnesses

end ProperCone
