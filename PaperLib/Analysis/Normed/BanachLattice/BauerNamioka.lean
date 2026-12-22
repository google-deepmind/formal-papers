/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# The Bauer–Namioka Continuous Positive Linear Extension Theorem

This module proves the Bauer–Namioka continuous positive linear extension theorem in three
settings, together with concrete two-dimensional examples on `ℝ × ℝ`:

1. **Locally convex pointed-cone criterion**: on a real locally convex topological vector space `E`
   with a pointed convex cone `C`, a linear functional `φ : F →ₗ[ℝ] ℝ` on a submodule `F` extends
   to a continuous linear functional `Φ : E →L[ℝ] ℝ` nonnegative on `C` if and only if there exists
   a neighborhood `U ∈ 𝓝 (0 : E)` such that `φ` is bounded below on `{y : F | (y : E) ∈ U + C}`.
2. **Preordered seminormed space specialization**: on a preordered real seminormed space `E` with
   positive wedge `{c : E | 0 ≤ c}`, a linear functional `φ : F →ₗ[ℝ] ℝ` extends to a continuous
   positive linear functional `Φ : E →L[ℝ] ℝ` (equivalently `0 ≤ Φ` in `OrderedDual E`) if and
   only if `φ` is bounded below on `{y : F | (y : E) ∈ U + {c : E | 0 ≤ c}}` for some
   `U ∈ 𝓝 (0 : E)`.
3. **Quantitative closed-unit-ball norm bound**: if `0 ≤ M` and `-M ≤ φ y` for all `y : F` with
   `(y : E) ∈ Metric.closedBall 0 1 + C`, then `φ` admits a continuous `C`-nonnegative linear
   extension `Φ : E →L[ℝ] ℝ` with operator norm `‖Φ‖ ≤ M` (and similarly in `OrderedDual E`).
4. **Two-dimensional examples on `ℝ × ℝ`**: quantitative norm-`1` positive extension from the
   diagonal subspace `{(t, t)}`, contrasted with failure of extension on the horizontal axis
   `{(t, 0)}` for `φ (t, 0) = -t`.

## Main results

- `ConvexCone.exists_continuousLinearMap_extension_nonneg_iff`,
  `PointedCone.exists_continuousLinearMap_extension_nonneg_iff`: locally convex Bauer–Namioka
  extension criterion for pointed convex cones.
- `OrderedDual.exists_continuous_positive_linear_extension_iff`,
  `OrderedDual.exists_extension_nonneg_iff_bddBelow_nhds`: neighborhood lower-bound criterion on
  preordered real seminormed spaces.
- `ConvexCone.exists_continuousLinearMap_extension_of_closedBall_bddBelow`,
  `PointedCone.exists_continuousLinearMap_extension_of_closedBall_bddBelow`,
  `OrderedDual.exists_continuous_positive_linear_extension_of_closedBall_bddBelow`,
  `OrderedDual.exists_extension_of_closedBall_bddBelow`: quantitative norm-bounded Bauer–Namioka
  extension theorems.
- `OrderedDual.neg_one_le_fst_on_diag_closedBall_add_nonneg`,
  `OrderedDual.exists_positive_extension_norm_le_one_diag_prod_real`,
  `OrderedDual.not_exists_positive_extension_neg_fst_inl_prod_real`,
  `OrderedDual.not_bddBelow_neg_fst_inl_nhds_add_nonneg_prod_real`: concrete two-dimensional
  examples on `ℝ × ℝ`.

## References

* H. Bauer, *Über die Fortsetzung positiver Linearformen*, Bayer. Akad. Wiss. Math.-Natur. Kl.
  S.-B. (1957), 177–190.
* I. Namioka, *Partially ordered linear topological spaces*, Mem. Amer. Math. Soc. No. 24 (1957).
* [P. Meyer-Nieberg, *Banach lattices*][MeyerNieberg1991] (1991), Universitext, Springer-Verlag,
  Berlin, doi:10.1007/978-3-642-76724-1, ISBN 3-540-54201-9, MR1128093.
* [N. Bourbaki, *Topological vector spaces. Chapters 1–5*][bourbaki1987] (1987), Springer-Verlag,
  Berlin, Ch. II, doi:10.1007/978-3-642-61715-7, ISBN 3-540-13627-4, MR910295.
* [W. Rudin, *Functional analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, Ch. 3,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* Isaac Pesenson, *Exact positive cubature formulas via generalized sampling on combinatorial
  graphs*, arXiv:2307.14610 (2023) (source licensed under CC BY 4.0).

## Tags

Bauer–Namioka theorem, positive linear functional, continuous positive extension,
pointed convex cone, locally convex space, ordered dual, Hahn–Banach
-/

public section

open Filter Metric Set Topology
open scoped Pointwise

/-! ### Locally Convex Bauer–Namioka Criterion for Pointed Convex Cones -/

namespace ConvexCone

section LocallyConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Bauer–Namioka extension theorem (locally convex cone form)**: in a real locally convex
topological vector space `E` with a pointed convex cone `C`, a linear functional `φ : F →ₗ[ℝ] ℝ` on
a submodule `F` extends to a continuous linear functional `Φ : E →L[ℝ] ℝ` nonnegative on `C` if and
only if there exists a neighborhood `U` of `0` in `E` such that `φ` is bounded below on
`{y : F | (y : E) ∈ U + C}`. -/
theorem exists_continuousLinearMap_extension_nonneg_iff
    (C : ConvexCone ℝ E) (hC₀ : C.Pointed) (F : Submodule ℝ E) (φ : F →ₗ[ℝ] ℝ) :
    (∃ Φ : E →L[ℝ] ℝ, (∀ y : F, Φ y = φ y) ∧ ∀ c ∈ C, 0 ≤ Φ c) ↔
      ∃ U ∈ 𝓝 (0 : E), BddBelow (φ '' {y : F | (y : E) ∈ U + (C : Set E)}) := by
  constructor
  · -- Step 1: A `C`-nonnegative extension bounds `φ` below by `-1` on `Φ⁻¹((-1, 1)) + C`.
    rintro ⟨Φ, hΦ_ext, hΦ_pos⟩
    refine ⟨Φ ⁻¹' Ioo (-1 : ℝ) 1,
      Φ.continuous.continuousAt.preimage_mem_nhds
        (by rw [map_zero]; exact Ioo_mem_nhds (by norm_num) (by norm_num)),
      -1, ?_⟩
    rintro _ ⟨y, ⟨u, hu, c, hc, hy_eq⟩, rfl⟩
    have hΦy : Φ y = φ y := hΦ_ext y
    have hsum : Φ y = Φ u + Φ c := by rw [← hy_eq, map_add]
    have hu_lt : -1 < Φ u := hu.1
    have hc_nonneg : 0 ≤ Φ c := hΦ_pos c hc
    linarith
  · -- Step 2: Handle the trivial zero functional separately, else pick `y₀` with `φ y₀ ≠ 0`.
    rintro ⟨U, hU, m, hm⟩
    by_cases hφ0 : φ = 0
    · subst hφ0
      exact ⟨0, fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩
    · have ⟨y₀, hy₀⟩ : ∃ y₀ : F, φ y₀ ≠ 0 := by
        contrapose! hφ0
        ext y
        exact hφ0 y
      -- Step 3: Separate the open convex set `W = V + C` from the affine hyperplane `{φ = -K}`.
      obtain ⟨V, ⟨h0V, hV_open, hV_conv⟩, hVU⟩ :=
        (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp hU
      let K : ℝ := max (-m) 0 + 1
      have hK_pos : 0 < K := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
      have hKm : -K < m := by linarith [le_max_left (-m) 0]
      let W : Set E := V + (C : Set E)
      have hW_open : IsOpen W := hV_open.add_right
      have hW_conv : Convex ℝ W := hV_conv.add C.convex
      have h0W : (0 : E) ∈ W := ⟨0, h0V, 0, hC₀, add_zero 0⟩
      have hW_sub : W ⊆ U + (C : Set E) := add_subset_add_right hVU
      let y₁ : F := ((-K) / φ y₀) • y₀
      have hφy₁ : φ y₁ = -K := by
        dsimp only [y₁]
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy₀]
      let H : Set E := {x : E | ∃ y : F, (y : E) = x ∧ φ y = -K}
      have hH_conv : Convex ℝ H := by
        rintro _ ⟨a, rfl, ha⟩ _ ⟨b, rfl, hb⟩ s t _ _ hst
        refine ⟨s • a + t • b, rfl, ?_⟩
        rw [map_add, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul]
        linear_combination -K * hst
      have hdisj : Disjoint W H := by
        rw [Set.disjoint_left]
        rintro _ hw ⟨y, rfl, hyK⟩
        have hmy : m ≤ φ y := hm ⟨y, hW_sub hw, rfl⟩
        linarith
      obtain ⟨L, u, hLW, hLH⟩ := geometric_hahn_banach_open hW_conv hW_open hH_conv hdisj
      -- Step 4: Normalize the separating functional `L` to extend `φ` and stay nonnegative on `C`.
      have hu_pos : 0 < u := by simpa using hLW 0 h0W
      have hLy₁_pos : 0 < L y₁ := hu_pos.trans_le (hLH y₁ ⟨y₁, rfl, hφy₁⟩)
      have hL_ker : ∀ z : F, φ z = 0 → L z = 0 := fun z hz ↦ by
        by_contra hLz
        let t : ℝ := (u - 1 - L y₁) / L z
        have ht_mem : ((y₁ + t • z : F) : E) ∈ H :=
          ⟨y₁ + t • z, rfl, by rw [map_add, hφy₁, map_smul, hz, smul_zero, add_zero]⟩
        have hle := hLH _ ht_mem
        push_cast [map_add, map_smul] at hle
        rw [smul_eq_mul, div_mul_cancel₀ _ hLz] at hle
        linarith
      have hL_cone : ∀ c ∈ C, L c ≤ 0 := fun c hc ↦ by
        by_contra hLc_pos
        push Not at hLc_pos
        have ht_pos : 0 < u / L c := div_pos hu_pos hLc_pos
        have hmem : (u / L c) • c ∈ W :=
          ⟨0, h0V, (u / L c) • c, C.smul_mem ht_pos hc, zero_add _⟩
        have hlt := hLW _ hmem
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hLc_pos.ne'] at hlt
        exact lt_irrefl u hlt
      refine ⟨((-K) / L y₁) • L, fun y ↦ ?_, fun c hc ↦ ?_⟩
      · have hK_ne : K ≠ 0 := hK_pos.ne'
        have hker : φ (y + (φ y / K) • y₁) = 0 := by
          rw [map_add, map_smul, hφy₁, smul_eq_mul]
          field_simp
          ring
        have hLz := hL_ker (y + (φ y / K) • y₁) hker
        push_cast [map_add, map_smul] at hLz
        rw [smul_eq_mul] at hLz
        have hLy : L y = -(φ y / K) * L y₁ := by linarith
        simp only [smul_apply, smul_eq_mul, hLy]
        have hLy₁_ne : L y₁ ≠ 0 := hLy₁_pos.ne'
        field_simp
      · simp only [smul_apply, smul_eq_mul]
        have hcoeff : (-K) / L y₁ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK_pos.le) hLy₁_pos.le
        exact mul_nonneg_of_nonpos_of_nonpos hcoeff (hL_cone c hc)

end LocallyConvex

/-! ### Quantitative Norm-Bounded Bauer–Namioka Extension for Pointed Cones -/

section QuantitativeNormBound

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Quantitative Bauer–Namioka theorem (pointed convex cone form)**: on a real seminormed space
`E` with a pointed convex cone `C`, if `0 ≤ M` and `-M ≤ φ y` for every `y : F` with
`(y : E) ∈ Metric.closedBall 0 1 + C`, then `φ : F →ₗ[ℝ] ℝ` admits a continuous linear extension
`Φ : E →L[ℝ] ℝ` satisfying `0 ≤ Φ c` for all `c ∈ C` and `‖Φ‖ ≤ M`. -/
theorem exists_continuousLinearMap_extension_of_closedBall_bddBelow
    (C : ConvexCone ℝ E) (hC₀ : C.Pointed) (F : Submodule ℝ E) (φ : F →ₗ[ℝ] ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ y : F, (y : E) ∈ closedBall (0 : E) 1 + (C : Set E) → -M ≤ φ y) :
    ∃ Φ : E →L[ℝ] ℝ, (∀ y : F, Φ y = φ y) ∧ (∀ c ∈ C, 0 ≤ Φ c) ∧ ‖Φ‖ ≤ M := by
  -- Step 1: Define the sublinear Minkowski-cone majorant `p x = M * inf {‖x + c‖ : c ∈ C}`.
  let S : E → Set ℝ := fun x ↦ {r : ℝ | ∃ c ∈ C, r = ‖x + c‖}
  have hS_ne : ∀ x : E, (S x).Nonempty := fun x ↦ ⟨‖x‖, 0, hC₀, by simp⟩
  have hS_bdd : ∀ x : E, BddBelow (S x) := fun x ↦
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
  let p : E → ℝ := fun x ↦ M * sInf (S x)
  have hp_le : ∀ x : E, p x ≤ M * ‖x‖ := fun x ↦
    mul_le_mul_of_nonneg_left (csInf_le (hS_bdd x) ⟨0, hC₀, by simp⟩) hM
  have hp_hom : ∀ t : ℝ, 0 < t → ∀ x : E, p (t • x) = t * p x := fun t ht x ↦ by
    dsimp only [p]
    have hset : S (t • x) = (fun r : ℝ ↦ t * r) '' S x := by
      ext r
      constructor
      · rintro ⟨c, hc, rfl⟩
        refine ⟨‖x + t⁻¹ • c‖, ⟨t⁻¹ • c, C.smul_mem (inv_pos.mpr ht) hc, rfl⟩, ?_⟩
        have h1 : t • x + c = t • (x + t⁻¹ • c) := by simp [smul_add, smul_inv_smul₀ ht.ne']
        dsimp only
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        refine ⟨t • c, C.smul_mem ht hc, ?_⟩
        dsimp only
        rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hinf : sInf (S (t • x)) = t * sInf (S x) := by
      rw [hset]
      exact Real.sInf_smul_of_nonneg ht.le (S x)
    rw [hinf]
    ring
  have hp_add : ∀ x₁ x₂ : E, p (x₁ + x₂) ≤ p x₁ + p x₂ := fun x₁ x₂ ↦ by
    dsimp only [p]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (le_of_forall_pos_le_add fun ε hε ↦ ?_) hM
    obtain ⟨r₁, ⟨c₁, hc₁, rfl⟩, hr₁⟩ :=
      exists_lt_of_csInf_lt (hS_ne x₁) (lt_add_of_pos_right (sInf (S x₁)) (half_pos hε))
    obtain ⟨r₂, ⟨c₂, hc₂, rfl⟩, hr₂⟩ :=
      exists_lt_of_csInf_lt (hS_ne x₂) (lt_add_of_pos_right (sInf (S x₂)) (half_pos hε))
    have hle := csInf_le (hS_bdd (x₁ + x₂)) ⟨c₁ + c₂, C.add_mem hc₁ hc₂, rfl⟩
    have htri : ‖x₁ + x₂ + (c₁ + c₂)‖ ≤ ‖x₁ + c₁‖ + ‖x₂ + c₂‖ := by
      rw [show x₁ + x₂ + (c₁ + c₂) = (x₁ + c₁) + (x₂ + c₂) by abel]
      exact norm_add_le _ _
    linarith
  have hp_neg : ∀ c ∈ C, p (-c) ≤ 0 := fun c hc ↦
    mul_nonpos_of_nonneg_of_nonpos hM (csInf_le (hS_bdd (-c)) ⟨c, hc, by simp⟩)
  -- Step 2: Deduce `φ ≤ p` on `F` by rescaling `-(y + c)` into `closedBall 0 1`.
  have hφ_eps : ∀ (y : F) {c : E}, c ∈ C → ∀ {ε : ℝ}, 0 < ε →
      φ y ≤ M * (‖(y : E) + c‖ + ε) := fun y {c} hc {ε} hε ↦ by
    let s : ℝ := ‖(y : E) + c‖ + ε
    have hs_pos : 0 < s := by positivity
    have hmem : ((-(s⁻¹ • y) : F) : E) ∈ closedBall (0 : E) 1 + (C : Set E) := by
      refine ⟨s⁻¹ • (-(y : E) - c), ?_, s⁻¹ • c, C.smul_mem (inv_pos.mpr hs_pos) hc, ?_⟩
      · rw [mem_closedBall, dist_zero_right, show -(y : E) - c = -((y : E) + c) by abel,
          norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
        exact (inv_mul_le_iff₀ hs_pos).mpr (by dsimp only [s]; linarith)
      · dsimp only
        rw [← smul_add, sub_add_cancel, smul_neg]
        rfl
    have hge := hbdd (-(s⁻¹ • y)) hmem
    rw [map_neg, map_smul, smul_eq_mul] at hge
    have hle_s : s⁻¹ * φ y ≤ M := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle_s hs_pos.le
    rwa [mul_inv_cancel_left₀ hs_pos.ne', mul_comm s M] at hmul
  have hφ_le : ∀ y : F, φ y ≤ p y := fun y ↦ by
    rcases hM.eq_or_lt with rfl | hM_pos
    · simpa [p] using hφ_eps y hC₀ zero_lt_one
    · dsimp only [p]
      rw [← div_le_iff₀' hM_pos]
      refine le_csInf (hS_ne y) ?_
      rintro _ ⟨c, hc, rfl⟩
      rw [div_le_iff₀' hM_pos]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have h := hφ_eps y hc (div_pos hδ hM_pos)
      rwa [mul_add, mul_div_cancel₀ _ hM_pos.ne'] at h
  -- Step 3: Extend via Hahn–Banach and bound `‖Φ‖ ≤ M` and `0 ≤ Φ c`.
  obtain ⟨Φ₀, hΦ_ext, hΦ_le⟩ := exists_extension_of_le_sublinear ⟨F, φ⟩ p hp_hom hp_add hφ_le
  have hbound : ∀ x : E, ‖Φ₀ x‖ ≤ M * ‖x‖ := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hΦ_le x).trans (hp_le x)⟩
    have hneg := (hΦ_le (-x)).trans (hp_le (-x))
    rw [map_neg, norm_neg] at hneg
    linarith
  let Φ : E →L[ℝ] ℝ := Φ₀.mkContinuous M hbound
  refine ⟨Φ, hΦ_ext, fun c hc ↦ ?_, LinearMap.mkContinuous_norm_le Φ₀ hM hbound⟩
  have hle := (hΦ_le (-c)).trans (hp_neg c hc)
  rw [map_neg] at hle
  change 0 ≤ Φ₀ c
  linarith

end QuantitativeNormBound

end ConvexCone

/-! ### `PointedCone` Wrappers -/

namespace PointedCone

/-- **Bauer–Namioka extension theorem (`PointedCone` form)**: in a real locally convex topological
vector space `E` with `C : PointedCone ℝ E`, `φ : F →ₗ[ℝ] ℝ` extends to `Φ : E →L[ℝ] ℝ` nonnegative
on `C` if and only if `φ` is bounded below on `{y : F | (y : E) ∈ U + C}` for some `U ∈ 𝓝 (0 : E)`.
-/
theorem exists_continuousLinearMap_extension_nonneg_iff
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (C : PointedCone ℝ E) (F : Submodule ℝ E) (φ : F →ₗ[ℝ] ℝ) :
    (∃ Φ : E →L[ℝ] ℝ, (∀ y : F, Φ y = φ y) ∧ ∀ c ∈ C, 0 ≤ Φ c) ↔
      ∃ U ∈ 𝓝 (0 : E), BddBelow (φ '' {y : F | (y : E) ∈ U + (C : Set E)}) :=
  ConvexCone.exists_continuousLinearMap_extension_nonneg_iff
    (C : ConvexCone ℝ E) C.pointed_toConvexCone F φ

/-- **Quantitative Bauer–Namioka theorem (`PointedCone` form)**: on a real seminormed space `E` with
`C : PointedCone ℝ E`, if `0 ≤ M` and `-M ≤ φ y` on `F ∩ (Metric.closedBall 0 1 + C)`, then `φ`
admits a continuous `C`-nonnegative linear extension `Φ : E →L[ℝ] ℝ` with `‖Φ‖ ≤ M`. -/
theorem exists_continuousLinearMap_extension_of_closedBall_bddBelow
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : PointedCone ℝ E) (F : Submodule ℝ E) (φ : F →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ y : F, (y : E) ∈ closedBall (0 : E) 1 + (C : Set E) → -M ≤ φ y) :
    ∃ Φ : E →L[ℝ] ℝ, (∀ y : F, Φ y = φ y) ∧ (∀ c ∈ C, 0 ≤ Φ c) ∧ ‖Φ‖ ≤ M :=
  ConvexCone.exists_continuousLinearMap_extension_of_closedBall_bddBelow
    (C : ConvexCone ℝ E) C.pointed_toConvexCone F φ hM hbdd

end PointedCone

/-! ### Preordered Seminormed Space Specializations and `OrderedDual` Forms -/

private def nonnegConvexCone (M : Type*) [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
    [Module ℝ M] [PosSMulMono ℝ M] : ConvexCone ℝ M where
  carrier := {c : M | 0 ≤ c}
  smul_mem' _ hc _ hx := smul_nonneg hc.le hx
  add_mem' _ hx _ hy := add_nonneg hx hy

namespace OrderedDual

section PreorderedSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Preorder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]

/-- **Bauer–Namioka extension theorem for preordered seminormed spaces**: `φ : F →ₗ[ℝ] ℝ` extends
to a continuous positive linear functional `Φ : E →L[ℝ] ℝ` if and only if there exists a
neighborhood `U ∈ 𝓝 (0 : E)` such that `φ` is bounded below on
`{y : F | (y : E) ∈ U + {c : E | 0 ≤ c}}`. -/
theorem exists_continuous_positive_linear_extension_iff (F : Submodule ℝ E) (φ : F →ₗ[ℝ] ℝ) :
    (∃ Φ : E →L[ℝ] ℝ, (∀ y : F, Φ y = φ y) ∧ IsPositiveLinearMap Φ) ↔
      ∃ U ∈ 𝓝 (0 : E), BddBelow (φ '' {y : F | (y : E) ∈ U + {c : E | 0 ≤ c}}) := by
  simpa [isPositiveLinearMap_iff, nonnegConvexCone] using
    ConvexCone.exists_continuousLinearMap_extension_nonneg_iff (nonnegConvexCone E) le_rfl F φ

/-- **Quantitative Bauer–Namioka theorem for preordered seminormed spaces**: if `0 ≤ M` and
`-M ≤ φ y` for all `y : F` with `(y : E) ∈ Metric.closedBall 0 1 + {c : E | 0 ≤ c}`, then `φ`
admits a continuous positive linear extension `Φ : E →L[ℝ] ℝ` with `‖Φ‖ ≤ M`. -/
theorem exists_continuous_positive_linear_extension_of_closedBall_bddBelow
    (F : Submodule ℝ E) (φ : F →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ y : F, (y : E) ∈ closedBall (0 : E) 1 + {c : E | 0 ≤ c} → -M ≤ φ y) :
    ∃ Φ : E →L[ℝ] ℝ, (∀ y : F, Φ y = φ y) ∧ IsPositiveLinearMap Φ ∧ ‖Φ‖ ≤ M := by
  obtain ⟨Φ, hΦ_ext, hΦ_pos, hΦ_norm⟩ :=
    ConvexCone.exists_continuousLinearMap_extension_of_closedBall_bddBelow
      (nonnegConvexCone E) le_rfl F φ hM hbdd
  exact ⟨Φ, hΦ_ext, (isPositiveLinearMap_iff Φ).mpr fun _ hc ↦ hΦ_pos _ hc, hΦ_norm⟩

/-- **`OrderedDual` Bauer–Namioka criterion**: on a preordered real seminormed space `E`, a linear
functional `φ : F →ₗ[ℝ] ℝ` extends to `Φ : OrderedDual E` with `0 ≤ Φ` if and only if there exists
`U ∈ 𝓝 (0 : E)` such that `φ` is bounded below on `{y : F | (y : E) ∈ U + {c : E | 0 ≤ c}}`. -/
theorem exists_extension_nonneg_iff_bddBelow_nhds (F : Submodule ℝ E) (φ : F →ₗ[ℝ] ℝ) :
    (∃ Φ : OrderedDual E, (∀ y : F, ofOrderedDual Φ y = φ y) ∧ 0 ≤ Φ) ↔
      ∃ U ∈ 𝓝 (0 : E), BddBelow (φ '' {y : F | (y : E) ∈ U + {c : E | 0 ≤ c}}) := by
  rw [← exists_continuous_positive_linear_extension_iff]
  exact ⟨fun ⟨Φ, h1, h2⟩ ↦ ⟨ofOrderedDual Φ, h1, fun _ hc ↦ nonneg_iff.mp h2 _ hc⟩,
    fun ⟨Φ, h1, h2⟩ ↦ ⟨toOrderedDual Φ, h1, nonneg_iff.mpr fun _ hc ↦ h2 hc⟩⟩

/-- **`OrderedDual` quantitative Bauer–Namioka theorem**: if `0 ≤ M` and `-M ≤ φ y` for all `y : F`
with `(y : E) ∈ Metric.closedBall 0 1 + {c : E | 0 ≤ c}`, then `φ` extends to `Φ : OrderedDual E`
satisfying `0 ≤ Φ` and `‖Φ‖ ≤ M`. -/
theorem exists_extension_of_closedBall_bddBelow
    (F : Submodule ℝ E) (φ : F →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ y : F, (y : E) ∈ closedBall (0 : E) 1 + {c : E | 0 ≤ c} → -M ≤ φ y) :
    ∃ Φ : OrderedDual E, (∀ y : F, ofOrderedDual Φ y = φ y) ∧ 0 ≤ Φ ∧ ‖Φ‖ ≤ M := by
  obtain ⟨Φ, hΦ_ext, hΦ_pos, hΦ_norm⟩ :=
    exists_continuous_positive_linear_extension_of_closedBall_bddBelow F φ hM hbdd
  exact ⟨toOrderedDual Φ, hΦ_ext, nonneg_iff.mpr fun _ hc ↦ hΦ_pos hc, hΦ_norm⟩

end PreorderedSeminormed

/-! ### Concrete Two-Dimensional Examples on `ℝ × ℝ` -/

section Examples

/-- On the diagonal subspace `{(t, t) | t : ℝ}` of `ℝ × ℝ`, the functional `(t, t) ↦ t` is
bounded below by `-1` on `Metric.closedBall 0 1 + {p : ℝ × ℝ | 0 ≤ p}`. -/
theorem neg_one_le_fst_on_diag_closedBall_add_nonneg
    (y : LinearMap.range (LinearMap.prod (LinearMap.id : ℝ →ₗ[ℝ] ℝ) LinearMap.id))
    (hy : (y : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) 1 + {p : ℝ × ℝ | 0 ≤ p}) :
    (-1 : ℝ) ≤ ((LinearMap.fst ℝ ℝ ℝ).comp (Submodule.subtype _)) y := by
  obtain ⟨u, hu, c, hc, hsum⟩ := hy
  rw [mem_closedBall, dist_zero_right, Prod.norm_def] at hu
  have hu₁ : -1 ≤ u.1 := by
    have habs : |u.1| ≤ 1 := (le_max_left ‖u.1‖ ‖u.2‖).trans hu
    exact (abs_le.mp habs).1
  have hc₁ : 0 ≤ c.1 := hc.1
  have hy₁ : (y : ℝ × ℝ).1 = u.1 + c.1 := congrArg Prod.fst hsum.symm
  change (-1 : ℝ) ≤ (y : ℝ × ℝ).1
  linarith

/-- The linear functional `(t, t) ↦ t` on the diagonal subspace `{(t, t) | t : ℝ}` of `ℝ × ℝ`
admits a continuous positive linear extension `Φ : (ℝ × ℝ) →L[ℝ] ℝ` with `‖Φ‖ ≤ 1`. -/
theorem exists_positive_extension_norm_le_one_diag_prod_real :
    let F : Submodule ℝ (ℝ × ℝ) :=
      LinearMap.range (LinearMap.prod (LinearMap.id : ℝ →ₗ[ℝ] ℝ) LinearMap.id)
    let φ : F →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp F.subtype
    ∃ Φ : (ℝ × ℝ) →L[ℝ] ℝ, (∀ y : F, Φ y = φ y) ∧ IsPositiveLinearMap Φ ∧ ‖Φ‖ ≤ 1 :=
  exists_continuous_positive_linear_extension_of_closedBall_bddBelow _ _ zero_le_one
    neg_one_le_fst_on_diag_closedBall_add_nonneg

/-- On the horizontal axis `F = LinearMap.range (LinearMap.inl ℝ ℝ ℝ)` of `ℝ × ℝ`, the functional
`φ (t, 0) = -t` admits no continuous positive linear extension to `ℝ × ℝ`. -/
theorem not_exists_positive_extension_neg_fst_inl_prod_real :
    let F : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inl ℝ ℝ ℝ)
    let φ : F →ₗ[ℝ] ℝ := -(LinearMap.fst ℝ ℝ ℝ).comp F.subtype
    ¬ ∃ Φ : (ℝ × ℝ) →L[ℝ] ℝ, (∀ y : F, Φ y = φ y) ∧ IsPositiveLinearMap Φ := by
  intro F φ ⟨Φ, hΦ_ext, hΦ_pos⟩
  let e₁ : F := ⟨(1, 0), 1, rfl⟩
  have hnonneg : (0 : ℝ × ℝ) ≤ (1, 0) := ⟨zero_le_one, le_rfl⟩
  have hge : 0 ≤ Φ (1, 0) := hΦ_pos hnonneg
  have heq : Φ (1, 0) = -1 := by simpa [φ, e₁] using hΦ_ext e₁
  linarith

/-- On the horizontal axis `F = LinearMap.range (LinearMap.inl ℝ ℝ ℝ)` of `ℝ × ℝ`, for every
neighborhood `U ∈ 𝓝 (0 : ℝ × ℝ)`, the image of `F ∩ (U + {c : ℝ × ℝ | 0 ≤ c})` under
`φ (t, 0) = -t` is unbounded from below. -/
theorem not_bddBelow_neg_fst_inl_nhds_add_nonneg_prod_real :
    let F : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inl ℝ ℝ ℝ)
    let φ : F →ₗ[ℝ] ℝ := -(LinearMap.fst ℝ ℝ ℝ).comp F.subtype
    ∀ U ∈ 𝓝 (0 : ℝ × ℝ), ¬ BddBelow (φ '' {y : F | (y : ℝ × ℝ) ∈ U + {c : ℝ × ℝ | 0 ≤ c}}) := by
  intro F φ U hU hbdd
  exact not_exists_positive_extension_neg_fst_inl_prod_real
    ((exists_continuous_positive_linear_extension_iff F φ).mpr ⟨U, hU, hbdd⟩)

end Examples

end OrderedDual

end
