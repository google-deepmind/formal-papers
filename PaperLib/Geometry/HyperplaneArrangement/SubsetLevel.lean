/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity

/-!
# Subset Levels and Ehrenborg's Recession-Cone Formula for Open Polyhedra

Formalization of Ehrenborg's notion of the **level** of a subset `X ⊆ E` of a finite-dimensional
real normed vector space `E`—defined as the minimum dimension `ℓ : ℕ` of a linear subspace
`W : Submodule ℝ E` such that `X` lies within a uniform positive metric distance `r > 0` of `W`—
together with its functorial invariance under injective affine maps and its exact recession-cone
characterization for nonempty finite intersections of open half-spaces.

## Main declarations

- **Level bounds and `sInf` attainment**: `HyperplaneArrangement.HasLevelBound`,
  `HyperplaneArrangement.infDist_le_norm_sub`,
  `HyperplaneArrangement.exists_mem_norm_sub_le_of_infDist_le`,
  `HyperplaneArrangement.levelSet`, `HyperplaneArrangement.finrank_mem_levelSet`,
  `HyperplaneArrangement.levelSet_nonempty`, `HyperplaneArrangement.subsetLevel`,
  `HyperplaneArrangement.subsetLevel_mem_levelSet`,
  `HyperplaneArrangement.exists_subspace_hasLevelBound`,
  `HyperplaneArrangement.subsetLevel_le_of_hasLevelBound`,
  `HyperplaneArrangement.subsetLevel_eq_iff`.
- **Structural and functorial properties**: `HyperplaneArrangement.subsetLevel_le_finrank`,
  `HyperplaneArrangement.subsetLevel_mono`, `HyperplaneArrangement.subsetLevel_empty`,
  `HyperplaneArrangement.subsetLevel_singleton`,
  `HyperplaneArrangement.subsetLevel_eq_zero_iff_isBounded`,
  `HyperplaneArrangement.subsetLevel_closure`, `HyperplaneArrangement.subsetLevel_vadd`,
  `HyperplaneArrangement.subsetLevel_image_affineMap_le`,
  `HyperplaneArrangement.subsetLevel_image_of_injective_affineMap`,
  `HyperplaneArrangement.subsetLevel_image_affineEquiv`,
  `HyperplaneArrangement.subsetLevel_image_linearEquiv`.
- **Recession cones and open polyhedra**:
  `HyperplaneArrangement.span_le_of_hasLevelBound_of_ray`,
  `HyperplaneArrangement.finrank_span_le_subsetLevel_of_ray`,
  `HyperplaneArrangement.subsetLevel_eq_finrank_of_isOpen_addCone`,
  `HyperplaneArrangement.openPolyhedron`, `HyperplaneArrangement.polyhedronRecCone`,
  `HyperplaneArrangement.recessionSet_openPolyhedron_eq`,
  `HyperplaneArrangement.subsetLevel_openPolyhedron`.
- **Planar Euclidean witnesses**: `HyperplaneArrangement.subsetLevel_openTriangle_two`,
  `HyperplaneArrangement.subsetLevel_openStrip_two`,
  `HyperplaneArrangement.subsetLevel_openQuadrant_two`,
  `HyperplaneArrangement.subsetLevel_emptyOpenPolyhedron_ne_finrank_recCone`.

## References

* Ningxin Zhang, *Characteristic Polynomials of Deformations of Coxeter Arrangements via levels
  of regions*, arXiv:2411.03756 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace HyperplaneArrangement

/-! ### 1. Subspace distance bounds, `levelSet`, and `subsetLevel` -/

section HasLevelBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `X ⊆ E` has level bound `(W, r)` when `0 < r` and every point `x ∈ X` lies within
metric infimum distance `r` of the `ℝ`-submodule `W`. Because `(0 : E) ∈ W`, the carrier
`(W : Set E)` is unconditionally nonempty, so `Metric.infDist x (W : Set E)` equals the genuine
norm distance `⨅ w ∈ W, ‖x - w‖`. -/
def HasLevelBound (W : Submodule ℝ E) (r : ℝ) (X : Set E) : Prop :=
  0 < r ∧ ∀ x ∈ X, Metric.infDist x (W : Set E) ≤ r

lemma hasLevelBound_def (W : Submodule ℝ E) (r : ℝ) (X : Set E) :
    HasLevelBound W r X ↔ 0 < r ∧ ∀ x ∈ X, Metric.infDist x (W : Set E) ≤ r := Iff.rfl

@[simp, grind =]
theorem hasLevelBound_iff {W : Submodule ℝ E} {r : ℝ} {X : Set E} :
    HasLevelBound W r X ↔ 0 < r ∧ ∀ x ∈ X, Metric.infDist x (W : Set E) ≤ r := Iff.rfl

/-- Positivity of the tubular radius in a `HasLevelBound` witness. -/
theorem HasLevelBound.pos {W : Submodule ℝ E} {r : ℝ} {X : Set E}
    (h : HasLevelBound W r X) : 0 < r := h.1

/-- Pointwise subspace-distance bound extracted from `HasLevelBound`. -/
theorem HasLevelBound.infDist_le {W : Submodule ℝ E} {r : ℝ} {X : Set E}
    (h : HasLevelBound W r X) {x : E} (hx : x ∈ X) : Metric.infDist x (W : Set E) ≤ r :=
  h.2 x hx

/-- The metric infimum distance from `x` to a submodule `W` is bounded above by `‖x - w‖` for
every `w ∈ W`. -/
theorem infDist_le_norm_sub {W : Submodule ℝ E} {x w : E} (hw : w ∈ W) :
    Metric.infDist x (W : Set E) ≤ ‖x - w‖ := by
  simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) hw

/-- If `Metric.infDist x (W : Set E) ≤ r`, then for every `ε > 0` there exists `w ∈ W` with
`‖x - w‖ ≤ r + ε`. -/
theorem exists_mem_norm_sub_le_of_infDist_le {W : Submodule ℝ E} {x : E} {r ε : ℝ}
    (hr : Metric.infDist x (W : Set E) ≤ r) (hε : 0 < ε) :
    ∃ w ∈ W, ‖x - w‖ ≤ r + ε := by
  have hlt : Metric.infDist x (W : Set E) < r + ε := by linarith
  obtain ⟨w, hw, hdist⟩ := (Metric.infDist_lt_iff ⟨0, W.zero_mem⟩).mp hlt
  exact ⟨w, hw, by rw [← dist_eq_norm]; exact hdist.le⟩

/-- For every `x : E` and `ε > 0`, some vector `w ∈ W` comes within `ε` of realizing
`Metric.infDist x (W : Set E)`. -/
theorem exists_mem_norm_sub_le_infDist_add {W : Submodule ℝ E} (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ W, ‖x - w‖ ≤ Metric.infDist x (W : Set E) + ε :=
  exists_mem_norm_sub_le_of_infDist_le le_rfl hε

/-- Pointwise norm-approximation witness from `HasLevelBound W r X`. -/
theorem HasLevelBound.exists_mem_norm_sub_le {W : Submodule ℝ E} {r : ℝ} {X : Set E}
    (h : HasLevelBound W r X) {x : E} (hx : x ∈ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ W, ‖x - w‖ ≤ r + ε :=
  exists_mem_norm_sub_le_of_infDist_le (h.infDist_le hx) hε

/-- Monotonicity of `HasLevelBound` under subset inclusion. -/
theorem HasLevelBound.mono_set {W : Submodule ℝ E} {r : ℝ} {X Y : Set E}
    (h : HasLevelBound W r Y) (hXY : X ⊆ Y) : HasLevelBound W r X :=
  ⟨h.1, fun x hx ↦ h.2 x (hXY hx)⟩

/-- Monotonicity of `HasLevelBound` under enlarging the tubular radius. -/
theorem HasLevelBound.mono_radius {W : Submodule ℝ E} {r r' : ℝ} {X : Set E}
    (h : HasLevelBound W r X) (hr : r ≤ r') : HasLevelBound W r' X :=
  ⟨h.1.trans_le hr, fun x hx ↦ (h.2 x hx).trans hr⟩

/-- Monotonicity of `HasLevelBound` under enlarging the subspace `W`. -/
theorem HasLevelBound.mono_submodule {W₁ W₂ : Submodule ℝ E} {r : ℝ} {X : Set E}
    (h : HasLevelBound W₁ r X) (hW : W₁ ≤ W₂) : HasLevelBound W₂ r X :=
  ⟨h.1, fun x hx ↦
    (Metric.infDist_le_infDist_of_subset hW ⟨0, W₁.zero_mem⟩).trans (h.2 x hx)⟩

/-- Every subset `X ⊆ E` satisfies `HasLevelBound ⊤ r X` for any `r > 0`. -/
theorem hasLevelBound_top {r : ℝ} (hr : 0 < r) (X : Set E) :
    HasLevelBound (⊤ : Submodule ℝ E) r X :=
  ⟨hr, fun x _ ↦ (infDist_le_norm_sub (w := x) Submodule.mem_top).trans (by simp [hr.le])⟩

/-- The empty subset satisfies `HasLevelBound W r ∅` for every submodule `W` and `r > 0`. -/
theorem hasLevelBound_empty (W : Submodule ℝ E) {r : ℝ} (hr : 0 < r) :
    HasLevelBound W r (∅ : Set E) :=
  ⟨hr, fun _ hx ↦ False.elim hx⟩

end HasLevelBound

section SubsetLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of dimensions `ℓ : ℕ` of subspaces `W : Submodule ℝ E` admitting a positive tubular
bound `HasLevelBound W r X` around `X`. -/
def levelSet (X : Set E) : Set ℕ :=
  {ℓ : ℕ | ∃ (W : Submodule ℝ E) (r : ℝ), Module.finrank ℝ W = ℓ ∧ HasLevelBound W r X}

lemma levelSet_def (X : Set E) :
    levelSet X =
      {ℓ : ℕ | ∃ (W : Submodule ℝ E) (r : ℝ), Module.finrank ℝ W = ℓ ∧ HasLevelBound W r X} := by
  rfl

@[simp, grind =]
theorem mem_levelSet_iff {X : Set E} {ℓ : ℕ} :
    ℓ ∈ levelSet X ↔
      ∃ (W : Submodule ℝ E) (r : ℝ), Module.finrank ℝ W = ℓ ∧ HasLevelBound W r X := Iff.rfl

/-- For every subset `X ⊆ E`, `Module.finrank ℝ E` belongs to `levelSet X` (witnessed by `W = ⊤`
and `r = 1`). -/
theorem finrank_mem_levelSet (X : Set E) : Module.finrank ℝ E ∈ levelSet X :=
  ⟨⊤, 1, finrank_top ℝ E, hasLevelBound_top zero_lt_one X⟩

/-- `levelSet X` is unconditionally nonempty for every subset `X ⊆ E`. -/
theorem levelSet_nonempty (X : Set E) : (levelSet X).Nonempty :=
  ⟨Module.finrank ℝ E, finrank_mem_levelSet X⟩

/-- Ehrenborg's **level** of a subset `X ⊆ E`: the smallest dimension `ℓ : ℕ` of a subspace
`W : Submodule ℝ E` for which `HasLevelBound W r X` holds for some `r > 0`. -/
noncomputable def subsetLevel (X : Set E) : ℕ :=
  sInf (levelSet X)

lemma subsetLevel_def (X : Set E) : subsetLevel X = sInf (levelSet X) := by rfl

/-- Because `levelSet X ⊆ ℕ` is nonempty, `subsetLevel X` is attained in `levelSet X`. -/
theorem subsetLevel_mem_levelSet (X : Set E) : subsetLevel X ∈ levelSet X :=
  Nat.sInf_mem (levelSet_nonempty X)

/-- Every subset `X ⊆ E` admits a subspace `W : Submodule ℝ E` of `ℝ`-finrank equal to
`subsetLevel X` and a radius `r > 0` satisfying `HasLevelBound W r X`. -/
theorem exists_subspace_hasLevelBound (X : Set E) :
    ∃ (W : Submodule ℝ E) (r : ℝ), Module.finrank ℝ W = subsetLevel X ∧ HasLevelBound W r X :=
  subsetLevel_mem_levelSet X

/-- Any subspace `W` bounding `X` within a positive distance `r` has `ℝ`-finrank at least
`subsetLevel X`. -/
theorem subsetLevel_le_of_hasLevelBound {W : Submodule ℝ E} {r : ℝ} {X : Set E}
    (h : HasLevelBound W r X) : subsetLevel X ≤ Module.finrank ℝ W :=
  Nat.sInf_le ⟨W, r, rfl, h⟩

/-- Lower-bound characterization of `subsetLevel X`. -/
theorem le_subsetLevel_iff {X : Set E} {k : ℕ} :
    k ≤ subsetLevel X ↔
      ∀ (W : Submodule ℝ E) (r : ℝ), HasLevelBound W r X → k ≤ Module.finrank ℝ W :=
  ⟨fun hk _ _ hW ↦ hk.trans (subsetLevel_le_of_hasLevelBound hW), fun hk ↦ by
    obtain ⟨W, r, hdim, hW⟩ := exists_subspace_hasLevelBound X
    exact hdim ▸ hk W r hW⟩

/-- Upper-bound characterization of `subsetLevel X`. -/
theorem subsetLevel_le_iff {X : Set E} {k : ℕ} :
    subsetLevel X ≤ k ↔
      ∃ (W : Submodule ℝ E) (r : ℝ), Module.finrank ℝ W ≤ k ∧ HasLevelBound W r X :=
  ⟨fun hk ↦ by
    obtain ⟨W, r, hdim, hW⟩ := exists_subspace_hasLevelBound X
    exact ⟨W, r, hdim.le.trans hk, hW⟩,
   fun ⟨_, _, hdim, hW⟩ ↦ (subsetLevel_le_of_hasLevelBound hW).trans hdim⟩

/-- Exact characterization of `subsetLevel X = ℓ` by attainment and minimality. -/
theorem subsetLevel_eq_iff {X : Set E} {ℓ : ℕ} :
    subsetLevel X = ℓ ↔
      (∃ (W : Submodule ℝ E) (r : ℝ), Module.finrank ℝ W = ℓ ∧ HasLevelBound W r X) ∧
        ∀ (W : Submodule ℝ E) (r : ℝ), HasLevelBound W r X → ℓ ≤ Module.finrank ℝ W :=
  ⟨by
    rintro rfl
    exact ⟨exists_subspace_hasLevelBound X, fun _ _ ↦ subsetLevel_le_of_hasLevelBound⟩,
   fun ⟨⟨_, _, hdim, hW⟩, hmin⟩ ↦
    le_antisymm (hdim ▸ subsetLevel_le_of_hasLevelBound hW) (le_subsetLevel_iff.mpr hmin)⟩

/-! ### 2. Structural and functorial properties -/

/-- In a finite-dimensional real normed space `E`, the level of any subset `X ⊆ E` is at most
`Module.finrank ℝ E`. -/
theorem subsetLevel_le_finrank [FiniteDimensional ℝ E] (X : Set E) :
    subsetLevel X ≤ Module.finrank ℝ E := by
  obtain ⟨W, _, hdim, _⟩ := exists_subspace_hasLevelBound X
  exact hdim ▸ Submodule.finrank_le W

/-- Subset inclusion is monotone for `subsetLevel`. -/
theorem subsetLevel_mono {X Y : Set E} (hXY : X ⊆ Y) : subsetLevel X ≤ subsetLevel Y := by
  obtain ⟨W, r, hdim, hY⟩ := exists_subspace_hasLevelBound Y
  exact hdim ▸ subsetLevel_le_of_hasLevelBound (hY.mono_set hXY)

@[simp]
theorem subsetLevel_empty : subsetLevel (∅ : Set E) = 0 := by
  have hle := subsetLevel_le_of_hasLevelBound (hasLevelBound_empty (⊥ : Submodule ℝ E) zero_lt_one)
  rwa [finrank_bot, Nat.le_zero] at hle

/-- Every singleton `{x} ⊆ E` has level `0`. -/
theorem subsetLevel_singleton (x : E) : subsetLevel ({x} : Set E) = 0 := by
  have hbound : HasLevelBound (⊥ : Submodule ℝ E) (‖x‖ + 1) {x} := ⟨by positivity, fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]
    exact (infDist_le_norm_sub (⊥ : Submodule ℝ E).zero_mem).trans (by simp)⟩
  have hle := subsetLevel_le_of_hasLevelBound hbound
  rwa [finrank_bot, Nat.le_zero] at hle

/-- Taking the topological closure preserves `subsetLevel`. -/
theorem subsetLevel_closure (X : Set E) : subsetLevel (closure X) = subsetLevel X := by
  refine le_antisymm ?_ (subsetLevel_mono subset_closure)
  obtain ⟨W, r, hdim, hr, hX⟩ := exists_subspace_hasLevelBound X
  have hclosed : IsClosed {x : E | Metric.infDist x (W : Set E) ≤ r} :=
    isClosed_le (Metric.continuous_infDist_pt (W : Set E)) continuous_const
  exact hdim ▸ subsetLevel_le_of_hasLevelBound ⟨hr, closure_minimal (fun x hx ↦ hX x hx) hclosed⟩

/-- In a finite-dimensional real normed space `E`, `subsetLevel X = 0` if and only if `X` is
metrically bounded. -/
theorem subsetLevel_eq_zero_iff_isBounded [FiniteDimensional ℝ E] {X : Set E} :
    subsetLevel X = 0 ↔ Bornology.IsBounded X := by
  constructor
  · intro h0
    obtain ⟨W, r, hdim, _, hdist⟩ := exists_subspace_hasLevelBound X
    have hW : W = ⊥ := Submodule.finrank_eq_zero.mp (h0 ▸ hdim)
    rw [hW] at hdist
    have hbot : ((⊥ : Submodule ℝ E) : Set E) = {0} := by ext z; simp
    refine isBounded_iff_forall_norm_le.mpr ⟨r, fun x hx ↦ ?_⟩
    have hx' := hdist x hx
    rwa [hbot, Metric.infDist_singleton, dist_zero_right] at hx'
  · intro hX
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hX
    have hbound : HasLevelBound (⊥ : Submodule ℝ E) (max R 0 + 1) X :=
      ⟨by positivity, fun x hx ↦ (infDist_le_norm_sub (⊥ : Submodule ℝ E).zero_mem).trans
        (by simpa using (hR x hx).trans (by linarith [le_max_left R 0]))⟩
    have hle := subsetLevel_le_of_hasLevelBound hbound
    rwa [finrank_bot, Nat.le_zero] at hle

/-- Translation by any vector `v : E` preserves `subsetLevel`. -/
theorem subsetLevel_vadd (v : E) (X : Set E) :
    subsetLevel ((v + ·) '' X) = subsetLevel X := by
  have hle : ∀ (u : E) (S : Set E), subsetLevel ((u + ·) '' S) ≤ subsetLevel S := fun u S ↦ by
    obtain ⟨W, r, hdim, hr, hS⟩ := exists_subspace_hasLevelBound S
    refine hdim ▸ subsetLevel_le_of_hasLevelBound (r := r + 1 + ‖u‖) ⟨by positivity, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hxw⟩ := exists_mem_norm_sub_le_of_infDist_le (hS x hx) zero_lt_one
    calc Metric.infDist (u + x) (W : Set E)
        ≤ ‖u + x - w‖ := infDist_le_norm_sub hw
      _ = ‖u + (x - w)‖ := by abel_nf
      _ ≤ ‖u‖ + ‖x - w‖ := norm_add_le u (x - w)
      _ ≤ r + 1 + ‖u‖ := by linarith
  refine le_antisymm (hle v X) ?_
  have himg : (-v + ·) '' ((v + ·) '' X) = X := by ext x; simp
  calc subsetLevel X = subsetLevel ((-v + ·) '' ((v + ·) '' X)) := by rw [himg]
    _ ≤ subsetLevel ((v + ·) '' X) := hle (-v) ((v + ·) '' X)

end SubsetLevel

section AffineFunctoriality

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Applying any affine map `f : E₁ →ᵃ[ℝ] E₂` from a finite-dimensional real normed space `E₁`
does not increase `subsetLevel`. -/
theorem subsetLevel_image_affineMap_le (f : E₁ →ᵃ[ℝ] E₂) (X : Set E₁) :
    subsetLevel (f '' X) ≤ subsetLevel X := by
  obtain ⟨W, r, hdim, hr, hX⟩ := exists_subspace_hasLevelBound X
  let L : E₁ →L[ℝ] E₂ := f.linear.toContinuousLinearMap
  let r' : ℝ := ‖f 0‖ + ‖L‖ * (r + 1) + 1
  have hbound : HasLevelBound (W.map f.linear) r' (f '' X) := by
    refine ⟨by positivity, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hxw⟩ := exists_mem_norm_sub_le_of_infDist_le (hX x hx) zero_lt_one
    have hfx : f x = f.linear x + f 0 :=
      eq_add_of_sub_eq (by simpa [vsub_eq_sub] using (f.linear_apply_vsub x (0 : E₁)).symm)
    have hdiff : f x - f.linear w = f 0 + L (x - w) := by
      change f x - f.linear w = f 0 + f.linear (x - w)
      rw [hfx, map_sub]; abel
    calc Metric.infDist (f x) ((W.map f.linear : Submodule ℝ E₂) : Set E₂)
        ≤ ‖f x - f.linear w‖ := infDist_le_norm_sub (Submodule.mem_map_of_mem hw)
      _ = ‖f 0 + L (x - w)‖ := by rw [hdiff]
      _ ≤ ‖f 0‖ + ‖L (x - w)‖ := norm_add_le _ _
      _ ≤ ‖f 0‖ + ‖L‖ * ‖x - w‖ := by linarith [L.le_opNorm (x - w)]
      _ ≤ ‖f 0‖ + ‖L‖ * (r + 1) := by gcongr
      _ ≤ r' := by linarith
  calc subsetLevel (f '' X)
      ≤ Module.finrank ℝ (W.map f.linear) := subsetLevel_le_of_hasLevelBound hbound
    _ ≤ Module.finrank ℝ W := Submodule.finrank_map_le f.linear W
    _ = subsetLevel X := hdim

/-- Applying any linear map `f : E₁ →ₗ[ℝ] E₂` from a finite-dimensional real normed space `E₁`
does not increase `subsetLevel`. -/
theorem subsetLevel_image_linearMap_le (f : E₁ →ₗ[ℝ] E₂) (X : Set E₁) :
    subsetLevel (f '' X) ≤ subsetLevel X :=
  subsetLevel_image_affineMap_le f.toAffineMap X

/-- Any injective affine map `f : E₁ →ᵃ[ℝ] E₂` between finite-dimensional real normed spaces
preserves `subsetLevel`. -/
theorem subsetLevel_image_of_injective_affineMap [FiniteDimensional ℝ E₂]
    {f : E₁ →ᵃ[ℝ] E₂} (hf : Function.Injective f) (X : Set E₁) :
    subsetLevel (f '' X) = subsetLevel X := by
  refine le_antisymm (subsetLevel_image_affineMap_le f X) ?_
  have hlin_inj : LinearMap.ker f.linear = ⊥ :=
    LinearMap.ker_eq_bot.mpr (f.linear_injective_iff.mpr hf)
  obtain ⟨P, hP⟩ := f.linear.exists_leftInverse_of_injective hlin_inj
  let g : E₂ →ᵃ[ℝ] E₁ := (AffineMap.const ℝ E₂ (-P (f 0))) + P.toAffineMap
  have hgf : ∀ x : E₁, g (f x) = x := fun x ↦ by
    have hfx : f x = f.linear x + f 0 :=
      eq_add_of_sub_eq (by simpa [vsub_eq_sub] using (f.linear_apply_vsub x (0 : E₁)).symm)
    have hPx : P (f.linear x) = x := LinearMap.congr_fun hP x
    change -P (f 0) + P (f x) = x
    rw [hfx, map_add, hPx]; abel
  have hcomp : g ∘ f = id := funext hgf
  have himg : g '' (f '' X) = X := by rw [← Set.image_comp, hcomp, Set.image_id]
  calc subsetLevel X = subsetLevel (g '' (f '' X)) := by rw [himg]
    _ ≤ subsetLevel (f '' X) := subsetLevel_image_affineMap_le g (f '' X)

/-- Any injective linear map `f : E₁ →ₗ[ℝ] E₂` between finite-dimensional real normed spaces
preserves `subsetLevel`. -/
theorem subsetLevel_image_of_injective_linearMap [FiniteDimensional ℝ E₂]
    {f : E₁ →ₗ[ℝ] E₂} (hf : Function.Injective f) (X : Set E₁) :
    subsetLevel (f '' X) = subsetLevel X :=
  subsetLevel_image_of_injective_affineMap (f := f.toAffineMap) hf X

@[simp]
theorem subsetLevel_image_affineEquiv [FiniteDimensional ℝ E₂]
    (e : E₁ ≃ᵃ[ℝ] E₂) (X : Set E₁) :
    subsetLevel (e '' X) = subsetLevel X :=
  subsetLevel_image_of_injective_affineMap (f := e.toAffineMap) e.injective X

@[simp]
theorem subsetLevel_image_linearEquiv [FiniteDimensional ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) (X : Set E₁) :
    subsetLevel (e '' X) = subsetLevel X :=
  subsetLevel_image_of_injective_linearMap (f := e.toLinearMap) e.injective X

end AffineFunctoriality

/-! ### 3. Recession rays, open cones, and Ehrenborg's open polyhedron level theorem -/

section RecessionAndPolyhedron

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `HasLevelBound W r X` holds in a finite-dimensional real normed space `E` and `X` contains
all rays `x₀ + t • v` (`t ≥ 0`) from `x₀ : E` along directions `v ∈ C`, then
`Submodule.span ℝ C ≤ W`. -/
theorem span_le_of_hasLevelBound_of_ray [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} {r : ℝ} {X C : Set E} {x₀ : E}
    (hW : HasLevelBound W r X)
    (hray : ∀ v ∈ C, ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ X) :
    Submodule.span ℝ C ≤ W := by
  rw [Submodule.span_le]
  intro v hv
  rw [W.isClosed_of_finiteDimensional.mem_iff_infDist_zero ⟨0, W.zero_mem⟩]
  refine le_antisymm ?_ Metric.infDist_nonneg
  by_contra hpos
  push Not at hpos
  have hr : 0 < r := hW.pos
  let t : ℝ := (r + 1 + ‖x₀‖ + 1) / Metric.infDist v (W : Set E)
  have ht : 0 < t := by positivity
  obtain ⟨w, hw, hxw⟩ :=
    exists_mem_norm_sub_le_of_infDist_le (hW.infDist_le (hray v hv t ht.le)) zero_lt_one
  have hdiff : v - t⁻¹ • w = t⁻¹ • ((x₀ + t • v - w) - x₀) := by
    rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ ht.ne']; abel
  have hbound : Metric.infDist v (W : Set E) ≤ (r + 1 + ‖x₀‖) / t :=
    calc Metric.infDist v (W : Set E)
        ≤ ‖v - t⁻¹ • w‖ := infDist_le_norm_sub (W.smul_mem t⁻¹ hw)
      _ = ‖t⁻¹ • ((x₀ + t • v - w) - x₀)‖ := by rw [hdiff]
      _ = t⁻¹ * ‖(x₀ + t • v - w) - x₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      _ ≤ t⁻¹ * (‖x₀ + t • v - w‖ + ‖x₀‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ t⁻¹ * (r + 1 + ‖x₀‖) := by gcongr
      _ = (r + 1 + ‖x₀‖) / t := by ring
  have hquot : (r + 1 + ‖x₀‖) / t < Metric.infDist v (W : Set E) := by
    rw [div_lt_iff₀ ht]
    have hdef : Metric.infDist v (W : Set E) * t = r + 1 + ‖x₀‖ + 1 :=
      mul_div_cancel₀ _ hpos.ne'
    linarith
  linarith

/-- General ray lower bound: if `x₀ + t • v ∈ X` for all `v ∈ C` and `t ≥ 0`, then
`Module.finrank ℝ (Submodule.span ℝ C) ≤ subsetLevel X`. -/
theorem finrank_span_le_subsetLevel_of_ray [FiniteDimensional ℝ E]
    {X C : Set E} {x₀ : E}
    (hray : ∀ v ∈ C, ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ X) :
    Module.finrank ℝ (Submodule.span ℝ C) ≤ subsetLevel X := by
  obtain ⟨W, _, hdim, hW⟩ := exists_subspace_hasLevelBound X
  exact hdim ▸ Submodule.finrank_mono (span_le_of_hasLevelBound_of_ray hW hray)

/-- Every nonempty open subset `X ⊆ E` closed under nonnegative ray translations `x + t • y`
(`x, y ∈ X`, `t ≥ 0`) has full level `Module.finrank ℝ E`. -/
theorem subsetLevel_eq_finrank_of_isOpen_addCone [FiniteDimensional ℝ E]
    {X : Set E} (hne : X.Nonempty) (hop : IsOpen X)
    (hcone : ∀ x ∈ X, ∀ y ∈ X, ∀ t : ℝ, 0 ≤ t → x + t • y ∈ X) :
    subsetLevel X = Module.finrank ℝ E := by
  refine le_antisymm (subsetLevel_le_finrank X) ?_
  obtain ⟨x₀, hx₀⟩ := hne
  have hspan : Submodule.span ℝ X = ⊤ := Submodule.eq_top_iff'.mpr fun v ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop x₀ hx₀
    let δ : ℝ := ε / (2 * (‖v‖ + 1))
    have hδ : 0 < δ := by positivity
    have hmem : x₀ + δ • v ∈ X := hball <| by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ.le]
      have hmul : δ * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
      nlinarith [norm_nonneg v]
    have hδv : δ • v ∈ Submodule.span ℝ X := by
      simpa using (Submodule.span ℝ X).sub_mem (Submodule.subset_span hmem)
        (Submodule.subset_span hx₀)
    simpa [inv_smul_smul₀ hδ.ne'] using (Submodule.span ℝ X).smul_mem δ⁻¹ hδv
  have hle := finrank_span_le_subsetLevel_of_ray (hcone x₀ hx₀)
  rwa [hspan, finrank_top] at hle

/-- The open polyhedron cut out by an indexed family of strict linear inequalities `d i < g i x`. -/
def openPolyhedron (g : ι → (E →ₗ[ℝ] ℝ)) (d : ι → ℝ) : Set E :=
  {x : E | ∀ i, d i < g i x}

lemma openPolyhedron_def (g : ι → (E →ₗ[ℝ] ℝ)) (d : ι → ℝ) :
    openPolyhedron g d = {x : E | ∀ i, d i < g i x} := by rfl

@[simp, grind =]
theorem mem_openPolyhedron_iff {g : ι → (E →ₗ[ℝ] ℝ)} {d : ι → ℝ} {x : E} :
    x ∈ openPolyhedron g d ↔ ∀ i, d i < g i x := Iff.rfl

/-- The recession cone `{v : E | ∀ i, 0 ≤ g i v}` associated with linear forms
`g : ι → E →ₗ[ℝ] ℝ`. -/
def polyhedronRecCone (g : ι → (E →ₗ[ℝ] ℝ)) : Set E :=
  {v : E | ∀ i, 0 ≤ g i v}

lemma polyhedronRecCone_def (g : ι → (E →ₗ[ℝ] ℝ)) :
    polyhedronRecCone g = {v : E | ∀ i, 0 ≤ g i v} := by rfl

@[simp, grind =]
theorem mem_polyhedronRecCone_iff {g : ι → (E →ₗ[ℝ] ℝ)} {v : E} :
    v ∈ polyhedronRecCone g ↔ ∀ i, 0 ≤ g i v := Iff.rfl

theorem zero_mem_polyhedronRecCone (g : ι → (E →ₗ[ℝ] ℝ)) :
    (0 : E) ∈ polyhedronRecCone g := by simp

/-- `polyhedronRecCone g` is closed under vector addition. -/
theorem add_mem_polyhedronRecCone {g : ι → (E →ₗ[ℝ] ℝ)} {u v : E}
    (hu : u ∈ polyhedronRecCone g) (hv : v ∈ polyhedronRecCone g) :
    u + v ∈ polyhedronRecCone g :=
  fun i ↦ by rw [map_add]; exact add_nonneg (hu i) (hv i)

/-- `polyhedronRecCone g` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_polyhedronRecCone {g : ι → (E →ₗ[ℝ] ℝ)} {v : E} {t : ℝ}
    (ht : 0 ≤ t) (hv : v ∈ polyhedronRecCone g) :
    t • v ∈ polyhedronRecCone g :=
  fun i ↦ by rw [map_smul, smul_eq_mul]; exact mul_nonneg ht (hv i)

private lemma sum_mem_polyhedronRecCone {α : Type*} (g : ι → (E →ₗ[ℝ] ℝ))
    (s : Finset α) (f : α → E) (hf : ∀ a ∈ s, f a ∈ polyhedronRecCone g) :
    (∑ a ∈ s, f a) ∈ polyhedronRecCone g :=
  fun i ↦ by rw [map_sum]; exact Finset.sum_nonneg fun a ha ↦ hf a ha i

/-- Translating any point of `openPolyhedron g d` along `t • v` (`t ≥ 0`) with
`v ∈ polyhedronRecCone g` stays inside `openPolyhedron g d`. -/
theorem add_smul_mem_openPolyhedron {g : ι → (E →ₗ[ℝ] ℝ)} {d : ι → ℝ}
    {x v : E} {t : ℝ} (hx : x ∈ openPolyhedron g d) (hv : v ∈ polyhedronRecCone g)
    (ht : 0 ≤ t) : x + t • v ∈ openPolyhedron g d :=
  fun i ↦ by rw [map_add, map_smul, smul_eq_mul]; linarith [hx i, mul_nonneg ht (hv i)]

/-- For any nonempty `openPolyhedron g d`, its set of recession directions coincides with
`polyhedronRecCone g`. -/
theorem recessionSet_openPolyhedron_eq {g : ι → (E →ₗ[ℝ] ℝ)} {d : ι → ℝ}
    (hne : (openPolyhedron g d).Nonempty) :
    {v : E | ∀ x ∈ openPolyhedron g d, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ openPolyhedron g d} =
      polyhedronRecCone g := by
  obtain ⟨x₀, hx₀⟩ := hne
  ext v
  simp only [Set.mem_ofPred_eq, mem_polyhedronRecCone_iff]
  refine ⟨fun hv i ↦ ?_, fun hv x hx t ht ↦ add_smul_mem_openPolyhedron hx hv ht⟩
  by_contra hneg
  push Not at hneg
  have hpos_num : 0 < g i x₀ - d i := sub_pos.mpr (hx₀ i)
  have hpos_den : 0 < -g i v := neg_pos.mpr hneg
  let t : ℝ := (g i x₀ - d i) / (-g i v) + 1
  have ht : 0 < t := by positivity
  have hmem := hv x₀ hx₀ t ht.le i
  rw [map_add, map_smul, smul_eq_mul] at hmem
  have hmul : t * (-g i v) = (g i x₀ - d i) + (-g i v) := by
    dsimp [t]; rw [add_mul, div_mul_cancel₀ _ hpos_den.ne', one_mul]
  linarith

/-- Lower bound in Ehrenborg's open polyhedron level theorem (valid for arbitrary index types `ι`
whenever `openPolyhedron g d` is nonempty). -/
theorem le_subsetLevel_openPolyhedron [FiniteDimensional ℝ E]
    (g : ι → (E →ₗ[ℝ] ℝ)) (d : ι → ℝ) (hne : (openPolyhedron g d).Nonempty) :
    Module.finrank ℝ (Submodule.span ℝ (polyhedronRecCone g)) ≤
      subsetLevel (openPolyhedron g d) := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact finrank_span_le_subsetLevel_of_ray fun _ hv _ ht ↦ add_smul_mem_openPolyhedron hx₀ hv ht

private lemma mem_span_polyhedronRecCone_of_forall_zero [Finite ι]
    (g : ι → (E →ₗ[ℝ] ℝ)) {u : E}
    (hu : ∀ i : ι, (∀ v ∈ polyhedronRecCone g, g i v = 0) → 0 ≤ g i u) :
    u ∈ Submodule.span ℝ (polyhedronRecCone g) := by
  classical
  have := Fintype.ofFinite ι
  let C : Set E := polyhedronRecCone g
  let W : Submodule ℝ E := Submodule.span ℝ C
  let I₀ : Finset ι := Finset.univ.filter fun i ↦ ∀ v ∈ C, g i v = 0
  let vDir : ι → E := fun i ↦ if h : ∃ v ∈ C, 0 < g i v then Classical.choose h else 0
  have hvDir_mem : ∀ i, vDir i ∈ C := fun i ↦ by
    dsimp [vDir]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact zero_mem_polyhedronRecCone g
  let vStar : E := ∑ i : ι, vDir i
  have hvStar_mem : vStar ∈ C := sum_mem_polyhedronRecCone g Finset.univ vDir fun i _ ↦ hvDir_mem i
  have hvStar_pos : ∀ i, i ∉ I₀ → 0 < g i vStar := fun i hi ↦ by
    simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    push Not at hi
    obtain ⟨v, hvC, hgv_ne⟩ := hi
    have hchoose : 0 < g i (vDir i) := by
      dsimp [vDir]
      split_ifs with hex
      · exact (Classical.choose_spec hex).2
      · exact False.elim (hex ⟨v, hvC, lt_of_le_of_ne (hvC i) hgv_ne.symm⟩)
    refine hchoose.trans_le ?_
    dsimp [vStar]; rw [map_sum]
    exact Finset.single_le_sum (fun j _ ↦ hvDir_mem j i) (Finset.mem_univ i)
  let term : ι → ℝ := fun j ↦ if j ∈ I₀ then 0 else |g j u| / g j vStar
  have hterm_nonneg : ∀ j : ι, 0 ≤ term j := fun j ↦ by
    dsimp [term]
    split_ifs with hj
    · exact le_rfl
    · exact div_nonneg (abs_nonneg _) (hvStar_pos j hj).le
  let t : ℝ := ∑ j : ι, term j
  have hut_mem : u + t • vStar ∈ C := fun i ↦ by
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hi : i ∈ I₀
    · rw [(Finset.mem_filter.mp hi).2 vStar hvStar_mem, mul_zero, add_zero]
      exact hu i (Finset.mem_filter.mp hi).2
    · have heq : term i = |g i u| / g i vStar := by dsimp [term]; split_ifs; rfl
      have hle_t : |g i u| / g i vStar ≤ t :=
        heq ▸ Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ i)
      have hmul : |g i u| ≤ t * g i vStar := (div_le_iff₀ (hvStar_pos i hi)).mp hle_t
      linarith [neg_abs_le (g i u)]
  simpa using W.sub_mem (Submodule.subset_span hut_mem)
    (W.smul_mem t (Submodule.subset_span hvStar_mem))

/-- Upper bound in Ehrenborg's open polyhedron level theorem (valid unconditionally for finite
families `g : ι → E →ₗ[ℝ] ℝ`, even when `openPolyhedron g d` is empty). -/
theorem subsetLevel_openPolyhedron_le [FiniteDimensional ℝ E] [Finite ι]
    (g : ι → (E →ₗ[ℝ] ℝ)) (d : ι → ℝ) :
    subsetLevel (openPolyhedron g d) ≤
      Module.finrank ℝ (Submodule.span ℝ (polyhedronRecCone g)) := by
  classical
  have := Fintype.ofFinite ι
  let C : Set E := polyhedronRecCone g
  let W : Submodule ℝ E := Submodule.span ℝ C
  let I₀ : Finset ι := Finset.univ.filter fun i ↦ ∀ v ∈ C, g i v = 0
  have hmemW_of_nonneg_I₀ : ∀ u : E, (∀ i ∈ I₀, 0 ≤ g i u) → u ∈ W := fun u hu ↦
    mem_span_polyhedronRecCone_of_forall_zero g fun i hi ↦
      hu i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hvanishW : ∀ i ∈ I₀, ∀ w ∈ W, g i w = 0 := fun i hi w hw ↦ by
    have hle : W ≤ LinearMap.ker (g i) :=
      Submodule.span_le.mpr fun v hv ↦ (Finset.mem_filter.mp hi).2 v hv
    exact hle hw
  obtain ⟨U, hWU⟩ := W.exists_isCompl
  by_cases hU0 : ∀ u : U, u = 0
  · refine subsetLevel_le_of_hasLevelBound (r := 1) ⟨zero_lt_one, fun x _ ↦ ?_⟩
    obtain ⟨w, hw, u, hu, rfl⟩ :=
      Submodule.mem_sup.mp (by rw [hWU.codisjoint.eq_top]; trivial : x ∈ W ⊔ U)
    have hu0 : u = 0 := congrArg Subtype.val (hU0 ⟨u, hu⟩)
    rw [hu0, add_zero]
    exact (infDist_le_norm_sub hw).trans (by simp)
  · push Not at hU0
    obtain ⟨u₀, hu₀⟩ := hU0
    have hnotW : ∀ u : U, u ≠ 0 → (u : E) ∉ W := fun u hu hmem ↦ hu <| Subtype.ext <| by
      have hbot : (u : E) ∈ W ⊓ U := ⟨hmem, u.property⟩
      rwa [hWU.disjoint.eq_bot, Submodule.mem_bot] at hbot
    have hI₀_ne : I₀.Nonempty := by
      by_contra hI₀_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hI₀_empty
      exact hnotW u₀ hu₀ (hmemW_of_nonneg_I₀ u₀ fun i hi ↦ by simp [hI₀_empty] at hi)
    let S : Set U := Metric.sphere (0 : U) 1
    have hS_ne : S.Nonempty := ⟨‖u₀‖⁻¹ • u₀, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u₀)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]⟩
    let Φ : U → ℝ := fun u ↦ I₀.sup' hI₀_ne fun i ↦ -g i (u : E)
    have hΦ_cont : Continuous Φ := Continuous.finset_sup'_apply hI₀_ne fun i _ ↦
      (((g i).comp U.subtype).continuous_of_finiteDimensional).neg
    obtain ⟨uMin, huMinS, huMin⟩ :=
      (isCompact_sphere (0 : U) 1).exists_isMinOn hS_ne hΦ_cont.continuousOn
    let δ : ℝ := Φ uMin
    have huMin_ne : uMin ≠ 0 := fun h0 ↦ by simp [h0] at huMinS
    have hδ_pos : 0 < δ := by
      have hex_neg : ∃ i ∈ I₀, g i (uMin : E) < 0 := by
        by_contra hall; push Not at hall
        exact hnotW uMin huMin_ne (hmemW_of_nonneg_I₀ uMin hall)
      obtain ⟨i, hi, hneg⟩ := hex_neg
      exact (neg_pos.mpr hneg).trans_le (Finset.le_sup' (fun j ↦ -g j (uMin : E)) hi)
    let M : ℝ := ∑ j : ι, |d j|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg (d j)
    let r : ℝ := M / δ + 1
    refine subsetLevel_le_of_hasLevelBound (r := r) ⟨by positivity, fun x hx ↦ ?_⟩
    obtain ⟨w, hw, u, hu, rfl⟩ :=
      Submodule.mem_sup.mp (by rw [hWU.codisjoint.eq_top]; trivial : x ∈ W ⊔ U)
    by_cases hu0 : u = 0
    · rw [hu0, add_zero]
      exact (infDist_le_norm_sub hw).trans (by simp only [sub_self, norm_zero]; positivity)
    · let uSub : U := ⟨u, hu⟩
      have huSub_pos : 0 < ‖uSub‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mp hu0)
      let uHat : U := ‖uSub‖⁻¹ • uSub
      have huHatS : uHat ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr huSub_pos.le), inv_mul_cancel₀ huSub_pos.ne']
      obtain ⟨i, hi, hi_eq⟩ := Finset.exists_mem_eq_sup' hI₀_ne fun j ↦ -g j (uHat : E)
      have hscale : -g i (uHat : E) = ‖uSub‖⁻¹ * (-g i u) := by
        change -g i (‖uSub‖⁻¹ • u) = ‖uSub‖⁻¹ * (-g i u)
        rw [map_smul, smul_eq_mul]; ring
      have hδ_norm : δ * ‖u‖ ≤ -g i u :=
        (le_inv_mul_iff₀' huSub_pos).mp
          ((isMinOn_iff.mp huMin uHat huHatS).trans (hi_eq.trans hscale).le)
      have hg_x : d i < g i u := by
        have hx_i := hx i
        rwa [map_add, hvanishW i hi w hw, zero_add] at hx_i
      have hdi_le : -d i ≤ M :=
        (neg_le_abs (d i)).trans
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (d j)) (Finset.mem_univ i))
      have hu_le : ‖u‖ ≤ r := by
        have hdiv : ‖u‖ ≤ M / δ := (le_div_iff₀' hδ_pos).mpr (by linarith)
        dsimp [r]; linarith
      exact (infDist_le_norm_sub hw).trans (by simpa using hu_le)

/-- **Ehrenborg's Open Polyhedron Level Theorem**: for any nonempty finite intersection
`openPolyhedron g d` of open half-spaces in a finite-dimensional real normed space `E`,
`subsetLevel (openPolyhedron g d)` equals the `ℝ`-finrank of the linear span of its recession cone
`polyhedronRecCone g`. -/
theorem subsetLevel_openPolyhedron [FiniteDimensional ℝ E] [Finite ι]
    (g : ι → (E →ₗ[ℝ] ℝ)) (d : ι → ℝ) (hne : (openPolyhedron g d).Nonempty) :
    subsetLevel (openPolyhedron g d) =
      Module.finrank ℝ (Submodule.span ℝ (polyhedronRecCone g)) :=
  le_antisymm (subsetLevel_openPolyhedron_le g d) (le_subsetLevel_openPolyhedron g d hne)

end RecessionAndPolyhedron

/-! ### 4. Concrete witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- The bounded open triangle `{x : ℝ² | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}` in
`EuclideanSpace ℝ (Fin 2)` has `subsetLevel` equal to `0`. -/
theorem subsetLevel_openTriangle_two :
    subsetLevel
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1} = 0 := by
  rw [subsetLevel_eq_zero_iff_isBounded, isBounded_iff_forall_norm_le]
  refine ⟨2, fun x ⟨hx0, hx1, hsum⟩ ↦ ?_⟩
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith
  nlinarith [norm_nonneg x]

/-- The unbounded open strip `{x : ℝ² | 0 < x 0 ∧ x 0 < 1}` in `EuclideanSpace ℝ (Fin 2)` has
`subsetLevel` equal to `1`. -/
theorem subsetLevel_openStrip_two :
    subsetLevel {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1} = 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ x 0 < 1}
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h1 : e₁ 1 = 0 := by simp [h]
    simp [e₁] at h1
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  have hdimW : Module.finrank ℝ W = 1 := finrank_span_singleton he₁_ne
  refine le_antisymm ?_ ?_
  · have hbound : HasLevelBound W 1 S := ⟨zero_lt_one, fun x hx ↦ by
      have hw : (x 1) • e₁ ∈ W := W.smul_mem (x 1) (Submodule.subset_span rfl)
      have hsq : ‖x - (x 1) • e₁‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have h0 : (x - (x 1) • e₁) 0 = x 0 := by simp [e₁]
        have h1 : (x - (x 1) • e₁) 1 = 0 := by simp [e₁]
        rw [h0, h1]; nlinarith [hx.1, hx.2]
      exact (infDist_le_norm_sub hw).trans (by nlinarith [norm_nonneg (x - (x 1) • e₁)])⟩
    change subsetLevel S ≤ 1
    rw [← hdimW]; exact subsetLevel_le_of_hasLevelBound hbound
  · let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
    have hray : ∀ v ∈ ({e₁} : Set (EuclideanSpace ℝ (Fin 2))), ∀ t : ℝ, 0 ≤ t →
        x₀ + t • v ∈ S := by
      rintro v hv t _
      rcases Set.mem_singleton_iff.mp hv with rfl
      simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        x₀, e₁, Matrix.cons_val_zero]
      norm_num
    change 1 ≤ subsetLevel S
    rw [← hdimW]; exact finrank_span_le_subsetLevel_of_ray hray

/-- The open positive quadrant `{x : ℝ² | 0 < x 0 ∧ 0 < x 1}` in `EuclideanSpace ℝ (Fin 2)` has
`subsetLevel` equal to `2`. -/
theorem subsetLevel_openQuadrant_two :
    subsetLevel {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1} = 2 := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 0 < x 1}
  have hne : Q.Nonempty := ⟨!₂[1, 1], by simp [Q]⟩
  have hop : IsOpen Q :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
  have hcone : ∀ x ∈ Q, ∀ y ∈ Q, ∀ t : ℝ, 0 ≤ t → x + t • y ∈ Q := fun x hx y hy t ht ↦
    ⟨by change 0 < x 0 + t * y 0; nlinarith [hx.1, hy.1],
     by change 0 < x 1 + t * y 1; nlinarith [hx.2, hy.2]⟩
  rw [subsetLevel_eq_finrank_of_isOpen_addCone hne hop hcone, finrank_euclideanSpace_fin]

/-- Hypothesis-sharpness witness for `subsetLevel_openPolyhedron`: the contradictory system
`0 < x 0 ∧ x 0 < 0` in `EuclideanSpace ℝ (Fin 2)` cuts out the empty polyhedron of `subsetLevel`
equal to `0`, whereas `Submodule.span ℝ (polyhedronRecCone g)` is `1`-dimensional. -/
theorem subsetLevel_emptyOpenPolyhedron_ne_finrank_recCone :
    ∃ (g : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) (d : Fin 2 → ℝ),
      subsetLevel (openPolyhedron g d) ≠
        Module.finrank ℝ (Submodule.span ℝ (polyhedronRecCone g)) := by
  let pr₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let g : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) := ![pr₀, -pr₀]
  let d : Fin 2 → ℝ := ![0, 0]
  refine ⟨g, d, ?_⟩
  have hempty : openPolyhedron g d = ∅ := by
    ext x
    simp only [mem_openPolyhedron_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have h0 : 0 < x 0 := hx 0
    have h1 : 0 < -x 0 := hx 1
    linarith
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h1 : e₁ 1 = 0 := by simp [h]
    simp [e₁] at h1
  have hrec : Submodule.span ℝ (polyhedronRecCone g) = Submodule.span ℝ {e₁} := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_)
      (Submodule.span_mono <| Set.singleton_subset_iff.mpr fun i ↦ ?_)
    · have hx0 : v 0 = 0 := by linarith [show 0 ≤ v 0 from hv 0, show 0 ≤ -v 0 from hv 1]
      have hveq : v = (v 1) • e₁ := by ext i; fin_cases i <;> simp [e₁, hx0]
      exact hveq ▸ (Submodule.span ℝ {e₁}).smul_mem (v 1) (Submodule.subset_span rfl)
    · fin_cases i
      · change 0 ≤ e₁ 0; simp [e₁]
      · change 0 ≤ -e₁ 0; simp [e₁]
  rw [hempty, subsetLevel_empty, hrec, finrank_span_singleton he₁_ne]
  exact zero_ne_one

end PlanarWitnesses

end HyperplaneArrangement
