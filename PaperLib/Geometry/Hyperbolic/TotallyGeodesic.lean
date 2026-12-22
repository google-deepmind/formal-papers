/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon

/-!
# Radius-$R$ Hyperboloids and Totally Geodesic Subspaces

This module develops the geometry of the radius-$R$ hyperboloid model of hyperbolic space in
`ℝ × E` for a real inner product space `E`, built on `TauCeti.hyperboloid`,
`TauCeti.lorentzForm`, and `TauCeti.Hyperboloid.hyperboloidDist`.

## Main declarations

- `TauCeti.Hyperboloid.twoSheetedHyperboloid`, `TauCeti.Hyperboloid.hyperboloidRadius`,
  `TauCeti.Hyperboloid.hyperboloidRadius_one`, `TauCeti.Hyperboloid.hyperboloidRadiusHomeomorph`,
  `TauCeti.Hyperboloid.hyperboloidRadiusDist`,
  `TauCeti.Hyperboloid.connectedComponentIn_twoSheetedHyperboloid_eq`:
  two-sheeted and upper-sheet radius-$R$ hyperboloids, scaling homeomorphism to the unit
  hyperboloid, intrinsic radius-$R$ distance, and connected-component identification.
- `TauCeti.Hyperboloid.IsTimelikeSubspace`, `TauCeti.Hyperboloid.IsHyperboloidSubspace`,
  `TauCeti.Hyperboloid.span_hyperboloidRadius_inter`,
  `TauCeti.Hyperboloid.nonempty_inter_hyperboloidRadius_iff_isTimelikeSubspace`,
  `TauCeti.Hyperboloid.hyperboloidTimelikeSubspaceEquiv`:
  timelike subspaces, totally geodesic $k$-planes on `hyperboloidRadius E R`, linear span recovery,
  nonemptiness characterization, and the canonical subspace bijection.
- `TauCeti.Hyperboloid.timelikeHyperboloidSubspaceIsometryEquiv`,
  `TauCeti.Hyperboloid.lorentzForm_timelikeHyperboloidSubspaceIsometryEquiv`,
  `TauCeti.Hyperboloid.hyperboloidRadiusDist_timelikeHyperboloidSubspaceIsometryEquiv`,
  `TauCeti.Hyperboloid.geodesicCurve_mem_hyperboloidRadius_and_mem`:
  intrinsic Lorentz-form and distance-preserving identification of a $(k + 1)$-dimensional timelike
  section with `hyperboloidRadius (EuclideanSpace ℝ (Fin k)) R`, and total geodesicity of
  hyperboloid sections under unit-speed hyperbolic geodesics.
- `TauCeti.Hyperboloid.standardSpacelikeSubspace`, `TauCeti.Hyperboloid.standardTimelikeSubspace`,
  `TauCeti.Hyperboloid.finrank_standardSpacelikeSubspace`,
  `TauCeti.Hyperboloid.not_isTimelikeSubspace_standardSpacelikeSubspace`,
  `TauCeti.Hyperboloid.twoSheetedHyperboloid_inter_standardSpacelikeSubspace_eq_empty`,
  `TauCeti.Hyperboloid.finrank_standardTimelikeSubspace`,
  `TauCeti.Hyperboloid.isTimelikeSubspace_standardTimelikeSubspace`:
  canonical spacelike counterexample and timelike positive witness on
  `ℝ × EuclideanSpace ℝ (Fin n)`.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace TauCeti.Hyperboloid

/-! ### Radius-`R` two-sheeted and upper-sheet hyperboloids -/

section RadiusHyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The **two-sheeted hyperboloid** of radius `R` in `ℝ × E`, given by
`{v | lorentzForm v v = -R ^ 2}`. -/
def twoSheetedHyperboloid (R : ℝ) : Set (ℝ × E) := {v | lorentzForm v v = -R ^ 2}

variable (E) in
/-- Definitional unfolding of `TauCeti.Hyperboloid.twoSheetedHyperboloid`. -/
lemma twoSheetedHyperboloid_def (R : ℝ) :
    twoSheetedHyperboloid E R = {v | lorentzForm v v = -R ^ 2} := by rfl

@[simp, grind =]
theorem mem_twoSheetedHyperboloid_iff {R : ℝ} {v : ℝ × E} :
    v ∈ twoSheetedHyperboloid E R ↔ lorentzForm v v = -R ^ 2 := by rfl

variable (E) in
@[simp, grind =]
theorem twoSheetedHyperboloid_neg (R : ℝ) :
    twoSheetedHyperboloid E (-R) = twoSheetedHyperboloid E R := by ext v; simp

variable (E) in
/-- The **upper sheet of the radius-`R` hyperboloid** in `ℝ × E`, given by
`{v | 0 < v.1 ∧ lorentzForm v v = -R ^ 2}`. -/
def hyperboloidRadius (R : ℝ) : Set (ℝ × E) := {v | 0 < v.1 ∧ lorentzForm v v = -R ^ 2}

variable (E) in
/-- Definitional unfolding of `TauCeti.Hyperboloid.hyperboloidRadius`. -/
lemma hyperboloidRadius_def (R : ℝ) :
    hyperboloidRadius E R = {v | 0 < v.1 ∧ lorentzForm v v = -R ^ 2} := by rfl

@[simp, grind =]
theorem mem_hyperboloidRadius_iff {R : ℝ} {v : ℝ × E} :
    v ∈ hyperboloidRadius E R ↔ 0 < v.1 ∧ lorentzForm v v = -R ^ 2 := by rfl

variable (E) in
/-- The upper sheet lies in the two-sheeted hyperboloid. -/
theorem hyperboloidRadius_subset_twoSheetedHyperboloid (R : ℝ) :
    hyperboloidRadius E R ⊆ twoSheetedHyperboloid E R := fun _ hv ↦ hv.2

variable (E) in
/-- The radius-`1` upper hyperboloid agrees with `TauCeti.hyperboloid E`. -/
@[simp, grind =]
theorem hyperboloidRadius_one : hyperboloidRadius E 1 = TauCeti.hyperboloid E := by
  ext v
  rw [mem_hyperboloidRadius_iff, mem_hyperboloid, lorentzForm_self]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- The basepoint `(R, 0)` lies on `hyperboloidRadius E R` whenever `0 < R`. -/
theorem basepoint_mem_hyperboloidRadius {R : ℝ} (hR : 0 < R) :
    (R, (0 : E)) ∈ hyperboloidRadius E R := by
  rw [mem_hyperboloidRadius_iff, lorentzForm_apply]; exact ⟨hR, by simp [pow_two]⟩

/-- The opposite pole `(-R, 0)` lies on `twoSheetedHyperboloid E R`. -/
theorem neg_basepoint_mem_twoSheetedHyperboloid (R : ℝ) :
    (-R, (0 : E)) ∈ twoSheetedHyperboloid E R := by
  rw [mem_twoSheetedHyperboloid_iff, lorentzForm_apply]; simp [pow_two]

/-- For `R ≠ 0`, the origin does not lie on `twoSheetedHyperboloid E R`. -/
theorem zero_notMem_twoSheetedHyperboloid {R : ℝ} (hR : R ≠ 0) :
    (0 : ℝ × E) ∉ twoSheetedHyperboloid E R := by
  rw [mem_twoSheetedHyperboloid_iff]; simp [pow_ne_zero 2 hR]

/-- Time coordinate of a point on `hyperboloidRadius E R` is positive. -/
theorem hyperboloidRadius_time_pos {R : ℝ} (p : hyperboloidRadius E R) : 0 < (p : ℝ × E).1 :=
  (mem_hyperboloidRadius_iff.mp p.property).1

/-- Lorentz square of a point on `hyperboloidRadius E R` equals `-R ^ 2`. -/
@[grind =]
theorem lorentzForm_self_hyperboloidRadius {R : ℝ} (p : hyperboloidRadius E R) :
    lorentzForm (p : ℝ × E) p = -R ^ 2 :=
  (mem_hyperboloidRadius_iff.mp p.property).2

private lemma smul_mem_hyperboloidRadius {R : ℝ} (hR : 0 < R) {v : ℝ × E}
    (hv : v ∈ TauCeti.hyperboloid E) : R • v ∈ hyperboloidRadius E R := by
  have hv' := mem_hyperboloid.mp hv
  refine mem_hyperboloidRadius_iff.mpr ⟨by simpa [Prod.smul_fst] using mul_pos hR hv'.1, ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_self, hv'.2]; ring

private lemma inv_smul_mem_hyperboloid {R : ℝ} (hR : 0 < R) {v : ℝ × E}
    (hv : v ∈ hyperboloidRadius E R) : R⁻¹ • v ∈ TauCeti.hyperboloid E := by
  have hv' := mem_hyperboloidRadius_iff.mp hv
  refine mem_hyperboloid.mpr ⟨by simpa [Prod.smul_fst] using mul_pos (inv_pos.mpr hR) hv'.1, ?_⟩
  have hq : lorentzForm (R⁻¹ • v) (R⁻¹ • v) = -1 := by
    simp only [map_smul, smul_apply, smul_eq_mul, hv'.2]; field_simp [hR.ne']
  linarith [lorentzForm_self (R⁻¹ • v)]

/-- Explicit scaling homeomorphism `p ↦ R • p` from `TauCeti.hyperboloid E` to
`hyperboloidRadius E R` for `0 < R`. -/
def hyperboloidRadiusHomeomorph {R : ℝ} (hR : 0 < R) :
    TauCeti.hyperboloid E ≃ₜ hyperboloidRadius E R where
  toFun p := ⟨R • (p : ℝ × E), smul_mem_hyperboloidRadius hR p.property⟩
  invFun p := ⟨R⁻¹ • (p : ℝ × E), inv_smul_mem_hyperboloid hR p.property⟩
  left_inv p := Subtype.ext (by simp [hR.ne'])
  right_inv p := Subtype.ext (by simp [hR.ne'])
  continuous_toFun := ((continuous_const (y := R)).smul continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_const (y := R⁻¹)).smul continuous_subtypeVal).subtype_mk _

@[simp, grind =]
theorem coe_hyperboloidRadiusHomeomorph_apply {R : ℝ} (hR : 0 < R) (p : TauCeti.hyperboloid E) :
    (hyperboloidRadiusHomeomorph hR p : ℝ × E) = R • (p : ℝ × E) := by rfl

@[simp, grind =]
theorem coe_hyperboloidRadiusHomeomorph_symm_apply {R : ℝ} (hR : 0 < R)
    (p : hyperboloidRadius E R) :
    ((hyperboloidRadiusHomeomorph hR).symm p : ℝ × E) = R⁻¹ • (p : ℝ × E) := by rfl

/-- The intrinsic **radius-`R` hyperbolic distance** on `hyperboloidRadius E R`, obtained by
scaling `TauCeti.Hyperboloid.hyperboloidDist` by `R`. -/
def hyperboloidRadiusDist {R : ℝ} (hR : 0 < R) (p q : hyperboloidRadius E R) : ℝ :=
  R * hyperboloidDist ((hyperboloidRadiusHomeomorph hR).symm p)
    ((hyperboloidRadiusHomeomorph hR).symm q)

/-- Definitional unfolding of `TauCeti.Hyperboloid.hyperboloidRadiusDist`. -/
lemma hyperboloidRadiusDist_def {R : ℝ} (hR : 0 < R) (p q : hyperboloidRadius E R) :
    hyperboloidRadiusDist hR p q =
      R * hyperboloidDist ((hyperboloidRadiusHomeomorph hR).symm p)
        ((hyperboloidRadiusHomeomorph hR).symm q) := by rfl

@[simp, grind =]
theorem hyperboloidRadiusDist_self {R : ℝ} (hR : 0 < R) (p : hyperboloidRadius E R) :
    hyperboloidRadiusDist hR p p = 0 := by
  rw [hyperboloidRadiusDist_def, hyperboloidDist_self, mul_zero]

/-- Symmetry of the radius-`R` hyperboloid distance. -/
theorem hyperboloidRadiusDist_comm {R : ℝ} (hR : 0 < R) (p q : hyperboloidRadius E R) :
    hyperboloidRadiusDist hR p q = hyperboloidRadiusDist hR q p := by
  rw [hyperboloidRadiusDist_def, hyperboloidRadiusDist_def, hyperboloidDist_comm]

/-- Nonnegativity of the radius-`R` hyperboloid distance. -/
theorem hyperboloidRadiusDist_nonneg {R : ℝ} (hR : 0 < R) (p q : hyperboloidRadius E R) :
    0 ≤ hyperboloidRadiusDist hR p q :=
  mul_nonneg hR.le (hyperboloidDist_nonneg _ _)

/-- The radius-`R` hyperboloid distance vanishes if and only if the two points coincide. -/
@[simp, grind =]
theorem hyperboloidRadiusDist_eq_zero_iff {R : ℝ} (hR : 0 < R) (p q : hyperboloidRadius E R) :
    hyperboloidRadiusDist hR p q = 0 ↔ p = q := by
  rw [hyperboloidRadiusDist_def, mul_eq_zero, or_iff_right hR.ne',
    hyperboloidDist_eq_zero_iff, EquivLike.apply_eq_iff_eq]

/-- Strict positivity of `hyperboloidRadiusDist` characterizes distinct points. -/
theorem hyperboloidRadiusDist_pos_iff {R : ℝ} (hR : 0 < R) (p q : hyperboloidRadius E R) :
    0 < hyperboloidRadiusDist hR p q ↔ p ≠ q := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h hpq ↦ h.2 ((hyperboloidRadiusDist_eq_zero_iff hR p q).mpr hpq).symm,
    fun h ↦ ⟨hyperboloidRadiusDist_nonneg hR p q,
      fun h0 ↦ h ((hyperboloidRadiusDist_eq_zero_iff hR p q).mp h0.symm)⟩⟩

/-- Triangle inequality for the radius-`R` hyperboloid distance. -/
theorem hyperboloidRadiusDist_triangle {R : ℝ} (hR : 0 < R) (p r q : hyperboloidRadius E R) :
    hyperboloidRadiusDist hR p q ≤
      hyperboloidRadiusDist hR p r + hyperboloidRadiusDist hR r q := by
  rw [hyperboloidRadiusDist_def, hyperboloidRadiusDist_def, hyperboloidRadiusDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hyperboloidDist_triangle _ _ _) hR.le

/-- Hyperbolic cosine formula for the radius-`R` hyperboloid distance:
`cosh (hyperboloidRadiusDist hR p q / R) = -lorentzForm p q / R ^ 2`. -/
@[simp, grind =]
theorem cosh_hyperboloidRadiusDist_div {R : ℝ} (hR : 0 < R) (p q : hyperboloidRadius E R) :
    Real.cosh (hyperboloidRadiusDist hR p q / R) =
      -lorentzForm (p : ℝ × E) (q : ℝ × E) / R ^ 2 := by
  rw [hyperboloidRadiusDist_def, mul_div_cancel_left₀ _ hR.ne', cosh_hyperboloidDist,
    coe_hyperboloidRadiusHomeomorph_symm_apply, coe_hyperboloidRadiusHomeomorph_symm_apply]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [hR.ne']

/-- Reversed Lorentzian Cauchy–Schwarz inequality on `hyperboloidRadius E R`:
`lorentzForm p q ≤ -R ^ 2`. -/
theorem lorentzForm_le_neg_sq {R : ℝ} (hR : 0 < R) (p q : hyperboloidRadius E R) :
    lorentzForm (p : ℝ × E) (q : ℝ × E) ≤ -R ^ 2 := by
  have h1 := lorentzForm_le_neg_one ((hyperboloidRadiusHomeomorph hR).symm p)
    ((hyperboloidRadiusHomeomorph hR).symm q)
  rw [coe_hyperboloidRadiusHomeomorph_symm_apply,
    coe_hyperboloidRadiusHomeomorph_symm_apply] at h1
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_pos_of_pos hR).le
  have hlhs : R ^ 2 * (R⁻¹ * (R⁻¹ * lorentzForm (p : ℝ × E) (q : ℝ × E))) =
      lorentzForm (p : ℝ × E) (q : ℝ × E) := by field_simp [hR.ne']
  linarith

private lemma fst_ne_zero_of_mem_twoSheetedHyperboloid {R : ℝ} (hR : 0 < R) {v : ℝ × E}
    (hv : v ∈ twoSheetedHyperboloid E R) : v.1 ≠ 0 := by
  intro hv0
  have hq := mem_twoSheetedHyperboloid_iff.mp hv
  rw [lorentzForm_apply, hv0, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hq
  nlinarith [sq_pos_of_pos hR, sq_nonneg ‖v.2‖]

/-- For `0 < R`, the upper sheet `hyperboloidRadius E R` is connected. -/
theorem isConnected_hyperboloidRadius {R : ℝ} (hR : 0 < R) :
    IsConnected (hyperboloidRadius E R) := by
  have hconn_unit : IsConnected (TauCeti.hyperboloid E) := by
    let f : E → ℝ × E :=
      fun x ↦ ((parametrization (E := E) x : TauCeti.hyperboloid E) : ℝ × E)
    have hrange : f '' Set.univ = TauCeti.hyperboloid E := by
      ext v; simp only [Set.mem_image, Set.mem_univ, true_and, f]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (parametrization (E := E) x).property, fun hv ↦
        ⟨(parametrization (E := E)).symm ⟨v, hv⟩,
          congrArg Subtype.val ((parametrization (E := E)).apply_symm_apply ⟨v, hv⟩)⟩⟩
    rw [← hrange]
    exact isConnected_univ.image f
      (continuous_subtypeVal.comp (parametrization (E := E)).continuous).continuousOn
  have hrange :
      (fun v : ℝ × E ↦ R • v) '' TauCeti.hyperboloid E = hyperboloidRadius E R := by
    ext v
    exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ smul_mem_hyperboloidRadius hR hw,
      fun hv ↦ ⟨R⁻¹ • v, inv_smul_mem_hyperboloid hR hv, by simp [hR.ne']⟩⟩
  rw [← hrange]
  exact hconn_unit.image _ ((continuous_const (y := R)).smul continuous_id).continuousOn

/-- For `0 < R`, the two-sheeted hyperboloid `twoSheetedHyperboloid E R` is disconnected. -/
theorem not_isConnected_twoSheetedHyperboloid {R : ℝ} (hR : 0 < R) :
    ¬ IsConnected (twoSheetedHyperboloid E R) := by
  intro hconn
  have hp_pos : (R, (0 : E)) ∈ twoSheetedHyperboloid E R :=
    hyperboloidRadius_subset_twoSheetedHyperboloid E R (basepoint_mem_hyperboloidRadius hR)
  have hlt := hconn.isPreconnected.lt_of_ne continuous_fst.continuousOn
    (fun _ hq ↦ fst_ne_zero_of_mem_twoSheetedHyperboloid hR hq)
    ⟨(R, 0), hp_pos, hR⟩ (neg_basepoint_mem_twoSheetedHyperboloid R)
  change 0 < -R at hlt; linarith

/-- **Connected Component Theorem**: for `0 < R`, the connected component of `(R, 0)` inside
`twoSheetedHyperboloid E R` is precisely the upper sheet `hyperboloidRadius E R`. -/
theorem connectedComponentIn_twoSheetedHyperboloid_eq {R : ℝ} (hR : 0 < R) :
    connectedComponentIn (twoSheetedHyperboloid E R) (R, (0 : E)) = hyperboloidRadius E R := by
  apply Set.Subset.antisymm
  · intro p hp
    have hp_mem : p ∈ twoSheetedHyperboloid E R :=
      connectedComponentIn_subset (twoSheetedHyperboloid E R) (R, 0) hp
    have hbase_mem : (R, (0 : E)) ∈ connectedComponentIn (twoSheetedHyperboloid E R) (R, 0) :=
      mem_connectedComponentIn
        (hyperboloidRadius_subset_twoSheetedHyperboloid E R (basepoint_mem_hyperboloidRadius hR))
    have hne : ∀ q ∈ connectedComponentIn (twoSheetedHyperboloid E R) (R, 0), q.1 ≠ 0 :=
      fun _ hq ↦ fst_ne_zero_of_mem_twoSheetedHyperboloid hR
        (connectedComponentIn_subset (twoSheetedHyperboloid E R) (R, 0) hq)
    exact ⟨isPreconnected_connectedComponentIn.lt_of_ne continuous_fst.continuousOn hne
      ⟨(R, 0), hbase_mem, hR⟩ hp, mem_twoSheetedHyperboloid_iff.mp hp_mem⟩
  · exact (isConnected_hyperboloidRadius hR).isPreconnected.subset_connectedComponentIn
      (basepoint_mem_hyperboloidRadius hR) (hyperboloidRadius_subset_twoSheetedHyperboloid E R)

end RadiusHyperboloid

/-! ### Timelike subspaces and totally geodesic `k`-planes -/

section TimelikeSubspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear subspace `W ≤ ℝ × E` is **timelike** if it contains a vector `w ∈ W` with
`lorentzForm w w < 0`. -/
def IsTimelikeSubspace (W : Submodule ℝ (ℝ × E)) : Prop := ∃ w ∈ W, lorentzForm w w < 0

/-- Definitional unfolding of `TauCeti.Hyperboloid.IsTimelikeSubspace`. -/
lemma isTimelikeSubspace_def (W : Submodule ℝ (ℝ × E)) :
    IsTimelikeSubspace W ↔ ∃ w ∈ W, lorentzForm w w < 0 := Iff.rfl

@[simp, grind =]
theorem isTimelikeSubspace_iff {W : Submodule ℝ (ℝ × E)} :
    IsTimelikeSubspace W ↔ ∃ w ∈ W, lorentzForm w w < 0 := Iff.rfl

/-- A subset `S` of `hyperboloidRadius E R` is a **totally geodesic `k`-plane**
(`IsHyperboloidSubspace R k S`) if it is the intersection of `hyperboloidRadius E R` with a
`(k + 1)`-dimensional timelike linear subspace `W ≤ ℝ × E`. -/
def IsHyperboloidSubspace (R : ℝ) (k : ℕ) (S : Set (hyperboloidRadius E R)) : Prop :=
  ∃ W : Submodule ℝ (ℝ × E), Module.finrank ℝ W = k + 1 ∧ IsTimelikeSubspace W ∧
    S = {p : hyperboloidRadius E R | (p : ℝ × E) ∈ W}

/-- Definitional unfolding of `TauCeti.Hyperboloid.IsHyperboloidSubspace`. -/
lemma isHyperboloidSubspace_def (R : ℝ) (k : ℕ) (S : Set (hyperboloidRadius E R)) :
    IsHyperboloidSubspace R k S ↔
      ∃ W : Submodule ℝ (ℝ × E), Module.finrank ℝ W = k + 1 ∧ IsTimelikeSubspace W ∧
        S = {p : hyperboloidRadius E R | (p : ℝ × E) ∈ W} := Iff.rfl

@[simp, grind =]
theorem isHyperboloidSubspace_iff {R : ℝ} {k : ℕ} {S : Set (hyperboloidRadius E R)} :
    IsHyperboloidSubspace R k S ↔
      ∃ W : Submodule ℝ (ℝ × E), Module.finrank ℝ W = k + 1 ∧ IsTimelikeSubspace W ∧
        S = {p : hyperboloidRadius E R | (p : ℝ × E) ∈ W} := Iff.rfl

private lemma normalize_timelike_mem_hyperboloidRadius {R : ℝ} (hR : 0 < R) {v : ℝ × E}
    (hv : lorentzForm v v < 0) : ∃ c : ℝ, c ≠ 0 ∧ c • v ∈ hyperboloidRadius E R := by
  have hpos : 0 < -lorentzForm v v := neg_pos.mpr hv
  have hv1_ne : v.1 ≠ 0 := by
    intro h0
    rw [lorentzForm_apply, h0, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hv
    linarith [sq_nonneg ‖v.2‖]
  let ε : ℝ := if 0 < v.1 then 1 else -1
  have hε_cases : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
  have hε_sq : ε ^ 2 = 1 := by rcases hε_cases with h | h <;> simp [h]
  have hε_pos : 0 < ε * v.1 := by
    dsimp only [ε]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hv1_ne]
  let s : ℝ := Real.sqrt (-lorentzForm v v)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  let c : ℝ := ε * R / s
  have hc_ne : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (by rcases hε_cases with h | h <;> norm_num [h]) hR.ne') hs_pos.ne'
  refine ⟨c, hc_ne, mem_hyperboloidRadius_iff.mpr ⟨?_, ?_⟩⟩
  · simp only [Prod.smul_fst, smul_eq_mul, c]
    rw [show ε * R / s * v.1 = R * (ε * v.1) / s by ring]
    exact div_pos (mul_pos hR hε_pos) hs_pos
  · simp only [map_smul, smul_apply, smul_eq_mul, c]
    have hs_sq : s ^ 2 = -lorentzForm v v := Real.sq_sqrt hpos.le
    calc ε * R / s * (ε * R / s * lorentzForm v v)
      _ = -(ε ^ 2 * R ^ 2 * (-lorentzForm v v) / s ^ 2) := by ring
      _ = -(1 * R ^ 2 * s ^ 2 / s ^ 2) := by rw [hε_sq, hs_sq]
      _ = -R ^ 2 := by field_simp [hs_pos.ne']

/-- **Exact Characterization**: for `0 < R`, a linear subspace `W ≤ ℝ × E` intersects
`hyperboloidRadius E R` nontrivially if and only if `W` is timelike. -/
theorem nonempty_inter_hyperboloidRadius_iff_isTimelikeSubspace {R : ℝ} (hR : 0 < R)
    (W : Submodule ℝ (ℝ × E)) :
    {p : hyperboloidRadius E R | (p : ℝ × E) ∈ W}.Nonempty ↔ IsTimelikeSubspace W := by
  constructor
  · rintro ⟨p, hpW⟩
    refine ⟨(p : ℝ × E), hpW, ?_⟩
    rw [lorentzForm_self_hyperboloidRadius]; linarith [sq_pos_of_pos hR]
  · rintro ⟨w, hwW, hw_neg⟩
    obtain ⟨c, _, hc_mem⟩ := normalize_timelike_mem_hyperboloidRadius hR hw_neg
    exact ⟨⟨c • w, hc_mem⟩, W.smul_mem c hwW⟩

/-- **Linear Span Recovery**: for `0 < R` and any timelike subspace `W ≤ ℝ × E`, the linear
span of `W ∩ hyperboloidRadius E R` in `ℝ × E` equals `W`. -/
theorem span_hyperboloidRadius_inter {R : ℝ} (hR : 0 < R) {W : Submodule ℝ (ℝ × E)}
    (ht : IsTimelikeSubspace W) :
    Submodule.span ℝ ((↑) '' {p : hyperboloidRadius E R | (p : ℝ × E) ∈ W}) = W := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, hpW, hp⟩ ↦ hp ▸ hpW) ?_
  obtain ⟨p, hpW⟩ := (nonempty_inter_hyperboloidRadius_iff_isTimelikeSubspace hR W).mpr ht
  have hp_mem : (p : ℝ × E) ∈
      Submodule.span ℝ ((↑) '' {q : hyperboloidRadius E R | (q : ℝ × E) ∈ W}) :=
    Submodule.subset_span ⟨p, hpW, rfl⟩
  intro w hwW
  have hcont : Continuous
      (fun t : ℝ ↦ lorentzForm ((p : ℝ × E) + t • w) ((p : ℝ × E) + t • w)) := by
    have h1 : Continuous (fun t : ℝ ↦ (p : ℝ × E) + t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (lorentzForm.continuous₂).comp (h1.prodMk h1)
  have h0 :
      lorentzForm ((p : ℝ × E) + (0 : ℝ) • w) ((p : ℝ × E) + (0 : ℝ) • w) < 0 := by
    simp only [zero_smul, add_zero, lorentzForm_self_hyperboloidRadius]
    linarith [sq_pos_of_pos hR]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (isOpen_Iio.mem_nhds h0))
  have ht_pos : 0 < δ / 2 := half_pos hδ_pos
  have hneg : lorentzForm ((p : ℝ × E) + (δ / 2) • w) ((p : ℝ × E) + (δ / 2) • w) < 0 :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)
  obtain ⟨c, hc_ne, hc_mem⟩ := normalize_timelike_mem_hyperboloidRadius hR hneg
  have hcw_mem : c • ((p : ℝ × E) + (δ / 2) • w) ∈
      Submodule.span ℝ ((↑) '' {q : hyperboloidRadius E R | (q : ℝ × E) ∈ W}) :=
    Submodule.subset_span ⟨⟨c • ((p : ℝ × E) + (δ / 2) • w), hc_mem⟩,
      W.smul_mem c (W.add_mem hpW (W.smul_mem (δ / 2) hwW)), rfl⟩
  have hsum_mem : (p : ℝ × E) + (δ / 2) • w ∈
      Submodule.span ℝ ((↑) '' {q : hyperboloidRadius E R | (q : ℝ × E) ∈ W}) := by
    have h := Submodule.smul_mem _ c⁻¹ hcw_mem; rwa [inv_smul_smul₀ hc_ne] at h
  have htw_mem : (δ / 2) • w ∈
      Submodule.span ℝ ((↑) '' {q : hyperboloidRadius E R | (q : ℝ × E) ∈ W}) := by
    have h := Submodule.sub_mem _ hsum_mem hp_mem; rwa [add_sub_cancel_left] at h
  have hw_span := Submodule.smul_mem _ (δ / 2)⁻¹ htw_mem
  rwa [inv_smul_smul₀ ht_pos.ne'] at hw_span

/-- Canonical bijection between totally geodesic `k`-planes of `hyperboloidRadius E R` (`0 < R`)
and `(k + 1)`-dimensional timelike linear subspaces of `ℝ × E`. -/
def hyperboloidTimelikeSubspaceEquiv {R : ℝ} (hR : 0 < R) (k : ℕ) :
    {S : Set (hyperboloidRadius E R) // IsHyperboloidSubspace R k S} ≃
      {W : Submodule ℝ (ℝ × E) // Module.finrank ℝ W = k + 1 ∧ IsTimelikeSubspace W} where
  toFun S :=
    ⟨Submodule.span ℝ ((↑) '' S.val), by
      obtain ⟨W, hfin, ht, hS⟩ := S.property
      rw [hS, span_hyperboloidRadius_inter hR ht]; exact ⟨hfin, ht⟩⟩
  invFun W :=
    ⟨{p : hyperboloidRadius E R | (p : ℝ × E) ∈ W.val}, ⟨W.val, W.property.1, W.property.2, rfl⟩⟩
  left_inv S := by
    apply Subtype.ext; obtain ⟨W, _, ht, hS⟩ := S.property
    simp only [hS, span_hyperboloidRadius_inter hR ht]
  right_inv W := Subtype.ext (span_hyperboloidRadius_inter hR W.property.2)

@[simp, grind =]
theorem coe_hyperboloidTimelikeSubspaceEquiv_apply {R : ℝ} (hR : 0 < R) (k : ℕ)
    (S : {S : Set (hyperboloidRadius E R) // IsHyperboloidSubspace R k S}) :
    (hyperboloidTimelikeSubspaceEquiv hR k S : Submodule ℝ (ℝ × E)) =
      Submodule.span ℝ ((↑) '' S.val) := by rfl

@[simp, grind =]
theorem coe_hyperboloidTimelikeSubspaceEquiv_symm_apply {R : ℝ} (hR : 0 < R) (k : ℕ)
    (W : {W : Submodule ℝ (ℝ × E) // Module.finrank ℝ W = k + 1 ∧ IsTimelikeSubspace W}) :
    ((hyperboloidTimelikeSubspaceEquiv hR k).symm W : Set (hyperboloidRadius E R)) =
      {p : hyperboloidRadius E R | (p : ℝ × E) ∈ W.val} := by rfl

end TimelikeSubspaces

/-! ### Intrinsic geodesic isometry to `hyperboloidRadius (EuclideanSpace ℝ (Fin k)) R` -/

section GeodesicIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_unit_basepoint_mem {W : Submodule ℝ (ℝ × E)} (ht : IsTimelikeSubspace W) :
    ∃ p₀ : TauCeti.hyperboloid E, (p₀ : ℝ × E) ∈ W := by
  obtain ⟨p, hpW⟩ := (nonempty_inter_hyperboloidRadius_iff_isTimelikeSubspace one_pos W).mpr ht
  exact ⟨⟨(p : ℝ × E), (hyperboloidRadius_one E) ▸ p.property⟩, hpW⟩

private lemma exists_lorentzOrthonormal_family {p₀ : TauCeti.hyperboloid E} :
    ∀ {k : ℕ} (V : Submodule ℝ (ℝ × E)) [Module.Finite ℝ V],
      V ≤ tangent p₀ → Module.finrank ℝ V = k →
      ∃ u : Fin k → ℝ × E, (∀ i, u i ∈ V) ∧
        (∀ i j, lorentzForm (u i) (u j) = if i = j then 1 else 0) ∧
        (∀ v ∈ V, v = ∑ i : Fin k, lorentzForm (u i) v • u i)
  | 0, V, _, _, hV => by
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun v hv ↦ ?_⟩
    have hV_bot : V = ⊥ := Submodule.finrank_eq_zero.mp hV
    subst hV_bot; simpa using hv
  | k + 1, V, _, hV_tan, hV => by
    have hV_ne_bot : V ≠ ⊥ := fun hbot ↦ by subst hbot; simp at hV
    obtain ⟨v₀, hv₀V, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne_bot
    have hv₀_pos : 0 < lorentzForm v₀ v₀ :=
      lorentzForm_self_pos p₀ ⟨v₀, hV_tan hv₀V⟩
        (fun h0 ↦ hv₀_ne (congrArg Subtype.val h0))
    let s : ℝ := Real.sqrt (lorentzForm v₀ v₀)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hv₀_pos
    let e₀ : ℝ × E := s⁻¹ • v₀
    have he₀V : e₀ ∈ V := V.smul_mem _ hv₀V
    have he₀_sq : lorentzForm e₀ e₀ = 1 := by
      dsimp only [e₀]; simp only [map_smul, smul_apply, smul_eq_mul]
      have hs_sq : s ^ 2 = lorentzForm v₀ v₀ := Real.sq_sqrt hv₀_pos.le
      calc s⁻¹ * (s⁻¹ * lorentzForm v₀ v₀) = s⁻¹ * (s⁻¹ * s ^ 2) := by rw [hs_sq]
        _ = 1 := by field_simp [hs_pos.ne']
    let ψ : V →ₗ[ℝ] ℝ := (lorentzForm e₀).toLinearMap.comp V.subtype
    have hψ_surj : Function.Surjective ψ := fun r ↦
      ⟨r • ⟨e₀, he₀V⟩, by
        change lorentzForm e₀ (r • e₀) = r
        rw [map_smul, smul_eq_mul, he₀_sq, mul_one]⟩
    have hker_fin : Module.finrank ℝ (LinearMap.ker ψ) = k := by
      have hr := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self, hV] at hr; omega
    let V' : Submodule ℝ (ℝ × E) := (LinearMap.ker ψ).map V.subtype
    have hV'_le : V' ≤ V := Submodule.map_subtype_le V (LinearMap.ker ψ)
    let eV' : LinearMap.ker ψ ≃ₗ[ℝ] V' :=
      Submodule.equivMapOfInjective V.subtype Subtype.val_injective (LinearMap.ker ψ)
    have hV'_eq : Module.finrank ℝ V' = k := by rw [← eV'.finrank_eq, hker_fin]
    have hfinV' : Module.Finite ℝ V' := Module.Finite.equiv eV'
    obtain ⟨u', hu'V', hu'_ortho, hu'_decomp⟩ :=
      exists_lorentzOrthonormal_family V' (hV'_le.trans hV_tan) hV'_eq
    have hu'_orth : ∀ i : Fin k, lorentzForm e₀ (u' i) = 0 := fun i ↦ by
      rcases hu'V' i with ⟨⟨_, _⟩, hxker, rfl⟩; exact hxker
    let u : Fin (k + 1) → ℝ × E := Fin.cons e₀ u'
    refine ⟨u, Fin.cases he₀V fun i ↦ hV'_le (hu'V' i), fun i j ↦ ?_, fun v hvV ↦ ?_⟩
    · refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases (by simp [u, he₀_sq]) (fun j' ↦ ?_) j
        simp only [u, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact hu'_orth j'
      · refine Fin.cases ?_ (fun j' ↦ by simp [u, hu'_ortho i' j']) j
        simp only [u, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
        rw [lorentzForm_comm, hu'_orth i']
    · let v' : ℝ × E := v - lorentzForm e₀ v • e₀
      have hv'V' : v' ∈ V' := ⟨⟨v', V.sub_mem hvV (V.smul_mem _ he₀V)⟩, by
        change lorentzForm e₀ (v - lorentzForm e₀ v • e₀) = 0
        simp only [map_sub, map_smul, smul_eq_mul, he₀_sq, mul_one, sub_self], rfl⟩
      have hpair : ∀ i : Fin k, lorentzForm (u' i) v' = lorentzForm (u' i) v := fun i ↦ by
        have h0 : lorentzForm (u' i) e₀ = 0 := by rw [lorentzForm_comm, hu'_orth i]
        dsimp only [v']; simp only [map_sub, map_smul, smul_eq_mul, h0, mul_zero, sub_zero]
      rw [Fin.sum_univ_succ]; simp only [u, Fin.cons_zero, Fin.cons_succ]
      have hsum : ∑ i : Fin k, lorentzForm (u' i) v • u' i = v' := by
        rw [hu'_decomp v' hv'V']; exact Finset.sum_congr rfl fun i _ ↦ by rw [hpair i]
      rw [hsum]; dsimp only [v']; abel

private lemma exists_lorentzOrthonormalBasis {k : ℕ} {W : Submodule ℝ (ℝ × E)}
    (hW : Module.finrank ℝ W = k + 1) (p₀ : TauCeti.hyperboloid E)
    (hp₀ : (p₀ : ℝ × E) ∈ W) :
    ∃ u : Fin k → ℝ × E, (∀ i, u i ∈ W) ∧
      (∀ i, lorentzForm (p₀ : ℝ × E) (u i) = 0) ∧
      (∀ i j, lorentzForm (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ w ∈ W, w = (-lorentzForm (p₀ : ℝ × E) w) • (p₀ : ℝ × E) +
        ∑ i : Fin k, lorentzForm (u i) w • u i) := by
  have hfinW : Module.Finite ℝ W := Module.finite_of_finrank_eq_succ hW
  let φ : W →ₗ[ℝ] ℝ := (lorentzForm (p₀ : ℝ × E)).toLinearMap.comp W.subtype
  have hφ_surj : Function.Surjective φ := fun r ↦
    ⟨(-r) • ⟨(p₀ : ℝ × E), hp₀⟩, by
      change lorentzForm (p₀ : ℝ × E) ((-r) • (p₀ : ℝ × E)) = r
      rw [map_smul, smul_eq_mul, lorentzForm_self_eq_neg_one]; ring⟩
  have hker_finrank : Module.finrank ℝ (LinearMap.ker φ) = k := by
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self, hW] at hr; omega
  let V : Submodule ℝ (ℝ × E) := (LinearMap.ker φ).map W.subtype
  have hV_le_W : V ≤ W := Submodule.map_subtype_le W (LinearMap.ker φ)
  have hV_le_tan : V ≤ tangent p₀ := by
    rintro _ ⟨⟨x, _⟩, hxker, rfl⟩
    rw [mem_tangent]; have h0 : lorentzForm (p₀ : ℝ × E) x = 0 := hxker
    rw [lorentzForm_apply, sub_eq_zero] at h0; exact h0
  let eV : LinearMap.ker φ ≃ₗ[ℝ] V :=
    Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker φ)
  have hV_finrank : Module.finrank ℝ V = k := by rw [← eV.finrank_eq, hker_finrank]
  have hfinV : Module.Finite ℝ V := Module.Finite.equiv eV
  obtain ⟨u, huV, hu_ortho, hu_decomp⟩ :=
    exists_lorentzOrthonormal_family V hV_le_tan hV_finrank
  refine ⟨u, fun i ↦ hV_le_W (huV i), fun i ↦
    lorentzForm_eq_zero_of_mem_tangent p₀ (hV_le_tan (huV i)), hu_ortho, fun w hwW ↦ ?_⟩
  let v : ℝ × E := w + lorentzForm (p₀ : ℝ × E) w • (p₀ : ℝ × E)
  have hvV : v ∈ V := ⟨⟨v, W.add_mem hwW (W.smul_mem _ hp₀)⟩, by
    change lorentzForm (p₀ : ℝ × E)
      (w + lorentzForm (p₀ : ℝ × E) w • (p₀ : ℝ × E)) = 0
    simp only [map_add, map_smul, smul_eq_mul, lorentzForm_self_eq_neg_one, mul_neg_one,
      add_neg_cancel], rfl⟩
  have hpair : ∀ i : Fin k, lorentzForm (u i) v = lorentzForm (u i) w := fun i ↦ by
    have h0 : lorentzForm (u i) (p₀ : ℝ × E) = 0 := by
      rw [lorentzForm_comm]; exact lorentzForm_eq_zero_of_mem_tangent p₀ (hV_le_tan (huV i))
    dsimp only [v]; simp only [map_add, map_smul, smul_eq_mul, h0, mul_zero, add_zero]
  have hsum : ∑ i : Fin k, lorentzForm (u i) w • u i = v := by
    rw [hu_decomp v hvV]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hpair i]
  rw [hsum]; dsimp only [v]; rw [neg_smul]; abel

private structure TimelikeFrame (k : ℕ) (W : Submodule ℝ (ℝ × E)) where
  p₀ : TauCeti.hyperboloid E
  hp₀ : (p₀ : ℝ × E) ∈ W
  u : Fin k → ℝ × E
  huW : ∀ i, u i ∈ W
  hu_orth : ∀ i, lorentzForm (p₀ : ℝ × E) (u i) = 0
  hu_ortho : ∀ i j, lorentzForm (u i) (u j) = if i = j then 1 else 0
  hdecomp : ∀ w ∈ W, w = (-lorentzForm (p₀ : ℝ × E) w) • (p₀ : ℝ × E) +
    ∑ i : Fin k, lorentzForm (u i) w • u i

private def chooseTimelikeFrame {k : ℕ} {W : Submodule ℝ (ℝ × E)}
    (hW : Module.finrank ℝ W = k + 1) (ht : IsTimelikeSubspace W) : TimelikeFrame k W :=
  let p₀ := (exists_unit_basepoint_mem ht).choose
  let hp₀ := (exists_unit_basepoint_mem ht).choose_spec
  let hex := exists_lorentzOrthonormalBasis hW p₀ hp₀
  ⟨p₀, hp₀, hex.choose, hex.choose_spec.1, hex.choose_spec.2.1,
    hex.choose_spec.2.2.1, hex.choose_spec.2.2.2⟩

private lemma TimelikeFrame.lorentzForm_toModel {k : ℕ} {W : Submodule ℝ (ℝ × E)}
    (F : TimelikeFrame k W) {v w : ℝ × E} (hv : v ∈ W) :
    lorentzForm
        ((-lorentzForm (F.p₀ : ℝ × E) v),
          WithLp.toLp 2 (fun i : Fin k ↦ lorentzForm (F.u i) v))
        ((-lorentzForm (F.p₀ : ℝ × E) w),
          WithLp.toLp 2 (fun i : Fin k ↦ lorentzForm (F.u i) w)) =
      lorentzForm v w := by
  have h1 : lorentzForm v w =
      (-lorentzForm (F.p₀ : ℝ × E) v) * lorentzForm (F.p₀ : ℝ × E) w +
        ∑ i : Fin k, lorentzForm (F.u i) v * lorentzForm (F.u i) w := by
    conv_lhs => rw [F.hdecomp v hv]
    simp only [map_add, map_smul, map_sum, add_apply, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul]
  rw [lorentzForm_apply, PiLp.inner_apply, h1]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : Fin k, lorentzForm (F.u i) w * lorentzForm (F.u i) v =
      ∑ i : Fin k, lorentzForm (F.u i) v * lorentzForm (F.u i) w :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum]; ring

private lemma TimelikeFrame.lorentzForm_fromModel {k : ℕ} {W : Submodule ℝ (ℝ × E)}
    (F : TimelikeFrame k W) (x y : ℝ × EuclideanSpace ℝ (Fin k)) :
    lorentzForm (x.1 • (F.p₀ : ℝ × E) + ∑ i : Fin k, x.2 i • F.u i)
        (y.1 • (F.p₀ : ℝ × E) + ∑ j : Fin k, y.2 j • F.u j) =
      lorentzForm x y := by
  have hu_orth' : ∀ i, lorentzForm (F.u i) (F.p₀ : ℝ × E) = 0 := fun i ↦ by
    rw [lorentzForm_comm, F.hu_orth i]
  simp only [map_add, map_smul, map_sum, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_eq_mul, lorentzForm_self_eq_neg_one, F.hu_orth, hu_orth', F.hu_ortho, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [lorentzForm_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : Fin k, y.2 i * x.2 i = ∑ i : Fin k, x.2 i * y.2 i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum]; ring

private lemma TimelikeFrame.fromModel_mem_hyperboloidRadius {k : ℕ} {R : ℝ} (hR : 0 < R)
    {W : Submodule ℝ (ℝ × E)} (F : TimelikeFrame k W)
    (x : hyperboloidRadius (EuclideanSpace ℝ (Fin k)) R) :
    ((x : ℝ × EuclideanSpace ℝ (Fin k)).1 • (F.p₀ : ℝ × E) +
      ∑ i : Fin k, (x : ℝ × EuclideanSpace ℝ (Fin k)).2 i • F.u i) ∈
      hyperboloidRadius E R := by
  let v : ℝ × E := (x : ℝ × EuclideanSpace ℝ (Fin k)).1 • (F.p₀ : ℝ × E) +
    ∑ i : Fin k, (x : ℝ × EuclideanSpace ℝ (Fin k)).2 i • F.u i
  have hv_sq : lorentzForm v v = -R ^ 2 := by
    rw [F.lorentzForm_fromModel, lorentzForm_self_hyperboloidRadius]
  have hv_p₀ :
      lorentzForm (F.p₀ : ℝ × E) v = -(x : ℝ × EuclideanSpace ℝ (Fin k)).1 := by
    dsimp only [v]
    simp only [map_add, map_smul, map_sum, lorentzForm_self_eq_neg_one, F.hu_orth, smul_eq_mul,
      mul_zero, Finset.sum_const_zero, add_zero]; ring
  have hv_pos : 0 < v.1 := by
    by_contra hle; push Not at hle
    have hneg_v : -v ∈ hyperboloidRadius E R := by
      refine mem_hyperboloidRadius_iff.mpr ⟨?_, ?_⟩
      · have hne : v.1 ≠ 0 := fst_ne_zero_of_mem_twoSheetedHyperboloid hR hv_sq
        simpa using neg_pos.mpr (lt_of_le_of_ne hle hne)
      · rw [map_neg, map_neg, neg_apply, neg_neg]; exact hv_sq
    have hR_p₀ : R • (F.p₀ : ℝ × E) ∈ hyperboloidRadius E R :=
      smul_mem_hyperboloidRadius hR F.p₀.property
    have hcs := lorentzForm_le_neg_sq hR ⟨R • (F.p₀ : ℝ × E), hR_p₀⟩ ⟨-v, hneg_v⟩
    simp only [map_smul, map_neg, smul_apply, smul_eq_mul, hv_p₀] at hcs
    have hx_pos : 0 < (x : ℝ × EuclideanSpace ℝ (Fin k)).1 := hyperboloidRadius_time_pos x
    nlinarith [sq_pos_of_pos hR]
  exact mem_hyperboloidRadius_iff.mpr ⟨hv_pos, hv_sq⟩

private def frameEquiv {k : ℕ} {R : ℝ} (hR : 0 < R) {W : Submodule ℝ (ℝ × E)}
    (F : TimelikeFrame k W) :
    {p : hyperboloidRadius E R // (p : ℝ × E) ∈ W} ≃
      hyperboloidRadius (EuclideanSpace ℝ (Fin k)) R where
  toFun p :=
    ⟨(-lorentzForm (F.p₀ : ℝ × E) (p.val : ℝ × E),
        WithLp.toLp 2 (fun i : Fin k ↦ lorentzForm (F.u i) (p.val : ℝ × E))),
      mem_hyperboloidRadius_iff.mpr ⟨by
        have hcs := lorentzForm_le_neg_sq hR
          ⟨R • (F.p₀ : ℝ × E), smul_mem_hyperboloidRadius hR F.p₀.property⟩ p.val
        simp only [map_smul, smul_apply, smul_eq_mul] at hcs; nlinarith [sq_pos_of_pos hR],
        by rw [F.lorentzForm_toModel p.property, lorentzForm_self_hyperboloidRadius]⟩⟩
  invFun x :=
    ⟨⟨(x : ℝ × EuclideanSpace ℝ (Fin k)).1 • (F.p₀ : ℝ × E) +
        ∑ i : Fin k, (x : ℝ × EuclideanSpace ℝ (Fin k)).2 i • F.u i,
        F.fromModel_mem_hyperboloidRadius hR x⟩,
      W.add_mem (W.smul_mem _ F.hp₀) (W.sum_mem fun i _ ↦ W.smul_mem _ (F.huW i))⟩
  left_inv p := Subtype.ext (Subtype.ext (F.hdecomp (p.val : ℝ × E) p.property).symm)
  right_inv x := by
    apply Subtype.ext; apply Prod.ext
    · simp only [map_add, map_smul, map_sum, lorentzForm_self_eq_neg_one, F.hu_orth, smul_eq_mul,
        mul_zero, Finset.sum_const_zero, add_zero]; ring
    · ext i
      have hu_orth' : lorentzForm (F.u i) (F.p₀ : ℝ × E) = 0 := by
        rw [lorentzForm_comm, F.hu_orth i]
      simp [map_add, map_smul, map_sum, hu_orth', F.hu_ortho]

/-- Intrinsic Lorentz-form and distance-preserving equivalence between the hyperboloid section
`{p : hyperboloidRadius E R // (p : ℝ × E) ∈ W}` of a `(k + 1)`-dimensional timelike subspace
`W ≤ ℝ × E` and the model `k`-dimensional radius-`R` hyperboloid
`hyperboloidRadius (EuclideanSpace ℝ (Fin k)) R`. -/
def timelikeHyperboloidSubspaceIsometryEquiv {k : ℕ} {R : ℝ} (hR : 0 < R)
    (W : Submodule ℝ (ℝ × E)) (hW : Module.finrank ℝ W = k + 1) (ht : IsTimelikeSubspace W) :
    {p : hyperboloidRadius E R // (p : ℝ × E) ∈ W} ≃
      hyperboloidRadius (EuclideanSpace ℝ (Fin k)) R :=
  frameEquiv hR (chooseTimelikeFrame hW ht)

/-- `timelikeHyperboloidSubspaceIsometryEquiv` preserves `lorentzForm`. -/
@[grind =]
theorem lorentzForm_timelikeHyperboloidSubspaceIsometryEquiv {k : ℕ} {R : ℝ} (hR : 0 < R)
    (W : Submodule ℝ (ℝ × E)) (hW : Module.finrank ℝ W = k + 1) (ht : IsTimelikeSubspace W)
    (p q : {p : hyperboloidRadius E R // (p : ℝ × E) ∈ W}) :
    lorentzForm (timelikeHyperboloidSubspaceIsometryEquiv hR W hW ht p :
        ℝ × EuclideanSpace ℝ (Fin k))
      (timelikeHyperboloidSubspaceIsometryEquiv hR W hW ht q :
        ℝ × EuclideanSpace ℝ (Fin k)) =
      lorentzForm (p.val : ℝ × E) (q.val : ℝ × E) :=
  (chooseTimelikeFrame hW ht).lorentzForm_toModel p.property

/-- The inverse of `timelikeHyperboloidSubspaceIsometryEquiv` preserves `lorentzForm`. -/
@[grind =]
theorem lorentzForm_timelikeHyperboloidSubspaceIsometryEquiv_symm {k : ℕ} {R : ℝ} (hR : 0 < R)
    (W : Submodule ℝ (ℝ × E)) (hW : Module.finrank ℝ W = k + 1) (ht : IsTimelikeSubspace W)
    (x y : hyperboloidRadius (EuclideanSpace ℝ (Fin k)) R) :
    lorentzForm (((timelikeHyperboloidSubspaceIsometryEquiv hR W hW ht).symm x).val : ℝ × E)
      (((timelikeHyperboloidSubspaceIsometryEquiv hR W hW ht).symm y).val : ℝ × E) =
      lorentzForm (x : ℝ × EuclideanSpace ℝ (Fin k)) (y : ℝ × EuclideanSpace ℝ (Fin k)) :=
  (chooseTimelikeFrame hW ht).lorentzForm_fromModel x y

/-- `timelikeHyperboloidSubspaceIsometryEquiv` preserves the intrinsic radius-`R` hyperbolic
distance `hyperboloidRadiusDist`. -/
@[simp, grind =]
theorem hyperboloidRadiusDist_timelikeHyperboloidSubspaceIsometryEquiv {k : ℕ} {R : ℝ}
    (hR : 0 < R) (W : Submodule ℝ (ℝ × E)) (hW : Module.finrank ℝ W = k + 1)
    (ht : IsTimelikeSubspace W) (p q : {p : hyperboloidRadius E R // (p : ℝ × E) ∈ W}) :
    hyperboloidRadiusDist hR (timelikeHyperboloidSubspaceIsometryEquiv hR W hW ht p)
      (timelikeHyperboloidSubspaceIsometryEquiv hR W hW ht q) =
      hyperboloidRadiusDist hR p.val q.val := by
  rw [hyperboloidRadiusDist_def, hyperboloidRadiusDist_def, hyperboloidDist_def,
    hyperboloidDist_def, coe_hyperboloidRadiusHomeomorph_symm_apply,
    coe_hyperboloidRadiusHomeomorph_symm_apply, coe_hyperboloidRadiusHomeomorph_symm_apply,
    coe_hyperboloidRadiusHomeomorph_symm_apply]
  simp only [map_smul, smul_apply, smul_eq_mul,
    lorentzForm_timelikeHyperboloidSubspaceIsometryEquiv]

/-- The inverse of `timelikeHyperboloidSubspaceIsometryEquiv` preserves `hyperboloidRadiusDist`. -/
@[simp, grind =]
theorem hyperboloidRadiusDist_timelikeHyperboloidSubspaceIsometryEquiv_symm {k : ℕ} {R : ℝ}
    (hR : 0 < R) (W : Submodule ℝ (ℝ × E)) (hW : Module.finrank ℝ W = k + 1)
    (ht : IsTimelikeSubspace W) (x y : hyperboloidRadius (EuclideanSpace ℝ (Fin k)) R) :
    hyperboloidRadiusDist hR ((timelikeHyperboloidSubspaceIsometryEquiv hR W hW ht).symm x).val
      ((timelikeHyperboloidSubspaceIsometryEquiv hR W hW ht).symm y).val =
      hyperboloidRadiusDist hR x y := by
  rw [hyperboloidRadiusDist_def, hyperboloidRadiusDist_def, hyperboloidDist_def,
    hyperboloidDist_def, coe_hyperboloidRadiusHomeomorph_symm_apply,
    coe_hyperboloidRadiusHomeomorph_symm_apply, coe_hyperboloidRadiusHomeomorph_symm_apply,
    coe_hyperboloidRadiusHomeomorph_symm_apply]
  simp only [map_smul, smul_apply, smul_eq_mul,
    lorentzForm_timelikeHyperboloidSubspaceIsometryEquiv_symm]

/-- **Total Geodesicity of Hyperboloid Sections**: for `0 < R`, a point
`p ∈ W ∩ hyperboloidRadius E R`, and a unit tangent vector `u ∈ W` satisfying
`lorentzForm p u = 0` and `lorentzForm u u = 1`, the unit-speed hyperbolic geodesic
`t ↦ cosh (t / R) • p + (R * sinh (t / R)) • u` stays in
`{q : hyperboloidRadius E R | (q : ℝ × E) ∈ W}` for all `t : ℝ`. -/
theorem geodesicCurve_mem_hyperboloidRadius_and_mem {R : ℝ} (hR : 0 < R)
    {W : Submodule ℝ (ℝ × E)} {p : hyperboloidRadius E R} {u : ℝ × E}
    (hpW : (p : ℝ × E) ∈ W) (huW : u ∈ W)
    (horth : lorentzForm (p : ℝ × E) u = 0) (hu : lorentzForm u u = 1) (t : ℝ) :
    ∃ hmem : Real.cosh (t / R) • (p : ℝ × E) + (R * Real.sinh (t / R)) • u ∈
        hyperboloidRadius E R,
      (⟨Real.cosh (t / R) • (p : ℝ × E) + (R * Real.sinh (t / R)) • u, hmem⟩ :
        hyperboloidRadius E R) ∈ {q : hyperboloidRadius E R | (q : ℝ × E) ∈ W} := by
  let γ : ℝ → ℝ × E :=
    fun s ↦ Real.cosh (s / R) • (p : ℝ × E) + (R * Real.sinh (s / R)) • u
  have hγ_two : ∀ s : ℝ, γ s ∈ twoSheetedHyperboloid E R := fun s ↦ by
    rw [mem_twoSheetedHyperboloid_iff]
    have horth' : lorentzForm u (p : ℝ × E) = 0 := by rw [lorentzForm_comm, horth]
    have hcs := Real.cosh_sq_sub_sinh_sq (s / R)
    dsimp only [γ]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      lorentzForm_self_hyperboloidRadius, horth, horth', hu]
    nlinarith
  have hγ_cont : Continuous γ :=
    (Real.continuous_cosh.comp (continuous_id.div_const R)).smul continuous_const |>.add
      ((continuous_const.mul (Real.continuous_sinh.comp (continuous_id.div_const R))).smul
        continuous_const)
  have hγ_fst_pos : 0 < (γ t).1 := by
    have h0_pos : 0 < (γ 0).1 := by
      simp only [γ, zero_div, Real.cosh_zero, Real.sinh_zero, mul_zero, one_smul, zero_smul,
        add_zero]
      exact hyperboloidRadius_time_pos p
    exact isPreconnected_univ.lt_of_ne (continuous_fst.comp hγ_cont).continuousOn
      (fun s _ ↦ fst_ne_zero_of_mem_twoSheetedHyperboloid hR (hγ_two s))
      ⟨0, Set.mem_univ 0, h0_pos⟩ (Set.mem_univ t)
  have hmem : γ t ∈ hyperboloidRadius E R :=
    mem_hyperboloidRadius_iff.mpr ⟨hγ_fst_pos, mem_twoSheetedHyperboloid_iff.mp (hγ_two t)⟩
  exact ⟨hmem, W.add_mem (W.smul_mem _ hpW) (W.smul_mem _ huW)⟩

end GeodesicIsometry

/-! ### Spacelike counterexample and timelike positive witness -/

section StandardSubspaces

private lemma piLp_sum_eval {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The **standard spacelike `(k + 1)`-subspace** in `ℝ × EuclideanSpace ℝ (Fin n)` spanned by
`{(0, e₀), ..., (0, eₖ)}` (for `k + 1 ≤ n`, its dimension is `k + 1`). -/
def standardSpacelikeSubspace (n k : ℕ) : Submodule ℝ (ℝ × EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦
    ((0 : ℝ), WithLp.toLp 2 fun j : Fin n ↦ if j.val = i.val then (1 : ℝ) else 0))

/-- Definitional unfolding of `TauCeti.Hyperboloid.standardSpacelikeSubspace`. -/
lemma standardSpacelikeSubspace_def (n k : ℕ) :
    standardSpacelikeSubspace n k =
      Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦
        ((0 : ℝ), WithLp.toLp 2 fun j : Fin n ↦
          if j.val = i.val then (1 : ℝ) else 0)) := by rfl

/-- Every vector in `standardSpacelikeSubspace n k` has vanishing time coordinate. -/
theorem fst_eq_zero_of_mem_standardSpacelikeSubspace {n k : ℕ}
    {v : ℝ × EuclideanSpace ℝ (Fin n)} (hv : v ∈ standardSpacelikeSubspace n k) :
    v.1 = 0 := by
  have hle : standardSpacelikeSubspace n k ≤ LinearMap.ker (LinearMap.fst ℝ ℝ _) := by
    rw [standardSpacelikeSubspace_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩; simp
  exact hle hv

/-- Dimension of `standardSpacelikeSubspace n k` equals `k + 1` whenever `k + 1 ≤ n`. -/
theorem finrank_standardSpacelikeSubspace {n k : ℕ} (hkn : k + 1 ≤ n) :
    Module.finrank ℝ (standardSpacelikeSubspace n k) = k + 1 := by
  let f : Fin (k + 1) → ℝ × EuclideanSpace ℝ (Fin n) := fun i ↦
    ((0 : ℝ), WithLp.toLp 2 fun j : Fin n ↦ if j.val = i.val then (1 : ℝ) else 0)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hi : i.val < n := lt_of_lt_of_le i.isLt hkn
    have hcoord := congrArg (fun v : ℝ × EuclideanSpace ℝ (Fin n) ↦ v.2 ⟨i.val, hi⟩) hg
    rw [Prod.snd_sum, piLp_sum_eval] at hcoord
    have hterm : ∀ j : Fin (k + 1),
        (g j • f j).2 ⟨i.val, hi⟩ = if j = i then g i else 0 := by
      intro j; change g j * (if i.val = j.val then 1 else 0) = if j = i then g i else 0
      by_cases hji : j = i
      · subst hji; simp
      · have hne : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm); simp [hji, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Prod.snd_zero,
      PiLp.zero_apply] at hcoord
    exact hcoord
  have hspan : standardSpacelikeSubspace n k = Submodule.span ℝ (Set.range f) := rfl
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- `standardSpacelikeSubspace n k` is never timelike. -/
theorem not_isTimelikeSubspace_standardSpacelikeSubspace (n k : ℕ) :
    ¬ IsTimelikeSubspace (standardSpacelikeSubspace n k) := by
  rintro ⟨w, hwW, hw_neg⟩
  rw [lorentzForm_apply, fst_eq_zero_of_mem_standardSpacelikeSubspace hwW, zero_mul, sub_zero,
    real_inner_self_eq_norm_sq] at hw_neg
  linarith [sq_nonneg ‖w.2‖]

/-- For `R ≠ 0`, `twoSheetedHyperboloid (EuclideanSpace ℝ (Fin n)) R` is disjoint from
`standardSpacelikeSubspace n k`. -/
theorem twoSheetedHyperboloid_inter_standardSpacelikeSubspace_eq_empty (n k : ℕ) {R : ℝ}
    (hR : R ≠ 0) :
    twoSheetedHyperboloid (EuclideanSpace ℝ (Fin n)) R ∩
        (standardSpacelikeSubspace n k : Set (ℝ × EuclideanSpace ℝ (Fin n))) = ∅ := by
  ext v
  simp only [Set.mem_inter_iff, mem_twoSheetedHyperboloid_iff, SetLike.mem_coe,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hv hvW
  rw [lorentzForm_apply, fst_eq_zero_of_mem_standardSpacelikeSubspace hvW, zero_mul, sub_zero,
    real_inner_self_eq_norm_sq] at hv
  nlinarith [sq_pos_of_ne_zero hR, sq_nonneg ‖v.2‖]

/-- For any `R : ℝ`, `standardSpacelikeSubspace n k` has empty intersection with
`hyperboloidRadius (EuclideanSpace ℝ (Fin n)) R`. -/
theorem hyperboloidRadius_inter_standardSpacelikeSubspace_eq_empty (n k : ℕ) (R : ℝ) :
    {p : hyperboloidRadius (EuclideanSpace ℝ (Fin n)) R |
        (p : ℝ × EuclideanSpace ℝ (Fin n)) ∈ standardSpacelikeSubspace n k} = ∅ := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hpW
  linarith [fst_eq_zero_of_mem_standardSpacelikeSubspace hpW, hyperboloidRadius_time_pos p]

/-- The **standard timelike `(k + 1)`-subspace** in `ℝ × EuclideanSpace ℝ (Fin n)` spanned by
`(1, 0)` and `{(0, e₀), ..., (0, e_{k - 1})}` (for `k ≤ n`, its dimension is `k + 1`). -/
def standardTimelikeSubspace (n k : ℕ) : Submodule ℝ (ℝ × EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦
    if i.val = 0 then ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
    else ((0 : ℝ), WithLp.toLp 2 fun j : Fin n ↦ if j.val = i.val - 1 then (1 : ℝ) else 0))

/-- Definitional unfolding of `TauCeti.Hyperboloid.standardTimelikeSubspace`. -/
lemma standardTimelikeSubspace_def (n k : ℕ) :
    standardTimelikeSubspace n k =
      Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦
        if i.val = 0 then ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
        else ((0 : ℝ), WithLp.toLp 2 fun j : Fin n ↦
          if j.val = i.val - 1 then (1 : ℝ) else 0)) := by rfl

/-- `standardTimelikeSubspace n k` is always timelike, witnessed by `(1, 0)`. -/
theorem isTimelikeSubspace_standardTimelikeSubspace (n k : ℕ) :
    IsTimelikeSubspace (standardTimelikeSubspace n k) :=
  ⟨((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))),
    by
      rw [standardTimelikeSubspace_def]
      exact Submodule.subset_span ⟨(0 : Fin (k + 1)), by simp⟩,
    by rw [lorentzForm_apply]; norm_num⟩

/-- Dimension of `standardTimelikeSubspace n k` equals `k + 1` whenever `k ≤ n`. -/
theorem finrank_standardTimelikeSubspace {n k : ℕ} (hkn : k ≤ n) :
    Module.finrank ℝ (standardTimelikeSubspace n k) = k + 1 := by
  let f : Fin (k + 1) → ℝ × EuclideanSpace ℝ (Fin n) := fun i ↦
    if i.val = 0 then ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
    else ((0 : ℝ), WithLp.toLp 2 fun j : Fin n ↦ if j.val = i.val - 1 then (1 : ℝ) else 0)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0; subst hi
      have hfst := congrArg (fun v : ℝ × EuclideanSpace ℝ (Fin n) ↦ v.1) hg
      rw [Prod.fst_sum] at hfst
      have hterm : ∀ j : Fin (k + 1), (g j • f j).1 = if j = 0 then g 0 else 0 := fun j ↦ by
        by_cases hj : j = 0
        · subst hj; simp [f]
        · simp [f, hj]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Prod.fst_zero] at hfst
      exact hfst
    · have hi_lt : i.val - 1 < n := by omega
      have hcoord :=
        congrArg (fun v : ℝ × EuclideanSpace ℝ (Fin n) ↦ v.2 ⟨i.val - 1, hi_lt⟩) hg
      rw [Prod.snd_sum, piLp_sum_eval] at hcoord
      have hterm : ∀ j : Fin (k + 1),
          (g j • f j).2 ⟨i.val - 1, hi_lt⟩ = if j = i then g i else 0 := fun j ↦ by
        by_cases hj : j = 0
        · subst hj
          have hji : (0 : Fin (k + 1)) ≠ i := fun h ↦ hi0 (by simp [← h])
          simp [f, hji]
        · have hfval : (f j).2 ⟨i.val - 1, hi_lt⟩ =
              if i.val - 1 = j.val - 1 then 1 else 0 := by simp [f, hj]
          change g j * (f j).2 ⟨i.val - 1, hi_lt⟩ = if j = i then g i else 0; rw [hfval]
          by_cases hji : j = i
          · subst hji; simp
          · have hne : i.val - 1 ≠ j.val - 1 := fun h ↦
              hji (Fin.ext (by have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0); omega))
            simp [hji, hne]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Prod.snd_zero,
        PiLp.zero_apply] at hcoord
      exact hcoord
  have hspan : standardTimelikeSubspace n k = Submodule.span ℝ (Set.range f) := rfl
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Positive witness for `IsHyperboloidSubspace`: for `k ≤ n`, `standardTimelikeSubspace n k`
cuts a totally geodesic `k`-plane on `hyperboloidRadius (EuclideanSpace ℝ (Fin n)) R`. -/
theorem isHyperboloidSubspace_standardTimelikeSubspace {n k : ℕ} (hkn : k ≤ n) (R : ℝ) :
    IsHyperboloidSubspace R k
      {p : hyperboloidRadius (EuclideanSpace ℝ (Fin n)) R |
        (p : ℝ × EuclideanSpace ℝ (Fin n)) ∈ standardTimelikeSubspace n k} :=
  ⟨standardTimelikeSubspace n k, finrank_standardTimelikeSubspace hkn,
    isTimelikeSubspace_standardTimelikeSubspace n k, rfl⟩

/-- Negative non-tautology witness for `IsHyperboloidSubspace`: for `0 < R`, the empty set is
never a totally geodesic `k`-plane. -/
theorem not_isHyperboloidSubspace_empty {n k : ℕ} {R : ℝ} (hR : 0 < R) :
    ¬ IsHyperboloidSubspace R k
      (∅ : Set (hyperboloidRadius (EuclideanSpace ℝ (Fin n)) R)) := by
  rintro ⟨W, _, ht, hS⟩
  obtain ⟨p, hpW⟩ := (nonempty_inter_hyperboloidRadius_iff_isTimelikeSubspace hR W).mpr ht
  exact Set.notMem_empty p (hS.symm ▸ hpW)

end StandardSubspaces

end TauCeti.Hyperboloid
