module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Compactly Gauged Cones and the Nonlinear Ehrling Inequality

This module develops positively homogeneous gauged cones (`MeasureTheory.GaugedCone`),
compactly gauged cones (`MeasureTheory.GaugedCone.IsCompactlyGauged`), their equivalence with
compact linear operators, the nonlinear Ehrling / Chen–Jüngel–Liu interpolation inequality for
compatible ambient embeddings, and concrete infinite-dimensional, non-convex, non-measurable-gauge,
and sharpness witnesses.

A gauged cone `X` in an `ℝ`-module `B` consists of a carrier cone `X.carrier ⊆ B` closed under
nonnegative scalar multiplication and a nonnegative positively homogeneous gauge `X.gauge : B → ℝ`
that is strictly positive on `X.carrier \ {0}` and vanishes outside `X.carrier`. Unlike `SetLike`,
two gauged cones may share the same carrier while carrying different gauges.

When `B` is a normed real vector space, `X` is compactly gauged if `closure (X.sublevel 1)` is
compact in `B`. Every compactly gauged cone satisfies linear norm domination
(`‖x‖ ≤ C * X.gauge x`) and a nonlinear Ehrling inequality relative to any normed space `Y`
compatibly embedded with `B` in a common `ℝ`-vector space `V`, without completeness on `B` or `Y`.

## Main declarations

* `MeasureTheory.GaugedCone`, `MeasureTheory.GaugedCone.ofNonempty`,
  `MeasureTheory.GaugedCone.sublevel`: positively homogeneous gauged cones, nonempty constructor,
  sublevel sets, and positive-homogeneity scaling (`sublevel_eq_smul_one`).
* `MeasureTheory.GaugedCone.IsCompactlyGauged`,
  `MeasureTheory.GaugedCone.isCompactlyGauged_iff_totallyBounded`,
  `MeasureTheory.GaugedCone.IsCompactlyGauged.isCompact_closure_sublevel`,
  `MeasureTheory.GaugedCone.IsCompactlyGauged.totallyBounded_sublevel`,
  `MeasureTheory.GaugedCone.IsCompactlyGauged.isBounded_sublevel`,
  `MeasureTheory.GaugedCone.IsCompactlyGauged.exists_norm_le_mul_gauge`: compactly gauged cones,
  total boundedness equivalence in Banach spaces, and linear norm domination.
* `MeasureTheory.GaugedCone.ofLinearMap`,
  `MeasureTheory.GaugedCone.sublevel_ofLinearMap_eq_image_closedBall`,
  `MeasureTheory.GaugedCone.isCompactlyGauged_ofLinearMap_iff`: canonical gauged cone of an
  injective linear map from a normed space, compactly gauged iff the operator is compact.
* `MeasureTheory.GaugedCone.IsCompactlyGauged.exists_norm_sub_le_mul_add_mul_norm`,
  `MeasureTheory.GaugedCone.IsCompactlyGauged.exists_norm_sub_le_of_continuousLinearMap`,
  `MeasureTheory.GaugedCone.exists_norm_le_of_isCompactOperator`: nonlinear Ehrling /
  Chen–Jüngel–Liu interpolation inequality and Aubin–Lions–Dubinskiĭ corollaries.
* `MeasureTheory.GaugedCone.w1p0Ioo`, `MeasureTheory.GaugedCone.isCompactlyGauged_w1p0Ioo`,
  `MeasureTheory.GaugedCone.exists_nonzero_mem_w1p0Ioo`: infinite-dimensional Sobolev witness
  `W^{1,2}_0(0, 1) ↪ L²(0, 1)`.
* `MeasureTheory.GaugedCone.axesCone`, `MeasureTheory.GaugedCone.isCompactlyGauged_axesCone`,
  `MeasureTheory.GaugedCone.not_convex_axesCone`: non-convex compactly gauged cone in `ℝ × ℝ`.
* `MeasureTheory.GaugedCone.exists_compactlyGaugedCone_nonMeasurable_gauge`: compactly gauged cone
  in `ℂ` admitting a continuous path whose composed gauge is not a.e.-measurable.
* `MeasureTheory.GaugedCone.not_isCompactlyGauged_ofLinearMap_id_L2`: sharpness showing that the
  identity cone on `L²(ℝ)` is not compactly gauged.

## References

* Harald Hanche-Olsen, Helge Holden, *The Aubin-Lions-Dubinskii theorems on compactness in
  Bochner spaces*, arXiv:2402.07308 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open Filter Set
open scoped Pointwise Topology

/-! ### 1. Gauged Cones -/

/-- A positively homogeneous cone in an `ℝ`-module `B` equipped with a nonnegative positively
homogeneous gauge that is strictly positive on nonzero elements of the cone and vanishes outside
the carrier.

We provide a `Membership` instance rather than `SetLike`, since two distinct gauged cones may share
the same carrier while carrying different gauges. -/
@[ext]
structure GaugedCone (B : Type*) [AddCommMonoid B] [Module ℝ B] where
  /-- The underlying cone subset of `B`. -/
  carrier : Set B
  /-- The cone contains `0`. -/
  zero_mem' : (0 : B) ∈ carrier
  /-- The cone is closed under multiplication by nonnegative real scalars. -/
  smul_mem' : ∀ {a : ℝ}, 0 ≤ a → ∀ {x : B}, x ∈ carrier → a • x ∈ carrier
  /-- The gauge functional `B → ℝ`, extended by `0` outside `carrier`. -/
  gauge : B → ℝ
  /-- The gauge takes nonnegative values everywhere. -/
  gauge_nonneg' : ∀ x, 0 ≤ gauge x
  /-- The gauge is positively homogeneous of degree `1` on `carrier`. -/
  gauge_smul' : ∀ {a : ℝ}, 0 ≤ a → ∀ {x : B}, x ∈ carrier → gauge (a • x) = a * gauge x
  /-- The gauge is strictly positive on nonzero elements of `carrier`. -/
  gauge_pos_of_ne_zero' : ∀ {x : B}, x ∈ carrier → x ≠ 0 → 0 < gauge x
  /-- The gauge vanishes outside `carrier`. -/
  gauge_of_notMem' : ∀ {x : B}, x ∉ carrier → gauge x = 0

namespace GaugedCone

section Basic

variable {B : Type*} [AddCommMonoid B] [Module ℝ B]

/-- Membership of a vector `x : B` in a gauged cone `X`, defined as membership in `X.carrier`. -/
instance : Membership B (GaugedCone B) where
  mem X x := x ∈ X.carrier

/-- Construct a gauged cone from a nonempty cone closed under nonnegative scalar multiplication,
deriving `0 ∈ carrier` from `0 • x = 0`. -/
def ofNonempty (carrier : Set B) (hne : carrier.Nonempty)
    (smul_mem : ∀ {a : ℝ}, 0 ≤ a → ∀ {x : B}, x ∈ carrier → a • x ∈ carrier)
    (gauge : B → ℝ) (gauge_nonneg : ∀ x, 0 ≤ gauge x)
    (gauge_smul : ∀ {a : ℝ}, 0 ≤ a → ∀ {x : B}, x ∈ carrier → gauge (a • x) = a * gauge x)
    (gauge_pos_of_ne_zero : ∀ {x : B}, x ∈ carrier → x ≠ 0 → 0 < gauge x)
    (gauge_of_notMem : ∀ {x : B}, x ∉ carrier → gauge x = 0) : GaugedCone B where
  carrier := carrier
  zero_mem' := by
    obtain ⟨x, hx⟩ := hne
    simpa only [zero_smul] using smul_mem le_rfl hx
  smul_mem' := smul_mem
  gauge := gauge
  gauge_nonneg' := gauge_nonneg
  gauge_smul' := gauge_smul
  gauge_pos_of_ne_zero' := gauge_pos_of_ne_zero
  gauge_of_notMem' := gauge_of_notMem

@[simp, grind =]
theorem mem_ofNonempty_iff {carrier : Set B} {hne : carrier.Nonempty}
    {smul_mem : ∀ {a : ℝ}, 0 ≤ a → ∀ {x : B}, x ∈ carrier → a • x ∈ carrier}
    {gauge : B → ℝ} {gauge_nonneg : ∀ x, 0 ≤ gauge x}
    {gauge_smul : ∀ {a : ℝ}, 0 ≤ a → ∀ {x : B}, x ∈ carrier → gauge (a • x) = a * gauge x}
    {gauge_pos_of_ne_zero : ∀ {x : B}, x ∈ carrier → x ≠ 0 → 0 < gauge x}
    {gauge_of_notMem : ∀ {x : B}, x ∉ carrier → gauge x = 0} {x : B} :
    x ∈ ofNonempty carrier hne smul_mem gauge gauge_nonneg gauge_smul
      gauge_pos_of_ne_zero gauge_of_notMem ↔ x ∈ carrier :=
  Iff.rfl

@[simp, grind =]
theorem gauge_ofNonempty_apply {carrier : Set B} {hne : carrier.Nonempty}
    {smul_mem : ∀ {a : ℝ}, 0 ≤ a → ∀ {x : B}, x ∈ carrier → a • x ∈ carrier}
    {gauge : B → ℝ} {gauge_nonneg : ∀ x, 0 ≤ gauge x}
    {gauge_smul : ∀ {a : ℝ}, 0 ≤ a → ∀ {x : B}, x ∈ carrier → gauge (a • x) = a * gauge x}
    {gauge_pos_of_ne_zero : ∀ {x : B}, x ∈ carrier → x ≠ 0 → 0 < gauge x}
    {gauge_of_notMem : ∀ {x : B}, x ∉ carrier → gauge x = 0} (x : B) :
    (ofNonempty carrier hne smul_mem gauge gauge_nonneg gauge_smul
      gauge_pos_of_ne_zero gauge_of_notMem).gauge x = gauge x :=
  rfl

@[simp, grind =]
theorem mem_carrier {X : GaugedCone B} {x : B} : x ∈ X.carrier ↔ x ∈ X :=
  Iff.rfl

@[simp]
theorem zero_mem (X : GaugedCone B) : (0 : B) ∈ X :=
  X.zero_mem'

/-- A gauged cone is closed under multiplication by nonnegative real scalars. -/
theorem smul_mem (X : GaugedCone B) {a : ℝ} (ha : 0 ≤ a) {x : B} (hx : x ∈ X) : a • x ∈ X :=
  X.smul_mem' ha hx

/-- The gauge of a gauged cone is everywhere nonnegative. -/
theorem gauge_nonneg (X : GaugedCone B) (x : B) : 0 ≤ X.gauge x :=
  X.gauge_nonneg' x

@[simp, grind =]
theorem gauge_zero (X : GaugedCone B) : X.gauge 0 = 0 := by
  simpa only [zero_smul, zero_mul] using X.gauge_smul' (le_refl (0 : ℝ)) X.zero_mem'

/-- Positive homogeneity of the gauge on the carrier cone. -/
theorem gauge_smul (X : GaugedCone B) {a : ℝ} (ha : 0 ≤ a) {x : B} (hx : x ∈ X) :
    X.gauge (a • x) = a * X.gauge x :=
  X.gauge_smul' ha hx

/-- The gauge is strictly positive on nonzero elements of the cone. -/
theorem gauge_pos_of_ne_zero (X : GaugedCone B) {x : B} (hx : x ∈ X) (hx0 : x ≠ 0) :
    0 < X.gauge x :=
  X.gauge_pos_of_ne_zero' hx hx0

/-- On the carrier cone, the gauge vanishes if and only if the vector is `0`. -/
theorem gauge_eq_zero_iff (X : GaugedCone B) {x : B} (hx : x ∈ X) :
    X.gauge x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ X.gauge_zero⟩
  by_contra hx0
  exact (X.gauge_pos_of_ne_zero hx hx0).ne' h

/-- On the carrier cone, the gauge is strictly positive if and only if the vector is nonzero. -/
theorem gauge_pos_iff (X : GaugedCone B) {x : B} (hx : x ∈ X) :
    0 < X.gauge x ↔ x ≠ 0 :=
  ⟨fun h hx0 ↦ lt_irrefl (0 : ℝ) (by rwa [hx0, X.gauge_zero] at h), X.gauge_pos_of_ne_zero hx⟩

/-- Outside the carrier cone, the gauge equals `0`. -/
theorem gauge_of_notMem (X : GaugedCone B) {x : B} (hx : x ∉ X) : X.gauge x = 0 :=
  X.gauge_of_notMem' hx

/-- The `r`-sublevel set `{x ∈ X | X.gauge x ≤ r}` of a gauged cone `X`. -/
def sublevel (X : GaugedCone B) (r : ℝ) : Set B :=
  {x | x ∈ X ∧ X.gauge x ≤ r}

/-- Definitional expansion of `GaugedCone.sublevel`. -/
theorem sublevel_def (X : GaugedCone B) (r : ℝ) :
    X.sublevel r = {x | x ∈ X ∧ X.gauge x ≤ r} :=
  rfl

@[simp, grind =]
theorem mem_sublevel_iff (X : GaugedCone B) (r : ℝ) {x : B} :
    x ∈ X.sublevel r ↔ x ∈ X ∧ X.gauge x ≤ r :=
  Iff.rfl

/-- `0` lies in every nonnegative sublevel set of a gauged cone. -/
theorem zero_mem_sublevel (X : GaugedCone B) {r : ℝ} (hr : 0 ≤ r) :
    (0 : B) ∈ X.sublevel r :=
  ⟨X.zero_mem, by simpa only [gauge_zero] using hr⟩

/-- Sublevel sets of a gauged cone are monotone in the radius. -/
theorem sublevel_mono (X : GaugedCone B) {r s : ℝ} (hrs : r ≤ s) :
    X.sublevel r ⊆ X.sublevel s :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans hrs⟩

/-- Every sublevel set is contained in the carrier of the gauged cone. -/
theorem sublevel_subset_carrier (X : GaugedCone B) (r : ℝ) :
    X.sublevel r ⊆ X.carrier :=
  fun _ hx ↦ hx.1

/-- Negative sublevel sets of a gauged cone are empty. -/
theorem sublevel_eq_empty_of_neg (X : GaugedCone B) {r : ℝ} (hr : r < 0) :
    X.sublevel r = ∅ := by
  ext x
  simp only [mem_sublevel_iff, mem_empty_iff_false, iff_false, not_and, not_le]
  exact fun _ ↦ hr.trans_le (X.gauge_nonneg x)

/-- The zero sublevel set of a gauged cone is `{0}`. -/
theorem sublevel_zero (X : GaugedCone B) : X.sublevel 0 = {0} := by
  ext x
  simp only [mem_sublevel_iff, mem_singleton_iff]
  exact ⟨fun ⟨hx, hgx⟩ ↦ (X.gauge_eq_zero_iff hx).mp (le_antisymm hgx (X.gauge_nonneg x)),
    fun hx ↦ hx ▸ X.zero_mem_sublevel le_rfl⟩

/-- Positive homogeneity of sublevel sets: for `0 < r`, `X.sublevel r = r • X.sublevel 1`. -/
theorem sublevel_eq_smul_one (X : GaugedCone B) {r : ℝ} (hr : 0 < r) :
    X.sublevel r = r • X.sublevel 1 := by
  ext x
  simp only [mem_sublevel_iff, Set.mem_smul_set]
  constructor
  · rintro ⟨hx, hgx⟩
    refine ⟨r⁻¹ • x, ⟨X.smul_mem (inv_nonneg.mpr hr.le) hx, ?_⟩,
      by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
    rw [X.gauge_smul (inv_nonneg.mpr hr.le) hx]
    exact (mul_le_mul_of_nonneg_left hgx (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')
  · rintro ⟨y, ⟨hy, hgy⟩, rfl⟩
    refine ⟨X.smul_mem hr.le hy, ?_⟩
    rw [X.gauge_smul hr.le hy]
    exact (mul_le_mul_of_nonneg_left hgy hr.le).trans_eq (mul_one r)

end Basic

/-! ### 2. Compactly Gauged Cones -/

section Compact

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A gauged cone `X` in a normed real vector space `B` is **compactly gauged** if the closure of
its unit sublevel set `X.sublevel 1` is compact in `B`. -/
def IsCompactlyGauged (X : GaugedCone B) : Prop :=
  IsCompact (closure (X.sublevel 1))

/-- Definitional expansion of `GaugedCone.IsCompactlyGauged`. -/
theorem isCompactlyGauged_def (X : GaugedCone B) :
    X.IsCompactlyGauged = IsCompact (closure (X.sublevel 1)) :=
  rfl

/-- In a complete normed real vector space, a gauged cone is compactly gauged if and only if its
unit sublevel set is totally bounded. -/
theorem isCompactlyGauged_iff_totallyBounded [CompleteSpace B] (X : GaugedCone B) :
    X.IsCompactlyGauged ↔ TotallyBounded (X.sublevel 1) :=
  ⟨fun hX ↦ hX.totallyBounded.subset subset_closure,
    fun htb ↦ htb.closure.isCompact_of_isClosed isClosed_closure⟩

/-- Every sublevel set of a compactly gauged cone has compact closure. -/
theorem IsCompactlyGauged.isCompact_closure_sublevel {X : GaugedCone B}
    (hX : X.IsCompactlyGauged) (r : ℝ) :
    IsCompact (closure (X.sublevel r)) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [X.sublevel_eq_empty_of_neg hr, closure_empty]
    exact isCompact_empty
  · rw [X.sublevel_zero, closure_singleton]
    exact isCompact_singleton
  · rw [X.sublevel_eq_smul_one hr]
    exact (hX.smul r).closure_of_subset (Set.smul_set_mono subset_closure)

/-- Every sublevel set of a compactly gauged cone is totally bounded. -/
theorem IsCompactlyGauged.totallyBounded_sublevel {X : GaugedCone B}
    (hX : X.IsCompactlyGauged) (r : ℝ) :
    TotallyBounded (X.sublevel r) :=
  (hX.isCompact_closure_sublevel r).totallyBounded.subset subset_closure

/-- Every sublevel set of a compactly gauged cone is metrically bounded. -/
theorem IsCompactlyGauged.isBounded_sublevel {X : GaugedCone B}
    (hX : X.IsCompactlyGauged) (r : ℝ) :
    Bornology.IsBounded (X.sublevel r) :=
  (hX.isCompact_closure_sublevel r).isBounded.subset subset_closure

/-- **Norm domination for compactly gauged cones.** Every compactly gauged cone `X` in `B`
satisfies `‖x‖ ≤ C * X.gauge x` for some constant `C ≥ 0` and all `x ∈ X`. -/
theorem IsCompactlyGauged.exists_norm_le_mul_gauge {X : GaugedCone B}
    (hX : X.IsCompactlyGauged) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ X, ‖x‖ ≤ C * X.gauge x := by
  obtain ⟨R, hR⟩ := (hX.isBounded_sublevel 1).subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hg : 0 < X.gauge x := X.gauge_pos_of_ne_zero hx hx0
    have hy : (X.gauge x)⁻¹ • x ∈ X.sublevel 1 :=
      ⟨X.smul_mem (inv_nonneg.mpr hg.le) hx, by
        rw [X.gauge_smul (inv_nonneg.mpr hg.le) hx, inv_mul_cancel₀ hg.ne']⟩
    have hny : ‖(X.gauge x)⁻¹ • x‖ ≤ max R 0 :=
      (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)] at hny
    calc
      ‖x‖ = X.gauge x * ((X.gauge x)⁻¹ * ‖x‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul]
      _ ≤ X.gauge x * max R 0 := mul_le_mul_of_nonneg_left hny hg.le
      _ = max R 0 * X.gauge x := mul_comm _ _

end Compact

/-! ### 3. Canonical Gauged Cone of an Injective Linear Map -/

section LinearMap

/-- The canonical gauged cone attached to an injective linear map `ι : E →ₗ[ℝ] B` from a real
normed space `E`: its carrier is `Set.range ι`, its gauge sends `ι e` to `‖e‖`, and its gauge
vanishes outside `Set.range ι`. -/
noncomputable def ofLinearMap {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommMonoid B] [Module ℝ B] (ι : E →ₗ[ℝ] B) (hι : Function.Injective ι) :
    GaugedCone B where
  carrier := Set.range ι
  zero_mem' := ⟨0, map_zero ι⟩
  smul_mem' := by
    rintro a _ _ ⟨e, rfl⟩
    exact ⟨a • e, map_smul ι a e⟩
  gauge x := by
    classical
    exact if h : x ∈ Set.range ι then ‖h.choose‖ else 0
  gauge_nonneg' x := by
    classical
    split_ifs <;> positivity
  gauge_smul' := by
    classical
    rintro a ha _ ⟨e, rfl⟩
    have h1 : ι e ∈ Set.range ι := ⟨e, rfl⟩
    have h2 : a • ι e ∈ Set.range ι := ⟨a • e, map_smul ι a e⟩
    simp only [h1, h2, ↓reduceDIte]
    rw [hι h1.choose_spec, hι (h2.choose_spec.trans (map_smul ι a e).symm),
      norm_smul, Real.norm_of_nonneg ha]
  gauge_pos_of_ne_zero' := by
    classical
    rintro _ ⟨e, rfl⟩ he0
    have h1 : ι e ∈ Set.range ι := ⟨e, rfl⟩
    simp only [h1, ↓reduceDIte]
    rw [hι h1.choose_spec]
    exact norm_pos_iff.mpr fun h0 ↦ he0 (by rw [h0, map_zero])
  gauge_of_notMem' := by
    classical
    intro x hx
    simp only [hx, ↓reduceDIte]

@[simp, grind =]
theorem mem_ofLinearMap_iff {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommMonoid B] [Module ℝ B] (ι : E →ₗ[ℝ] B) (hι : Function.Injective ι) {x : B} :
    x ∈ ofLinearMap ι hι ↔ x ∈ Set.range ι :=
  Iff.rfl

@[simp, grind =]
theorem gauge_ofLinearMap_apply {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommMonoid B] [Module ℝ B] (ι : E →ₗ[ℝ] B) (hι : Function.Injective ι) (e : E) :
    (ofLinearMap ι hι).gauge (ι e) = ‖e‖ := by
  classical
  have h1 : ι e ∈ Set.range ι := ⟨e, rfl⟩
  change (if h : ι e ∈ Set.range ι then ‖h.choose‖ else 0) = ‖e‖
  simp only [h1, ↓reduceDIte]
  rw [hι h1.choose_spec]

/-- Every sublevel set of `GaugedCone.ofLinearMap ι hι` is the image of the corresponding closed
ball in `E` under `ι`. -/
theorem sublevel_ofLinearMap_eq_image_closedBall {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommMonoid B] [Module ℝ B]
    (ι : E →ₗ[ℝ] B) (hι : Function.Injective ι) (r : ℝ) :
    (ofLinearMap ι hι).sublevel r = ι '' Metric.closedBall 0 r := by
  ext x
  simp only [mem_sublevel_iff, mem_ofLinearMap_iff, Set.mem_range, Set.mem_image,
    Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨⟨e, he⟩, hge⟩ ↦ ⟨e, by simpa only [← he, gauge_ofLinearMap_apply] using hge, he⟩,
    fun ⟨e, he, hxe⟩ ↦ ⟨⟨e, hxe⟩, by rwa [← hxe, gauge_ofLinearMap_apply]⟩⟩

/-- The gauged cone `GaugedCone.ofLinearMap ι hι` is compactly gauged if and only if `ι` is a
compact operator. -/
theorem isCompactlyGauged_ofLinearMap_iff {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (ι : E →ₗ[ℝ] B) (hι : Function.Injective ι) :
    (ofLinearMap ι hι).IsCompactlyGauged ↔ IsCompactOperator ι := by
  rw [isCompactlyGauged_def, sublevel_ofLinearMap_eq_image_closedBall,
    isCompactOperator_iff_isCompact_closure_image_closedBall ι one_pos]

end LinearMap

/-! ### 4. Nonlinear Ehrling / Chen–Jüngel–Liu Inequality -/

section Ehrling

/-- **Nonlinear Ehrling / Chen–Jüngel–Liu inequality.** Let `X` be a compactly gauged cone in a
real normed space `B`, and let `ιB : B →ₗ[ℝ] V` and `ιY : Y →ₗ[ℝ] V` be linear maps into a common
`ℝ`-vector space `V` satisfying sequential zero-limit compatibility: whenever
`ιB (wB n) = ιY (wY n)`, `wY n → 0` in `Y`, and `wB n → w` in `B`, we have `w = 0`. Then for every
`η > 0`, there exists `c > 0` such that
`‖u - v‖ ≤ η * (X.gauge u + X.gauge v) + c * ‖y‖`
whenever `u, v ∈ X` and `ιB (u - v) = ιY y`. Neither `B` nor `Y` need be complete. -/
theorem IsCompactlyGauged.exists_norm_sub_le_mul_add_mul_norm
    {V B Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    (hcompat : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ X, ∀ v ∈ X, ∀ y : Y, ιB (u - v) = ιY y →
      ‖u - v‖ ≤ η * (X.gauge u + X.gauge v) + c * ‖y‖ := by
  obtain ⟨C, _, hC⟩ := hX.exists_norm_le_mul_gauge
  by_contra hcon
  push Not at hcon
  have hfail : ∀ n : ℕ, ∃ (u v : B) (y : Y), u ∈ X.sublevel 1 ∧ v ∈ X.sublevel 1 ∧
      ιB (u - v) = ιY y ∧ η ≤ ‖u - v‖ ∧ ‖y‖ ≤ C / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨u, hu, v, hv, y, hι, hlt⟩ := hcon ((n : ℝ) + 1) (by positivity)
    have hs_pos : 0 < X.gauge u + X.gauge v := by
      rcases lt_or_eq_of_le (add_nonneg (X.gauge_nonneg u) (X.gauge_nonneg v)) with hpos | heq
      · exact hpos
      · have hgu : 0 ≤ X.gauge u := X.gauge_nonneg u
        have hgv : 0 ≤ X.gauge v := X.gauge_nonneg v
        have hu0 : u = 0 := (X.gauge_eq_zero_iff hu).mp (by linarith)
        have hv0 : v = 0 := (X.gauge_eq_zero_iff hv).mp (by linarith)
        rw [hu0, hv0, sub_self, norm_zero, X.gauge_zero, add_zero, mul_zero, zero_add] at hlt
        linarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (norm_nonneg y)]
    set s := X.gauge u + X.gauge v
    have hs_inv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    have hu' : s⁻¹ • u ∈ X.sublevel 1 :=
      ⟨X.smul_mem hs_inv_pos.le hu, by
        rw [X.gauge_smul hs_inv_pos.le hu]
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (X.gauge_nonneg v))
          hs_inv_pos.le).trans_eq (inv_mul_cancel₀ hs_pos.ne')⟩
    have hv' : s⁻¹ • v ∈ X.sublevel 1 :=
      ⟨X.smul_mem hs_inv_pos.le hv, by
        rw [X.gauge_smul hs_inv_pos.le hv]
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (X.gauge_nonneg u))
          hs_inv_pos.le).trans_eq (inv_mul_cancel₀ hs_pos.ne')⟩
    have hnorm_sub : ‖s⁻¹ • u - s⁻¹ • v‖ = s⁻¹ * ‖u - v‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs_inv_pos.le]
    have hnorm_y : ‖s⁻¹ • y‖ = s⁻¹ * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs_inv_pos.le]
    have hstrict : η + ((n : ℝ) + 1) * ‖s⁻¹ • y‖ < ‖s⁻¹ • u - s⁻¹ • v‖ := by
      have hmul := mul_lt_mul_of_pos_left hlt hs_inv_pos
      rw [hnorm_sub, hnorm_y]
      have h1 : s⁻¹ * (η * s) = η := by
        rw [← mul_assoc, mul_comm s⁻¹ η, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
      linarith [show s⁻¹ * (η * s + ((n : ℝ) + 1) * ‖y‖) = η + ((n : ℝ) + 1) * (s⁻¹ * ‖y‖) by
        rw [mul_add, h1]; ring]
    have hupper : ‖s⁻¹ • u - s⁻¹ • v‖ ≤ C := by
      have hsum : X.gauge (s⁻¹ • u) + X.gauge (s⁻¹ • v) = 1 := by
        rw [X.gauge_smul hs_inv_pos.le hu, X.gauge_smul hs_inv_pos.le hv, ← mul_add,
          inv_mul_cancel₀ hs_pos.ne']
      calc
        ‖s⁻¹ • u - s⁻¹ • v‖ ≤ ‖s⁻¹ • u‖ + ‖s⁻¹ • v‖ := norm_sub_le _ _
        _ ≤ C * X.gauge (s⁻¹ • u) + C * X.gauge (s⁻¹ • v) :=
          add_le_add (hC _ hu'.1) (hC _ hv'.1)
        _ = C := by rw [← mul_add, hsum, mul_one]
    refine ⟨s⁻¹ • u, s⁻¹ • v, s⁻¹ • y, hu', hv', by rw [← smul_sub, map_smul, map_smul, hι],
      by linarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * ‖s⁻¹ • y‖ by positivity], ?_⟩
    rw [le_div_iff₀' (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    linarith
  choose u v y hu hv hι hge hy using hfail
  have hK : IsCompact ((fun p : B × B ↦ p.1 - p.2) ''
      (closure (X.sublevel 1) ×ˢ closure (X.sublevel 1))) :=
    (hX.prod hX).image continuous_sub
  obtain ⟨w, -, φ, hφ, hw⟩ := hK.tendsto_subseq fun n ↦
    ⟨(u n, v n), ⟨subset_closure (hu n), subset_closure (hv n)⟩, rfl⟩
  have hy0 : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ hy (φ k)) ?_
    have hdiv : Tendsto (fun n : ℕ ↦ C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    exact hdiv.comp hφ.tendsto_atTop
  have hw0 : w = 0 := hcompat (fun k ↦ u (φ k) - v (φ k)) (fun k ↦ y (φ k)) w
    (fun k ↦ hι (φ k)) hy0 hw
  have hη_le : η ≤ ‖w‖ := ge_of_tendsto' hw.norm fun k ↦ hge (φ k)
  rw [hw0, norm_zero] at hη_le
  exact hη_le.not_gt hη

/-- **Aubin–Lions–Dubinskiĭ inequality for an injective continuous linear map.** If `X` is a
compactly gauged cone in `B` and `j : B →L[ℝ] Y` is an injective continuous linear map into a
normed space `Y`, then for every `η > 0` there exists `c > 0` with
`‖u - v‖ ≤ η * (X.gauge u + X.gauge v) + c * ‖j u - j v‖` for all `u, v ∈ X`. -/
theorem IsCompactlyGauged.exists_norm_sub_le_of_continuousLinearMap
    {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    (j : B →L[ℝ] Y) (hj : Function.Injective j) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ X, ∀ v ∈ X,
      ‖u - v‖ ≤ η * (X.gauge u + X.gauge v) + c * ‖j u - j v‖ := by
  have hcompat : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, j.toLinearMap (wB n) = (LinearMap.id : Y →ₗ[ℝ] Y) (wY n)) →
      Tendsto wY atTop (𝓝 0) → Tendsto wB atTop (𝓝 w) → w = 0 := by
    intro wB wY w heq hwY hwB
    have hjw : Tendsto (fun n ↦ j (wB n)) atTop (𝓝 (j w)) := (j.continuous.tendsto w).comp hwB
    have hjw0 : Tendsto (fun n ↦ j (wB n)) atTop (𝓝 0) := by
      simpa only [show (fun n ↦ j (wB n)) = wY from funext heq] using hwY
    exact hj ((tendsto_nhds_unique hjw hjw0).trans (map_zero j).symm)
  obtain ⟨c, hc, hbound⟩ :=
    hX.exists_norm_sub_le_mul_add_mul_norm j.toLinearMap (LinearMap.id : Y →ₗ[ℝ] Y) hcompat hη
  exact ⟨c, hc, fun u hu v hv ↦ by simpa only [map_sub] using hbound u hu v hv (j (u - v)) rfl⟩

/-- **Aubin–Lions–Ehrling inequality for a compact linear operator.** If `i : E →ₗ[ℝ] B` is a
compact operator and `j : B →L[ℝ] Y` is an injective continuous linear map, then for every `η > 0`
there exists `c > 0` such that `‖i e‖ ≤ η * ‖e‖ + c * ‖j (i e)‖` for all `e : E`. -/
theorem exists_norm_le_of_isCompactOperator
    {E B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : E →ₗ[ℝ] B} (hi : IsCompactOperator i)
    {j : B →L[ℝ] Y} (hj : Function.Injective j) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : E, ‖i e‖ ≤ η * ‖e‖ + c * ‖j (i e)‖ := by
  let iCLM : E →L[ℝ] B := ⟨i, hi.continuous⟩
  have hiCLM : IsCompactOperator iCLM := hi
  let K : Submodule ℝ E := iCLM.ker
  have hKclosed : IsClosed (K : Set E) := isClosed_eq hi.continuous continuous_const
  let iBar : E ⧸ K →L[ℝ] B := K.liftQL iCLM le_rfl
  have hiBar_comp : IsCompactOperator iBar.toLinearMap := hiCLM.liftQL (S := K) le_rfl
  have hiBar_inj : Function.Injective iBar.toLinearMap := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun e₁ e₂ h ↦ ?_) hq
    change Submodule.Quotient.mk e₁ = Submodule.Quotient.mk e₂
    rw [Submodule.Quotient.eq]
    change i (e₁ - e₂) = 0
    rw [map_sub, sub_eq_zero]
    exact h
  have hX : (ofLinearMap iBar.toLinearMap hiBar_inj).IsCompactlyGauged :=
    (isCompactlyGauged_ofLinearMap_iff iBar.toLinearMap hiBar_inj).mpr hiBar_comp
  obtain ⟨c, hc, hbound⟩ := hX.exists_norm_sub_le_of_continuousLinearMap j hj hη
  refine ⟨c, hc, fun e ↦ ?_⟩
  have hspec := hbound (i e) ⟨K.mkQ e, rfl⟩ 0 (zero_mem _)
  rw [sub_zero, map_zero, sub_zero, gauge_zero, add_zero,
    show (ofLinearMap iBar.toLinearMap hiBar_inj).gauge (i e) = ‖K.mkQ e‖ from
      gauge_ofLinearMap_apply iBar.toLinearMap hiBar_inj (K.mkQ e)] at hspec
  exact hspec.trans (add_le_add (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le K e)
    hη.le) le_rfl)

end Ehrling

/-! ### 5. Concrete Domain-Authentic Witnesses and Sharpness -/

section Witnesses

/-- Infinite-dimensional compactly gauged cone in `L²(0, 1)` induced by the Rellich–Kondrachov
embedding `W^{1,2}_0(0, 1) ↪ L²(0, 1)`. -/
noncomputable def w1p0Ioo :
    GaugedCone (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  ofLinearMap
    (TauCeti.W1p0.valueL (mu := (volume : Measure ℝ))
      (Omega := ⟨Set.Ioo 0 1, isOpen_Ioo⟩) (p := 2)).toLinearMap
    (show Function.Injective
      (TauCeti.W1p0.valueL (mu := (volume : Measure ℝ))
        (Omega := ⟨Set.Ioo 0 1, isOpen_Ioo⟩) (p := 2)).toLinearMap from
      fun _ _ huv ↦ Subtype.ext <| TauCeti.W1p.ext_value <|
        by simpa only [ContinuousLinearMap.coe_coe, TauCeti.W1p0.valueL_apply] using huv)

@[simp, grind =]
theorem mem_w1p0Ioo_iff (u : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    u ∈ w1p0Ioo ↔
      ∃ w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo 0 1, isOpen_Ioo⟩ 2,
        TauCeti.W1p0.valueL w = u :=
  Iff.rfl

/-- The gauge of `w1p0Ioo` on the value of `w ∈ W^{1,2}_0(0, 1)` equals the Sobolev norm `‖w‖`. -/
theorem gauge_w1p0Ioo_apply
    (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo 0 1, isOpen_Ioo⟩ 2) :
    w1p0Ioo.gauge (TauCeti.W1p0.valueL w) = ‖w‖ :=
  gauge_ofLinearMap_apply _ _ w

/-- The Sobolev cone `W^{1,2}_0(0, 1) ↪ L²(0, 1)` is compactly gauged by the Rellich–Kondrachov
theorem. -/
theorem isCompactlyGauged_w1p0Ioo : w1p0Ioo.IsCompactlyGauged := by
  rw [w1p0Ioo, isCompactlyGauged_ofLinearMap_iff]
  exact TauCeti.W1p0.isCompactOperator_valueL (by norm_num) (Metric.isBounded_Ioo (0 : ℝ) 1)

/-- The Sobolev cone `w1p0Ioo` contains a nonzero `L²(0, 1)` function. -/
theorem exists_nonzero_mem_w1p0Ioo : ∃ u ∈ w1p0Ioo, u ≠ 0 := by
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := (volume : Measure ℝ))
    (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) (Set.nonempty_Ioo.mpr zero_lt_one)
  exact ⟨TauCeti.W1p0.valueL w, (mem_w1p0Ioo_iff _).mpr ⟨w, rfl⟩,
    by simpa only [TauCeti.W1p0.valueL_apply] using hw⟩

/-- The non-convex coordinate-axes cone `{(x, y) : ℝ × ℝ | x = 0 ∨ y = 0}` equipped with the
ambient product norm gauge. -/
noncomputable def axesCone : GaugedCone (ℝ × ℝ) where
  carrier := {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0}
  zero_mem' := Or.inl rfl
  smul_mem' := by
    rintro a _ p (hp | hp)
    · exact Or.inl (by simp [hp])
    · exact Or.inr (by simp [hp])
  gauge p := by
    classical
    exact if p.1 = 0 ∨ p.2 = 0 then ‖p‖ else 0
  gauge_nonneg' p := by
    classical
    split_ifs <;> positivity
  gauge_smul' := by
    classical
    intro a ha p hp
    have hp' : p.1 = 0 ∨ p.2 = 0 := hp
    have hap : (a • p).1 = 0 ∨ (a • p).2 = 0 :=
      hp'.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr (by simp [h]))
    simp only [hp', hap, ↓reduceIte, norm_smul, Real.norm_of_nonneg ha]
  gauge_pos_of_ne_zero' := by
    classical
    intro p hp hp0
    have hp' : p.1 = 0 ∨ p.2 = 0 := hp
    simp only [hp', ↓reduceIte]
    exact norm_pos_iff.mpr hp0
  gauge_of_notMem' := by
    classical
    intro p hp
    have hp' : ¬ (p.1 = 0 ∨ p.2 = 0) := hp
    simp only [hp', ↓reduceIte]

@[simp, grind =]
theorem mem_axesCone_iff (p : ℝ × ℝ) : p ∈ axesCone ↔ p.1 = 0 ∨ p.2 = 0 :=
  Iff.rfl

/-- On `axesCone`, the gauge coincides with the product norm on `ℝ × ℝ`. -/
theorem gauge_axesCone_of_mem {p : ℝ × ℝ} (hp : p ∈ axesCone) :
    axesCone.gauge p = ‖p‖ := by
  classical
  have hp' : p.1 = 0 ∨ p.2 = 0 := hp
  change (if p.1 = 0 ∨ p.2 = 0 then ‖p‖ else (0 : ℝ)) = ‖p‖
  simp only [hp', ↓reduceIte]

/-- The coordinate-axes cone in `ℝ × ℝ` is compactly gauged. -/
theorem isCompactlyGauged_axesCone : axesCone.IsCompactlyGauged := by
  have hsub : axesCone.sublevel 1 ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    rintro p ⟨hp, hgp⟩
    rw [mem_closedBall_zero_iff, ← gauge_axesCone_of_mem hp]
    exact hgp
  exact (isCompact_closedBall (0 : ℝ × ℝ) 1).closure_of_subset hsub

/-- The coordinate-axes cone in `ℝ × ℝ` is not convex. -/
theorem not_convex_axesCone : ¬ Convex ℝ axesCone.carrier := by
  intro hconv
  have hmid := hconv (Or.inr rfl : ((1 : ℝ), (0 : ℝ)) ∈ axesCone.carrier)
    (Or.inl rfl : ((0 : ℝ), (1 : ℝ)) ∈ axesCone.carrier)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcoord : ((1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ))) =
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by ext <;> norm_num
  rw [hcoord] at hmid
  rcases hmid with h | h <;> norm_num at h

/-- A Vitali transversal shifted into `[1 / 2, 3 / 2) ⊆ (0, π)` fails to be null-measurable for
Lebesgue measure restricted to `(0, π)`. -/
private lemma exists_subset_Ioo_pi_not_nullMeasurableSet :
    ∃ V : Set ℝ, V ⊆ Set.Ioo 0 Real.pi ∧
      ¬ NullMeasurableSet V (volume.restrict (Set.Ioo 0 Real.pi)) := by
  let Q : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
  let r : Setoid ℝ := QuotientAddGroup.leftRel Q
  let V : Set ℝ := Set.range fun c : Quotient r ↦ (1 / 2 : ℝ) + Int.fract (Quotient.out c)
  have hV_Ico : V ⊆ Set.Ico (1 / 2 : ℝ) (3 / 2) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨by linarith [Int.fract_nonneg (Quotient.out c)],
      by linarith [Int.fract_lt_one (Quotient.out c)]⟩
  have hV_sub : V ⊆ Set.Ioo 0 Real.pi := fun x hx ↦
    ⟨by linarith [(hV_Ico hx).1], by linarith [(hV_Ico hx).2, Real.two_le_pi]⟩
  refine ⟨V, hV_sub, fun hV_rest ↦ ?_⟩
  have hV_nm : NullMeasurableSet V volume :=
    (nullMeasurableSet_restrict_of_subset hV_sub).mp hV_rest
  have hdiff : ∀ x ∈ V, ∀ y ∈ V, ∀ q : ℚ, x - y = q → x = y := by
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ q hq
    have hrel : r (Quotient.out c₁) (Quotient.out c₂) := by
      rw [QuotientAddGroup.leftRel_apply]
      refine ⟨-q + (⌊Quotient.out c₂⌋ - ⌊Quotient.out c₁⌋ : ℤ), ?_⟩
      change ((-q + (⌊Quotient.out c₂⌋ - ⌊Quotient.out c₁⌋ : ℤ) : ℚ) : ℝ) =
        -Quotient.out c₁ + Quotient.out c₂
      push_cast
      linarith [Int.self_sub_fract (Quotient.out c₁), Int.self_sub_fract (Quotient.out c₂)]
    rw [show c₁ = c₂ by rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]; exact Quotient.sound hrel]
  have htrans_nm : ∀ t : ℝ, NullMeasurableSet ((fun x : ℝ ↦ x + t) '' V) volume := by
    intro t
    have heq : (fun x : ℝ ↦ x + t) '' V = (fun x : ℝ ↦ x - t) ⁻¹' V := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, h⟩ ↦ by rwa [← h, add_sub_cancel_right],
        fun h ↦ ⟨x - t, h, sub_add_cancel x t⟩⟩
    rw [heq]
    exact hV_nm.preimage (measurePreserving_sub_right volume t).quasiMeasurePreserving
  have htrans_vol : ∀ t : ℝ, volume ((fun x : ℝ ↦ x + t) '' V) = volume V := fun t ↦ by
    rw [Set.image_add_right, measure_preimage_add_right]
  have hV_zero : volume V = 0 := by
    let S : ℕ → Set ℝ := fun k ↦ (fun x : ℝ ↦ x + (1 / ((k : ℝ) + 1))) '' V
    have hdisj : Pairwise (Function.onFun Disjoint S) := by
      intro i j hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have hxy' : x = y := hdiff x hx y hy (1 / ((j : ℚ) + 1) - 1 / ((i : ℚ) + 1))
        (by push_cast; linarith)
      have hij' : (i : ℝ) + 1 = (j : ℝ) + 1 := by
        simpa only [one_div, inv_inj] using (show (1 : ℝ) / ((i : ℝ) + 1) = 1 / ((j : ℝ) + 1) by
          linarith)
      exact hij (Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ)))
    have hsub : (⋃ k : ℕ, S k) ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
      rintro z ⟨_, ⟨k, rfl⟩, x, hx, rfl⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
        (div_le_one hk_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ⟨by linarith [(hV_Ico hx).1, div_nonneg zero_le_one hk_pos.le],
        by linarith [(hV_Ico hx).2]⟩
    have hfin : ∑' k : ℕ, volume V < ⊤ := by
      calc
        ∑' k : ℕ, volume V = ∑' k : ℕ, volume (S k) := tsum_congr fun k ↦ (htrans_vol _).symm
        _ = volume (⋃ k : ℕ, S k) :=
          (measure_iUnion₀ (hdisj.mono fun _ _ h ↦ h.aedisjoint) (fun k ↦ htrans_nm _)).symm
        _ ≤ volume (Set.Icc (1 / 2 : ℝ) (5 / 2)) := measure_mono hsub
        _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    by_contra hne
    exact hfin.ne (ENNReal.tsum_const_eq_top_of_ne_zero hne)
  have hcov : (⋃ q : ℚ, (fun x : ℝ ↦ x + (q : ℝ)) '' V) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    let c : Quotient r := Quotient.mk r x
    have hrel : r (Quotient.out c) x := Quotient.exact (Quotient.out_eq c)
    rw [QuotientAddGroup.leftRel_apply] at hrel
    obtain ⟨q₀, hq₀⟩ := hrel
    have hq₀' : (q₀ : ℝ) = -Quotient.out c + x := hq₀
    refine ⟨q₀ + (⌊Quotient.out c⌋ : ℚ) - 1 / 2,
      (1 / 2 : ℝ) + Int.fract (Quotient.out c), ⟨c, rfl⟩, ?_⟩
    push_cast
    linarith [Int.self_sub_fract (Quotient.out c)]
  have huniv0 : volume (Set.univ : Set ℝ) = 0 := by
    rw [← hcov, measure_iUnion_null_iff]
    exact fun q ↦ by rw [htrans_vol, hV_zero]
  have h1 : volume (Set.Icc (0 : ℝ) 1) ≤ volume (Set.univ : Set ℝ) := measure_mono (subset_univ _)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, huniv0] at h1
  exact one_ne_zero (le_bot_iff.mp h1)

/-- **Non-measurability of the gauge along a continuous path.** There exists a compactly gauged
cone `X` in `ℂ` and a continuous curve `f : ℝ → ℂ` taking values in `X` on `(0, π)` such that the
composed gauge `θ ↦ X.gauge (f θ)` is not a.e.-measurable with respect to `volume.restrict (0, π)`.
-/
theorem exists_compactlyGaugedCone_nonMeasurable_gauge :
    ∃ (X : GaugedCone ℂ) (f : ℝ → ℂ),
      X.IsCompactlyGauged ∧
      Continuous f ∧
      (∀ θ ∈ Set.Ioo 0 Real.pi, f θ ∈ X) ∧
      ¬ AEMeasurable (fun θ ↦ X.gauge (f θ)) (volume.restrict (Set.Ioo 0 Real.pi)) := by
  classical
  obtain ⟨V, hV_sub, hV_not_nm⟩ := exists_subset_Ioo_pi_not_nullMeasurableSet
  let ψ : ℝ → ℝ := fun θ ↦ if θ ∈ V then (3 / 4 : ℝ) else 1 / 2
  have hψ_lo : ∀ θ, (1 / 2 : ℝ) ≤ ψ θ := fun θ ↦ by dsimp only [ψ]; split_ifs <;> norm_num
  have hψ_pos : ∀ θ, (0 : ℝ) < ψ θ := fun θ ↦ by linarith [hψ_lo θ]
  let X : GaugedCone ℂ :=
    { carrier := {z : ℂ | z = 0 ∨ 0 < z.im}
      zero_mem' := Or.inl rfl
      smul_mem' := by
        rintro a ha z (rfl | hz)
        · exact Or.inl (smul_zero a)
        · rcases eq_or_lt_of_le ha with rfl | ha_pos
          · exact Or.inl (zero_smul ℝ z)
          · exact Or.inr (by simp [Complex.real_smul, mul_pos ha_pos hz])
      gauge := fun z ↦ if z = 0 ∨ 0 < z.im then ‖z‖ * ψ (Complex.arg z) else 0
      gauge_nonneg' := fun z ↦ by
        split_ifs
        · exact mul_nonneg (norm_nonneg z) (hψ_pos _).le
        · exact le_rfl
      gauge_smul' := by
        rintro a ha z hz
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp
        · rcases hz with rfl | hz_im
          · simp
          · have hmem1 : z = 0 ∨ 0 < z.im := Or.inr hz_im
            have hmem2 : a • z = 0 ∨ 0 < (a • z).im :=
              Or.inr (by simp [Complex.real_smul, mul_pos ha_pos hz_im])
            have harg : Complex.arg (a • z) = Complex.arg z := by
              rw [Complex.real_smul]
              exact Complex.arg_ofReal_mul ha_pos z
            simp only [hmem1, hmem2, ↓reduceIte, norm_smul, Real.norm_of_nonneg ha, harg,
              mul_assoc]
      gauge_pos_of_ne_zero' := by
        intro z hz hz0
        have hz' : z = 0 ∨ 0 < z.im := hz
        simp only [hz', ↓reduceIte]
        exact mul_pos (norm_pos_iff.mpr hz0) (hψ_pos _)
      gauge_of_notMem' := by
        intro z hz
        have hz' : ¬ (z = 0 ∨ 0 < z.im) := hz
        simp only [hz', ↓reduceIte] }
  let f : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  have hX_comp : X.IsCompactlyGauged := by
    have hsub : X.sublevel 1 ⊆ Metric.closedBall (0 : ℂ) 2 := by
      rintro z ⟨hz, hgz⟩
      rw [mem_closedBall_zero_iff]
      have hz' : z = 0 ∨ 0 < z.im := hz
      have hgz' : ‖z‖ * ψ (Complex.arg z) ≤ 1 := by simpa only [X, hz', ↓reduceIte] using hgz
      linarith [mul_le_mul_of_nonneg_left (hψ_lo (Complex.arg z)) (norm_nonneg z)]
    exact (isCompact_closedBall (0 : ℂ) 2).closure_of_subset hsub
  have hf_cont : Continuous f :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hf_mem : ∀ θ ∈ Set.Ioo 0 Real.pi, f θ ∈ X := fun θ hθ ↦
    Or.inr (by
      rw [show (f θ).im = Real.sin θ by
        simp [f, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]]
      exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hgauge_eq : ∀ θ ∈ Set.Ioo 0 Real.pi, X.gauge (f θ) = ψ θ := by
    intro θ hθ
    have hmem : f θ = 0 ∨ 0 < (f θ).im := hf_mem θ hθ
    have hnorm : ‖f θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have harg : Complex.arg (f θ) = θ := by
      simpa only [f, Complex.exp_mul_I] using Complex.arg_cos_add_sin_mul_I
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    simp only [X, hmem, ↓reduceIte, hnorm, one_mul, harg]
  refine ⟨X, f, hX_comp, hf_cont, hf_mem, fun hmeas ↦ hV_not_nm ?_⟩
  have hpre : NullMeasurableSet ((fun θ ↦ X.gauge (f θ)) ⁻¹' {(3 / 4 : ℝ)})
      (volume.restrict (Set.Ioo 0 Real.pi)) :=
    hmeas.nullMeasurable (measurableSet_singleton (3 / 4 : ℝ))
  have hae : (fun θ ↦ X.gauge (f θ)) ⁻¹' {(3 / 4 : ℝ)} =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      V := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hgauge_eq θ hθ, ψ]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · exact ⟨fun heq ↦ absurd heq (by norm_num), fun h' ↦ absurd h' h⟩
  exact hpre.congr hae

/-- **Sharpness on `L²(ℝ)`.** The identity gauged cone on `Lp ℝ 2 (volume : Measure ℝ)` is not
compactly gauged, witnessed by the disjoint unit-interval indicator functions `1_{(n, n + 1)}`. -/
theorem not_isCompactlyGauged_ofLinearMap_id_L2 :
    ¬ (ofLinearMap
        (LinearMap.id : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ))
        Function.injective_id).IsCompactlyGauged := by
  rw [isCompactlyGauged_ofLinearMap_iff]
  intro hcomp
  let s : ℕ → Set ℝ := fun n ↦ Set.Ioo (n : ℝ) ((n : ℝ) + 1)
  have hs_meas : ∀ n, MeasurableSet (s n) := fun _ ↦ measurableSet_Ioo
  have hs_vol : ∀ n, volume (s n) = 1 := fun n ↦ by simp [s, Real.volume_Ioo]
  have hs_fin : ∀ n, volume (s n) ≠ ⊤ := fun n ↦ by rw [hs_vol n]; exact ENNReal.one_ne_top
  let u : ℕ → Lp ℝ 2 (volume : Measure ℝ) :=
    fun n ↦ indicatorConstLp 2 (hs_meas n) (hs_fin n) (1 : ℝ)
  have hu_norm : ∀ n, ‖u n‖ = 1 := fun n ↦ by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real_def, hs_vol n]
    simp
  have hu_inner : ∀ m n, m ≠ n → inner ℝ (u m) (u n) = 0 := by
    intro m n hmn
    rw [L2.inner_def]
    have hae : (fun x : ℝ ↦ inner ℝ (u m x) (u n x)) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs_meas m) (hμs := hs_fin m)
          (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (hs := hs_meas n) (hμs := hs_fin n) (c := (1 : ℝ))]
        with x hxm hxn
      rw [hxm, hxn]
      by_cases h1 : x ∈ s m
      · have h2 : x ∉ s n := fun h2 ↦ by
          rcases lt_or_gt_of_ne hmn with hlt | hgt
          · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith [h1.2, h2.1]
          · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith [h2.2, h1.1]
        simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
      · simp [Set.indicator_of_notMem h1]
    rw [integral_congr_ae hae, integral_zero]
  obtain ⟨m, n, hmn, hdist⟩ :=
    hcomp.exists_dist_lt_of_norm_le (R := 1) (u := u) (fun n ↦ (hu_norm n).le) zero_lt_one
  have hsq : ‖u m - u n‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hu_norm m, hu_norm n, hu_inner m n hmn.ne]
    norm_num
  have hlt : ‖u m - u n‖ < 1 := by simpa only [LinearMap.id_apply, dist_eq_norm] using hdist
  nlinarith [norm_nonneg (u m - u n)]

end Witnesses

end GaugedCone

end MeasureTheory
