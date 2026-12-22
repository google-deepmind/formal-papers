module

public import PaperLib.Analysis.Normed.DiameterTwo.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.RCLike.Extend

import PaperLib.Analysis.Normed.DiameterTwo.Bourgain
import PaperLib.Analysis.LocallyConvex.ConeSeparation
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.RestrictScalars

/-!
# Delta Points, Daugavet Points, and Diametral Diameter-Two Properties

This module develops delta sets, delta points, Daugavet points, the diametral diameter-two
hierarchy (`HasConvexDLD2P`, `HasDLD2P`, `HasDD2P`, `HasSSD2P`), structural implications,
rank-one projection characterizations, `ℓ_∞`-product stability of `HasD2P`, `RCLike` bridges,
real linear-isometric invariance, and sharpness witnesses.

## Main definitions

* `PaperLib.NormedSpace.deltaSet`, `PaperLib.NormedSpace.IsDeltaPoint`,
  `PaperLib.NormedSpace.IsDaugavetPoint`, `PaperLib.NormedSpace.HasConvexDLD2P`,
  `PaperLib.NormedSpace.HasDLD2P`, `PaperLib.NormedSpace.HasDD2P`,
  `PaperLib.NormedSpace.HasSSD2P`.

## Main results

* `PaperLib.NormedSpace.HasADLD2P.hasDLD2P`, `PaperLib.NormedSpace.HasDaugavetProperty.hasDD2P`,
  `PaperLib.NormedSpace.HasDD2P.hasDLD2P`, `PaperLib.NormedSpace.HasDD2P.hasD2P`,
  `PaperLib.NormedSpace.HasDLD2P.hasConvexDLD2P`, `PaperLib.NormedSpace.HasConvexDLD2P.hasLD2P`,
  `PaperLib.NormedSpace.HasSSD2P.hasSD2P`, `PaperLib.NormedSpace.hasDLD2P_iff_forall_isDeltaPoint`,
  `PaperLib.NormedSpace.hasDaugavetProperty_iff_forall_isDaugavetPoint`.
* `PaperLib.NormedSpace.isDeltaPoint_iff_forall_opNorm_id_sub_proj_ge_two`,
  `PaperLib.NormedSpace.isDeltaPoint_iff_forall_opNorm_id_sub_proj_ge_two_real`,
  `PaperLib.NormedSpace.isDeltaPoint_restrictScalars_iff_forall_opNorm_id_sub_proj_ge_two`.
* `PaperLib.NormedSpace.HasD2P.prod_top`, `RCLike` duality bridges,
  `PaperLib.LinearIsometryEquiv` invariance lemmas, `not_hasLD2P_of_finiteDimensional`, and
  real/`PUnit` witnesses.

## References

* T. A. Abrahamsen, V. Lima, and O. Nygaard, *Remarks on diameter 2 properties*,
  J. Convex Anal. **20** (2013), no. 2, 439–452, DOI `10.68381/jca20026`.
* V. M. Kadets, R. V. Shvidkoy, G. G. Sirotkin, and D. Werner, *Banach spaces with the Daugavet
  property*, Trans. Amer. Math. Soc. **352** (2000), no. 2, 855–873,
  DOI `10.1090/s0002-9947-99-02377-6`.
* R. Shvydkoy, *Geometric aspects of the Daugavet property*,
  J. Funct. Anal. **176** (2000), no. 2, 198–212, DOI `10.1006/jfan.2000.3626`.
* J. Diestel, *Sequences and Series in Banach Spaces*, Springer, 1984,
  DOI `10.1007/978-1-4612-5200-9`.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI `10.1007/978-1-4612-0603-3`.
* Han Ju Lee, Hyung-Joon Tag, *Diameter two properties in some vector-valued function spaces*,
  arXiv:2103.04012 (2021) (source licensed under CC BY 4.0).
-/

public section

open Metric Set
open scoped Topology

namespace PaperLib.NormedSpace

/-! ### Delta sets, delta points, and Daugavet points -/

section DeltaAndDaugavetPoints

/-- The `ε`-delta subset `Δ_ε(x) := { y : E | ‖y‖ ≤ 1 ∧ 2 - ε ≤ ‖x - y‖ }` of the closed unit
ball relative to a vector `x : E`. -/
@[expose] def deltaSet {E : Type*} [SeminormedAddCommGroup E] (x : E) (ε : ℝ) : Set E :=
  { y : E | ‖y‖ ≤ 1 ∧ 2 - ε ≤ ‖x - y‖ }

/-- Definitional set-comprehension equality for `PaperLib.NormedSpace.deltaSet`. -/
theorem deltaSet_def {E : Type*} [SeminormedAddCommGroup E] (x : E) (ε : ℝ) :
    deltaSet x ε = { y : E | ‖y‖ ≤ 1 ∧ 2 - ε ≤ ‖x - y‖ } := rfl

/-- Membership characterization of `PaperLib.NormedSpace.deltaSet`. -/
@[simp, grind =]
theorem mem_deltaSet_iff {E : Type*} [SeminormedAddCommGroup E] {x y : E} {ε : ℝ} :
    y ∈ deltaSet x ε ↔ ‖y‖ ≤ 1 ∧ 2 - ε ≤ ‖x - y‖ := Iff.rfl

/-- Every `PaperLib.NormedSpace.deltaSet x ε` is contained in `Metric.closedBall (0 : E) 1`. -/
theorem deltaSet_subset_closedBall {E : Type*} [SeminormedAddCommGroup E] (x : E) (ε : ℝ) :
    deltaSet x ε ⊆ Metric.closedBall (0 : E) 1 :=
  fun _ hy ↦ mem_closedBall_zero_iff.mpr hy.1

/-- Monotonicity of `PaperLib.NormedSpace.deltaSet` in the tolerance parameter `ε`. -/
theorem deltaSet_mono {E : Type*} [SeminormedAddCommGroup E] (x : E) {ε₁ ε₂ : ℝ}
    (h : ε₁ ≤ ε₂) : deltaSet x ε₁ ⊆ deltaSet x ε₂ :=
  fun _ hy ↦ ⟨hy.1, by linarith [hy.2]⟩

private lemma neg_image_deltaSet {E : Type*} [SeminormedAddCommGroup E] (x : E) (ε : ℝ) :
    Neg.neg '' deltaSet x ε = deltaSet (-x) ε := by
  ext y
  rw [Set.image_neg_eq_neg, Set.mem_neg]
  simp only [mem_deltaSet_iff, norm_neg]
  rw [show x - -y = -(-x - y) by abel, norm_neg]

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector `x` in a real seminormed space `E` is a **delta point** (`IsDeltaPoint x`) if
`x ∈ Metric.sphere 0 1` and `x ∈ closure (convexHull ℝ (deltaSet x ε))` for every `ε > 0`. -/
@[expose] def IsDeltaPoint (x : E) : Prop :=
  x ∈ Metric.sphere (0 : E) 1 ∧ ∀ ε : ℝ, 0 < ε → x ∈ closure (convexHull ℝ (deltaSet x ε))

/-- Definitional equality for `PaperLib.NormedSpace.IsDeltaPoint`. -/
theorem isDeltaPoint_def (x : E) :
    IsDeltaPoint x = (x ∈ Metric.sphere (0 : E) 1 ∧
      ∀ ε : ℝ, 0 < ε → x ∈ closure (convexHull ℝ (deltaSet x ε))) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.IsDeltaPoint`. -/
@[grind =]
theorem isDeltaPoint_iff {x : E} :
    IsDeltaPoint x ↔ x ∈ Metric.sphere (0 : E) 1 ∧
      ∀ ε : ℝ, 0 < ε → x ∈ closure (convexHull ℝ (deltaSet x ε)) := Iff.rfl

/-- Every delta point lies on the unit sphere `Metric.sphere (0 : E) 1`. -/
theorem IsDeltaPoint.mem_sphere {x : E} (hx : IsDeltaPoint x) : x ∈ Metric.sphere (0 : E) 1 :=
  hx.1

private lemma neg_image_closure_convexHull_deltaSet (x : E) (ε : ℝ) :
    Neg.neg '' closure (convexHull ℝ (deltaSet x ε)) =
      closure (convexHull ℝ (deltaSet (-x) ε)) := by
  change (Homeomorph.neg E) '' closure (convexHull ℝ (deltaSet x ε)) = _
  rw [(Homeomorph.neg E).image_closure]
  congr 1
  have hlin := (-LinearMap.id : E →ₗ[ℝ] E).image_convexHull (deltaSet x ε)
  change (Homeomorph.neg E) '' convexHull ℝ (deltaSet x ε) = _ at hlin
  rw [hlin, show ((-LinearMap.id : E →ₗ[ℝ] E) '' deltaSet x ε) = deltaSet (-x) ε from
    neg_image_deltaSet x ε]

/-- Negation preserves `PaperLib.NormedSpace.IsDeltaPoint`. -/
theorem IsDeltaPoint.neg {x : E} (hx : IsDeltaPoint x) : IsDeltaPoint (-x) := by
  refine ⟨by simpa using hx.1, fun ε hε ↦ ?_⟩
  rw [← neg_image_closure_convexHull_deltaSet]
  exact ⟨x, hx.2 ε hε, rfl⟩

/-- A vector `x` in a real seminormed space `E` is a **Daugavet point** (`IsDaugavetPoint x`) if
`x ∈ Metric.sphere 0 1` and `Metric.closedBall (0 : E) 1 ⊆ closure (convexHull ℝ (deltaSet x ε))`
for every `ε > 0`. -/
@[expose] def IsDaugavetPoint (x : E) : Prop :=
  x ∈ Metric.sphere (0 : E) 1 ∧
    ∀ ε : ℝ, 0 < ε → Metric.closedBall (0 : E) 1 ⊆ closure (convexHull ℝ (deltaSet x ε))

/-- Definitional equality for `PaperLib.NormedSpace.IsDaugavetPoint`. -/
theorem isDaugavetPoint_def (x : E) :
    IsDaugavetPoint x =
      (x ∈ Metric.sphere (0 : E) 1 ∧
        ∀ ε : ℝ, 0 < ε → Metric.closedBall (0 : E) 1 ⊆ closure (convexHull ℝ (deltaSet x ε))) :=
  rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.IsDaugavetPoint`. -/
@[grind =]
theorem isDaugavetPoint_iff {x : E} :
    IsDaugavetPoint x ↔
      x ∈ Metric.sphere (0 : E) 1 ∧
        ∀ ε : ℝ, 0 < ε → Metric.closedBall (0 : E) 1 ⊆ closure (convexHull ℝ (deltaSet x ε)) :=
  Iff.rfl

/-- Every Daugavet point lies on the unit sphere `Metric.sphere (0 : E) 1`. -/
theorem IsDaugavetPoint.mem_sphere {x : E} (hx : IsDaugavetPoint x) :
    x ∈ Metric.sphere (0 : E) 1 := hx.1

/-- Every Daugavet point is a delta point. -/
theorem IsDaugavetPoint.isDeltaPoint {x : E} (hx : IsDaugavetPoint x) : IsDeltaPoint x :=
  ⟨hx.1, fun ε hε ↦ hx.2 ε hε (mem_closedBall_zero_iff.mpr (by simpa using hx.1.le))⟩

/-- Negation preserves `PaperLib.NormedSpace.IsDaugavetPoint`. -/
theorem IsDaugavetPoint.neg {x : E} (hx : IsDaugavetPoint x) : IsDaugavetPoint (-x) := by
  refine ⟨by simpa using hx.1, fun ε hε y hy ↦ ?_⟩
  rw [← neg_image_closure_convexHull_deltaSet]
  exact ⟨-y, hx.2 ε hε (by simpa using hy), neg_neg y⟩

/-- A unit vector `x` is a Daugavet point iff `closure (convexHull ℝ (deltaSet x ε))` equals the
closed unit ball `Metric.closedBall (0 : E) 1` for every `ε > 0`. -/
theorem isDaugavetPoint_iff_closure_eq {x : E} :
    IsDaugavetPoint x ↔
      x ∈ Metric.sphere (0 : E) 1 ∧
        ∀ ε : ℝ, 0 < ε → closure (convexHull ℝ (deltaSet x ε)) = Metric.closedBall (0 : E) 1 := by
  rw [isDaugavetPoint_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun ε ↦ forall_congr' fun _ ↦ ?_
  have hsub : closure (convexHull ℝ (deltaSet x ε)) ⊆ Metric.closedBall (0 : E) 1 :=
    closure_minimal (convexHull_min (deltaSet_subset_closedBall x ε) (convex_closedBall 0 1))
      isClosed_closedBall
  exact ⟨fun h ↦ le_antisymm hsub h, fun h ↦ h.symm.subset⟩

end DeltaAndDaugavetPoints

/-! ### Diametral diameter-two properties -/

section DiametralProperties

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real seminormed space `E` has the **convex diametral local diameter-two property**
(`HasConvexDLD2P`) if `Metric.closedBall 0 1 ⊆ closure (convexHull ℝ { x : E | IsDeltaPoint x })`.
-/
@[expose] def HasConvexDLD2P : Prop :=
  Metric.closedBall (0 : E) 1 ⊆ closure (convexHull ℝ { x : E | IsDeltaPoint x })

/-- A real seminormed space `E` has the **diametral local diameter-two property** (`HasDLD2P`) if
for every slice `slice xStar α` (`‖xStar‖ = 1`, `0 < α`), every `x ∈ slice xStar α ∩ sphere 0 1`,
and every `ε > 0`, there exists `y ∈ slice xStar α` with `2 - ε ≤ ‖x - y‖`. -/
@[expose] def HasDLD2P : Prop :=
  ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
    ∀ α : ℝ, 0 < α → ∀ x ∈ slice xStar α ∩ Metric.sphere (0 : E) 1,
      ∀ ε : ℝ, 0 < ε → ∃ y ∈ slice xStar α, 2 - ε ≤ ‖x - y‖

/-- A real seminormed space `E` has the **diametral diameter-two property** (`HasDD2P`) if for
every weakly open set `U`, every `x ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ sphere 0 1`, and every `ε > 0`,
there exists `y ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ closedBall 0 1` with `2 - ε ≤ ‖x - y‖`. -/
@[expose] def HasDD2P : Prop :=
  ∀ U : Set (WeakSpace ℝ E), IsOpen U →
    ∀ x ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.sphere (0 : E) 1,
      ∀ ε : ℝ, 0 < ε →
        ∃ y ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1, 2 - ε ≤ ‖x - y‖

/-- A real seminormed space `E` has the **symmetric strong diameter-two property** (`HasSSD2P`) if
for every finite family of slices `slice (f i) (α i)` (`‖f i‖ = 1`, `0 < α i`, `0 < n`) and
every `ε > 0`, there exist `x i ∈ slice (f i) (α i)` and a common shift `y ∈ closedBall 0 1` with
`1 - ε < ‖y‖` such that `x i + y ∈ slice (f i) (α i)` and `x i - y ∈ slice (f i) (α i)` for
every `i`. -/
@[expose] def HasSSD2P : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (f : Fin n → StrongDual ℝ E)
    (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
    (α : Fin n → ℝ) (_ : ∀ i, 0 < α i) (ε : ℝ), 0 < ε →
    ∃ x : Fin n → E, (∀ i, x i ∈ slice (f i) (α i)) ∧
      ∃ y ∈ Metric.closedBall (0 : E) 1, 1 - ε < ‖y‖ ∧
        ∀ i, x i + y ∈ slice (f i) (α i) ∧ x i - y ∈ slice (f i) (α i)

variable {E}

/-- Definitional equality for `PaperLib.NormedSpace.HasConvexDLD2P`. -/
theorem hasConvexDLD2P_def :
    HasConvexDLD2P E =
      (Metric.closedBall (0 : E) 1 ⊆ closure (convexHull ℝ { x : E | IsDeltaPoint x })) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasConvexDLD2P`. -/
@[simp, grind =]
theorem hasConvexDLD2P_iff :
    HasConvexDLD2P E ↔
      Metric.closedBall (0 : E) 1 ⊆ closure (convexHull ℝ { x : E | IsDeltaPoint x }) := Iff.rfl

/-- `PaperLib.NormedSpace.HasConvexDLD2P E` holds iff the closed convex hull of delta points equals
the closed unit ball `Metric.closedBall (0 : E) 1`. -/
theorem hasConvexDLD2P_iff_closure_eq :
    HasConvexDLD2P E ↔
      closure (convexHull ℝ { x : E | IsDeltaPoint x }) = Metric.closedBall (0 : E) 1 := by
  have hsub : closure (convexHull ℝ { x : E | IsDeltaPoint x }) ⊆ Metric.closedBall (0 : E) 1 :=
    closure_minimal (convexHull_min (fun _ hx ↦ mem_closedBall_zero_iff.mpr
      (by simpa using hx.mem_sphere.le)) (convex_closedBall 0 1)) isClosed_closedBall
  rw [hasConvexDLD2P_iff]
  exact ⟨fun h ↦ le_antisymm hsub h, fun h ↦ h.symm.subset⟩

/-- Definitional equality for `PaperLib.NormedSpace.HasDLD2P`. -/
theorem hasDLD2P_def :
    HasDLD2P E =
      (∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        ∀ α : ℝ, 0 < α → ∀ x ∈ slice xStar α ∩ Metric.sphere (0 : E) 1,
          ∀ ε : ℝ, 0 < ε → ∃ y ∈ slice xStar α, 2 - ε ≤ ‖x - y‖) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasDLD2P`. -/
@[grind =]
theorem hasDLD2P_iff :
    HasDLD2P E ↔
      ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        ∀ α : ℝ, 0 < α → ∀ x ∈ slice xStar α ∩ Metric.sphere (0 : E) 1,
          ∀ ε : ℝ, 0 < ε → ∃ y ∈ slice xStar α, 2 - ε ≤ ‖x - y‖ := Iff.rfl

/-- Strict-inequality characterization of `PaperLib.NormedSpace.HasDLD2P`. -/
theorem hasDLD2P_iff_forall_lt :
    HasDLD2P E ↔
      ∀ (xStar : StrongDual ℝ E), xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 →
        ∀ α : ℝ, 0 < α → ∀ x ∈ slice xStar α ∩ Metric.sphere (0 : E) 1,
          ∀ ε : ℝ, 0 < ε → ∃ y ∈ slice xStar α, 2 - ε < ‖x - y‖ :=
  ⟨fun h xStar hxStar α hα x hx ε hε ↦
    let ⟨y, hy, hd⟩ := h xStar hxStar α hα x hx (ε / 2) (half_pos hε); ⟨y, hy, by linarith⟩,
  fun h xStar hxStar α hα x hx ε hε ↦
    let ⟨y, hy, hd⟩ := h xStar hxStar α hα x hx ε hε; ⟨y, hy, hd.le⟩⟩

/-- Definitional equality for `PaperLib.NormedSpace.HasDD2P`. -/
theorem hasDD2P_def :
    HasDD2P E =
      (∀ U : Set (WeakSpace ℝ E), IsOpen U →
        ∀ x ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.sphere (0 : E) 1,
          ∀ ε : ℝ, 0 < ε →
            ∃ y ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1, 2 - ε ≤ ‖x - y‖) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasDD2P`. -/
@[grind =]
theorem hasDD2P_iff :
    HasDD2P E ↔
      ∀ U : Set (WeakSpace ℝ E), IsOpen U →
        ∀ x ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.sphere (0 : E) 1,
          ∀ ε : ℝ, 0 < ε →
            ∃ y ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1, 2 - ε ≤ ‖x - y‖ := Iff.rfl

/-- Strict-inequality characterization of `PaperLib.NormedSpace.HasDD2P`. -/
theorem hasDD2P_iff_forall_lt :
    HasDD2P E ↔
      ∀ U : Set (WeakSpace ℝ E), IsOpen U →
        ∀ x ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.sphere (0 : E) 1,
          ∀ ε : ℝ, 0 < ε →
            ∃ y ∈ (toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1, 2 - ε < ‖x - y‖ :=
  ⟨fun h U hU x hx ε hε ↦
    let ⟨y, hy, hd⟩ := h U hU x hx (ε / 2) (half_pos hε); ⟨y, hy, by linarith⟩,
  fun h U hU x hx ε hε ↦ let ⟨y, hy, hd⟩ := h U hU x hx ε hε; ⟨y, hy, hd.le⟩⟩

/-- Definitional equality for `PaperLib.NormedSpace.HasSSD2P`. -/
theorem hasSSD2P_def :
    HasSSD2P E =
      (∀ (n : ℕ) (_ : 0 < n) (f : Fin n → StrongDual ℝ E)
        (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
        (α : Fin n → ℝ) (_ : ∀ i, 0 < α i) (ε : ℝ), 0 < ε →
        ∃ x : Fin n → E, (∀ i, x i ∈ slice (f i) (α i)) ∧
          ∃ y ∈ Metric.closedBall (0 : E) 1, 1 - ε < ‖y‖ ∧
            ∀ i, x i + y ∈ slice (f i) (α i) ∧ x i - y ∈ slice (f i) (α i)) := rfl

/-- Unfolding characterization of `PaperLib.NormedSpace.HasSSD2P`. -/
@[grind =]
theorem hasSSD2P_iff :
    HasSSD2P E ↔
      ∀ (n : ℕ) (_ : 0 < n) (f : Fin n → StrongDual ℝ E)
        (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
        (α : Fin n → ℝ) (_ : ∀ i, 0 < α i) (ε : ℝ), 0 < ε →
        ∃ x : Fin n → E, (∀ i, x i ∈ slice (f i) (α i)) ∧
          ∃ y ∈ Metric.closedBall (0 : E) 1, 1 - ε < ‖y‖ ∧
            ∀ i, x i + y ∈ slice (f i) (α i) ∧ x i - y ∈ slice (f i) (α i) := Iff.rfl

end DiametralProperties

/-! ### Structural implications and pointwise characterizations -/

section Implications

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_mem_convexHull_lt_of_mem_closure {s : Set E} {z : E}
    (hz : z ∈ closure (convexHull ℝ s)) {xStar : StrongDual ℝ E} {c : ℝ} (hc : c < xStar z) :
    ∃ y ∈ s, c < xStar y := by
  obtain ⟨v, hv_gt, hv_hull⟩ := (_root_.mem_closure_iff.mp hz) { v : E | c < xStar v }
    (isOpen_lt continuous_const xStar.continuous) hc
  obtain ⟨ι, _, w, y, hw0, hw1, hy, hv_eq⟩ := mem_convexHull_iff_exists_fintype.mp hv_hull
  by_contra hnot
  push Not at hnot
  have hle : xStar v ≤ c := by
    rw [← hv_eq, map_sum]
    calc
      ∑ i, xStar (w i • y i) = ∑ i, w i * xStar (y i) := by simp only [map_smul, smul_eq_mul]
      _ ≤ ∑ i, w i * c :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hnot (y i) (hy i)) (hw0 i)
      _ = c := by rw [← Finset.sum_mul, hw1, one_mul]
  have hv_lt : c < xStar v := hv_gt
  linarith

private lemma exists_norm_one_dual_separating_deltaSet {x z : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) (hz : z ∈ Metric.closedBall (0 : E) 1)
    {ε : ℝ} (hε : 0 < ε) (hzK : z ∉ closure (convexHull ℝ (deltaSet x ε))) :
    ∃ xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1, ∃ α : ℝ, 0 < α ∧
      z ∈ slice xStar α ∧ ∀ y ∈ deltaSet x ε, y ∉ slice xStar α := by
  have hx1 : ‖x‖ = 1 := by simpa using hx
  have hnegx : -x ∈ closure (convexHull ℝ (deltaSet x ε)) := by
    refine subset_closure (subset_convexHull ℝ _
      (mem_deltaSet_iff.mpr ⟨by simpa using hx1.le, ?_⟩))
    rw [show x - (-x) = (2 : ℝ) • x by rw [sub_neg_eq_add, two_smul], norm_smul,
      Real.norm_of_nonneg (by norm_num), hx1]
    linarith
  obtain ⟨f, u, hfb, hfz⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hzK
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h1 := hfb (-x) hnegx; rw [h0, zero_apply] at h1 hfz; linarith
  have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm fun h0 ↦ hf_ne
    (ContinuousLinearMap.ext fun w ↦ norm_eq_zero.mp (le_antisymm
      (by simpa [h0] using f.le_opNorm w) (norm_nonneg _))))
  let xStar : StrongDual ℝ E := ‖f‖⁻¹ • f
  have hxStar_norm : ‖xStar‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
  have hxStar_z_le : xStar z ≤ 1 := (Real.le_norm_self _).trans ((xStar.le_opNorm z).trans
    (by rw [hxStar_norm, one_mul]; exact mem_closedBall_zero_iff.mp hz))
  have hlt : u / ‖f‖ < xStar z := by
    change u / ‖f‖ < ‖f‖⁻¹ * f z; rw [inv_mul_eq_div]; exact div_lt_div_of_pos_right hfz hf_pos
  refine ⟨xStar, by simpa [Metric.mem_sphere, dist_zero_right] using hxStar_norm,
    1 - u / ‖f‖, by linarith, mem_slice_iff.mpr ⟨mem_closedBall_zero_iff.mp hz, by linarith⟩,
    fun y hyK hy_slice ↦ ?_⟩
  have hy_lt : xStar y < u / ‖f‖ := by
    change ‖f‖⁻¹ * f y < u / ‖f‖; rw [inv_mul_eq_div]
    exact div_lt_div_of_pos_right (hfb y (subset_closure (subset_convexHull ℝ _ hyK))) hf_pos
  linarith [(mem_slice_iff.mp hy_slice).2]

/-- The attaining diametral local diameter-two property (`HasADLD2P`) implies the diametral local
diameter-two property (`HasDLD2P`). -/
theorem HasADLD2P.hasDLD2P (h : HasADLD2P E) : HasDLD2P E :=
  fun xStar hxStar α hα x hx _ _ ↦
    let ⟨y, hy, hd⟩ := h xStar hxStar α hα x hx; ⟨y, hy, by linarith⟩

/-- The diametral diameter-two property (`HasDD2P`) implies the diametral local diameter-two
property (`HasDLD2P`). -/
theorem HasDD2P.hasDLD2P (h : HasDD2P E) : HasDLD2P E := by
  intro xStar _ α _ x hx ε hε
  obtain ⟨U, hU, hslice⟩ := isOpen_toWeakSpace_slice_preimage xStar α
  obtain ⟨y, hy, hdist⟩ := h U hU x ⟨(hslice ▸ hx.1).1, hx.2⟩ ε hε
  exact ⟨y, hslice ▸ hy, hdist⟩

/-- The convex diametral local diameter-two property (`HasConvexDLD2P`) implies the local
diameter-two property (`HasLD2P`). -/
theorem HasConvexDLD2P.hasLD2P (h : HasConvexDLD2P E) : HasLD2P E := by
  rw [hasLD2P_iff_forall_lt]
  intro xStar hxStar α hα ε hε
  have hxStar_norm : ‖xStar‖ = 1 := by simpa using hxStar
  obtain ⟨z, hz_slice, hz_norm⟩ := exists_mem_slice_norm_eq_one hxStar (half_pos hα)
  obtain ⟨w, hw_hull, hw_dist⟩ :=
    Metric.mem_closure_iff.mp (h (mem_closedBall_zero_iff.mpr hz_norm.le)) (α / 2) (half_pos hα)
  have hw_gt : 1 - α < xStar w := by
    have hdiff : |xStar z - xStar w| ≤ ‖z - w‖ := by
      rw [← Real.norm_eq_abs, ← map_sub]; simpa [hxStar_norm] using xStar.le_opNorm (z - w)
    rw [dist_eq_norm] at hw_dist
    linarith [(abs_le.mp (hdiff.trans hw_dist.le)).2, (mem_slice_iff.mp hz_slice).2]
  obtain ⟨p, hp_delta, hp_gt⟩ :=
    exists_mem_convexHull_lt_of_mem_closure (subset_closure hw_hull) hw_gt
  have hp_slice : p ∈ slice xStar α :=
    mem_slice_iff.mpr ⟨(by simpa using hp_delta.mem_sphere : ‖p‖ = 1).le, hp_gt⟩
  obtain ⟨q, hq_delta, hq_gt⟩ :=
    exists_mem_convexHull_lt_of_mem_closure (hp_delta.2 (ε / 2) (half_pos hε)) hp_gt
  exact ⟨p, hp_slice, q, mem_slice_iff.mpr ⟨hq_delta.1, hq_gt⟩, by linarith [hq_delta.2]⟩

/-- The symmetric strong diameter-two property (`HasSSD2P`) implies the strong diameter-two
property (`HasSD2P`). -/
theorem HasSSD2P.hasSD2P (h : HasSSD2P E) : HasSD2P E := by
  rw [hasSD2P_iff_forall_lt]
  intro n hn w _ hw₁ f hf α hα ε hε
  obtain ⟨x, _, y, _, hy_norm, hxy⟩ := h n hn f hf α hα (ε / 2) (half_pos hε)
  refine ⟨∑ i, w i • (x i + y), ⟨fun i ↦ x i + y, fun i ↦ (hxy i).1, rfl⟩,
    ∑ i, w i • (x i - y), ⟨fun i ↦ x i - y, fun i ↦ (hxy i).2, rfl⟩, ?_⟩
  have hdiff : ∑ i, w i • (x i + y) - ∑ i, w i • (x i - y) = (2 : ℝ) • y := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n, w i • (x i + y) - w i • (x i - y) = (2 * w i) • y := fun i ↦ by
      rw [smul_add, smul_sub, two_mul, add_smul]; abel
    simp_rw [hterm, ← Finset.sum_smul, ← Finset.mul_sum, hw₁, mul_one]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- A real seminormed space satisfies `HasDLD2P` iff every unit vector is a delta point. -/
theorem hasDLD2P_iff_forall_isDeltaPoint :
    HasDLD2P E ↔ ∀ x ∈ Metric.sphere (0 : E) 1, IsDeltaPoint x := by
  constructor
  · intro h x hx
    refine ⟨hx, fun ε hε ↦ ?_⟩
    by_contra hxK
    obtain ⟨xStar, hxStar, α, hα, hx_slice, hnot⟩ := exists_norm_one_dual_separating_deltaSet
      hx (mem_closedBall_zero_iff.mpr (by simpa using hx.le)) hε hxK
    obtain ⟨y, hy_slice, hy_dist⟩ := h xStar hxStar α hα x ⟨hx_slice, hx⟩ ε hε
    exact hnot y ⟨(mem_slice_iff.mp hy_slice).1, hy_dist⟩ hy_slice
  · intro h xStar _ α _ x hx ε hε
    obtain ⟨y, hy_delta, hy_gt⟩ :=
      exists_mem_convexHull_lt_of_mem_closure ((h x hx.2).2 ε hε) (mem_slice_iff.mp hx.1).2
    exact ⟨y, mem_slice_iff.mpr ⟨hy_delta.1, hy_gt⟩, hy_delta.2⟩

/-- A real seminormed space satisfies `HasDaugavetProperty` iff every unit vector is a Daugavet
point. -/
theorem hasDaugavetProperty_iff_forall_isDaugavetPoint :
    HasDaugavetProperty E ↔ ∀ x ∈ Metric.sphere (0 : E) 1, IsDaugavetPoint x := by
  rw [hasDaugavetProperty_iff]
  constructor
  · intro h x hx
    refine ⟨hx, fun ε hε z hz ↦ ?_⟩
    by_contra hzK
    obtain ⟨xStar, hxStar, α, hα, _, hnot⟩ :=
      exists_norm_one_dual_separating_deltaSet hx hz hε hzK
    obtain ⟨y, hy_slice, hy_dist⟩ := h x hx xStar hxStar α hα ε hε
    exact hnot y ⟨(mem_slice_iff.mp hy_slice).1, hy_dist⟩ hy_slice
  · intro h x hx xStar hxStar α hα ε hε
    obtain ⟨z, hz_slice, hz_norm⟩ := exists_mem_slice_norm_eq_one hxStar hα
    obtain ⟨y, hy_delta, hy_gt⟩ := exists_mem_convexHull_lt_of_mem_closure
      ((h x hx).2 ε hε (mem_closedBall_zero_iff.mpr hz_norm.le)) (mem_slice_iff.mp hz_slice).2
    exact ⟨y, mem_slice_iff.mpr ⟨hy_delta.1, hy_gt⟩, hy_delta.2⟩

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_mem_slice_norm_add_smul_gt_aux (h : HasDaugavetProperty E) (u : E)
    {c : ℝ} (hc : 0 < c) {xStar : StrongDual ℝ E}
    (hxStar : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {α : ℝ} (hα : 0 < α)
    {η : ℝ} (hη : 0 < η) :
    ∃ y ∈ slice xStar α, ‖u‖ + c - η < ‖u + c • y‖ := by
  by_cases hu : ‖u‖ = 0
  · obtain ⟨y, hy, hy_norm⟩ := exists_mem_slice_norm_eq_one hxStar hα
    have htri := norm_sub_le (u + c • y) u
    rw [show (u + c • y) - u = c • y by abel, norm_smul, Real.norm_of_nonneg hc.le, hy_norm,
      mul_one, hu, add_zero] at htri
    exact ⟨y, hy, by linarith⟩
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    let x : E := ‖u‖⁻¹ • u
    have hx_norm : ‖x‖ = 1 := by
      simp [x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu]
    let M : ℝ := max ‖u‖ c
    have hM_pos : 0 < M := lt_of_lt_of_le hc (le_max_right _ _)
    obtain ⟨y, hy, hdist⟩ := (hasDaugavetProperty_iff_forall_lt.mp h) (-x)
      (by simpa [Metric.mem_sphere, dist_zero_right] using hx_norm) xStar hxStar α hα
      (η / M) (div_pos hη hM_pos)
    have hxy_gt : 2 - η / M < ‖x + y‖ := by
      rwa [show -x - y = -(x + y) by abel, norm_neg] at hdist
    have hM_gt : 2 * M - η < M * ‖x + y‖ := by
      have hmul := mul_lt_mul_of_pos_left hxy_gt hM_pos
      rwa [mul_sub, mul_div_cancel₀ _ hM_pos.ne', mul_comm M 2] at hmul
    have hu_eq : ‖u‖ • x = u := by simp [x, smul_smul, mul_inv_cancel₀ hu]
    have hsplit : M • (x + y) = (u + c • y) + ((M - ‖u‖) • x + (M - c) • y) := by
      rw [sub_smul, sub_smul, smul_add]; nth_rw 1 [← hu_eq]; abel
    have hMu : 0 ≤ M - ‖u‖ := sub_nonneg.mpr (le_max_left _ _)
    have hMc : 0 ≤ M - c := sub_nonneg.mpr (le_max_right _ _)
    have hnorm_le : ‖M • (x + y)‖ ≤ ‖u + c • y‖ + (2 * M - ‖u‖ - c) := by
      rw [hsplit]
      have htri := (norm_add_le (u + c • y) ((M - ‖u‖) • x + (M - c) • y)).trans
        (add_le_add le_rfl (norm_add_le ((M - ‖u‖) • x) ((M - c) • y)))
      rw [norm_smul (M - ‖u‖), norm_smul (M - c), Real.norm_of_nonneg hMu,
        Real.norm_of_nonneg hMc, hx_norm, mul_one] at htri
      have hy1 : (M - c) * ‖y‖ ≤ M - c := mul_le_of_le_one_right hMc (mem_slice_iff.mp hy).1
      linarith
    rw [norm_smul, Real.norm_of_nonneg hM_pos.le] at hnorm_le; exact ⟨y, hy, by linarith⟩

private lemma exists_forall_mem_slice_norm_sub_sum_gt_aux (h : HasDaugavetProperty E) :
    ∀ (n : ℕ) (u : E) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i)
      (f : Fin n → StrongDual ℝ E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
      (α : Fin n → ℝ) (_ : ∀ i, 0 < α i) (δ : ℝ) (_ : 0 < δ),
      ∃ y : Fin n → E, (∀ i, y i ∈ slice (f i) (α i)) ∧
        ‖u‖ + (∑ i, w i) - δ < ‖u - ∑ i, w i • y i‖
  | 0, u, _, _, _, _, _, _, δ, hδ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hδ]⟩
  | n + 1, u, w, hw, f, hf, α, hα, δ, hδ => by
      obtain ⟨y', hy', hgt'⟩ := exists_forall_mem_slice_norm_sub_sum_gt_aux h n u
        (fun i ↦ w i.castSucc) (fun i ↦ hw i.castSucc) (fun i ↦ f i.castSucc)
        (fun i ↦ hf i.castSucc) (fun i ↦ α i.castSucc) (fun i ↦ hα i.castSucc)
        (δ / 2) (half_pos hδ)
      obtain ⟨y_last, hy_last, hgt_last⟩ := exists_mem_slice_norm_add_smul_gt_aux h
        (-(u - ∑ i, w i.castSucc • y' i)) (hw (Fin.last n)) (hf (Fin.last n))
        (hα (Fin.last n)) (half_pos hδ)
      rw [norm_neg, show -(u - ∑ i, w i.castSucc • y' i) + w (Fin.last n) • y_last =
        -((u - ∑ i, w i.castSucc • y' i) - w (Fin.last n) • y_last) by abel, norm_neg] at hgt_last
      refine ⟨Fin.snoc y' y_last, Fin.lastCases (by simpa [Fin.snoc_last] using hy_last)
        (fun i ↦ by simpa [Fin.snoc_castSucc] using hy' i), ?_⟩
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [show u - (∑ i : Fin n, w i.castSucc • y' i + w (Fin.last n) • y_last) =
        (u - ∑ i : Fin n, w i.castSucc • y' i) - w (Fin.last n) • y_last by abel]
      linarith

/-- On any real normed space, the Daugavet property implies the diametral diameter-two property
(`HasDD2P`). -/
theorem HasDaugavetProperty.hasDD2P (h : HasDaugavetProperty E) : HasDD2P E := by
  intro U hU x hx ε hε
  have hx1 : ‖x‖ = 1 := by simpa using hx.2
  have : Nontrivial E := ⟨⟨x, 0, fun h0 ↦ by simp [h0] at hx1⟩⟩
  have hne : ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty :=
    ⟨x, hx.1, mem_closedBall_zero_iff.mpr hx1.le⟩
  obtain ⟨n, _, w, hw₀, hw₁, f, hf, α, hα, hsub⟩ :=
    exists_convexCombSlices_subset_of_isWeakOpen hU hne
  obtain ⟨y_fn, hy_fn, hgt⟩ :=
    exists_forall_mem_slice_norm_sub_sum_gt_aux h n x w hw₀ f hf α hα ε hε
  refine ⟨∑ i, w i • y_fn i, hsub ⟨y_fn, hy_fn, rfl⟩, ?_⟩
  rw [hx1, hw₁] at hgt; linarith

/-- No nontrivial finite-dimensional real normed space has the local diameter-two property
(`HasLD2P`). -/
theorem not_hasLD2P_of_finiteDimensional [Nontrivial E] [FiniteDimensional ℝ E] :
    ¬ HasLD2P E := by
  intro h
  let K : Set E := Metric.closedBall (0 : E) 1
  have hK_comp : IsCompact K := isCompact_closedBall 0 1
  have hK_conv : Convex ℝ K := convex_closedBall 0 1
  have hex_ne : (K.extremePoints ℝ).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hclos := closure_convexHull_extremePoints hK_comp hK_conv
    rw [hempty, convexHull_empty, closure_empty] at hclos
    exact hclos.symm.subset (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one))
  obtain ⟨e, he⟩ := hex_ne
  obtain ⟨l, c, hl_lt, hl_gt⟩ := hK_comp.exists_strongDual_slice_subset hK_conv he
    Metric.isOpen_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  let φ : StrongDual ℝ E := -l; let d : ℝ := -c
  have hd_lt : d < φ e := neg_lt_neg hl_lt
  have hd_gt : ∀ y ∈ K \ Metric.ball e (1 / 2), φ y < d := fun y hy ↦ neg_lt_neg (hl_gt y hy)
  obtain ⟨u, hu_norm⟩ := exists_norm_ne_zero E
  let v : E := ‖u‖⁻¹ • u
  have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, hu_norm]
  have hnot_both : ¬ (v ∈ Metric.ball e (1 / 2) ∧ -v ∈ Metric.ball e (1 / 2)) := by
    rintro ⟨hv_b, hnegv_b⟩
    have h3 : dist v (-v) = 2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul,
        Real.norm_of_nonneg (by norm_num), hv1, mul_one]
    linarith [dist_triangle v e (-v), Metric.mem_ball.mp hv_b, Metric.mem_ball'.mp hnegv_b]
  obtain ⟨w, hw⟩ : (K \ Metric.ball e (1 / 2)).Nonempty := by
    by_cases hv : v ∈ Metric.ball e (1 / 2)
    · exact ⟨-v, mem_closedBall_zero_iff.mpr (by simp [hv1]), fun hm ↦ hnot_both ⟨hv, hm⟩⟩
    · exact ⟨v, mem_closedBall_zero_iff.mpr hv1.le, hv⟩
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have h1 := hd_gt w hw; rw [h0, zero_apply] at h1 hd_lt; linarith
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  let xStar : StrongDual ℝ E := ‖φ‖⁻¹ • φ
  have hxStar_sphere : xStar ∈ Metric.sphere (0 : StrongDual ℝ E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le), inv_mul_cancel₀ hφ_pos.ne']
  have hφ_e_le : φ e ≤ ‖φ‖ := (Real.le_norm_self _).trans ((φ.le_opNorm e).trans
    (mul_le_of_le_one_right hφ_pos.le (mem_closedBall_zero_iff.mp (extremePoints_subset he))))
  let α : ℝ := (‖φ‖ - d) / ‖φ‖; have hα : 0 < α := div_pos (by linarith) hφ_pos
  have hslice_sub : slice xStar α ⊆ Metric.ball e (1 / 2) := by
    intro y hy; by_contra hy_not
    have hy_lt : φ y < d := hd_gt y ⟨slice_subset_closedBall xStar α hy, hy_not⟩
    have hmul : ‖φ‖ * (1 - α) < ‖φ‖ * xStar y :=
      mul_lt_mul_of_pos_left (mem_slice_iff.mp hy).2 hφ_pos
    have h1 : ‖φ‖ * (1 - α) = d := by dsimp [α]; field_simp [hφ_pos.ne']; ring
    have h2 : ‖φ‖ * xStar y = φ y := mul_inv_cancel_left₀ hφ_pos.ne' (φ y)
    linarith
  have hdiam_le : Metric.diam (slice xStar α) ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one fun a ha b hb ↦ ((dist_triangle a e b).trans_lt
      (by linarith [Metric.mem_ball.mp (hslice_sub ha), Metric.mem_ball'.mp (hslice_sub hb)])).le
  linarith [h xStar hxStar_sphere α hα]

private lemma exists_fin_strongDual_ball_subset_aux {U : Set (WeakSpace ℝ E)} (hU : IsOpen U)
    {x₀ : E} (hx₀ : toWeakSpace ℝ E x₀ ∈ U) :
    ∃ (m : ℕ) (g : Fin m → StrongDual ℝ E) (δ : ℝ), 0 < δ ∧
      { x : E | ∀ j : Fin m, |g j x - g j x₀| < δ } ⊆ (toWeakSpace ℝ E) ⁻¹' U := by
  let f : WeakSpace ℝ E → (StrongDual ℝ E → ℝ) := fun x φ ↦ φ ((toWeakSpace ℝ E).symm x)
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp
    (show @IsOpen (WeakSpace ℝ E) (TopologicalSpace.induced f Pi.topologicalSpace) U from hU)
  have hW_nhds := hW_open.mem_nhds (by rw [← Set.mem_preimage, hW_eq]; exact hx₀)
  rw [nhds_pi, Filter.mem_pi'] at hW_nhds
  obtain ⟨I, t, ht_nhds, hpi_sub⟩ := hW_nhds
  choose r hr_pos hr_sub using fun φ ↦ Metric.mem_nhds_iff.mp (by simpa [f] using ht_nhds φ)
  by_cases hI : I.Nonempty
  · refine ⟨I.card, fun j ↦ (I.equivFin.symm j).val, I.inf' hI r,
      (Finset.lt_inf'_iff hI).mpr fun φ _ ↦ hr_pos φ, fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    refine hpi_sub fun φ hφ ↦ hr_sub φ ?_
    have hgx : |φ x - φ x₀| < I.inf' hI r := by simpa using hx (I.equivFin ⟨φ, hφ⟩)
    simpa [f, Real.dist_eq] using hgx.trans_le (Finset.inf'_le r hφ)
  · refine ⟨0, Fin.elim0, 1, one_pos, fun _ _ ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    exact hpi_sub fun φ hφ ↦ False.elim (hI ⟨φ, hφ⟩)

private lemma exists_mem_weakOpen_sphere_of_not_finiteDimensional
    (hInf : ¬ FiniteDimensional ℝ E) {U : Set (WeakSpace ℝ E)} (hU : IsOpen U)
    (hne : ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty) :
    ((toWeakSpace ℝ E) ⁻¹' U ∩ Metric.sphere (0 : E) 1).Nonempty := by
  obtain ⟨x₀, hx₀U, hx₀_ball⟩ := hne
  by_cases hx₀_norm : ‖x₀‖ = 1
  · exact ⟨x₀, hx₀U, mem_sphere_zero_iff_norm.mpr hx₀_norm⟩
  have hx₀_lt : ‖x₀‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx₀_ball) hx₀_norm
  obtain ⟨m, g, δ, hδ, hg_sub⟩ := exists_fin_strongDual_ball_subset_aux hU hx₀U
  let T : E →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun j ↦ (g j).toLinearMap
  have hnot_inj : ¬ Function.Injective T :=
    fun hinj ↦ hInf (FiniteDimensional.of_injective T hinj)
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let t₁ : ℝ := (1 + ‖x₀‖) / ‖v‖; have ht₁_pos : 0 ≤ t₁ := by positivity
  have hγ_t₁ : 1 ≤ ‖x₀ + t₁ • v‖ := by
    have htri := norm_sub_le (x₀ + t₁ • v) x₀
    rw [show (x₀ + t₁ • v) - x₀ = t₁ • v by abel, norm_smul, Real.norm_of_nonneg ht₁_pos,
      show t₁ * ‖v‖ = 1 + ‖x₀‖ by dsimp [t₁]; field_simp [hv_norm.ne']] at htri
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc ht₁_pos (by fun_prop : Continuous (fun s : ℝ ↦
    ‖x₀ + s • v‖)).continuousOn ⟨by simpa using hx₀_lt.le, hγ_t₁⟩
  refine ⟨x₀ + t • v, hg_sub fun j ↦ ?_, mem_sphere_zero_iff_norm.mpr ht⟩
  have hv_j : g j v = 0 := congr_fun hv_ker j
  simpa [map_add, map_smul, hv_j] using hδ

/-- On any nontrivial real normed space, the diametral local diameter-two property (`HasDLD2P`)
implies the convex diametral local diameter-two property (`HasConvexDLD2P`). -/
theorem HasDLD2P.hasConvexDLD2P [Nontrivial E] (h : HasDLD2P E) : HasConvexDLD2P E := by
  have hdelta := hasDLD2P_iff_forall_isDeltaPoint.mp h
  intro z hz; refine subset_closure (convexHull_mono (fun x hx ↦ hdelta x hx) ?_)
  have hpair : ∀ (v : E) {a b : ℝ}, v ∈ Metric.sphere (0 : E) 1 → 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • v + b • (-v) ∈ convexHull ℝ (Metric.sphere (0 : E) 1) := fun v _ _ hv ha hb hab ↦
    convex_convexHull ℝ _ (subset_convexHull ℝ _ hv) (subset_convexHull ℝ _ (by simpa using hv))
      ha hb hab
  have hunit : ∀ {w : E}, w ≠ 0 → ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := fun hw ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  by_cases hz0 : z = 0
  · obtain ⟨u, hu⟩ := exists_norm_ne_zero E
    rw [show z = (1 / 2 : ℝ) • (‖u‖⁻¹ • u) + (1 / 2 : ℝ) • (-(‖u‖⁻¹ • u)) by
      rw [hz0, smul_neg]; abel]
    exact hpair _ (hunit (norm_ne_zero_iff.mp hu)) (by norm_num) (by norm_num) (by norm_num)
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    rw [show z = ((1 + ‖z‖) / 2) • (‖z‖⁻¹ • z) + ((1 - ‖z‖) / 2) • (-(‖z‖⁻¹ • z)) by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul,
        show (1 + ‖z‖) / 2 - (1 - ‖z‖) / 2 = ‖z‖ by ring, smul_smul,
        mul_inv_cancel₀ hz_pos.ne', one_smul]]
    exact hpair _ (hunit hz0) (by linarith) (by linarith) (by ring)

/-- On any nontrivial real normed space, the diametral diameter-two property (`HasDD2P`) implies
the diameter-two property (`HasD2P`). -/
theorem HasDD2P.hasD2P [Nontrivial E] (h : HasDD2P E) : HasD2P E := by
  have hInf : ¬ FiniteDimensional ℝ E := fun _ ↦
    not_hasLD2P_of_finiteDimensional (HasDD2P.hasDLD2P h).hasConvexDLD2P.hasLD2P
  rw [hasD2P_iff_forall_lt]
  intro U hU hne ε hε
  obtain ⟨x, hx⟩ := exists_mem_weakOpen_sphere_of_not_finiteDimensional hInf hU hne
  obtain ⟨y, hy, hdist⟩ := (hasDD2P_iff_forall_lt.mp h) U hU x hx ε hε
  exact ⟨x, ⟨hx.1, mem_closedBall_zero_iff.mpr (by simpa using hx.2.le)⟩, y, hy, hdist⟩

end Normed

end Implications

/-! ### Projection-norm characterizations of delta points -/

section ProjectionCharacterization

private lemma norm_sub_one_le_sqrt_two_mul {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜} {ε : ℝ}
    (hw_norm : ‖w‖ ≤ 1) (hw_re : 1 - ε ≤ RCLike.re w) :
    ‖w - 1‖ ≤ Real.sqrt (2 * ε) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hid : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 - 2 * RCLike.re w + 1 := by
    rw [← RCLike.normSq_eq_def', RCLike.normSq_apply, ← RCLike.normSq_eq_def',
      RCLike.normSq_apply]
    simp only [map_sub, RCLike.one_re, RCLike.one_im, sub_zero]; ring
  have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  linarith

private lemma not_mem_closure_convexHull_add_span_aux {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) {K : Set E}
    (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (hK_ball : K ⊆ Metric.closedBall (0 : E) 1) (hxK : x ∉ K) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    x ∉ closure ((fun p : E × ℝ ↦ p.1 + p.2 • ((RCLike.I : 𝕜) • x)) ''
      (convexHull ℝ (K ∪ Metric.closedBall (0 : E) r) ×ˢ Set.univ)) := by
  intro hx_clos
  have hx1 : ‖x‖ = 1 := by simpa using hx
  obtain ⟨φ, hφ_norm, hφ_x⟩ := exists_dual_vector 𝕜 x (by simp [hx1])
  have hφ_x1 : φ x = 1 := by simpa [hx1] using hφ_x
  have hconv_eq := hK_conv.convexHull_union (convex_closedBall (0 : E) r) hK_ne
    ⟨0, mem_closedBall_zero_iff.mpr (by simp [hr0.le])⟩
  suffices hclose : ∀ δ : ℝ, 0 < δ → ∃ k ∈ K, ‖x - k‖ < δ from
    hxK (hK_closed.closure_eq ▸ Metric.mem_closure_iff.mpr fun δ hδ ↦
      let ⟨k, hk, hd⟩ := hclose δ hδ; ⟨k, hk, by simpa [dist_eq_norm] using hd⟩)
  intro δ hδ
  let η : ℝ := min ((1 - r) * min (1 / 4) (δ / 16)) (min (δ / 8) ((δ / 16) ^ 2))
  have hη_pos : 0 < η := by positivity
  have hη1 : η ≤ (1 - r) * (1 / 4) :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hr1.le))
  have hη1' : η ≤ (1 - r) * (δ / 16) :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hr1.le))
  have hη2 : η ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ (δ / 16) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hx_clos η hη_pos
  rw [dist_eq_norm] at hz_dist
  rcases hz_mem with ⟨⟨w, t⟩, ⟨hw, -⟩, rfl⟩; dsimp only at hw hz_dist
  rw [hconv_eq, mem_convexJoin] at hw
  obtain ⟨k, hk, b, hb, a₀, a₁, ha₀, ha₁, ha_sum, hw_eq⟩ := hw
  have hk_norm : ‖k‖ ≤ 1 := mem_closedBall_zero_iff.mp (hK_ball hk)
  have hb_norm : ‖b‖ ≤ r := mem_closedBall_zero_iff.mp hb
  have hφz_diff : ‖φ (w + t • ((RCLike.I : 𝕜) • x)) - 1‖ < η := by
    rw [← hφ_x1, ← map_sub]
    exact (φ.le_opNorm _).trans_lt (by simpa [hφ_norm, norm_sub_rev] using hz_dist)
  have hre_z_gt : 1 - η < RCLike.re (φ (w + t • ((RCLike.I : 𝕜) • x))) := by
    have h1 := RCLike.re_le_norm (1 - φ (w + t • ((RCLike.I : 𝕜) • x)))
    rw [map_sub, RCLike.one_re, norm_sub_rev] at h1; linarith
  have hφt : φ (t • ((RCLike.I : 𝕜) • x)) = t • (RCLike.I : 𝕜) := by
    rw [← algebraMap_smul 𝕜 t, φ.map_smul, φ.map_smul, hφ_x1]; simp [Algebra.smul_def]
  have hre_I : RCLike.re (φ (t • ((RCLike.I : 𝕜) • x))) = 0 := by
    rw [hφt, RCLike.smul_re, RCLike.I_re, mul_zero]
  have hre_k_le : RCLike.re (φ k) ≤ 1 :=
    (RCLike.re_le_norm _).trans ((φ.le_opNorm k).trans (by rw [hφ_norm, one_mul]; exact hk_norm))
  have hre_b_le : RCLike.re (φ b) ≤ r :=
    (RCLike.re_le_norm _).trans ((φ.le_opNorm b).trans (by rw [hφ_norm, one_mul]; exact hb_norm))
  have hre_w : RCLike.re (φ (w + t • ((RCLike.I : 𝕜) • x))) =
      a₀ * RCLike.re (φ k) + a₁ * RCLike.re (φ b) := by
    rw [map_add, map_add, hre_I, add_zero, ← hw_eq, map_add, map_add,
      ← algebraMap_smul 𝕜 a₀ k, ← algebraMap_smul 𝕜 a₁ b, φ.map_smul, φ.map_smul,
      algebraMap_smul, algebraMap_smul, RCLike.smul_re, RCLike.smul_re]
  have hk1 : a₀ * RCLike.re (φ k) ≤ a₀ := mul_le_of_le_one_right ha₀ hre_k_le
  have hb1 : a₁ * RCLike.re (φ b) ≤ a₁ * r := mul_le_mul_of_nonneg_left hre_b_le ha₁
  have ha₁_lt : a₁ < η / (1 - r) :=
    (lt_div_iff₀ (sub_pos.mpr hr1)).mpr (by rw [hre_w] at hre_z_gt; linarith)
  have ha₁_quarter : a₁ < 1 / 4 :=
    ha₁_lt.trans_le ((div_le_iff₀ (sub_pos.mpr hr1)).mpr (by linarith [hη1]))
  have ha₀_half : 1 / 2 < a₀ := by linarith
  have hre_k_ge : 1 - 2 * η ≤ RCLike.re (φ k) := by
    have hbr : a₁ * r ≤ a₁ := mul_le_of_le_one_right ha₁ hr1.le
    have h2 : a₀ - a₀ * RCLike.re (φ k) < η := by rw [hre_w] at hre_z_gt; linarith
    have hhalf : (1 / 2) * (1 - RCLike.re (φ k)) ≤ a₀ * (1 - RCLike.re (φ k)) :=
      mul_le_mul_of_nonneg_right ha₀_half.le (by linarith)
    rw [mul_sub, mul_one] at hhalf; linarith [h2]
  have hφk_sub : ‖φ k - 1‖ ≤ 2 * Real.sqrt η := by
    have h := norm_sub_one_le_sqrt_two_mul
      ((φ.le_opNorm k).trans (by rw [hφ_norm, one_mul]; exact hk_norm)) hre_k_ge
    rwa [show 2 * (2 * η) = 2 ^ 2 * η by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)] at h
  have ht_norm : ‖t • ((RCLike.I : 𝕜) • x)‖ ≤ η + 2 * Real.sqrt η + 2 * a₁ := by
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
    · rw [hI0, zero_smul, smul_zero, norm_zero]; positivity
    · have him_eq : RCLike.im (φ (w + t • ((RCLike.I : 𝕜) • x)) - 1) =
          a₀ * RCLike.im (φ k - 1) + a₁ * RCLike.im (φ b - 1) + t := by
        rw [map_sub, map_add, map_add, hφt, ← hw_eq, map_add, map_add,
          ← algebraMap_smul 𝕜 a₀ k, ← algebraMap_smul 𝕜 a₁ b, φ.map_smul, φ.map_smul,
          algebraMap_smul, algebraMap_smul, RCLike.smul_im, RCLike.smul_im, RCLike.smul_im,
          RCLike.one_im, hI1, mul_one]; simp only [map_sub, RCLike.one_im, sub_zero]
      have hφz_im : |RCLike.im (φ (w + t • ((RCLike.I : 𝕜) • x)) - 1)| ≤ η :=
        (RCLike.abs_im_le_norm _).trans hφz_diff.le
      have hφk_im : |RCLike.im (φ k - 1)| ≤ 2 * Real.sqrt η :=
        (RCLike.abs_im_le_norm _).trans hφk_sub
      have hφb_im : |RCLike.im (φ b - 1)| ≤ 2 := by
        have hφb : ‖φ b‖ ≤ 1 := (φ.le_opNorm b).trans (by rw [hφ_norm, one_mul]; linarith)
        exact (RCLike.abs_im_le_norm _).trans ((norm_sub_le _ _).trans (by simp; linarith))
      have ht_abs : |t| ≤ η + 2 * Real.sqrt η + 2 * a₁ := by
        rw [show t = RCLike.im (φ (w + t • ((RCLike.I : 𝕜) • x)) - 1) -
            a₀ * RCLike.im (φ k - 1) - a₁ * RCLike.im (φ b - 1) by linarith]
        have htri := (abs_sub (RCLike.im (φ (w + t • ((RCLike.I : 𝕜) • x)) - 1) -
            a₀ * RCLike.im (φ k - 1)) (a₁ * RCLike.im (φ b - 1))).trans
          (add_le_add (abs_sub _ _) le_rfl)
        rw [abs_mul, abs_mul, abs_of_nonneg ha₀, abs_of_nonneg ha₁] at htri
        linarith [(mul_le_of_le_one_left (abs_nonneg (RCLike.im (φ k - 1)))
          (by linarith : a₀ ≤ 1)).trans hφk_im, mul_le_mul_of_nonneg_left hφb_im ha₁]
      have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
      rw [norm_smul, Real.norm_eq_abs, norm_smul, hx1, mul_one]
      exact (mul_le_of_le_one_right (abs_nonneg t) hI_le).trans ht_abs
  have hwk : ‖w - k‖ ≤ 2 * a₁ := by
    rw [show w - k = a₁ • (b - k) by
        rw [← hw_eq]; nth_rw 2 [← one_smul ℝ k]; rw [← ha_sum, add_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ha₁, mul_comm 2 a₁]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le b k).trans (by linarith)) ha₁
  have hsqrt_le : Real.sqrt η ≤ δ / 16 := Real.sqrt_le_iff.mpr ⟨by linarith, hη3⟩
  have ha₁_delta : a₁ ≤ δ / 16 :=
    (ha₁_lt.trans_le ((div_le_iff₀ (sub_pos.mpr hr1)).mpr (by linarith [hη1']))).le
  have htri1 := norm_sub_le_norm_sub_add_norm_sub x (w + t • ((RCLike.I : 𝕜) • x)) k
  rw [show w + t • ((RCLike.I : 𝕜) • x) - k =
      (w - k) + t • ((RCLike.I : 𝕜) • x) by abel] at htri1
  exact ⟨k, hk, by linarith [norm_add_le (w - k) (t • ((RCLike.I : 𝕜) • x))]⟩

/-- Rank-one projection characterization of delta points over any `RCLike` scalar field: a unit
vector `x` is a delta point iff `2 ≤ ‖ContinuousLinearMap.id 𝕜 E - xStar.smulRight x‖` for every
`xStar : StrongDual 𝕜 E` satisfying `xStar x = 1`. -/
theorem isDeltaPoint_iff_forall_opNorm_id_sub_proj_ge_two {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {x : E} :
    IsDeltaPoint x ↔
      x ∈ Metric.sphere (0 : E) 1 ∧
        ∀ xStar : StrongDual 𝕜 E, xStar x = 1 →
          2 ≤ ‖ContinuousLinearMap.id 𝕜 E - xStar.smulRight x‖ := by
  constructor
  · intro hx; refine ⟨hx.mem_sphere, fun xStar hxStar ↦ ?_⟩
    have hx1 : ‖x‖ = 1 := by simpa using hx.mem_sphere
    refine le_of_forall_pos_lt_add fun (δ : ℝ) hδ ↦ ?_
    let ε : ℝ := min (1 / 2) (min (δ / 4) ((δ / 16) ^ 2 / 2))
    have hε : 0 < ε := by positivity
    have hε_δ : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hsqrt : Real.sqrt (2 * ε) ≤ δ / 16 := Real.sqrt_le_iff.mpr ⟨by linarith, by
      have h := (min_le_right (1 / 2) _).trans (min_le_right (δ / 4) ((δ / 16) ^ 2 / 2))
      linarith⟩
    obtain ⟨v, hv_gt, hv_hull⟩ := (_root_.mem_closure_iff.mp (hx.2 ε hε))
      { v : E | 1 - ε < RCLike.re (xStar v) }
      (isOpen_lt continuous_const (RCLike.continuous_re.comp xStar.continuous))
      (by simp [hxStar, hε])
    obtain ⟨ι, _, w, y, hw0, hw1, hy, hv_eq⟩ := mem_convexHull_iff_exists_fintype.mp hv_hull
    have hex : ∃ i : ι, 1 - ε < RCLike.re (xStar (y i)) := by
      by_contra hnot; push Not at hnot
      have hle : RCLike.re (xStar v) ≤ 1 - ε := by
        rw [← hv_eq, map_sum, map_sum]
        calc ∑ i, RCLike.re (xStar (w i • y i)) = ∑ i, w i * RCLike.re (xStar (y i)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [← algebraMap_smul 𝕜 (w i) (y i), xStar.map_smul, algebraMap_smul,
                  RCLike.smul_re]
          _ ≤ ∑ i, w i * (1 - ε) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hnot i) (hw0 i)
          _ = 1 - ε := by rw [← Finset.sum_mul, hw1, one_mul]
      have hv_lt : 1 - ε < RCLike.re (xStar v) := hv_gt; linarith
    obtain ⟨i₀, hi₀⟩ := hex; have hyi : y i₀ ∈ deltaSet x ε := hy i₀
    set c : 𝕜 := xStar (y i₀)
    have hT_norm : 2 - δ < ‖(ContinuousLinearMap.id 𝕜 E - xStar.smulRight x) (y i₀)‖ := by
      change 2 - δ < ‖y i₀ - c • x‖
      by_cases hc : 3 ≤ ‖c‖
      · have htri := norm_sub_le (y i₀ - c • x) (y i₀)
        rw [show y i₀ - c • x - y i₀ = -(c • x) by abel,
          norm_neg, norm_smul, hx1, mul_one] at htri
        linarith [hyi.1]
      · push Not at hc; have hε_half : ε ≤ 1 / 2 := min_le_left _ _
        obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℝ (x - y i₀) (by linarith [hyi.2])
        let ψ : StrongDual 𝕜 E := StrongDual.extendRCLike φ
        have hψ_norm : ‖ψ‖ = 1 := (StrongDual.norm_extendRCLike φ).trans hφ_norm
        have hre_diff : 2 - ε ≤ RCLike.re (ψ x) - RCLike.re (ψ (y i₀)) := by
          rw [show RCLike.re (ψ x) - RCLike.re (ψ (y i₀)) = φ (x - y i₀) by
            rw [map_sub]; simp [ψ], hφ_val]; exact hyi.2
        have hψx_norm : ‖ψ x‖ ≤ 1 := (ψ.le_opNorm x).trans (by rw [hψ_norm, hx1, mul_one])
        have hψy_norm : ‖-ψ (y i₀)‖ ≤ 1 := by
          simpa [hψ_norm] using (ψ.le_opNorm (y i₀)).trans (by rw [hψ_norm, one_mul]; exact hyi.1)
        have hψx_sub : ‖ψ x - 1‖ ≤ Real.sqrt (2 * ε) := norm_sub_one_le_sqrt_two_mul hψx_norm
          (by linarith [(RCLike.re_le_norm _).trans hψy_norm, map_neg RCLike.re (ψ (y i₀))])
        have hψy_sub : ‖ψ (y i₀) + 1‖ ≤ Real.sqrt (2 * ε) := by
          rw [show ψ (y i₀) + 1 = -(-ψ (y i₀) - 1) by abel, norm_neg]
          exact norm_sub_one_le_sqrt_two_mul hψy_norm
            (by linarith [(RCLike.re_le_norm _).trans hψx_norm, map_neg RCLike.re (ψ (y i₀))])
        have hc1_ge : 2 - ε ≤ ‖c + 1‖ :=
          (show 2 - ε < RCLike.re (c + 1) by simp only [map_add, RCLike.one_re]; linarith)
            |>.le.trans (RCLike.re_le_norm _)
        have hlb : ‖c + 1‖ - ‖c‖ * ‖ψ x - 1‖ - ‖ψ (y i₀) + 1‖ ≤ ‖ψ (c • x - y i₀)‖ := by
          have h1 := norm_add_le ((c + 1) - ψ (c • x - y i₀)) (ψ (c • x - y i₀))
          rw [sub_add_cancel, show (c + 1) - ψ (c • x - y i₀) =
            (ψ (y i₀) + 1) - c * (ψ x - 1) by rw [map_sub, map_smul, smul_eq_mul]; ring] at h1
          have h2 := norm_sub_le (ψ (y i₀) + 1) (c * (ψ x - 1)); rw [norm_mul] at h2; linarith
        have hψ_le : ‖ψ (c • x - y i₀)‖ ≤ ‖y i₀ - c • x‖ := by
          rw [norm_sub_rev (y i₀)]; simpa [hψ_norm] using ψ.le_opNorm (c • x - y i₀)
        have hc_mul : ‖c‖ * ‖ψ x - 1‖ ≤ 3 * Real.sqrt (2 * ε) :=
          mul_le_mul hc.le hψx_sub (norm_nonneg _) (by norm_num)
        linarith
    have hle_op := (ContinuousLinearMap.id 𝕜 E - xStar.smulRight x).le_opNorm (y i₀)
    have hle_mul := mul_le_of_le_one_right
      (norm_nonneg (ContinuousLinearMap.id 𝕜 E - xStar.smulRight x)) hyi.1
    linarith
  · rintro ⟨hx, hnorm⟩; refine ⟨hx, fun ε₀ hε₀ ↦ ?_⟩; by_contra hxK₀
    let ε : ℝ := min ε₀ 1; have hε : 0 < ε := lt_min hε₀ one_pos
    have hε1 : ε ≤ 1 := min_le_right _ _
    have hxK : x ∉ closure (convexHull ℝ (deltaSet x ε)) := fun hx_mem ↦
      hxK₀ (closure_mono (convexHull_mono (deltaSet_mono x (min_le_left ε₀ 1))) hx_mem)
    let K : Set E := closure (convexHull ℝ (deltaSet x ε))
    let r : ℝ := 1 - ε / 8; have hr0 : 0 < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hK_negx : -x ∈ K := by
      refine subset_closure (subset_convexHull ℝ _
        (mem_deltaSet_iff.mpr ⟨by simpa using hx1.le, ?_⟩))
      rw [show x - (-x) = (2 : ℝ) • x by rw [sub_neg_eq_add, two_smul], norm_smul,
        Real.norm_of_nonneg (by norm_num), hx1]; linarith
    have hK_ball : K ⊆ Metric.closedBall (0 : E) 1 :=
      closure_minimal (convexHull_min (deltaSet_subset_closedBall x ε) (convex_closedBall 0 1))
        isClosed_closedBall
    let L : E × ℝ →ₗ[ℝ] E :=
      LinearMap.fst ℝ E ℝ + LinearMap.smulRight (LinearMap.snd ℝ E ℝ) ((RCLike.I : 𝕜) • x)
    let T : Set E := L '' (convexHull ℝ (K ∪ Metric.closedBall (0 : E) r) ×ˢ Set.univ)
    have hT_conv : Convex ℝ T := ((convex_convexHull ℝ _).prod convex_univ).linear_image L
    have hx_not_clos : x ∉ closure T := by
      simpa [T, L] using not_mem_closure_convexHull_add_span_aux hx
        (convex_convexHull ℝ _).closure isClosed_closure ⟨-x, hK_negx⟩ hK_ball hxK hr0 hr1
    obtain ⟨f, u, hfb, hfx⟩ :=
      geometric_hahn_banach_closed_point hT_conv.closure isClosed_closure hx_not_clos
    have h0_mem : (0 : E) ∈ T := ⟨(0, 0), ⟨subset_convexHull ℝ _ (Or.inr
      (mem_closedBall_zero_iff.mpr (by simp [hr0.le]))), trivial⟩, by simp [L]⟩
    have hf_pos : 0 < f x := by linarith [hfb 0 (subset_closure h0_mem), map_zero f]
    let f₀ : StrongDual ℝ E := (f x)⁻¹ • f
    have hf₀_x : f₀ x = 1 := by change (f x)⁻¹ * f x = 1; exact inv_mul_cancel₀ hf_pos.ne'
    let θ : ℝ := u / f x; have hθ_lt : θ < 1 := (div_lt_one hf_pos).mpr hfx
    have hf₀_T : ∀ z ∈ T, f₀ z < θ := fun z hz ↦ by
      change (f x)⁻¹ * f z < u / f x; rw [inv_mul_eq_div]
      exact div_lt_div_of_pos_right (hfb z (subset_closure hz)) hf_pos
    have hf₀_I : f₀ ((RCLike.I : 𝕜) • x) = 0 := by
      by_contra hne
      have hmem : ((1 : ℝ) / f₀ ((RCLike.I : 𝕜) • x)) • ((RCLike.I : 𝕜) • x) ∈ T :=
        ⟨(0, 1 / f₀ ((RCLike.I : 𝕜) • x)), ⟨subset_convexHull ℝ _ (Or.inr
          (mem_closedBall_zero_iff.mpr (by simp [hr0.le]))), trivial⟩, by simp [L]⟩
      have h1 := hf₀_T _ hmem; rw [map_smul, smul_eq_mul, one_div_mul_cancel hne] at h1; linarith
    let xStar : StrongDual 𝕜 E := StrongDual.extendRCLike f₀
    have hxStar_x : xStar x = 1 := by apply RCLike.ext <;> simp [xStar, hf₀_x, hf₀_I]
    have hxStar_norm : ‖xStar‖ ≤ 1 / r := by
      rw [StrongDual.norm_extendRCLike]
      refine ContinuousLinearMap.opNorm_bound_of_ball_bound hr0 1 f₀ fun z hz ↦ ?_
      have hball : ∀ w ∈ Metric.closedBall (0 : E) r, f₀ w < 1 := fun w hw ↦
        (hf₀_T w ⟨(w, 0), ⟨subset_convexHull ℝ _ (Or.inr hw), trivial⟩, by simp [L]⟩).trans hθ_lt
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [map_neg f₀ z ▸ hball (-z) (by simpa using hz)], (hball z hz).le⟩
    let α : ℝ := min (1 - θ) (ε / 4)
    have hα_pos : 0 < α := lt_min (sub_pos.mpr hθ_lt) (by linarith)
    have hα_le : α ≤ ε / 4 := min_le_right _ _
    have hα_θ : θ ≤ 1 - α := by linarith [min_le_left (1 - θ) (ε / 4)]
    have hnot_delta : ∀ u : E, ‖u‖ ≤ 1 → 1 - α ≤ RCLike.re (xStar u) → ‖x - u‖ < 2 - ε := by
      intro u hu_norm hu_re; by_contra hnot; push Not at hnot
      have hu_lt : RCLike.re (xStar u) < θ := by
        simpa [xStar] using hf₀_T u ⟨(u, 0), ⟨subset_convexHull ℝ _ (Or.inl (subset_closure
          (subset_convexHull ℝ _ ⟨hu_norm, hnot⟩))), trivial⟩, by simp [L]⟩
      linarith
    let M : ℝ := max (2 - ε / 2) (2 - α)
    have hM_lt : M < 2 := max_lt (by linarith) (by linarith)
    have hT_bound : ∀ y ∈ Metric.closedBall (0 : E) 1,
        ‖(ContinuousLinearMap.id 𝕜 E - xStar.smulRight x) y‖ ≤ M := by
      intro y hy; change ‖y - (xStar y) • x‖ ≤ M
      have hy_norm : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
      set c : 𝕜 := xStar y
      by_cases hc1 : ‖c‖ < 1 - α
      · have hle : ‖y - c • x‖ ≤ ‖y‖ + ‖c‖ := by
          simpa [norm_smul, hx1] using norm_sub_le y (c • x)
        exact hle.trans ((by linarith : ‖y‖ + ‖c‖ ≤ 2 - α).trans (le_max_right _ _))
      · push Not at hc1; have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        by_cases hc2 : ‖c‖ < 1
        · let u : E := ((‖c‖ : 𝕜) * c⁻¹) • y
          have hu_coeff : ‖(‖c‖ : 𝕜) * c⁻¹‖ = 1 := by
            rw [norm_mul, norm_inv, RCLike.norm_of_nonneg (norm_nonneg c),
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc_ne)]
          have hu_norm : ‖u‖ ≤ 1 := by simpa [u, norm_smul, hu_coeff] using hy_norm
          have hu_val : xStar u = (‖c‖ : 𝕜) := by
            simp [u, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc_ne, c]
          have hxu : ‖x - u‖ < 2 - ε := hnot_delta u hu_norm (by simpa [hu_val] using hc1)
          have hrot : ((‖c‖ : 𝕜) * c⁻¹) • (y - c • x) = (u - x) + (1 - ‖c‖) • x := by
            rw [smul_sub, smul_smul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one,
              ← algebraMap_smul 𝕜 (1 - ‖c‖) x, map_sub, map_one, sub_smul, one_smul]; abel
          have hle : ‖y - c • x‖ ≤ ‖u - x‖ + (1 - ‖c‖) := by
            rw [show ‖y - c • x‖ = ‖(u - x) + (1 - ‖c‖) • x‖ by
                rw [← hrot, norm_smul, hu_coeff, one_mul]]
            exact (norm_add_le _ _).trans (le_of_eq (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), hx1, mul_one]))
          rw [norm_sub_rev u x] at hle
          exact (by linarith : ‖y - c • x‖ ≤ 2 - ε / 2).trans (le_max_left _ _)
        · push Not at hc2; let w : E := c⁻¹ • y
          have hw_norm : ‖w‖ ≤ 1 := by
            rw [norm_smul, norm_inv]
            exact (mul_le_mul_of_nonneg_left hy_norm (inv_nonneg.mpr (norm_nonneg c))).trans
              (by simpa using inv_le_one_of_one_le₀ hc2)
          have hxw : ‖x - w‖ < 2 - ε := hnot_delta w hw_norm (by
            simp [w, map_smul, smul_eq_mul, inv_mul_cancel₀ hc_ne, c]; linarith)
          have hc_le_inv : ‖c‖ ≤ 1 / r := (xStar.le_opNorm y).trans
            ((mul_le_mul hxStar_norm hy_norm (norm_nonneg y) (by positivity)).trans (by simp))
          have hdiv : (2 - ε) / r ≤ 2 - ε / 2 := by
            rw [div_le_iff₀ hr0]; dsimp [r]
            linarith [sq_nonneg ε, show (2 - ε / 2) * (1 - ε / 8) =
              2 - 3 / 4 * ε + ε ^ 2 / 16 by ring]
          have hle : ‖y - c • x‖ ≤ (1 / r) * (2 - ε) := by
            rw [show y - c • x = c • (w - x) by rw [smul_sub, smul_smul, mul_inv_cancel₀ hc_ne,
              one_smul], norm_smul, norm_sub_rev w x]
            exact mul_le_mul hc_le_inv hxw.le (norm_nonneg _) (by positivity)
          rw [one_div_mul_eq_div] at hle; exact (hle.trans hdiv).trans (le_max_left _ _)
    have hop : ‖ContinuousLinearMap.id 𝕜 E - xStar.smulRight x‖ ≤ M := by
      refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (by linarith) (le_max_left _ _))
        fun y ↦ ?_
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hz_bound := hT_bound ((‖y‖⁻¹ : ℝ) • y) (by rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne'])
        rw [show (ContinuousLinearMap.id 𝕜 E - xStar.smulRight x) y =
            ‖y‖ • (ContinuousLinearMap.id 𝕜 E - xStar.smulRight x) ((‖y‖⁻¹ : ℝ) • y) by
          conv_lhs => rw [← show ‖y‖ • ((‖y‖⁻¹ : ℝ) • y) = y by simp [smul_smul, hy_pos.ne'],
            ← algebraMap_smul 𝕜 ‖y‖, map_smul, algebraMap_smul],
          norm_smul, Real.norm_of_nonneg hy_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hz_bound hy_pos.le
    linarith [hnorm xStar hxStar_x]

/-- Rank-one projection characterization of delta points over `ℝ`: a unit vector `x` is a delta
point iff `2 ≤ ‖ContinuousLinearMap.id ℝ E - xStar.smulRight x‖` for every
`xStar : StrongDual ℝ E` satisfying `xStar x = 1`. -/
theorem isDeltaPoint_iff_forall_opNorm_id_sub_proj_ge_two_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} :
    IsDeltaPoint x ↔
      x ∈ Metric.sphere (0 : E) 1 ∧
        ∀ xStar : StrongDual ℝ E, xStar x = 1 →
          2 ≤ ‖ContinuousLinearMap.id ℝ E - xStar.smulRight x‖ :=
  isDeltaPoint_iff_forall_opNorm_id_sub_proj_ge_two (𝕜 := ℝ)

end ProjectionCharacterization

/-! ### `ℓ_∞`-product stability of `HasD2P` -/

section ProdTop

/-- Product stability of `HasD2P`: if `E` has the diameter-two property (`HasD2P`), then the
`ℓ_∞`-product `WithLp ⊤ (E × F)` also has `HasD2P` for any real seminormed space `F`. -/
theorem HasD2P.prod_top {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (hE : HasD2P E) :
    HasD2P (WithLp ⊤ (E × F)) := by
  rw [hasD2P_iff_forall_lt]
  intro U hU ⟨z₀, hz₀U, hz₀_ball⟩ ε hε
  let ι : E →L[ℝ] WithLp ⊤ (E × F) :=
    ((WithLp.prodEquivₗᵢ (𝕜 := ℝ) (α := E) (β := F)).symm :
      E × F →L[ℝ] WithLp ⊤ (E × F)).comp (ContinuousLinearMap.inl ℝ E F)
  let g : WeakSpace ℝ E → WeakSpace ℝ (WithLp ⊤ (E × F)) :=
    fun u ↦ WeakSpace.map ι u + toWeakSpace ℝ (WithLp ⊤ (E × F)) (WithLp.toLp ⊤ (0, z₀.snd))
  have hg_apply : ∀ x : E, g (toWeakSpace ℝ E x) =
      toWeakSpace ℝ (WithLp ⊤ (E × F)) (WithLp.toLp ⊤ (x, z₀.snd)) := fun x ↦ by
    change toWeakSpace ℝ _ (WithLp.toLp ⊤ (x, 0)) +
      toWeakSpace ℝ _ (WithLp.toLp ⊤ (0, z₀.snd)) = _
    rw [← map_add, ← WithLp.toLp_add]; simp
  obtain ⟨x₁, hx₁, x₂, hx₂, hdist⟩ := (hasD2P_iff_forall_lt.mp hE) (g ⁻¹' U)
    (hU.preimage ((WeakSpace.map ι).continuous.add continuous_const))
    ⟨z₀.fst, by rw [Set.mem_preimage, Set.mem_preimage, hg_apply]; exact hz₀U,
      mem_closedBall_zero_iff.mpr ((WithLp.norm_fst_le E z₀).trans
        (mem_closedBall_zero_iff.mp hz₀_ball))⟩ ε hε
  have hy₀_norm : ‖z₀.snd‖ ≤ 1 :=
    (WithLp.norm_snd_le E z₀).trans (mem_closedBall_zero_iff.mp hz₀_ball)
  refine ⟨WithLp.toLp ⊤ (x₁, z₀.snd), ⟨by simpa [hg_apply] using hx₁.1, ?_⟩,
    WithLp.toLp ⊤ (x₂, z₀.snd), ⟨by simpa [hg_apply] using hx₂.1, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, WithLp.prod_norm_toLp, Prod.norm_def]
    exact max_le (mem_closedBall_zero_iff.mp hx₁.2) hy₀_norm
  · rw [mem_closedBall_zero_iff, WithLp.prod_norm_toLp, Prod.norm_def]
    exact max_le (mem_closedBall_zero_iff.mp hx₂.2) hy₀_norm
  · have hdiff : WithLp.toLp ⊤ (x₁, z₀.snd) - WithLp.toLp ⊤ (x₂, z₀.snd) =
        WithLp.toLp ⊤ (x₁ - x₂, (0 : F)) := by rw [← WithLp.toLp_sub]; simp
    simpa [hdiff] using hdist

end ProdTop

/-! ### `RCLike` weak-space and slice-extension bridges -/

section RCLikeBridges

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Description of a real slice via the `RCLike` extension `StrongDual.extendRCLike`. -/
theorem slice_extendRCLike (f : StrongDual ℝ E) (α : ℝ) :
    slice f α =
      { x : E | ‖x‖ ≤ 1 ∧ 1 - α < RCLike.re (StrongDual.extendRCLike (𝕜 := 𝕜) f x) } := by
  ext x; simp [mem_slice_iff]

/-- Description of the slice of the real restriction of a `𝕜`-linear functional
`g : StrongDual 𝕜 E`. -/
theorem slice_extendRCLike_symm (g : StrongDual 𝕜 E) (α : ℝ) :
    slice ((StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).symm g) α =
      { x : E | ‖x‖ ≤ 1 ∧ 1 - α < RCLike.re (g x) } := by
  ext x; simp [mem_slice_iff, StrongDual.extendRCLikeₗᵢ_symm_apply]

/-- Description of `convexCombSlices` via `StrongDual.extendRCLike`. -/
theorem convexCombSlices_extendRCLike (n : ℕ) (w : Fin n → ℝ) (f : Fin n → StrongDual ℝ E)
    (α : Fin n → ℝ) :
    convexCombSlices n w f α =
      { x : E | ∃ y : Fin n → E,
        (∀ i, ‖y i‖ ≤ 1 ∧ 1 - α i < RCLike.re (StrongDual.extendRCLike (𝕜 := 𝕜) (f i) (y i))) ∧
          x = ∑ i, w i • y i } := by
  ext x; simp [mem_convexCombSlices_iff, slice_extendRCLike (𝕜 := 𝕜)]

private lemma extendRCLike_sphere {f : StrongDual ℝ E}
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ E) 1) :
    StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E) f ∈ Metric.sphere (0 : StrongDual 𝕜 E) 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using hf

private lemma extendRCLike_symm_sphere {g : StrongDual 𝕜 E}
    (hg : g ∈ Metric.sphere (0 : StrongDual 𝕜 E) 1) :
    (StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)).symm g ∈
      Metric.sphere (0 : StrongDual ℝ E) 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using hg

/-- `HasLD2P E` characterized directly in terms of `StrongDual 𝕜 E`. -/
theorem hasLD2P_iff_rclike :
    HasLD2P E ↔
      ∀ (f : StrongDual 𝕜 E), f ∈ Metric.sphere (0 : StrongDual 𝕜 E) 1 →
        ∀ α : ℝ, 0 < α → Metric.diam { x : E | ‖x‖ ≤ 1 ∧ 1 - α < RCLike.re (f x) } = 2 := by
  let e := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)
  exact ⟨fun h f hf α hα ↦ (slice_extendRCLike_symm f α) ▸ h (e.symm f)
      (extendRCLike_symm_sphere hf) α hα,
    fun h fr hfr α hα ↦ (slice_extendRCLike (𝕜 := 𝕜) fr α).symm ▸ h (e fr)
      (extendRCLike_sphere hfr) α hα⟩

/-- `HasD2P E` characterized directly in terms of `WeakSpace 𝕜 E`. -/
theorem hasD2P_iff_rclike :
    HasD2P E ↔
      ∀ U : Set (WeakSpace 𝕜 E), IsOpen U →
        ((toWeakSpace 𝕜 E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1).Nonempty →
          Metric.diam ((toWeakSpace 𝕜 E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1) = 2 := by
  let e := WeakSpace.restrictScalars (𝕜 := 𝕜) (E := E)
  have hpre₁ (U : Set (WeakSpace 𝕜 E)) :
      (toWeakSpace ℝ E) ⁻¹' (e.symm ⁻¹' U) = (toWeakSpace 𝕜 E) ⁻¹' U := by
    ext x; simp [e]
  have hpre₂ (V : Set (WeakSpace ℝ E)) :
      (toWeakSpace 𝕜 E) ⁻¹' (e ⁻¹' V) = (toWeakSpace ℝ E) ⁻¹' V := by
    ext x; simp [e]
  exact ⟨fun h U hU hne ↦
      hpre₁ U ▸ h (e.symm ⁻¹' U) (hU.preimage e.symm.continuous) ((hpre₁ U).symm ▸ hne),
    fun h V hV hne ↦
      hpre₂ V ▸ h (e ⁻¹' V) (hV.preimage e.continuous) ((hpre₂ V).symm ▸ hne)⟩

/-- `HasSD2P E` characterized directly in terms of `StrongDual 𝕜 E`. -/
theorem hasSD2P_iff_rclike :
    HasSD2P E ↔
      ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (_ : ∀ i, 0 < w i) (_ : ∑ i, w i = 1)
        (f : Fin n → StrongDual 𝕜 E) (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual 𝕜 E) 1)
        (α : Fin n → ℝ) (_ : ∀ i, 0 < α i),
        Metric.diam { x : E | ∃ y : Fin n → E,
          (∀ i, ‖y i‖ ≤ 1 ∧ 1 - α i < RCLike.re (f i (y i))) ∧ x = ∑ i, w i • y i } = 2 := by
  let e := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)
  refine ⟨fun h n hn w hw hw₁ f hf α hα ↦ ?_, fun h n hn w hw hw₁ fr hfr α hα ↦ ?_⟩
  · have heq : { x : E | ∃ y : Fin n → E,
        (∀ i, ‖y i‖ ≤ 1 ∧ 1 - α i < RCLike.re (f i (y i))) ∧ x = ∑ i, w i • y i } =
        convexCombSlices n w (fun i ↦ e.symm (f i)) α := by
      ext x; simp [mem_convexCombSlices_iff, e, StrongDual.extendRCLikeₗᵢ_symm_apply]
    exact heq ▸ h n hn w hw hw₁ (fun i ↦ e.symm (f i))
      (fun i ↦ extendRCLike_symm_sphere (hf i)) α hα
  · rw [convexCombSlices_extendRCLike (𝕜 := 𝕜)]
    exact h n hn w hw hw₁ (fun i ↦ e (fr i)) (fun i ↦ extendRCLike_sphere (hfr i)) α hα

/-- `HasDaugavetProperty E` characterized directly in terms of `StrongDual 𝕜 E`. -/
theorem hasDaugavetProperty_iff_rclike :
    HasDaugavetProperty E ↔
      ∀ x ∈ Metric.sphere (0 : E) 1, ∀ (f : StrongDual 𝕜 E),
        f ∈ Metric.sphere (0 : StrongDual 𝕜 E) 1 → ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε →
          ∃ y ∈ { u : E | ‖u‖ ≤ 1 ∧ 1 - α < RCLike.re (f u) }, 2 - ε ≤ ‖x - y‖ := by
  let e := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)
  rw [hasDaugavetProperty_iff]
  exact ⟨fun h x hx f hf α hα ε hε ↦
      let ⟨y, hy, hd⟩ := h x hx (e.symm f) (extendRCLike_symm_sphere hf) α hα ε hε
      ⟨y, (slice_extendRCLike_symm f α).subset hy, hd⟩,
    fun h x hx fr hfr α hα ε hε ↦
      let ⟨y, hy, hd⟩ := h x hx (e fr) (extendRCLike_sphere hfr) α hα ε hε
      ⟨y, (slice_extendRCLike (𝕜 := 𝕜) fr α).symm.subset hy, hd⟩⟩

/-- `HasDD2P E` characterized directly in terms of `WeakSpace 𝕜 E`. -/
theorem hasDD2P_iff_rclike :
    HasDD2P E ↔
      ∀ U : Set (WeakSpace 𝕜 E), IsOpen U →
        ∀ x ∈ (toWeakSpace 𝕜 E) ⁻¹' U ∩ Metric.sphere (0 : E) 1,
          ∀ ε : ℝ, 0 < ε →
            ∃ y ∈ (toWeakSpace 𝕜 E) ⁻¹' U ∩ Metric.closedBall (0 : E) 1, 2 - ε ≤ ‖x - y‖ := by
  let e := WeakSpace.restrictScalars (𝕜 := 𝕜) (E := E)
  have hpre₁ (U : Set (WeakSpace 𝕜 E)) :
      (toWeakSpace ℝ E) ⁻¹' (e.symm ⁻¹' U) = (toWeakSpace 𝕜 E) ⁻¹' U := by
    ext x; simp [e]
  have hpre₂ (V : Set (WeakSpace ℝ E)) :
      (toWeakSpace 𝕜 E) ⁻¹' (e ⁻¹' V) = (toWeakSpace ℝ E) ⁻¹' V := by
    ext x; simp [e]
  exact ⟨fun h U hU x hx ε hε ↦
      hpre₁ U ▸ h (e.symm ⁻¹' U) (hU.preimage e.symm.continuous) x ((hpre₁ U).symm ▸ hx) ε hε,
    fun h V hV x hx ε hε ↦
      hpre₂ V ▸ h (e ⁻¹' V) (hV.preimage e.continuous) x ((hpre₂ V).symm ▸ hx) ε hε⟩

/-- `HasDLD2P E` characterized directly in terms of `StrongDual 𝕜 E`. -/
theorem hasDLD2P_iff_rclike :
    HasDLD2P E ↔
      ∀ (f : StrongDual 𝕜 E), f ∈ Metric.sphere (0 : StrongDual 𝕜 E) 1 →
        ∀ α : ℝ, 0 < α →
          ∀ x ∈ { u : E | ‖u‖ ≤ 1 ∧ 1 - α < RCLike.re (f u) } ∩ Metric.sphere (0 : E) 1,
            ∀ ε : ℝ, 0 < ε →
              ∃ y ∈ { u : E | ‖u‖ ≤ 1 ∧ 1 - α < RCLike.re (f u) }, 2 - ε ≤ ‖x - y‖ := by
  let e := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)
  exact ⟨fun h f hf α hα x hx ε hε ↦
      h (e.symm f) (extendRCLike_symm_sphere hf) α hα x
        ((slice_extendRCLike_symm f α).symm ▸ hx) ε hε |> fun ⟨y, hy, hd⟩ ↦
        ⟨y, (slice_extendRCLike_symm f α).subset hy, hd⟩,
    fun h fr hfr α hα x hx ε hε ↦
      h (e fr) (extendRCLike_sphere hfr) α hα x
        ((slice_extendRCLike (𝕜 := 𝕜) fr α) ▸ hx) ε hε |> fun ⟨y, hy, hd⟩ ↦
        ⟨y, (slice_extendRCLike (𝕜 := 𝕜) fr α).symm.subset hy, hd⟩⟩

/-- `HasSSD2P E` characterized directly in terms of `StrongDual 𝕜 E`. -/
theorem hasSSD2P_iff_rclike :
    HasSSD2P E ↔
      ∀ (n : ℕ) (_ : 0 < n) (f : Fin n → StrongDual 𝕜 E)
        (_ : ∀ i, f i ∈ Metric.sphere (0 : StrongDual 𝕜 E) 1)
        (α : Fin n → ℝ) (_ : ∀ i, 0 < α i) (ε : ℝ), 0 < ε →
        ∃ x : Fin n → E, (∀ i, ‖x i‖ ≤ 1 ∧ 1 - α i < RCLike.re (f i (x i))) ∧
          ∃ y ∈ Metric.closedBall (0 : E) 1, 1 - ε < ‖y‖ ∧
            ∀ i, (‖x i + y‖ ≤ 1 ∧ 1 - α i < RCLike.re (f i (x i + y))) ∧
              (‖x i - y‖ ≤ 1 ∧ 1 - α i < RCLike.re (f i (x i - y))) := by
  let e := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := E)
  refine ⟨fun h n hn f hf α hα ε hε ↦ ?_, fun h n hn fr hfr α hα ε hε ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hy_norm, hxy⟩ := h n hn (fun i ↦ e.symm (f i))
      (fun i ↦ extendRCLike_symm_sphere (hf i)) α hα ε hε
    exact ⟨x, fun i ↦ (slice_extendRCLike_symm (f i) (α i)).subset (hx i), y, hy, hy_norm,
      fun i ↦ ⟨(slice_extendRCLike_symm (f i) (α i)).subset (hxy i).1,
        (slice_extendRCLike_symm (f i) (α i)).subset (hxy i).2⟩⟩
  · obtain ⟨x, hx, y, hy, hy_norm, hxy⟩ := h n hn (fun i ↦ e (fr i))
      (fun i ↦ extendRCLike_sphere (hfr i)) α hα ε hε
    exact ⟨x, fun i ↦ (slice_extendRCLike (𝕜 := 𝕜) (fr i) (α i)).symm.subset (hx i), y, hy,
      hy_norm, fun i ↦ ⟨(slice_extendRCLike (𝕜 := 𝕜) (fr i) (α i)).symm.subset (hxy i).1,
        (slice_extendRCLike (𝕜 := 𝕜) (fr i) (α i)).symm.subset (hxy i).2⟩⟩

end RCLikeBridges

/-! ### Real linear-isometric invariance -/

section LinearIsometryTransfer

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma image_deltaSet_lie (e : E ≃ₗᵢ[ℝ] F) (x : E) (ε : ℝ) :
    e '' deltaSet x ε = deltaSet (e x) ε := by
  ext y; rw [e.image_eq_preimage_symm]
  simp only [Set.mem_preimage, mem_deltaSet_iff, e.symm.norm_map]
  exact and_congr_right fun _ ↦ by
    rw [← e.symm.norm_map (e x - y), map_sub, e.symm_apply_apply]

private lemma image_closure_convexHull_deltaSet_lie (e : E ≃ₗᵢ[ℝ] F) (x : E) (ε : ℝ) :
    e '' closure (convexHull ℝ (deltaSet x ε)) = closure (convexHull ℝ (deltaSet (e x) ε)) := by
  change e.toHomeomorph '' _ = _; rw [e.toHomeomorph.image_closure]
  change closure ((e.toLinearEquiv.toLinearMap) '' convexHull ℝ (deltaSet x ε)) = _
  rw [(e.toLinearEquiv.toLinearMap).image_convexHull]; congr 2; exact image_deltaSet_lie e x ε

private lemma opNorm_comp_lie (yStar : StrongDual ℝ F) (e : E ≃ₗᵢ[ℝ] F) :
    ‖yStar.comp (e : E →L[ℝ] F)‖ = ‖yStar‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg yStar) fun x ↦ by
      simpa [e.norm_map] using yStar.le_opNorm (e x))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      simpa [e.apply_symm_apply, e.symm.norm_map] using
        (yStar.comp (e : E →L[ℝ] F)).le_opNorm (e.symm y))

private lemma comp_lie_mem_sphere_iff {yStar : StrongDual ℝ F} (e : E ≃ₗᵢ[ℝ] F) :
    yStar.comp (e : E →L[ℝ] F) ∈ Metric.sphere (0 : StrongDual ℝ E) 1 ↔
      yStar ∈ Metric.sphere (0 : StrongDual ℝ F) 1 := by
  simp only [Metric.mem_sphere, dist_zero_right, opNorm_comp_lie]

private lemma image_slice_lie (e : E ≃ₗᵢ[ℝ] F) (yStar : StrongDual ℝ F) (α : ℝ) :
    e '' slice (yStar.comp (e : E →L[ℝ] F)) α = slice yStar α := by
  ext y; rw [e.image_eq_preimage_symm]
  simp [mem_slice_iff, e.apply_symm_apply, e.symm.norm_map]

private lemma HasDLD2P.of_lie (e : E ≃ₗᵢ[ℝ] F) (h : HasDLD2P E) : HasDLD2P F := by
  intro yStar hyStar α hα y hy ε hε
  obtain ⟨z, hz, hd⟩ := h (yStar.comp (e : E →L[ℝ] F))
    ((comp_lie_mem_sphere_iff e).mpr hyStar) α hα (e.symm y)
    ⟨mem_slice_iff.mpr ⟨by simpa [e.symm.norm_map] using hy.1.1,
      by simpa [e.apply_symm_apply] using hy.1.2⟩,
      mem_sphere_zero_iff_norm.mpr (by simpa [e.symm.norm_map] using hy.2)⟩ ε hε
  refine ⟨e z, image_slice_lie e yStar α ▸ Set.mem_image_of_mem e hz, ?_⟩
  rwa [← e.norm_map (e.symm y - z), map_sub, e.apply_symm_apply] at hd

private lemma HasDD2P.of_lie (e : E ≃ₗᵢ[ℝ] F) (h : HasDD2P E) : HasDD2P F := by
  intro U hU y hy ε hε
  obtain ⟨z, hz, hd⟩ := h (WeakSpace.map (e : E →L[ℝ] F) ⁻¹' U)
    (hU.preimage (WeakSpace.map (e : E →L[ℝ] F)).continuous) (e.symm y)
    ⟨by change toWeakSpace ℝ F (e (e.symm y)) ∈ U; rw [e.apply_symm_apply]; exact hy.1,
      mem_sphere_zero_iff_norm.mpr (by simpa [e.symm.norm_map] using hy.2)⟩ ε hε
  refine ⟨e z, ⟨hz.1, mem_closedBall_zero_iff.mpr (by simpa [e.norm_map] using hz.2)⟩, ?_⟩
  rwa [← e.norm_map (e.symm y - z), map_sub, e.apply_symm_apply] at hd

private lemma HasSSD2P.of_lie (e : E ≃ₗᵢ[ℝ] F) (h : HasSSD2P E) : HasSSD2P F := by
  intro n hn f hf α hα ε hε
  obtain ⟨x, hx, y, hy, hy_norm, hxy⟩ := h n hn (fun i ↦ (f i).comp (e : E →L[ℝ] F))
    (fun i ↦ (comp_lie_mem_sphere_iff e).mpr (hf i)) α hα ε hε
  exact ⟨fun i ↦ e (x i), fun i ↦ image_slice_lie e (f i) (α i) ▸ Set.mem_image_of_mem e (hx i),
    e y, mem_closedBall_zero_iff.mpr (by simpa [e.norm_map] using hy),
    by simpa [e.norm_map] using hy_norm, fun i ↦
      ⟨by rw [← map_add]; exact image_slice_lie e (f i) (α i) ▸ Set.mem_image_of_mem e (hxy i).1,
        by rw [← map_sub]; exact image_slice_lie e (f i) (α i) ▸ Set.mem_image_of_mem e (hxy i).2⟩⟩

end LinearIsometryTransfer

end PaperLib.NormedSpace

namespace PaperLib.LinearIsometryEquiv

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real linear isometric equivalences preserve and reflect
`PaperLib.NormedSpace.IsDeltaPoint`. -/
theorem isDeltaPoint_iff (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    PaperLib.NormedSpace.IsDeltaPoint (e x) ↔ PaperLib.NormedSpace.IsDeltaPoint x := by
  simp only [PaperLib.NormedSpace.isDeltaPoint_iff, Metric.mem_sphere, dist_zero_right, e.norm_map]
  refine and_congr_right fun _ ↦ forall_congr' fun ε ↦ forall_congr' fun _ ↦ ?_
  rw [← PaperLib.NormedSpace.image_closure_convexHull_deltaSet_lie e x ε,
    e.injective.mem_set_image]

/-- Real linear isometric equivalences preserve and reflect
`PaperLib.NormedSpace.IsDaugavetPoint`. -/
theorem isDaugavetPoint_iff (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    PaperLib.NormedSpace.IsDaugavetPoint (e x) ↔ PaperLib.NormedSpace.IsDaugavetPoint x := by
  simp only [PaperLib.NormedSpace.isDaugavetPoint_iff, Metric.mem_sphere, dist_zero_right,
    e.norm_map]
  refine and_congr_right fun _ ↦ forall_congr' fun ε ↦ forall_congr' fun _ ↦ ?_
  rw [← PaperLib.NormedSpace.image_closure_convexHull_deltaSet_lie e x ε]
  refine ⟨fun h y hy ↦ e.injective.mem_set_image.mp
      (h (by simpa [mem_closedBall_zero_iff, e.norm_map] using hy)),
    fun h y hy ↦ ⟨e.symm y, h (by simpa [mem_closedBall_zero_iff, e.symm.norm_map] using hy),
      e.apply_symm_apply y⟩⟩

/-- Real linear isometric equivalences preserve and reflect
`PaperLib.NormedSpace.HasConvexDLD2P`. -/
theorem hasConvexDLD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasConvexDLD2P E ↔ PaperLib.NormedSpace.HasConvexDLD2P F := by
  have himg1 : (e.toLinearEquiv.toLinearMap) '' { x : E | PaperLib.NormedSpace.IsDeltaPoint x } =
      { y : F | PaperLib.NormedSpace.IsDeltaPoint y } := by
    ext y; refine ⟨by rintro ⟨x, hx, rfl⟩; exact (isDeltaPoint_iff e x).mpr hx,
      fun hy ↦ ⟨e.symm y, (isDeltaPoint_iff e _).mp (by simpa using hy), e.apply_symm_apply y⟩⟩
  have himg : e '' closure (convexHull ℝ { x : E | PaperLib.NormedSpace.IsDeltaPoint x }) =
      closure (convexHull ℝ { y : F | PaperLib.NormedSpace.IsDeltaPoint y }) := by
    rw [show (e : E → F) = e.toHomeomorph from rfl, e.toHomeomorph.image_closure,
      show (e.toHomeomorph : E → F) = e.toLinearEquiv.toLinearMap from rfl,
      (e.toLinearEquiv.toLinearMap).image_convexHull, himg1]
  simp only [PaperLib.NormedSpace.hasConvexDLD2P_iff]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [← himg]
    exact ⟨e.symm y, h (by simpa [e.symm.norm_map] using hy), e.apply_symm_apply y⟩
  · have hex : e x ∈ Metric.closedBall (0 : F) 1 := by
      simpa [mem_closedBall_zero_iff, e.norm_map] using hx
    have hmem := h hex; rw [← himg] at hmem; exact e.injective.mem_set_image.mp hmem

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.HasDLD2P`. -/
theorem hasDLD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasDLD2P E ↔ PaperLib.NormedSpace.HasDLD2P F :=
  ⟨fun h ↦ h.of_lie e, fun h ↦ h.of_lie e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.HasDD2P`. -/
theorem hasDD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasDD2P E ↔ PaperLib.NormedSpace.HasDD2P F :=
  ⟨fun h ↦ h.of_lie e, fun h ↦ h.of_lie e.symm⟩

/-- Real linear isometric equivalences preserve and reflect `PaperLib.NormedSpace.HasSSD2P`. -/
theorem hasSSD2P_iff (e : E ≃ₗᵢ[ℝ] F) :
    PaperLib.NormedSpace.HasSSD2P E ↔ PaperLib.NormedSpace.HasSSD2P F :=
  ⟨fun h ↦ h.of_lie e, fun h ↦ h.of_lie e.symm⟩

end PaperLib.LinearIsometryEquiv

namespace PaperLib.NormedSpace

/-- Rank-one projection characterization of delta points for `RestrictScalars ℝ 𝕜 E` without
requiring `[NormedSpace ℝ E]` on `E`. -/
theorem isDeltaPoint_restrictScalars_iff_forall_opNorm_id_sub_proj_ge_two {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E} :
    IsDeltaPoint ((RestrictScalars.addEquiv ℝ 𝕜 E).symm x) ↔
      x ∈ Metric.sphere (0 : E) 1 ∧
        ∀ xStar : StrongDual 𝕜 E, xStar x = 1 →
          2 ≤ ‖ContinuousLinearMap.id 𝕜 E - xStar.smulRight x‖ := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  let e : RestrictScalars ℝ 𝕜 E ≃ₗᵢ[ℝ] E :=
    { RestrictScalars.addEquiv ℝ 𝕜 E with
      map_smul' := RestrictScalars.addEquiv_map_smul ℝ 𝕜 E, norm_map' := fun _ ↦ rfl }
  simpa [e] using (PaperLib.LinearIsometryEquiv.isDeltaPoint_iff e
    ((RestrictScalars.addEquiv ℝ 𝕜 E).symm x)).symm.trans
    (isDeltaPoint_iff_forall_opNorm_id_sub_proj_ge_two (𝕜 := 𝕜) (x := x))

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- The real line `ℝ` does not have the convex diametral local diameter-two property
(`HasConvexDLD2P`). -/
theorem not_hasConvexDLD2P_real : ¬ HasConvexDLD2P ℝ := fun h ↦ not_hasLD2P_real h.hasLD2P

/-- The real line `ℝ` does not have the diametral local diameter-two property (`HasDLD2P`). -/
theorem not_hasDLD2P_real : ¬ HasDLD2P ℝ := fun h ↦ not_hasConvexDLD2P_real h.hasConvexDLD2P

/-- The real line `ℝ` does not have the diametral diameter-two property (`HasDD2P`). -/
theorem not_hasDD2P_real : ¬ HasDD2P ℝ := fun h ↦ not_hasDLD2P_real h.hasDLD2P

/-- The real line `ℝ` does not have the symmetric strong diameter-two property (`HasSSD2P`). -/
theorem not_hasSSD2P_real : ¬ HasSSD2P ℝ := fun h ↦ not_hasSD2P_real h.hasSD2P

/-- `PUnit` does not have `PaperLib.NormedSpace.HasConvexDLD2P` (demonstrating that
`[Nontrivial E]` is essential in `PaperLib.NormedSpace.HasDLD2P.hasConvexDLD2P`). -/
theorem not_hasConvexDLD2P_punit : ¬ HasConvexDLD2P PUnit := fun h ↦ by
  have hmem := h (mem_closedBall_zero_iff.mpr (by simp : ‖(0 : PUnit)‖ ≤ 1))
  simp [isDeltaPoint_iff] at hmem

/-- `PUnit` vacuously satisfies `PaperLib.NormedSpace.HasDLD2P`. -/
theorem hasDLD2P_punit : HasDLD2P PUnit := fun _ _ _ _ x hx _ _ ↦
  False.elim (by simpa [Subsingleton.elim x 0] using hx.2)

/-- `PUnit` vacuously satisfies `PaperLib.NormedSpace.HasDD2P`. -/
theorem hasDD2P_punit : HasDD2P PUnit := fun _ _ x hx _ _ ↦
  False.elim (by simpa [Subsingleton.elim x 0] using hx.2)

/-- `PUnit` vacuously satisfies `PaperLib.NormedSpace.HasSSD2P`. -/
theorem hasSSD2P_punit : HasSSD2P PUnit := fun _ hn f hf _ _ _ _ ↦ by
  have h0 : f ⟨0, hn⟩ = 0 := ContinuousLinearMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero, zero_apply]
  have hs := hf ⟨0, hn⟩; simp [h0] at hs

end Witnesses

end PaperLib.NormedSpace

