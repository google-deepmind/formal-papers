module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Convex.SupportFunction

import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Convex Joins, Origin-Symmetric Bodies, Inner Width, and Low-Dimensional Aleksandrov Rigidity

This module develops the convex-join lattice operation on convex bodies, support-function and
width theory for origin-symmetric convex bodies (building on `ConvexBody.IsOriginSymmetric` from
`PaperLib.Geometry.Convex.SmoothBody`), directional inner-product width, planar `90`-degree
rotation, the two-dimensional identity equating projection area to perpendicular width, and the
continuous Aleksandrov uniqueness theorem in dimensions `0`, `1`, and `2`:

- **Convex join (`ConvexBody.convexJoin`)**: in any finite-dimensional real topological vector
  space, the convex hull of the union of two convex bodies is again a convex body
  (`ConvexBody.convexJoin`), forming the binary join in `ConvexBody V` with support function
  `h_{A ⊔ B} = max h_A h_B` (`ConvexBody.supportFun_convexJoin`,
  `ConvexBody.innerSupportFun_convexJoin`).
- **Origin-symmetric convex bodies (`ConvexBody.IsOriginSymmetric`)**: carrier and reflection
  characterizations (`ConvexBody.isOriginSymmetric_iff_neg_eq`,
  `ConvexBody.isOriginSymmetric_iff_neg_one_smul`), evenness of support functions
  (`ConvexBody.IsOriginSymmetric.supportFun_neg`,
  `ConvexBody.IsOriginSymmetric.innerSupportFun_neg`), width-support proportionality
  (`ConvexBody.IsOriginSymmetric.width_eq_two_mul_supportFun`), closure under convex join,
  Minkowski sum, and scalar dilation, and the width-of-join identity
  `w_{A ⊔ B}(f) = max (w_A f) (w_B f)` (`ConvexBody.width_convexJoin_of_isOriginSymmetric`),
  paired with a sharpness counterexample without origin-symmetry
  (`ConvexBody.exists_not_width_convexJoin_eq_max`).
- **Inner-product width (`ConvexBody.innerWidth`)**: directional width
  `u ↦ H_K(u) + H_K(-u)` on a real inner product space, its Fréchet–Riesz identification with dual
  width (`ConvexBody.innerWidth_eq_width_toDual`), homogeneity, monotonicity, Minkowski additivity,
  and determination of origin-symmetric bodies by their inner width
  (`ConvexBody.le_iff_forall_innerWidth_le_of_isOriginSymmetric`,
  `ConvexBody.eq_iff_innerWidth_eq_of_isOriginSymmetric`).
- **Planar projection area and low-dimensional continuous Aleksandrov rigidity**: the quarter-turn
  linear isometry `ConvexBody.planarRot90` on `EuclideanSpace ℝ (Fin 2)`, the planar identity
  `K.projArea u = K.innerWidth (planarRot90 u)` (`ConvexBody.projArea_eq_innerWidth_planarRot90`),
  dimension-`0` uniqueness (`ConvexBody.eq_of_projArea_eq_fin_zero`), the dimension-`1` projection
  area formula `K.projArea u = ‖u‖` (`ConvexBody.projArea_fin_one`) and failure of uniqueness
  (`ConvexBody.exists_isOriginSymmetric_ne_of_projArea_eq_fin_one`), and the dimension-`2`
  continuous Aleksandrov uniqueness theorem (`ConvexBody.eq_of_projArea_eq_fin_two`) together with
  a sharpness counterexample showing that origin-symmetry cannot be dropped
  (`ConvexBody.exists_ne_of_projArea_eq_fin_two`).

## Main declarations

- `ConvexBody.convexJoin`, `ConvexBody.convexJoin_def`, `ConvexBody.coe_convexJoin`,
  `ConvexBody.le_convexJoin_left`, `ConvexBody.le_convexJoin_right`, `ConvexBody.convexJoin_le`,
  `ConvexBody.convexJoin_comm`, `ConvexBody.convexJoin_assoc`, `ConvexBody.convexJoin_idem`,
  `ConvexBody.convexJoin_eq_left_iff`, `ConvexBody.convexJoin_eq_right_iff`,
  `ConvexBody.convexJoin_mono`, `ConvexBody.supportFun_convexJoin`,
  `ConvexBody.innerSupportFun_convexJoin`: convex join of convex bodies and its support function.
- `ConvexBody.isOriginSymmetric_iff_neg_eq`, `ConvexBody.isOriginSymmetric_iff_neg_one_smul`,
  `ConvexBody.IsOriginSymmetric.supportFun_neg`,
  `ConvexBody.IsOriginSymmetric.width_eq_two_mul_supportFun`,
  `ConvexBody.IsOriginSymmetric.innerSupportFun_neg`, `ConvexBody.IsOriginSymmetric.convexJoin`,
  `ConvexBody.IsOriginSymmetric.add`, `ConvexBody.IsOriginSymmetric.smul`,
  `ConvexBody.width_convexJoin_of_isOriginSymmetric`,
  `ConvexBody.exists_not_width_convexJoin_eq_max`: origin-symmetric support/width calculus, closure
  laws, and width of joins.
- `ConvexBody.innerWidth`, `ConvexBody.innerWidth_def`, `ConvexBody.innerWidth_eq_width_toDual`,
  `ConvexBody.innerWidth_zero`, `ConvexBody.innerWidth_neg`, `ConvexBody.innerWidth_nonneg`,
  `ConvexBody.innerWidth_smul`, `ConvexBody.innerWidth_mono`, `ConvexBody.innerWidth_add`,
  `ConvexBody.innerWidth_smul_left`,
  `ConvexBody.IsOriginSymmetric.innerWidth_eq_two_mul_innerSupportFun`,
  `ConvexBody.innerWidth_convexJoin_of_isOriginSymmetric`,
  `ConvexBody.le_iff_forall_innerWidth_le_of_isOriginSymmetric`,
  `ConvexBody.eq_iff_innerWidth_eq_of_isOriginSymmetric`: directional inner-product width and
  origin-symmetric rigidity.
- `ConvexBody.planarRot90`, `ConvexBody.planarRot90_apply_zero`,
  `ConvexBody.planarRot90_apply_one`, `ConvexBody.inner_planarRot90_self`,
  `ConvexBody.planarRot90_planarRot90`, `ConvexBody.norm_planarRot90`,
  `ConvexBody.projArea_eq_innerWidth_planarRot90`, `ConvexBody.eq_of_projArea_eq_fin_zero`,
  `ConvexBody.projArea_fin_one`,
  `ConvexBody.exists_isOriginSymmetric_ne_of_projArea_eq_fin_one`,
  `ConvexBody.eq_of_projArea_eq_fin_two`, `ConvexBody.exists_ne_of_projArea_eq_fin_two`: planar
  quarter-turn, projection-width duality, and low-dimensional continuous Aleksandrov theorems.
-/

public section

open MeasureTheory Module Set
open scoped Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Singleton support and width helpers -/

section SingletonSupport

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]

/-- The support function of a singleton convex body `{v}` at `f` equals `f v`. -/
@[simp, grind =]
theorem supportFun_singleton (v : V) (f : StrongDual ℝ V) :
    (singleton v).supportFun f = f v := by
  rw [supportFun_def, coe_singleton, image_singleton, csSup_singleton]

/-- Every singleton convex body `{v}` has directional width `0` along every functional `f`. -/
@[simp, grind =]
theorem width_singleton (v : V) (f : StrongDual ℝ V) :
    (singleton v).width f = 0 := by
  rw [width_def, supportFun_singleton, supportFun_singleton, neg_apply, add_neg_cancel]

end SingletonSupport

/-! ### Convex join of convex bodies -/

section ConvexJoin

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
  [Module ℝ V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V]

/-- The convex join $A \sqcup B = \mathrm{conv}(A \cup B)$ of two convex bodies in a
finite-dimensional real topological vector space, bundled as a `ConvexBody V`. -/
def convexJoin (A B : ConvexBody V) : ConvexBody V where
  carrier := convexHull ℝ ((A : Set V) ∪ (B : Set V))
  convex' := convex_convexHull ℝ ((A : Set V) ∪ (B : Set V))
  isCompact' := (A.isCompact.union B.isCompact).convexHull
  nonempty' := (A.nonempty.mono subset_union_left).convexHull

/-- Definitional unfolding of `ConvexBody.convexJoin`. -/
theorem convexJoin_def (A B : ConvexBody V) :
    A.convexJoin B =
      ⟨convexHull ℝ ((A : Set V) ∪ (B : Set V)),
        convex_convexHull ℝ ((A : Set V) ∪ (B : Set V)),
        (A.isCompact.union B.isCompact).convexHull,
        (A.nonempty.mono subset_union_left).convexHull⟩ :=
  (rfl)

/-- The underlying set of `A.convexJoin B` is `convexHull ℝ ((A : Set V) ∪ (B : Set V))`. -/
@[simp, grind =]
theorem coe_convexJoin (A B : ConvexBody V) :
    (A.convexJoin B : Set V) = convexHull ℝ ((A : Set V) ∪ (B : Set V)) :=
  (rfl)

/-- Membership in `A.convexJoin B` holds if and only if the point lies in
`convexHull ℝ ((A : Set V) ∪ (B : Set V))`. -/
@[simp, grind =]
theorem mem_convexJoin {A B : ConvexBody V} {x : V} :
    x ∈ A.convexJoin B ↔ x ∈ convexHull ℝ ((A : Set V) ∪ (B : Set V)) :=
  Iff.rfl

/-- Inclusion of the left factor into the convex join: `A ≤ A.convexJoin B`. -/
theorem le_convexJoin_left (A B : ConvexBody V) : A ≤ A.convexJoin B :=
  subset_union_left.trans (subset_convexHull ℝ _)

/-- Inclusion of the right factor into the convex join: `B ≤ A.convexJoin B`. -/
theorem le_convexJoin_right (A B : ConvexBody V) : B ≤ A.convexJoin B :=
  subset_union_right.trans (subset_convexHull ℝ _)

/-- Universal property of `ConvexBody.convexJoin`: if `A ≤ C` and `B ≤ C`, then
`A.convexJoin B ≤ C`. -/
theorem convexJoin_le {A B C : ConvexBody V} (hAC : A ≤ C) (hBC : B ≤ C) :
    A.convexJoin B ≤ C :=
  convexHull_min (union_subset hAC hBC) C.convex

/-- Commutativity of `ConvexBody.convexJoin`: `A.convexJoin B = B.convexJoin A`. -/
theorem convexJoin_comm (A B : ConvexBody V) : A.convexJoin B = B.convexJoin A :=
  ConvexBody.ext (by rw [coe_convexJoin, coe_convexJoin, union_comm])

/-- Associativity of `ConvexBody.convexJoin`:
`(A.convexJoin B).convexJoin C = A.convexJoin (B.convexJoin C)`. -/
theorem convexJoin_assoc (A B C : ConvexBody V) :
    (A.convexJoin B).convexJoin C = A.convexJoin (B.convexJoin C) :=
  le_antisymm
    (convexJoin_le
      (convexJoin_le (le_convexJoin_left A _)
        ((le_convexJoin_left B C).trans (le_convexJoin_right A _)))
      ((le_convexJoin_right B C).trans (le_convexJoin_right A _)))
    (convexJoin_le
      ((le_convexJoin_left A B).trans (le_convexJoin_left _ C))
      (convexJoin_le
        ((le_convexJoin_right A B).trans (le_convexJoin_left _ C))
        (le_convexJoin_right _ C)))

/-- Idempotence of `ConvexBody.convexJoin`: `A.convexJoin A = A`. -/
@[simp, grind =]
theorem convexJoin_idem (A : ConvexBody V) : A.convexJoin A = A :=
  le_antisymm (convexJoin_le le_rfl le_rfl) (le_convexJoin_left A A)

/-- `A.convexJoin B = A` if and only if `B ≤ A`. -/
theorem convexJoin_eq_left_iff {A B : ConvexBody V} : A.convexJoin B = A ↔ B ≤ A :=
  ⟨fun h ↦ h ▸ le_convexJoin_right A B,
    fun h ↦ le_antisymm (convexJoin_le le_rfl h) (le_convexJoin_left A B)⟩

/-- `A.convexJoin B = B` if and only if `A ≤ B`. -/
theorem convexJoin_eq_right_iff {A B : ConvexBody V} : A.convexJoin B = B ↔ A ≤ B := by
  rw [convexJoin_comm, convexJoin_eq_left_iff]

/-- Monotonicity of `ConvexBody.convexJoin` in both arguments. -/
theorem convexJoin_mono {A B C D : ConvexBody V} (hAC : A ≤ C) (hBD : B ≤ D) :
    A.convexJoin B ≤ C.convexJoin D :=
  convexJoin_le (hAC.trans (le_convexJoin_left C D)) (hBD.trans (le_convexJoin_right C D))

/-- The support function of a convex join equals the pointwise maximum of the support functions:
$h_{A \sqcup B}(f) = \max(h_A(f), h_B(f))$. -/
@[simp, grind =]
theorem supportFun_convexJoin (A B : ConvexBody V) (f : StrongDual ℝ V) :
    (A.convexJoin B).supportFun f = max (A.supportFun f) (B.supportFun f) := by
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff]
    set m : ℝ := max (A.supportFun f) (B.supportFun f)
    have hconv : Convex ℝ {x : V | f x ≤ m} := by
      intro x hx y hy a b ha hb hab
      change f x ≤ m at hx
      change f y ≤ m at hy
      change f (a • x + b • y) ≤ m
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
        show a * m + b * m = m by linear_combination m * hab]
    have hsub : (A : Set V) ∪ (B : Set V) ⊆ {x : V | f x ≤ m} := by
      rintro x (hx | hx)
      · exact (A.apply_le_supportFun f hx).trans (le_max_left _ _)
      · exact (B.apply_le_supportFun f hx).trans (le_max_right _ _)
    exact fun x hx ↦ convexHull_min hsub hconv hx
  · refine max_le ?_ ?_
    · exact A.supportFun_le_iff.mpr fun _ hx ↦
        (A.convexJoin B).apply_le_supportFun f (le_convexJoin_left A B hx)
    · exact B.supportFun_le_iff.mpr fun _ hx ↦
        (A.convexJoin B).apply_le_supportFun f (le_convexJoin_right A B hx)

end ConvexJoin

section ConvexJoinInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space, the inner support function of a convex join
equals the pointwise maximum of the inner support functions. -/
@[simp, grind =]
theorem innerSupportFun_convexJoin (A B : ConvexBody E) (u : E) :
    (A.convexJoin B).innerSupportFun u = max (A.innerSupportFun u) (B.innerSupportFun u) := by
  rw [innerSupportFun_eq_supportFun_toDual, innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_eq_supportFun_toDual, supportFun_convexJoin]

end ConvexJoinInner

/-! ### Origin-symmetric convex bodies -/

section OriginSymmetricTVS

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]

/-- A convex body is origin-symmetric if and only if its carrier equals its pointwise negation. -/
theorem isOriginSymmetric_iff_neg_eq {K : ConvexBody V} :
    K.IsOriginSymmetric ↔ -(K : Set V) = (K : Set V) := by
  constructor
  · exact IsOriginSymmetric.neg_coe
  · intro h
    rw [isOriginSymmetric_iff]
    intro x hx
    change -x ∈ (K : Set V)
    rw [← h]
    simpa using hx

/-- The support function of an origin-symmetric convex body is even: `h_K(-f) = h_K(f)`. -/
theorem IsOriginSymmetric.supportFun_neg {K : ConvexBody V} (hK : K.IsOriginSymmetric)
    (f : StrongDual ℝ V) : K.supportFun (-f) = K.supportFun f := by
  rw [supportFun_def, supportFun_def]
  congr 1
  ext r
  simp only [mem_image, neg_apply]
  exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨-x, hK.neg_mem hx, by rwa [map_neg]⟩,
    fun ⟨x, hx, hfx⟩ ↦ ⟨-x, hK.neg_mem hx, by rwa [map_neg, neg_neg]⟩⟩

/-- For an origin-symmetric convex body, directional width equals twice the support function:
`w_K(f) = 2 * h_K(f)`. -/
theorem IsOriginSymmetric.width_eq_two_mul_supportFun {K : ConvexBody V}
    (hK : K.IsOriginSymmetric) (f : StrongDual ℝ V) :
    K.width f = 2 * K.supportFun f := by
  rw [width_def, hK.supportFun_neg, two_mul]

/-- The Minkowski sum of two origin-symmetric convex bodies is origin-symmetric. -/
theorem IsOriginSymmetric.add [ContinuousAdd V] {A B : ConvexBody V} (hA : A.IsOriginSymmetric)
    (hB : B.IsOriginSymmetric) : (A + B).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [neg_add]
  exact add_mem_add (hA.neg_mem hx) (hB.neg_mem hy)

/-- Every real scalar multiple of an origin-symmetric convex body is origin-symmetric. -/
theorem IsOriginSymmetric.smul [ContinuousSMul ℝ V] {K : ConvexBody V}
    (hK : K.IsOriginSymmetric) (c : ℝ) : (c • K).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [← smul_neg]
  exact smul_mem_smul_set (hK.neg_mem hx)

/-- A convex body is origin-symmetric if and only if `(-1 : ℝ) • K = K`. -/
theorem isOriginSymmetric_iff_neg_one_smul [ContinuousSMul ℝ V] {K : ConvexBody V} :
    K.IsOriginSymmetric ↔ (-1 : ℝ) • K = K := by
  rw [isOriginSymmetric_iff_neg_eq, ← SetLike.coe_set_eq (p := (-1 : ℝ) • K), coe_smul]
  have hneg : ((-1 : ℝ) • (K : Set V)) = -(K : Set V) := by
    ext x
    simp only [mem_smul_set, mem_neg]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
        have hx : -x = y := by rw [← hyx]; simp
        rwa [hx],
      fun hx ↦ ⟨-x, hx, by simp⟩⟩
  rw [hneg]

end OriginSymmetricTVS

section OriginSymmetricInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner support function of an origin-symmetric convex body is even:
`H_K(-u) = H_K(u)`. -/
theorem IsOriginSymmetric.innerSupportFun_neg {K : ConvexBody E} (hK : K.IsOriginSymmetric)
    (u : E) : K.innerSupportFun (-u) = K.innerSupportFun u := by
  rw [innerSupportFun_def, innerSupportFun_def]
  congr 1
  ext r
  simp only [mem_image]
  exact ⟨fun ⟨x, hx, hxu⟩ ↦ ⟨-x, hK.neg_mem hx, by rwa [inner_neg_left, ← inner_neg_right]⟩,
    fun ⟨x, hx, hxu⟩ ↦ ⟨-x, hK.neg_mem hx, by rwa [inner_neg_left, inner_neg_right, neg_neg]⟩⟩

end OriginSymmetricInner

section OriginSymmetricFiniteDim

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
  [Module ℝ V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V]

/-- The convex join of two origin-symmetric convex bodies is origin-symmetric. -/
theorem IsOriginSymmetric.convexJoin {A B : ConvexBody V} (hA : A.IsOriginSymmetric)
    (hB : B.IsOriginSymmetric) : (A.convexJoin B).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]
  have hconv : Convex ℝ {x : V | -x ∈ A.convexJoin B} := by
    intro x hx y hy a b ha hb hab
    change -(a • x + b • y) ∈ A.convexJoin B
    rw [neg_add, ← smul_neg, ← smul_neg]
    exact (A.convexJoin B).convex hx hy ha hb hab
  have hsub : (A : Set V) ∪ (B : Set V) ⊆ {x : V | -x ∈ A.convexJoin B} := by
    rintro x (hx | hx)
    · exact le_convexJoin_left A B (hA.neg_mem hx)
    · exact le_convexJoin_right A B (hB.neg_mem hx)
  exact fun x hx ↦ convexHull_min hsub hconv hx

/-- For origin-symmetric convex bodies `A` and `B`, the directional width of the convex join
equals the pointwise maximum of the directional widths:
`w_{A ⊔ B}(f) = max (w_A f) (w_B f)`. -/
theorem width_convexJoin_of_isOriginSymmetric {A B : ConvexBody V} (hA : A.IsOriginSymmetric)
    (hB : B.IsOriginSymmetric) (f : StrongDual ℝ V) :
    (A.convexJoin B).width f = max (A.width f) (B.width f) := by
  rw [(hA.convexJoin hB).width_eq_two_mul_supportFun, hA.width_eq_two_mul_supportFun,
    hB.width_eq_two_mul_supportFun, supportFun_convexJoin,
    mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]

end OriginSymmetricFiniteDim

section OriginSymmetricWitnesses

/-- Non-vacuity witness: there exists an origin-symmetric convex body in `ℝ`. -/
theorem exists_isOriginSymmetric : ∃ K : ConvexBody ℝ, K.IsOriginSymmetric :=
  ⟨closedBall (0 : ℝ) 1 zero_le_one, isOriginSymmetric_closedBall_zero zero_le_one⟩

/-- Non-tautology witness: there exists a convex body in `ℝ` that is not origin-symmetric. -/
theorem exists_not_isOriginSymmetric : ∃ K : ConvexBody ℝ, ¬ K.IsOriginSymmetric := by
  refine ⟨singleton (1 : ℝ), fun h ↦ ?_⟩
  have hneg : (-1 : ℝ) ∈ singleton (1 : ℝ) := h.neg_mem (mem_singleton.mpr rfl)
  rw [mem_singleton] at hneg
  norm_num at hneg

/-- Sharpness witness: without origin-symmetry, the directional width of a convex join need not
equal the maximum of the directional widths. Witnessed by `{0}` and `{1}` in `ℝ` along the
identity functional, where `w({0}) = w({1}) = 0` while `w([0, 1]) = 1`. -/
theorem exists_not_width_convexJoin_eq_max :
    ∃ A B : ConvexBody ℝ, ∃ f : StrongDual ℝ ℝ,
      (A.convexJoin B).width f ≠ max (A.width f) (B.width f) := by
  refine ⟨singleton (0 : ℝ), singleton (1 : ℝ), ContinuousLinearMap.id ℝ ℝ, ?_⟩
  rw [width_def, supportFun_convexJoin, supportFun_convexJoin,
    supportFun_singleton, supportFun_singleton, supportFun_singleton, supportFun_singleton,
    width_singleton, width_singleton]
  norm_num

end OriginSymmetricWitnesses

/-! ### Inner-product directional width -/

section InnerWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner-product directional width $W_K(u) = H_K(u) + H_K(-u)$ of a convex body `K` along
a direction vector `u : E`. -/
noncomputable def innerWidth (K : ConvexBody E) (u : E) : ℝ :=
  K.innerSupportFun u + K.innerSupportFun (-u)

/-- Definitional unfolding of `ConvexBody.innerWidth`. -/
theorem innerWidth_def (K : ConvexBody E) (u : E) :
    K.innerWidth u = K.innerSupportFun u + K.innerSupportFun (-u) :=
  (rfl)

/-- On a complete real inner product space, `K.innerWidth u` equals `K.width` evaluated at the
Fréchet–Riesz dual `InnerProductSpace.toDual ℝ E u`. -/
theorem innerWidth_eq_width_toDual [CompleteSpace E] (K : ConvexBody E) (u : E) :
    K.innerWidth u = K.width (InnerProductSpace.toDual ℝ E u) := by
  rw [innerWidth_def, width_def, innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_eq_supportFun_toDual, map_neg]

/-- The inner-product width of `K` along `0` is `0`. -/
@[simp, grind =]
theorem innerWidth_zero (K : ConvexBody E) : K.innerWidth 0 = 0 := by
  simp [innerWidth_def]

/-- Inner-product width is even in the direction vector: `K.innerWidth (-u) = K.innerWidth u`. -/
@[simp, grind =]
theorem innerWidth_neg (K : ConvexBody E) (u : E) : K.innerWidth (-u) = K.innerWidth u := by
  simp [innerWidth_def, add_comm]

/-- Inner-product width is always nonnegative. -/
theorem innerWidth_nonneg (K : ConvexBody E) (u : E) : 0 ≤ K.innerWidth u := by
  obtain ⟨x, hx⟩ := K.nonempty
  have hneg : inner ℝ x (-u) = -inner ℝ x u := inner_neg_right x u
  rw [innerWidth_def]
  linarith [K.inner_le_innerSupportFun u hx, K.inner_le_innerSupportFun (-u) hx]

/-- Inner-product width is positively `1`-homogeneous with absolute value in the direction:
`K.innerWidth (c • u) = |c| * K.innerWidth u`. -/
@[simp, grind =]
theorem innerWidth_smul (K : ConvexBody E) (c : ℝ) (u : E) :
    K.innerWidth (c • u) = |c| * K.innerWidth u := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, innerWidth_def, innerWidth_def, ← smul_neg,
      K.innerSupportFun_smul_of_nonneg u hc, K.innerSupportFun_smul_of_nonneg (-u) hc, mul_add]
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
    have h1 : -(c • u) = (-c) • u := by rw [neg_smul]
    have h2 : c • u = (-c) • (-u) := by simp
    rw [abs_of_nonpos hc, innerWidth_def, innerWidth_def, h1, h2,
      K.innerSupportFun_smul_of_nonneg (-u) hc', K.innerSupportFun_smul_of_nonneg u hc',
      add_comm, mul_add]

/-- Inner-product width is monotone with respect to inclusion of convex bodies. -/
theorem innerWidth_mono {K L : ConvexBody E} (hKL : K ≤ L) (u : E) :
    K.innerWidth u ≤ L.innerWidth u :=
  add_le_add
    (K.innerSupportFun_le_iff.mpr fun _ hx ↦ L.inner_le_innerSupportFun u (hKL hx))
    (K.innerSupportFun_le_iff.mpr fun _ hx ↦ L.inner_le_innerSupportFun (-u) (hKL hx))

/-- Inner support functions are additive under Minkowski addition:
`H_{K + L}(u) = H_K(u) + H_L(u)`. -/
@[simp, grind =]
theorem innerSupportFun_add (K L : ConvexBody E) (u : E) :
    (K + L).innerSupportFun u = K.innerSupportFun u + L.innerSupportFun u := by
  refine le_antisymm ((K + L).innerSupportFun_le_iff.mpr ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left]
    exact add_le_add (K.inner_le_innerSupportFun u hx) (L.inner_le_innerSupportFun u hy)
  · obtain ⟨x₀, hx₀, hxu⟩ := K.exists_mem_inner_eq_innerSupportFun u
    obtain ⟨y₀, hy₀, hyu⟩ := L.exists_mem_inner_eq_innerSupportFun u
    calc K.innerSupportFun u + L.innerSupportFun u
        = inner ℝ (x₀ + y₀) u := by rw [inner_add_left, hxu, hyu]
      _ ≤ (K + L).innerSupportFun u :=
          (K + L).inner_le_innerSupportFun u (add_mem_add hx₀ hy₀)

/-- Inner-product width is additive under Minkowski addition:
`(K + L).innerWidth u = K.innerWidth u + L.innerWidth u`. -/
@[simp, grind =]
theorem innerWidth_add (K L : ConvexBody E) (u : E) :
    (K + L).innerWidth u = K.innerWidth u + L.innerWidth u := by
  simp only [innerWidth_def, innerSupportFun_add]
  ring

/-- Scaling a convex body by `c : ℝ` shifts the scalar onto the direction vector of the inner
support function: `(c • K).innerSupportFun u = K.innerSupportFun (c • u)`. -/
@[simp, grind =]
theorem innerSupportFun_smul_left (c : ℝ) (K : ConvexBody E) (u : E) :
    (c • K).innerSupportFun u = K.innerSupportFun (c • u) := by
  rw [innerSupportFun_def, innerSupportFun_def, coe_smul]
  congr 1
  ext r
  simp only [mem_image, mem_smul_set]
  refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, h⟩ ↦ ⟨c • x, ⟨x, hx, rfl⟩, ?_⟩⟩
  · rwa [real_inner_smul_left, ← real_inner_smul_right] at h
  · rwa [real_inner_smul_left, ← real_inner_smul_right]

/-- Scaling a convex body by `c : ℝ` scales its inner-product width by `|c|`:
`(c • K).innerWidth u = |c| * K.innerWidth u`. -/
@[simp, grind =]
theorem innerWidth_smul_left (c : ℝ) (K : ConvexBody E) (u : E) :
    (c • K).innerWidth u = |c| * K.innerWidth u := by
  rw [innerWidth_def, innerSupportFun_smul_left, innerSupportFun_smul_left, smul_neg,
    ← innerWidth_def, innerWidth_smul]

/-- For an origin-symmetric convex body, inner-product width equals twice the inner support
function: `W_K(u) = 2 * H_K(u)`. -/
theorem IsOriginSymmetric.innerWidth_eq_two_mul_innerSupportFun {K : ConvexBody E}
    (hK : K.IsOriginSymmetric) (u : E) : K.innerWidth u = 2 * K.innerSupportFun u := by
  rw [innerWidth_def, hK.innerSupportFun_neg, two_mul]

/-- For origin-symmetric convex bodies in a finite-dimensional real inner product space, the
inner-product width of the convex join equals the pointwise maximum of the inner-product widths. -/
theorem innerWidth_convexJoin_of_isOriginSymmetric [FiniteDimensional ℝ E] {A B : ConvexBody E}
    (hA : A.IsOriginSymmetric) (hB : B.IsOriginSymmetric) (u : E) :
    (A.convexJoin B).innerWidth u = max (A.innerWidth u) (B.innerWidth u) := by
  rw [innerWidth_eq_width_toDual, innerWidth_eq_width_toDual, innerWidth_eq_width_toDual,
    width_convexJoin_of_isOriginSymmetric hA hB]

/-- On a complete real inner product space, inclusion between origin-symmetric convex bodies is
characterized by pointwise comparison of inner-product widths. -/
theorem le_iff_forall_innerWidth_le_of_isOriginSymmetric [CompleteSpace E] {K L : ConvexBody E}
    (hK : K.IsOriginSymmetric) (hL : L.IsOriginSymmetric) :
    K ≤ L ↔ ∀ u : E, K.innerWidth u ≤ L.innerWidth u := by
  refine ⟨fun hKL u ↦ innerWidth_mono hKL u, fun hle ↦ le_iff_forall_supportFun_le.mpr fun f ↦ ?_⟩
  set u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfu : InnerProductSpace.toDual ℝ E u = f :=
    (InnerProductSpace.toDual ℝ E).apply_symm_apply f
  have hw : K.width f ≤ L.width f := by
    rw [← hfu, ← innerWidth_eq_width_toDual, ← innerWidth_eq_width_toDual]
    exact hle u
  rw [hK.width_eq_two_mul_supportFun, hL.width_eq_two_mul_supportFun] at hw
  linarith

/-- On a complete real inner product space, two origin-symmetric convex bodies coincide if and
only if they have identical inner-product width functions. -/
theorem eq_iff_innerWidth_eq_of_isOriginSymmetric [CompleteSpace E] {K L : ConvexBody E}
    (hK : K.IsOriginSymmetric) (hL : L.IsOriginSymmetric) :
    K = L ↔ K.innerWidth = L.innerWidth := by
  rw [le_antisymm_iff, le_iff_forall_innerWidth_le_of_isOriginSymmetric hK hL,
    le_iff_forall_innerWidth_le_of_isOriginSymmetric hL hK, funext_iff]
  exact ⟨fun ⟨h1, h2⟩ u ↦ le_antisymm (h1 u) (h2 u),
    fun h ↦ ⟨fun u ↦ (h u).le, fun u ↦ (h u).ge⟩⟩

end InnerWidth

/-! ### Planar quarter-turn, projection-width duality, and low-dimensional Aleksandrov rigidity -/

section PlanarRotationAndAleksandrov

/-- Counterclockwise `90`-degree rotation `(x₀, x₁) ↦ (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`
as a linear isometry equivalence. -/
def planarRot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-(x 1), x 0]
  invFun x := WithLp.toLp 2 ![x 1, -(x 0)]
  map_add' x y := by
    ext i
    fin_cases i
    · simp; ring
    · simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 ![-(x 1), x 0]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [add_comm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Definitional formula for `ConvexBody.planarRot90`: `(x₀, x₁) ↦ (-x₁, x₀)`. -/
theorem planarRot90_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 x = WithLp.toLp 2 ![-(x 1), x 0] :=
  (rfl)

/-- Definitional formula for `ConvexBody.planarRot90.symm`: `(x₀, x₁) ↦ (x₁, -x₀)`. -/
theorem planarRot90_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarRot90.symm x = WithLp.toLp 2 ![x 1, -(x 0)] :=
  (rfl)

/-- First coordinate of `planarRot90 x`: `(planarRot90 x) 0 = -x 1`. -/
@[simp, grind =]
theorem planarRot90_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 x 0 = -x 1 :=
  (rfl)

/-- Second coordinate of `planarRot90 x`: `(planarRot90 x) 1 = x 0`. -/
@[simp, grind =]
theorem planarRot90_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 x 1 = x 0 :=
  (rfl)

/-- First coordinate of `planarRot90.symm x`: `(planarRot90.symm x) 0 = x 1`. -/
@[simp, grind =]
theorem planarRot90_symm_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarRot90.symm x 0 = x 1 :=
  (rfl)

/-- Second coordinate of `planarRot90.symm x`: `(planarRot90.symm x) 1 = -x 0`. -/
@[simp, grind =]
theorem planarRot90_symm_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarRot90.symm x 1 = -x 0 :=
  (rfl)

/-- Every vector in `ℝ²` is orthogonal to its `90`-degree rotation. -/
@[simp, grind =]
theorem inner_planarRot90_self (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (planarRot90 x) x = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Applying `planarRot90` twice negates every vector in `ℝ²`. -/
@[simp, grind =]
theorem planarRot90_planarRot90 (x : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 (planarRot90 x) = -x := by
  ext i
  fin_cases i <;> simp

/-- `planarRot90` preserves the Euclidean norm. -/
theorem norm_planarRot90 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarRot90 x‖ = ‖x‖ :=
  planarRot90.norm_map x

private lemma inner_smul_eq_self_of_mem_orthogonal_fin_two
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ (ℝ ∙ u)ᗮ) :
    inner ℝ y (‖u‖⁻¹ • planarRot90 u) • (‖u‖⁻¹ • planarRot90 u) = y := by
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hyu : y 0 * u 0 + y 1 * u 1 = 0 := by
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at horth
    simpa [mul_comm] using horth
  have hinner : inner ℝ y (planarRot90 u) = -y 0 * u 1 + y 1 * u 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  rw [real_inner_smul_right, hinner, smul_smul]
  have hne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, planarRot90_apply_zero]
    have hmul : (‖u‖⁻¹ * (-y 0 * u 1 + y 1 * u 0) * ‖u‖⁻¹) * (-u 1) * ‖u‖ ^ 2 = y 0 * ‖u‖ ^ 2 := by
      have h1 : (‖u‖⁻¹ * (-y 0 * u 1 + y 1 * u 0) * ‖u‖⁻¹) * (-u 1) * ‖u‖ ^ 2 =
          (-y 0 * u 1 + y 1 * u 0) * (-u 1) := by
        field_simp [hnorm_pos.ne']
      rw [h1, hnorm_sq]
      linear_combination -(u 0) * hyu
    exact mul_right_cancel₀ hne hmul
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, planarRot90_apply_one]
    have hmul : (‖u‖⁻¹ * (-y 0 * u 1 + y 1 * u 0) * ‖u‖⁻¹) * u 0 * ‖u‖ ^ 2 = y 1 * ‖u‖ ^ 2 := by
      have h1 : (‖u‖⁻¹ * (-y 0 * u 1 + y 1 * u 0) * ‖u‖⁻¹) * u 0 * ‖u‖ ^ 2 =
          (-y 0 * u 1 + y 1 * u 0) * u 0 := by
        field_simp [hnorm_pos.ne']
      rw [h1, hnorm_sq]
      linear_combination -(u 1) * hyu
    exact mul_right_cancel₀ hne hmul

/-- **Planar projection-width duality**: for every convex body `K` in `EuclideanSpace ℝ (Fin 2)`
and every vector `u : EuclideanSpace ℝ (Fin 2)`, the projection area of `K` onto `uᗮ` (scaled by
`‖u‖`) equals the inner-product width of `K` in the perpendicular direction `planarRot90 u`. -/
theorem projArea_eq_innerWidth_planarRot90 (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) :
    K.projArea u = K.innerWidth (planarRot90 u) := by
  by_cases hu : u = 0
  · subst hu
    simp
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set e : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • planarRot90 u
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, norm_planarRot90,
      inv_mul_cancel₀ hnorm_pos.ne']
  have he_orth : e ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [real_inner_smul_left, inner_planarRot90_self, mul_zero]
  let e' : (ℝ ∙ u)ᗮ := ⟨e, he_orth⟩
  have he'_norm : ‖e'‖ = 1 := he_norm
  let φ : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ :=
    { toFun := fun t ↦ t • e'
      invFun := fun y ↦ inner ℝ (y : EuclideanSpace ℝ (Fin 2)) e
      map_add' := fun s t ↦ add_smul s t e'
      map_smul' := fun c t ↦ by simp [smul_smul]
      left_inv := fun t ↦ by
        change inner ℝ (t • e) e = t
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm]
        ring
      right_inv := fun y ↦ Subtype.ext (inner_smul_eq_self_of_mem_orthogonal_fin_two hu y.property)
      norm_map' := fun t ↦ by
        change ‖t • e'‖ = ‖t‖
        rw [norm_smul, he'_norm, mul_one] }
  set P : Set (ℝ ∙ u)ᗮ := Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (K : Set _))
  have hpre :
      φ.toMeasurableEquiv ⁻¹' P = Set.Icc (-K.innerSupportFun (-e)) (K.innerSupportFun e) := by
    have hstep : φ.toMeasurableEquiv ⁻¹' P = (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x e) ''
        (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext t
      constructor
      · rintro ⟨x, hx, hxe⟩
        refine ⟨x, hx, ?_⟩
        have h1 : inner ℝ ((ℝ ∙ u)ᗮ.starProjection x) e = inner ℝ (t • e) e :=
          congrArg (fun z ↦ inner ℝ z e) hxe
        rw [Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr he_orth,
          real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm] at h1
        linarith
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        let y : (ℝ ∙ u)ᗮ := ⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩
        have hy : inner ℝ (y : EuclideanSpace ℝ (Fin 2)) e = inner ℝ x e := by
          change inner ℝ ((ℝ ∙ u)ᗮ.starProjection x) e = inner ℝ x e
          rw [Submodule.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.mpr he_orth]
        have hrepr := congrArg Subtype.val (φ.apply_symm_apply y)
        change inner ℝ (y : EuclideanSpace ℝ (Fin 2)) e • e = (ℝ ∙ u)ᗮ.starProjection x at hrepr
        rw [hy] at hrepr
        exact hrepr.symm
    rw [hstep]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, K.inner_le_innerSupportFun e hx⟩
      have hneg := K.inner_le_innerSupportFun (-e) hx
      rw [inner_neg_right] at hneg
      linarith
    · have hconv : Convex ℝ ((fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x e) ''
          (K : Set (EuclideanSpace ℝ (Fin 2)))) := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
        refine ⟨a • x + b • y, K.convex hx hy ha hb hab, ?_⟩
        dsimp only
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
      obtain ⟨xMax, hxMax, hxMax_eq⟩ := K.exists_mem_inner_eq_innerSupportFun e
      obtain ⟨xMin, hxMin, hxMin_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (-e)
      have hmem_left : -K.innerSupportFun (-e) ∈
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x e) '' (K : Set _) :=
        ⟨xMin, hxMin, by rw [← hxMin_eq, inner_neg_right, neg_neg]⟩
      have hmem_right : K.innerSupportFun e ∈
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x e) '' (K : Set _) :=
        ⟨xMax, hxMax, hxMax_eq⟩
      exact hconv.ordConnected.out hmem_left hmem_right
  have hvol : volume.real P = K.innerWidth e := by
    rw [measureReal_def, ← φ.measurePreserving.measure_preimage_equiv (f := φ.toMeasurableEquiv),
      hpre, Real.volume_Icc, sub_neg_eq_add, ← innerWidth_def,
      ENNReal.toReal_ofReal (K.innerWidth_nonneg e)]
  rw [projArea_def]
  change ‖u‖ * volume.real P = K.innerWidth (planarRot90 u)
  rw [hvol, innerWidth_smul, abs_inv, abs_norm, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]

/-- **Continuous Aleksandrov uniqueness in dimension `0`**: any two convex bodies in
`EuclideanSpace ℝ (Fin 0)` are equal. -/
theorem eq_of_projArea_eq_fin_zero (K L : ConvexBody (EuclideanSpace ℝ (Fin 0))) : K = L :=
  ConvexBody.ext (by
    rw [Subsingleton.eq_univ_of_nonempty K.nonempty,
      Subsingleton.eq_univ_of_nonempty L.nonempty])

/-- In dimension `1`, every convex body `K` in `EuclideanSpace ℝ (Fin 1)` has projection area
`K.projArea u = ‖u‖` for every direction `u`, independent of `K`. -/
theorem projArea_fin_one (K : ConvexBody (EuclideanSpace ℝ (Fin 1)))
    (u : EuclideanSpace ℝ (Fin 1)) : K.projArea u = ‖u‖ := by
  by_cases hu : u = 0
  · subst hu
    simp
  rw [projArea_def]
  have hdim : Module.finrank ℝ (ℝ ∙ u)ᗮ = 0 := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hu,
      finrank_euclideanSpace_fin]
  have : Subsingleton (ℝ ∙ u)ᗮ := Module.finrank_zero_iff.mp hdim
  obtain ⟨x, hx⟩ := K.nonempty
  have hne :
      (Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (K : Set _)) : Set (ℝ ∙ u)ᗮ).Nonempty :=
    ⟨⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩, x, hx, rfl⟩
  rw [measureReal_def, TauCeti.volume_eq_one_of_subsingleton hne, ENNReal.toReal_one, mul_one]

/-- Failure of Aleksandrov uniqueness in dimension `1`: there exist distinct origin-symmetric
convex bodies with nonempty interior in `EuclideanSpace ℝ (Fin 1)` with identical projection areas
in every unit direction. -/
theorem exists_isOriginSymmetric_ne_of_projArea_eq_fin_one :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 1)),
      K.IsOriginSymmetric ∧ L.IsOriginSymmetric ∧
        (interior (K : Set (EuclideanSpace ℝ (Fin 1)))).Nonempty ∧
        (interior (L : Set (EuclideanSpace ℝ (Fin 1)))).Nonempty ∧
        (∀ u, ‖u‖ = 1 → K.projArea u = L.projArea u) ∧ K ≠ L := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin 1)) := closedBall 0 1 zero_le_one
  let L : ConvexBody (EuclideanSpace ℝ (Fin 1)) := closedBall 0 _ (by norm_num : (0 : ℝ) ≤ 2)
  have hKint : (interior (K : Set (EuclideanSpace ℝ (Fin 1)))).Nonempty :=
    ⟨0, by
      rw [coe_closedBall]
      exact mem_interior_iff_mem_nhds.mpr
        (Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one)⟩
  have hLint : (interior (L : Set (EuclideanSpace ℝ (Fin 1)))).Nonempty :=
    ⟨0, by
      rw [coe_closedBall]
      exact mem_interior_iff_mem_nhds.mpr
        (Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) (by norm_num : (0 : ℝ) < 2))⟩
  refine ⟨K, L, isOriginSymmetric_closedBall_zero _, isOriginSymmetric_closedBall_zero _,
    hKint, hLint, fun u _ ↦ by rw [projArea_fin_one, projArea_fin_one], fun hKL ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have hxL : x ∈ L := by
    rw [mem_closedBall, dist_zero_right]
    simp [x, PiLp.norm_single]
  have hxK : x ∈ K := hKL ▸ hxL
  rw [mem_closedBall, dist_zero_right] at hxK
  have hnorm : ‖x‖ = 2 := by
    simp [x, PiLp.norm_single]
  linarith

/-- **Continuous Aleksandrov uniqueness theorem in dimension `2`**: two origin-symmetric convex
bodies in `EuclideanSpace ℝ (Fin 2)` with equal projection areas in every unit direction
coincide. -/
theorem eq_of_projArea_eq_fin_two {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : K.IsOriginSymmetric) (hL : L.IsOriginSymmetric)
    (hproj : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → K.projArea u = L.projArea u) :
    K = L := by
  rw [eq_iff_innerWidth_eq_of_isOriginSymmetric hK hL]
  ext v
  by_cases hv : v = 0
  · subst hv
    simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • planarRot90.symm v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, planarRot90.symm.norm_map,
      inv_mul_cancel₀ hv_pos.ne']
  have hpeq : K.projArea u = L.projArea u := hproj u hu_norm
  rw [projArea_eq_innerWidth_planarRot90, projArea_eq_innerWidth_planarRot90] at hpeq
  have hrot : planarRot90 u = ‖v‖⁻¹ • v := by
    simp [u]
  rw [hrot, innerWidth_smul, innerWidth_smul] at hpeq
  exact mul_left_cancel₀ (abs_ne_zero.mpr (inv_ne_zero hv_pos.ne')) hpeq

/-- Sharpness witness for `ConvexBody.eq_of_projArea_eq_fin_two`: without origin-symmetry, two
distinct convex bodies in `EuclideanSpace ℝ (Fin 2)` (a ball and a translate) can have identical
projection areas in every unit direction. -/
theorem exists_ne_of_projArea_eq_fin_two :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → K.projArea u = L.projArea u) ∧ K ≠ L := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1 zero_le_one
  let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := singleton v + K
  refine ⟨K, L, fun u _ ↦ (K.projArea_vadd v u).symm, fun hKL ↦ ?_⟩
  have h2v_L : (2 : ℝ) • v ∈ L := by
    refine ⟨v, mem_singleton.mpr rfl, v, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_closedBall, dist_zero_right]
      simp [v, PiLp.norm_single]
    · rw [two_smul]
  have h2v_K : (2 : ℝ) • v ∈ K := hKL ▸ h2v_L
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2v_K
  have hv_norm : ‖v‖ = 1 := by
    simp [v, PiLp.norm_single]
  linarith

end PlanarRotationAndAleksandrov

end ConvexBody
