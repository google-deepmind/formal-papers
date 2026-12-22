module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Convex.Body

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Support Functions, Width, Minkowski Cancellation, and the Rådström Embedding

This module develops the support-function, supporting-face, directional-width, Minkowski
cancellation, and Rådström isometric-embedding theory of nonempty compact convex bodies
(`ConvexBody V`) over `Mathlib` and `TauCeti`:

- Support functions (`ConvexBody.supportFun`), supporting faces (`ConvexBody.supportFace`,
  `ConvexBody.supportFaceBody`), directional width (`ConvexBody.width`), constant-width bodies
  (`ConvexBody.HasConstantWidth`), and inner-product support functions
  (`ConvexBody.innerSupportFun`).
- Attainment, compactness, convexity, and exposedness of supporting faces; sublinearity and
  convexity of `ConvexBody.supportFun` on the continuous dual; functoriality under continuous
  linear maps (`ConvexBody.supportFun_map`); Minkowski linearity for `{0}`, `K + L`, and `c • K`;
  and Riesz identification of `ConvexBody.innerSupportFun` on real Hilbert spaces
  (`ConvexBody.innerSupportFun_eq_supportFun_toDual`).
- Support-function characterization of inclusion and equality of convex bodies on Hausdorff locally
  convex spaces (`ConvexBody.le_iff_forall_supportFun_le`, `ConvexBody.eq_iff_supportFun_eq`) and
  Minkowski order and equality cancellation (`ConvexBody.add_le_add_iff_right`,
  `ConvexBody.add_right_cancel_iff`, `ConvexBody.instIsCancelAdd`).
- Lipschitz continuity of `ConvexBody.supportFun` on the dual space, the dual unit-ball formula for
  Hausdorff distance (`ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub`), the directional
  width formula for metric diameter (`ConvexBody.diam_coe_eq_sSup_closedBall_width`), and
  Rådström's isometric cone-preserving order-embedding into bounded continuous functions on the
  dual closed unit ball (`ConvexBody.radstromEmbedding`, `ConvexBody.isometry_radstromEmbedding`).
- Constant width `2 * r` of closed balls in finite-dimensional real normed spaces
  (`ConvexBody.closedBall`, `ConvexBody.hasConstantWidth_closedBall`) together with explicit
  two-dimensional Euclidean witnesses (`ConvexBody.hasConstantWidth_unitBall_euclideanFinTwo`,
  `ConvexBody.rectOneTwoEuclideanFinTwo`,
  `ConvexBody.not_hasConstantWidth_rectOneTwoEuclideanFinTwo`).

## Main declarations

- `ConvexBody.supportFun`, `ConvexBody.supportFace`, `ConvexBody.supportFaceBody`,
  `ConvexBody.width`, `ConvexBody.HasConstantWidth`, `ConvexBody.innerSupportFun`: support
  functions, exposed supporting faces, directional width, constant-width predicate, and
  inner-product support functions.
- `ConvexBody.isExposed_supportFace`, `ConvexBody.convexOn_supportFun`,
  `ConvexBody.supportFun_map`, `ConvexBody.supportFun_add`, `ConvexBody.supportFun_smul`,
  `ConvexBody.innerSupportFun_eq_supportFun_toDual`: attainment, exposedness, sublinearity,
  functoriality, Minkowski additivity, and Riesz duality.
- `ConvexBody.le_iff_forall_supportFun_le`, `ConvexBody.eq_iff_supportFun_eq`,
  `ConvexBody.add_le_add_iff_right`, `ConvexBody.add_right_cancel_iff`,
  `ConvexBody.instIsCancelAdd`: support-function characterization and Minkowski cancellation.
- `ConvexBody.abs_supportFun_sub_le`, `ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub`,
  `ConvexBody.diam_coe_eq_sSup_closedBall_width`, `ConvexBody.radstromEmbedding`,
  `ConvexBody.isometry_radstromEmbedding`: Hausdorff–support isometry, diameter–width identity,
  and Rådström's embedding.
- `ConvexBody.closedBall`, `ConvexBody.hasConstantWidth_closedBall`,
  `ConvexBody.hasConstantWidth_unitBall_euclideanFinTwo`,
  `ConvexBody.rectOneTwoEuclideanFinTwo`,
  `ConvexBody.not_hasConstantWidth_rectOneTwoEuclideanFinTwo`: constant-width balls and
  non-constant-width Euclidean witnesses.
-/

public section

open Set
open scoped Pointwise Topology

namespace ConvexBody

/-! ### Private analytic helpers -/

private lemma continuous_image_sSup_props {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) {φ : X → ℝ} (hφ : Continuous φ) :
    BddAbove (φ '' S) ∧ (∃ x ∈ S, φ x = sSup (φ '' S)) ∧
      ∀ c : ℝ, sSup (φ '' S) ≤ c ↔ ∀ x ∈ S, φ x ≤ c := by
  have himg_cpt : IsCompact (φ '' S) := hS_cpt.image hφ
  have himg_ne : (φ '' S).Nonempty := hS_ne.image φ
  have hbdd : BddAbove (φ '' S) := himg_cpt.bddAbove
  obtain ⟨y, ⟨x, hx, rfl⟩, hmax⟩ := himg_cpt.exists_isMaxOn himg_ne continuousOn_id
  have hx_eq : φ x = sSup (φ '' S) :=
    le_antisymm (le_csSup hbdd ⟨x, hx, rfl⟩) (csSup_le himg_ne fun _ hz ↦ hmax hz)
  refine ⟨hbdd, ⟨x, hx, hx_eq⟩, fun c ↦ ⟨fun hc z hz ↦ (le_csSup hbdd ⟨z, hz, rfl⟩).trans hc,
    fun hc ↦ csSup_le himg_ne ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hc z hz

private lemma csSup_smul_image_of_nonneg {X : Type*} {S : Set X} (hS_ne : S.Nonempty)
    {φ : X → ℝ} (hbdd : BddAbove (φ '' S)) {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun x ↦ c * φ x) '' S) = c * sSup (φ '' S) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨x₀, hx₀⟩ := hS_ne
    have himg : (fun x : X ↦ (0 : ℝ) * φ x) '' S = {(0 : ℝ)} := by
      ext y
      simp only [mem_image, zero_mul, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
    rw [himg, zero_mul, csSup_singleton]
  · have hbdd_c : BddAbove ((fun x ↦ c * φ x) '' S) := by
      refine ⟨c * sSup (φ '' S), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) hc_pos.le
    refine le_antisymm ?_ ?_
    · refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) hc_pos.le
    · rw [← le_inv_mul_iff₀ hc_pos]
      refine csSup_le (hS_ne.image φ) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [le_inv_mul_iff₀ hc_pos]
      exact le_csSup hbdd_c ⟨x, hx, rfl⟩

private lemma sSup_closedBall_zero_one_eq_norm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : StrongDual ℝ V) :
    sSup (f '' Metric.closedBall (0 : V) 1) = ‖f‖ := by
  have hne : (f '' Metric.closedBall (0 : V) 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr zero_le_one).image f
  have hbdd : ∀ y ∈ f '' Metric.closedBall (0 : V) 1, y ≤ ‖f‖ := by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (f.unit_le_opNorm x (mem_closedBall_zero_iff.mp hx))
  refine le_antisymm (csSup_le hne hbdd) ?_
  rw [← f.sSup_unitClosedBall_eq_norm]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hneg : -x ∈ Metric.closedBall (0 : V) 1 := by
    simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hx
  dsimp only
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, le_csSup ⟨‖f‖, hbdd⟩ ⟨x, hx, rfl⟩⟩
  have h1 : f (-x) ≤ sSup (f '' Metric.closedBall (0 : V) 1) :=
    le_csSup ⟨‖f‖, hbdd⟩ ⟨-x, hneg, rfl⟩
  linarith [map_neg f x]

/-! ### Support functions, supporting faces, and directional width -/

section TopologicalVectorSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The support function $h_K(f) = \sup \{ f(x) \mid x \in K \}$ of a convex body $K$ in a real
topological vector space $V$, evaluated on a continuous linear functional $f \in V^*$. -/
noncomputable def supportFun (K : ConvexBody V) (f : StrongDual ℝ V) : ℝ :=
  sSup (f '' (K : Set V))

/-- Definitional unfolding of `ConvexBody.supportFun`. -/
theorem supportFun_def (K : ConvexBody V) (f : StrongDual ℝ V) :
    K.supportFun f = sSup (f '' (K : Set V)) := (rfl)

/-- The supporting face $F(K, f) = \{ x \in K \mid f(x) = h_K(f) \}$ of a convex body $K$ in
direction $f \in V^*$. -/
def supportFace (K : ConvexBody V) (f : StrongDual ℝ V) : Set V :=
  {x ∈ (K : Set V) | f x = K.supportFun f}

/-- Definitional unfolding of `ConvexBody.supportFace`. -/
theorem supportFace_def (K : ConvexBody V) (f : StrongDual ℝ V) :
    K.supportFace f = {x ∈ (K : Set V) | f x = K.supportFun f} := (rfl)

/-- Membership criterion for `ConvexBody.supportFace`: `x` lies in the supporting face of `K` in
direction `f` if and only if `x ∈ K` and `f x = K.supportFun f`. -/
@[simp, grind =]
theorem mem_supportFace {K : ConvexBody V} {f : StrongDual ℝ V} {x : V} :
    x ∈ K.supportFace f ↔ x ∈ K ∧ f x = K.supportFun f :=
  Iff.rfl

/-- The directional width $w_K(f) = h_K(f) + h_K(-f)$ of a convex body $K$ along a continuous
linear functional $f \in V^*$. -/
noncomputable def width (K : ConvexBody V) (f : StrongDual ℝ V) : ℝ :=
  K.supportFun f + K.supportFun (-f)

/-- Definitional unfolding of `ConvexBody.width`. -/
theorem width_def (K : ConvexBody V) (f : StrongDual ℝ V) :
    K.width f = K.supportFun f + K.supportFun (-f) := (rfl)

/-- For every continuous linear functional $f \in V^*$, the image $f(K) \subseteq \mathbb{R}$ is
nonempty. -/
theorem image_nonempty (K : ConvexBody V) (f : StrongDual ℝ V) :
    (f '' (K : Set V)).Nonempty :=
  K.nonempty.image f

/-- For every continuous linear functional $f \in V^*$, the image $f(K) \subseteq \mathbb{R}$ is
compact. -/
theorem isCompact_image (K : ConvexBody V) (f : StrongDual ℝ V) :
    IsCompact (f '' (K : Set V)) :=
  K.isCompact.image f.continuous

/-- Every point $x \in K$ satisfies $f(x) \le h_K(f)$. -/
theorem apply_le_supportFun {K : ConvexBody V} (f : StrongDual ℝ V) {x : V} (hx : x ∈ K) :
    f x ≤ K.supportFun f :=
  le_csSup (K.isCompact_image f).bddAbove ⟨x, hx, rfl⟩

/-- The support function $h_K(f)$ is bounded above by $c \in \mathbb{R}$ if and only if
$f(x) \le c$ for all $x \in K$. -/
theorem supportFun_le_iff {K : ConvexBody V} {f : StrongDual ℝ V} {c : ℝ} :
    K.supportFun f ≤ c ↔ ∀ x ∈ K, f x ≤ c :=
  (continuous_image_sSup_props K.isCompact K.nonempty f.continuous).2.2 c

/-- Every continuous linear functional $f \in V^*$ attains its maximum $h_K(f)$ at some point of
the supporting face $F(K, f)$. -/
theorem exists_mem_supportFace (K : ConvexBody V) (f : StrongDual ℝ V) :
    ∃ x, x ∈ K.supportFace f :=
  let ⟨x, hx, hfx⟩ := (continuous_image_sSup_props K.isCompact K.nonempty f.continuous).2.1
  ⟨x, hx, hfx⟩

/-- The supporting face $F(K, f)$ of a convex body $K$ in direction $f$ is nonempty. -/
theorem nonempty_supportFace (K : ConvexBody V) (f : StrongDual ℝ V) :
    (K.supportFace f).Nonempty :=
  K.exists_mem_supportFace f

/-- The supporting face $F(K, f)$ of a convex body $K$ in direction $f$ is compact. -/
theorem isCompact_supportFace (K : ConvexBody V) (f : StrongDual ℝ V) :
    IsCompact (K.supportFace f) := by
  have heq : K.supportFace f = (K : Set V) ∩ f ⁻¹' {K.supportFun f} := rfl
  rw [heq]
  exact K.isCompact.inter_right (isClosed_singleton.preimage f.continuous)

/-- The supporting face $F(K, f)$ of a convex body $K$ in direction $f$ is convex. -/
theorem convex_supportFace (K : ConvexBody V) (f : StrongDual ℝ V) :
    Convex ℝ (K.supportFace f) := by
  intro x hx y hy a b ha hb hab
  refine ⟨K.convex hx.1 hy.1 ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul, hx.2, hy.2, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]

/-- The supporting face $F(K, f)$ is an exposed subset of $K$. -/
theorem isExposed_supportFace (K : ConvexBody V) (f : StrongDual ℝ V) :
    IsExposed ℝ (K : Set V) (K.supportFace f) :=
  fun _ ↦ ⟨f, Subset.antisymm
    (fun _ hx ↦ ⟨hx.1, fun _ hy ↦ (K.apply_le_supportFun f hy).trans hx.2.symm.le⟩)
    (fun _ hx ↦ ⟨hx.1, le_antisymm (K.apply_le_supportFun f hx.1)
      (K.supportFun_le_iff.mpr fun y hy ↦ hx.2 y hy)⟩)⟩

/-- The supporting face $F(K, f)$ bundled as a convex body in $V$. -/
def supportFaceBody (K : ConvexBody V) (f : StrongDual ℝ V) : ConvexBody V where
  carrier := K.supportFace f
  convex' := K.convex_supportFace f
  isCompact' := K.isCompact_supportFace f
  nonempty' := K.nonempty_supportFace f

/-- The underlying set of `K.supportFaceBody f` is `K.supportFace f`. -/
@[simp, grind =]
theorem coe_supportFaceBody (K : ConvexBody V) (f : StrongDual ℝ V) :
    (K.supportFaceBody f : Set V) = K.supportFace f := (rfl)

/-- Membership criterion for `ConvexBody.supportFaceBody`: `x ∈ K.supportFaceBody f` if and only if
`x ∈ K` and `f x = K.supportFun f`. -/
@[simp, grind =]
theorem mem_supportFaceBody {K : ConvexBody V} {f : StrongDual ℝ V} {x : V} :
    x ∈ K.supportFaceBody f ↔ x ∈ K ∧ f x = K.supportFun f :=
  Iff.rfl

/-- Evaluating the support function at the zero functional yields `0`. -/
@[simp, grind =]
theorem supportFun_zero_right (K : ConvexBody V) : K.supportFun 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  exact le_antisymm (K.supportFun_le_iff.mpr fun _ _ ↦ le_rfl)
    (by simpa using K.apply_le_supportFun 0 hx₀)

/-- The support function is positively homogeneous: $h_K(c f) = c \, h_K(f)$ for $c \ge 0$. -/
theorem supportFun_smul_of_nonneg (K : ConvexBody V) (f : StrongDual ℝ V) {c : ℝ} (hc : 0 ≤ c) :
    K.supportFun (c • f) = c * K.supportFun f :=
  csSup_smul_image_of_nonneg K.nonempty (K.isCompact_image f).bddAbove hc

/-- The support function is subadditive: $h_K(f + g) \le h_K(f) + h_K(g)$. -/
theorem supportFun_add_le (K : ConvexBody V) (f g : StrongDual ℝ V) :
    K.supportFun (f + g) ≤ K.supportFun f + K.supportFun g :=
  K.supportFun_le_iff.mpr fun _ hx ↦
    add_le_add (K.apply_le_supportFun f hx) (K.apply_le_supportFun g hx)

/-- The support function $h_K \colon V^* \to \mathbb{R}$ is convex on $V^*$. -/
theorem convexOn_supportFun (K : ConvexBody V) : ConvexOn ℝ univ K.supportFun :=
  ⟨convex_univ, fun f _ g _ a b ha hb _ ↦
    (K.supportFun_add_le (a • f) (b • g)).trans_eq
      (by simp [K.supportFun_smul_of_nonneg f ha, K.supportFun_smul_of_nonneg g hb])⟩

/-- The directional width of `K` along the zero functional vanishes. -/
@[simp, grind =]
theorem width_zero (K : ConvexBody V) : K.width 0 = 0 := by simp [width_def]

/-- Directional width is even in the direction functional: $w_K(-f) = w_K(f)$. -/
@[simp, grind =]
theorem width_neg (K : ConvexBody V) (f : StrongDual ℝ V) : K.width (-f) = K.width f := by
  simp [width_def, add_comm]

/-- Directional width is nonnegative along every continuous linear functional. -/
theorem width_nonneg (K : ConvexBody V) (f : StrongDual ℝ V) : 0 ≤ K.width f := by
  obtain ⟨x, hx⟩ := K.nonempty
  rw [width_def]
  linarith [K.apply_le_supportFun f hx, K.apply_le_supportFun (-f) hx, neg_apply f x]

/-- For a continuous linear map $T \colon V \to W$ and $g \in W^*$, the support function of the
image body `K.map T` satisfies $h_{T(K)}(g) = h_K(g \circ T)$. -/
@[simp, grind =]
theorem supportFun_map {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (T : V →L[ℝ] W) (K : ConvexBody V) (g : StrongDual ℝ W) :
    (K.map T).supportFun g = K.supportFun (g.comp T) := by
  rw [supportFun_def, supportFun_def, coe_map, ← image_comp]
  rfl

/-- The support function of the zero convex body `{0}` vanishes identically. -/
@[simp, grind =]
theorem supportFun_zero (f : StrongDual ℝ V) : (0 : ConvexBody V).supportFun f = 0 := by
  rw [supportFun_def, coe_zero, image_zero, map_zero, csSup_singleton]

end TopologicalVectorSpace

section MinkowskiOperations

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

section ContinuousAdd

variable [ContinuousAdd V]

/-- Support functions are additive under Minkowski addition: $h_{K + L}(f) = h_K(f) + h_L(f)$. -/
@[simp, grind =]
theorem supportFun_add (K L : ConvexBody V) (f : StrongDual ℝ V) :
    (K + L).supportFun f = K.supportFun f + L.supportFun f := by
  refine le_antisymm ((K + L).supportFun_le_iff.mpr ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    exact add_le_add (K.apply_le_supportFun f hx) (L.apply_le_supportFun f hy)
  · obtain ⟨x₀, hx₀, hfx₀⟩ := K.exists_mem_supportFace f
    obtain ⟨y₀, hy₀, hfy₀⟩ := L.exists_mem_supportFace f
    calc K.supportFun f + L.supportFun f = f (x₀ + y₀) := by rw [map_add, hfx₀, hfy₀]
      _ ≤ (K + L).supportFun f := (K + L).apply_le_supportFun f (add_mem_add hx₀ hy₀)

/-- Directional width is additive under Minkowski addition: $w_{K + L}(f) = w_K(f) + w_L(f)$. -/
@[simp, grind =]
theorem width_add (K L : ConvexBody V) (f : StrongDual ℝ V) :
    (K + L).width f = K.width f + L.width f := by
  simp only [width_def, supportFun_add]
  ring

end ContinuousAdd

section ContinuousSMul

variable [ContinuousSMul ℝ V]

/-- Under real scalar dilation $c \in \mathbb{R}$, $h_{c K}(f) = h_K(c f)$. -/
@[simp, grind =]
theorem supportFun_smul (c : ℝ) (K : ConvexBody V) (f : StrongDual ℝ V) :
    (c • K).supportFun f = K.supportFun (c • f) := by
  rw [supportFun_def, supportFun_def, coe_smul]
  congr 1; ext y
  simp only [mem_image, mem_smul_set, smul_apply, smul_eq_mul]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, by simpa using hy⟩,
    fun ⟨x, hx, hy⟩ ↦ ⟨c • x, ⟨x, hx, rfl⟩, by simpa using hy⟩⟩

/-- For nonnegative scalars $c \ge 0$, $h_{c K}(f) = c \, h_K(f)$. -/
theorem supportFun_smul_eq_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody V)
    (f : StrongDual ℝ V) :
    (c • K).supportFun f = c * K.supportFun f := by
  rw [supportFun_smul, K.supportFun_smul_of_nonneg f hc]

/-- For nonnegative scalars $c \ge 0$, directional width scales as $w_{c K}(f) = c \, w_K(f)$. -/
theorem width_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody V) (f : StrongDual ℝ V) :
    (c • K).width f = c * K.width f := by
  rw [width_def, width_def, supportFun_smul_eq_mul_of_nonneg hc,
    supportFun_smul_eq_mul_of_nonneg hc, mul_add]

end ContinuousSMul

end MinkowskiOperations

/-! ### Constant-width predicate and inner-product support functions -/

section SeminormedSpace

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A convex body $K$ in a real seminormed space $V$ has constant width $w \in \mathbb{R}$ if
$w_K(f) = w$ for every unit-norm functional $f \in V^*$. -/
def HasConstantWidth (K : ConvexBody V) (w : ℝ) : Prop :=
  ∀ f : StrongDual ℝ V, ‖f‖ = 1 → K.width f = w

/-- Definitional unfolding of `ConvexBody.HasConstantWidth`. -/
theorem hasConstantWidth_def (K : ConvexBody V) (w : ℝ) :
    K.HasConstantWidth w = ∀ f : StrongDual ℝ V, ‖f‖ = 1 → K.width f = w := (rfl)

/-- Characterization of `ConvexBody.HasConstantWidth`: `K` has constant width `w` if and only if
`K.width f = w` for every unit-norm functional `f : StrongDual ℝ V`. -/
@[simp, grind =]
theorem hasConstantWidth_iff {K : ConvexBody V} {w : ℝ} :
    K.HasConstantWidth w ↔ ∀ f : StrongDual ℝ V, ‖f‖ = 1 → K.width f = w :=
  Iff.rfl

end SeminormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner support function $H_K(u) = \sup \{ \langle x, u \rangle \mid x \in K \}$ of a convex
body $K$ in a real inner product space $E$. -/
noncomputable def innerSupportFun (K : ConvexBody E) (u : E) : ℝ :=
  sSup ((fun x : E ↦ inner ℝ x u) '' (K : Set E))

/-- Definitional unfolding of `ConvexBody.innerSupportFun`. -/
theorem innerSupportFun_def (K : ConvexBody E) (u : E) :
    K.innerSupportFun u = sSup ((fun x : E ↦ inner ℝ x u) '' (K : Set E)) := (rfl)

/-- Every point $x \in K$ satisfies $\langle x, u \rangle \le H_K(u)$. -/
theorem inner_le_innerSupportFun {K : ConvexBody E} (u : E) {x : E} (hx : x ∈ K) :
    inner ℝ x u ≤ K.innerSupportFun u :=
  le_csSup (continuous_image_sSup_props K.isCompact K.nonempty
    (continuous_id.inner continuous_const)).1 ⟨x, hx, rfl⟩

/-- For every vector $u \in E$, the inner support function $H_K(u)$ is attained at some point of
$K$. -/
theorem exists_mem_inner_eq_innerSupportFun (K : ConvexBody E) (u : E) :
    ∃ x ∈ K, inner ℝ x u = K.innerSupportFun u :=
  (continuous_image_sSup_props K.isCompact K.nonempty
    (continuous_id.inner continuous_const)).2.1

/-- The inner support function satisfies $H_K(u) \le c$ if and only if
$\langle x, u \rangle \le c$ for all $x \in K$. -/
theorem innerSupportFun_le_iff {K : ConvexBody E} {u : E} {c : ℝ} :
    K.innerSupportFun u ≤ c ↔ ∀ x ∈ K, inner ℝ x u ≤ c :=
  (continuous_image_sSup_props K.isCompact K.nonempty
    (continuous_id.inner continuous_const)).2.2 c

/-- Evaluating the inner support function at `0` yields `0`. -/
@[simp, grind =]
theorem innerSupportFun_zero (K : ConvexBody E) : K.innerSupportFun 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  exact le_antisymm (K.innerSupportFun_le_iff.mpr fun x _ ↦ by simp)
    (by simpa using K.inner_le_innerSupportFun 0 hx₀)

/-- Positive homogeneity of the inner support function: $H_K(c u) = c \, H_K(u)$ for $c \ge 0$. -/
theorem innerSupportFun_smul_of_nonneg (K : ConvexBody E) (u : E) {c : ℝ} (hc : 0 ≤ c) :
    K.innerSupportFun (c • u) = c * K.innerSupportFun u := by
  have himg : (fun x : E ↦ inner ℝ x (c • u)) = fun x : E ↦ c * inner ℝ x u :=
    funext fun x ↦ real_inner_smul_right x u c
  rw [innerSupportFun_def, himg]
  exact csSup_smul_image_of_nonneg K.nonempty
    (continuous_image_sSup_props K.isCompact K.nonempty
      (continuous_id.inner continuous_const)).1 hc

/-- On a complete real inner product space, the inner support function coincides with the dual
support function composed with the Fréchet–Riesz isometry `InnerProductSpace.toDual ℝ E`. -/
theorem innerSupportFun_eq_supportFun_toDual [CompleteSpace E] (K : ConvexBody E) (u : E) :
    K.innerSupportFun u = K.supportFun (InnerProductSpace.toDual ℝ E u) := by
  rw [innerSupportFun_def, supportFun_def]
  congr 1
  ext r
  simp only [mem_image, InnerProductSpace.toDual_apply_apply, real_inner_comm]

end InnerProductSpace

/-! ### Support-function characterization and Minkowski cancellation -/

section LocallyConvex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]

/-- In a Hausdorff locally convex real topological vector space, $K \le L$ (inclusion of convex
bodies) holds if and only if $h_K(f) \le h_L(f)$ for every $f \in V^*$. -/
theorem le_iff_forall_supportFun_le {K L : ConvexBody V} :
    K ≤ L ↔ ∀ f : StrongDual ℝ V, K.supportFun f ≤ L.supportFun f := by
  refine ⟨fun hKL f ↦ K.supportFun_le_iff.mpr fun _ hx ↦ L.apply_le_supportFun f (hKL hx),
    fun hle x₀ hx₀ ↦ ?_⟩
  by_contra hx₀L
  obtain ⟨f, u, hfL, hfx₀⟩ := geometric_hahn_banach_closed_point L.convex L.isClosed hx₀L
  obtain ⟨y₀, hy₀, hfy₀⟩ := L.exists_mem_supportFace f
  linarith [hfL y₀ hy₀, hfx₀.trans_le (K.apply_le_supportFun f hx₀), hle f]

/-- Carrier-inclusion form of `ConvexBody.le_iff_forall_supportFun_le`. -/
theorem coe_subset_iff_forall_supportFun_le {K L : ConvexBody V} :
    (K : Set V) ⊆ L ↔ ∀ f : StrongDual ℝ V, K.supportFun f ≤ L.supportFun f :=
  le_iff_forall_supportFun_le

/-- Two convex bodies in a Hausdorff locally convex space are equal if and only if their support
functions coincide. -/
theorem eq_iff_supportFun_eq {K L : ConvexBody V} :
    K = L ↔ K.supportFun = L.supportFun := by
  rw [le_antisymm_iff, le_iff_forall_supportFun_le, le_iff_forall_supportFun_le, funext_iff]
  exact ⟨fun ⟨h1, h2⟩ f ↦ le_antisymm (h1 f) (h2 f), fun h ↦ ⟨fun f ↦ (h f).le, fun f ↦ (h f).ge⟩⟩

/-- Minkowski order cancellation on the right: $K + C \le L + C \iff K \le L$. -/
theorem add_le_add_iff_right {K L : ConvexBody V} (C : ConvexBody V) :
    K + C ≤ L + C ↔ K ≤ L := by
  simp only [le_iff_forall_supportFun_le, supportFun_add, _root_.add_le_add_iff_right]

/-- Minkowski equality cancellation on the right: $K + C = L + C \iff K = L$. -/
theorem add_right_cancel_iff {K L : ConvexBody V} {C : ConvexBody V} :
    K + C = L + C ↔ K = L := by
  rw [le_antisymm_iff, add_le_add_iff_right, add_le_add_iff_right, ← le_antisymm_iff]

/-- Minkowski equality cancellation on the left: $C + K = C + L \iff K = L$. -/
theorem add_left_cancel_iff {C : ConvexBody V} {K L : ConvexBody V} :
    C + K = C + L ↔ K = L := by
  rw [add_comm C K, add_comm C L, add_right_cancel_iff]

/-- Convex bodies in a Hausdorff locally convex real topological vector space form a cancellative
additive commutative monoid under Minkowski addition. -/
instance instIsCancelAdd : IsCancelAdd (ConvexBody V) where
  add_left_cancel _ _ _ h := add_left_cancel_iff.mp h
  add_right_cancel _ _ _ h := add_right_cancel_iff.mp h

end LocallyConvex

/-! ### Hausdorff–support isometry, diameter–width formula, and the Rådström embedding -/

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The maximum norm $\sup_{x \in K} \|x\|$ of a convex body $K$ is nonnegative. -/
theorem sSup_norm_image_nonneg (K : ConvexBody V) :
    0 ≤ sSup ((‖·‖) '' (K : Set V)) := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  exact (norm_nonneg x₀).trans
    (le_csSup (continuous_image_sSup_props K.isCompact K.nonempty continuous_norm).1 ⟨x₀, hx₀, rfl⟩)

/-- Lipschitz bound for `supportFun` on the dual space:
$|h_K(f) - h_K(g)| \le (\sup_{x \in K} \|x\|) \, \|f - g\|$. -/
theorem abs_supportFun_sub_le (K : ConvexBody V) (f g : StrongDual ℝ V) :
    |K.supportFun f - K.supportFun g| ≤ sSup ((‖·‖) '' (K : Set V)) * ‖f - g‖ := by
  have hbdd_norm := (continuous_image_sSup_props K.isCompact K.nonempty continuous_norm).1
  have hstep : ∀ φ ψ : StrongDual ℝ V,
      K.supportFun φ - K.supportFun ψ ≤ sSup ((‖·‖) '' (K : Set V)) * ‖φ - ψ‖ := by
    intro φ ψ
    rw [sub_le_iff_le_add']
    refine K.supportFun_le_iff.mpr fun x hx ↦ ?_
    rw [show φ x = ψ x + (φ - ψ) x by simp]
    refine add_le_add (K.apply_le_supportFun ψ hx) ?_
    calc (φ - ψ) x ≤ ‖(φ - ψ) x‖ := le_abs_self _
      _ ≤ ‖φ - ψ‖ * ‖x‖ := (φ - ψ).le_opNorm x
      _ ≤ ‖φ - ψ‖ * sSup ((‖·‖) '' (K : Set V)) :=
        mul_le_mul_of_nonneg_left (le_csSup hbdd_norm ⟨x, hx, rfl⟩) (norm_nonneg _)
      _ = sSup ((‖·‖) '' (K : Set V)) * ‖φ - ψ‖ := mul_comm _ _
  rw [abs_sub_le_iff]
  exact ⟨hstep f g, by simpa [norm_sub_rev] using hstep g f⟩

private lemma abs_supportFun_le_of_norm_le_one (K : ConvexBody V) {f : StrongDual ℝ V}
    (hf : ‖f‖ ≤ 1) :
    |K.supportFun f| ≤ sSup ((‖·‖) '' (K : Set V)) := by
  have h1 := K.abs_supportFun_sub_le f 0
  rw [supportFun_zero_right, sub_zero, sub_zero] at h1
  exact h1.trans (mul_le_of_le_one_right K.sSup_norm_image_nonneg hf)

private lemma bddAbove_closedBall_abs_supportFun_sub (K L : ConvexBody V) :
    BddAbove ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
      Metric.closedBall 0 1) := by
  refine ⟨sSup ((‖·‖) '' (K : Set V)) + sSup ((‖·‖) '' (L : Set V)), ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
  exact (abs_sub _ _).trans (add_le_add (abs_supportFun_le_of_norm_le_one K hf1)
    (abs_supportFun_le_of_norm_le_one L hf1))

private lemma infDist_le_sSup_closedBall_abs_supportFun_sub (K L : ConvexBody V)
    {x₀ : V} (hx₀ : x₀ ∈ K) :
    Metric.infDist x₀ L ≤
      sSup ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
        Metric.closedBall 0 1) := by
  set S := sSup ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
    Metric.closedBall 0 1)
  have hSbdd := bddAbove_closedBall_abs_supportFun_sub K L
  have hS0 : 0 ≤ S :=
    (abs_nonneg _).trans (le_csSup hSbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  obtain ⟨xL, hxL⟩ := L.nonempty
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r := S + ε
  have hr : 0 < r := by linarith
  set W : Set V := closure ((L : Set V) + Metric.closedBall 0 r)
  have hW_conv : Convex ℝ W := (L.convex.add (convex_closedBall 0 r)).closure
  have hx₀W : x₀ ∈ W := by
    by_contra hx₀_notMem
    obtain ⟨f, u, hfW, hfx₀⟩ :=
      geometric_hahn_banach_closed_point hW_conv isClosed_closure hx₀_notMem
    have hxL_mem : xL ∈ W :=
      subset_closure ⟨xL, hxL, 0, Metric.mem_closedBall_self hr.le, add_zero _⟩
    have hf_ne : f ≠ 0 := by
      rintro rfl
      have h1 : (0 : ℝ) < u := by simpa using hfW xL hxL_mem
      have h2 : u < (0 : ℝ) := by simpa using hfx₀
      linarith
    have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    set g : StrongDual ℝ V := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hfnorm_pos.ne']
    have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℝ V) 1 := by
      rw [mem_closedBall_zero_iff, hg_norm]
    have hg_le : ∀ y ∈ L, g y + r ≤ ‖f‖⁻¹ * u := by
      intro y hy
      have hbz : ∀ z ∈ Metric.closedBall (0 : V) 1, g z ≤ r⁻¹ * (‖f‖⁻¹ * u - g y) := by
        intro z hz
        have hrz : r • z ∈ Metric.closedBall (0 : V) r := by
          rw [mem_closedBall_zero_iff] at hz ⊢
          rw [norm_smul, Real.norm_of_nonneg hr.le]
          nlinarith
        have hgu : g (y + r • z) < ‖f‖⁻¹ * u := by
          simpa [g, smul_eq_mul] using mul_lt_mul_of_pos_left
            (hfW _ (subset_closure ⟨y, hy, r • z, hrz, rfl⟩)) (inv_pos.mpr hfnorm_pos)
        rw [map_add, map_smul, smul_eq_mul] at hgu
        rw [le_inv_mul_iff₀ hr, mul_comm r]
        linarith
      have hsup : sSup (g '' Metric.closedBall (0 : V) 1) ≤ r⁻¹ * (‖f‖⁻¹ * u - g y) :=
        csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image g)
          fun _ ⟨z, hz, hgz⟩ ↦ hgz ▸ hbz z hz
      rw [sSup_closedBall_zero_one_eq_norm g, hg_norm, le_inv_mul_iff₀ hr, mul_one] at hsup
      linarith
    have hL_sup : L.supportFun g ≤ ‖f‖⁻¹ * u - r :=
      L.supportFun_le_iff.mpr fun y hy ↦ by linarith [hg_le y hy]
    have hgx₀ : ‖f‖⁻¹ * u < g x₀ := by
      simpa [g, smul_eq_mul] using mul_lt_mul_of_pos_left hfx₀ (inv_pos.mpr hfnorm_pos)
    have hdiff : r < |K.supportFun g - L.supportFun g| :=
      lt_of_lt_of_le (by linarith [K.apply_le_supportFun g hx₀]) (le_abs_self _)
    linarith [le_csSup hSbdd ⟨g, hg_mem, rfl⟩]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨w, ⟨y, hy, z, hz, rfl⟩, hwdist⟩ := Metric.mem_closure_iff.mp hx₀W δ hδ
  have hzy : dist (y + z) y ≤ r := by simpa [dist_eq_norm, mem_closedBall_zero_iff] using hz
  calc Metric.infDist x₀ L ≤ dist x₀ y := Metric.infDist_le_dist_of_mem hy
    _ ≤ dist x₀ (y + z) + dist (y + z) y := dist_triangle _ _ _
    _ ≤ r + δ := by linarith

/-- The Hausdorff distance between convex bodies in a real normed space equals the supremum of
$|h_K(f) - h_L(f)|$ over the closed unit ball of the dual space $V^*$. -/
theorem dist_eq_sSup_closedBall_abs_supportFun_sub (K L : ConvexBody V) :
    dist K L =
      sSup ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
        Metric.closedBall 0 1) := by
  have hne : ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
      Metric.closedBall 0 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr zero_le_one).image _
  have hSbdd := bddAbove_closedBall_abs_supportFun_sub K L
  have hS0 : 0 ≤ sSup ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
      Metric.closedBall 0 1) :=
    (abs_nonneg _).trans (le_csSup hSbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  refine le_antisymm ?_ ?_
  · rw [← hausdorffDist_coe]
    refine Metric.hausdorffDist_le_of_infDist hS0
      (fun x hx ↦ infDist_le_sSup_closedBall_abs_supportFun_sub K L hx) fun y hy ↦ ?_
    have hsymm : (fun f : StrongDual ℝ V ↦ |L.supportFun f - K.supportFun f|) =
        (fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) :=
      funext fun _ ↦ abs_sub_comm _ _
    simpa [hsymm] using infDist_le_sSup_closedBall_abs_supportFun_sub L K hy
  · refine csSup_le hne ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
    have hdir : ∀ A B : ConvexBody V, A.supportFun f - B.supportFun f ≤ dist A B := by
      intro A B
      rw [sub_le_iff_le_add']
      refine A.supportFun_le_iff.mpr fun x hx ↦ ?_
      obtain ⟨y, hy, hdist⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
      have hxy : ‖x - y‖ ≤ dist A B := by
        rw [← dist_eq_norm, ← hdist, ← hausdorffDist_coe]
        exact Metric.infDist_le_hausdorffDist_of_mem hx hausdorffEDist_ne_top
      rw [show f x = f y + f (x - y) by simp [map_sub]]
      refine add_le_add (B.apply_le_supportFun f hy) ?_
      calc f (x - y) ≤ ‖f (x - y)‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm (x - y)
        _ ≤ 1 * dist A B := mul_le_mul hf1 hxy (norm_nonneg _) zero_le_one
        _ = dist A B := one_mul _
    rw [abs_sub_le_iff]
    exact ⟨hdir K L, by simpa [dist_comm] using hdir L K⟩

/-- The metric diameter of a convex body $K$ equals the supremum of its directional width $w_K(f)$
over the closed unit ball of the dual space $V^*$. -/
theorem diam_coe_eq_sSup_closedBall_width (K : ConvexBody V) :
    Metric.diam (K : Set V) = sSup (K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1) := by
  have hne : (K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr zero_le_one).image K.width
  have hbdd_upper : ∀ w ∈ K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1,
      w ≤ Metric.diam (K : Set V) := by
    rintro _ ⟨f, hf, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
    obtain ⟨x, hx, hfx⟩ := K.exists_mem_supportFace f
    obtain ⟨y, hy, hfy⟩ := K.exists_mem_supportFace (-f)
    have hxy : ‖x - y‖ ≤ Metric.diam (K : Set V) := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem K.isBounded hx hy
    rw [width_def, ← hfx, ← hfy, neg_apply, ← sub_eq_add_neg, ← map_sub]
    calc f (x - y) ≤ ‖f (x - y)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm (x - y)
      _ ≤ 1 * Metric.diam (K : Set V) := mul_le_mul hf1 hxy (norm_nonneg _) zero_le_one
      _ = Metric.diam (K : Set V) := one_mul _
  have hbdd : BddAbove (K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1) :=
    ⟨Metric.diam (K : Set V), hbdd_upper⟩
  have hsup_nonneg : 0 ≤ sSup (K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1) :=
    (K.width_nonneg 0).trans (le_csSup hbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  refine le_antisymm ?_ (csSup_le hne hbdd_upper)
  refine Metric.diam_le_of_forall_dist_le hsup_nonneg fun x hx y hy ↦ ?_
  obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector'' ℝ (x - y)
  have hf_mem : f ∈ Metric.closedBall (0 : StrongDual ℝ V) 1 :=
    mem_closedBall_zero_iff.mpr hf_norm
  calc dist x y = ‖x - y‖ := dist_eq_norm x y
    _ = f (x - y) := hf_val.symm
    _ = f x + (-f) y := by simp [sub_eq_add_neg]
    _ ≤ K.supportFun f + K.supportFun (-f) :=
      add_le_add (K.apply_le_supportFun f hx) (K.apply_le_supportFun (-f) hy)
    _ = K.width f := rfl
    _ ≤ sSup (K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1) :=
      le_csSup hbdd ⟨f, hf_mem, rfl⟩

/-- Continuity of the support function restricted to the dual closed unit ball. -/
theorem continuous_supportFun_closedBall (K : ConvexBody V) :
    Continuous fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ K.supportFun f.val := by
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set V)), K.sSup_norm_image_nonneg⟩
      K.supportFun :=
    LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact K.abs_supportFun_sub_le f g
  exact hlip.continuous.comp continuous_subtypeVal

/-- Uniform norm bound for the support function on the dual closed unit ball. -/
theorem norm_supportFun_closedBall_le (K : ConvexBody V)
    (f : Metric.closedBall (0 : StrongDual ℝ V) 1) :
    ‖K.supportFun f.val‖ ≤ sSup ((‖·‖) '' (K : Set V)) := by
  rw [Real.norm_eq_abs]
  exact abs_supportFun_le_of_norm_le_one K (mem_closedBall_zero_iff.mp f.property)

/-- Rådström's isometric embedding sending a convex body $K \subseteq V$ to the restriction of its
support function $h_K$ to the closed unit ball of $V^*$. -/
noncomputable def radstromEmbedding (K : ConvexBody V) :
    BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ K.supportFun f.val)
    (continuous_supportFun_closedBall K)
    (sSup ((‖·‖) '' (K : Set V)))
    (norm_supportFun_closedBall_le K)

/-- Definitional unfolding of `ConvexBody.radstromEmbedding`. -/
theorem radstromEmbedding_def (K : ConvexBody V) :
    radstromEmbedding K = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ K.supportFun f.val)
      (continuous_supportFun_closedBall K)
      (sSup ((‖·‖) '' (K : Set V)))
      (norm_supportFun_closedBall_le K) :=
  (rfl)

/-- Evaluating Rådström's embedding `radstromEmbedding K` at a dual unit-ball functional `f` yields
the support function `K.supportFun f.1`. -/
@[simp, grind =]
theorem radstromEmbedding_apply (K : ConvexBody V)
    (f : Metric.closedBall (0 : StrongDual ℝ V) 1) :
    radstromEmbedding K f = K.supportFun f.val := (rfl)

/-- Rådström's embedding `ConvexBody.radstromEmbedding` is an isometry from `ConvexBody V` (with
the Hausdorff metric) into bounded continuous functions on the dual closed unit ball. -/
theorem isometry_radstromEmbedding : Isometry (radstromEmbedding (V := V)) :=
  Isometry.of_dist_eq fun K L ↦ by
    rw [BoundedContinuousFunction.dist_eq_iSup, dist_eq_sSup_closedBall_abs_supportFun_sub,
      sSup_image']
    exact iSup_congr fun f ↦ Real.dist_eq _ _

/-- Rådström's embedding maps the zero convex body `{0}` to the zero bounded continuous function. -/
@[simp, grind =]
theorem radstromEmbedding_zero :
    radstromEmbedding (0 : ConvexBody V) = 0 := by
  ext f
  simp

/-- Rådström's embedding is additive under Minkowski addition of convex bodies. -/
@[simp, grind =]
theorem radstromEmbedding_add (K L : ConvexBody V) :
    radstromEmbedding (K + L) = radstromEmbedding K + radstromEmbedding L := by
  ext f
  simp

/-- Rådström's embedding commutes with nonnegative scalar dilation. -/
theorem radstromEmbedding_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody V) :
    radstromEmbedding (c • K) = c • radstromEmbedding K := by
  ext f
  simp [supportFun_smul_eq_mul_of_nonneg hc]

/-- Rådström's embedding is an order embedding: $K \le L \iff \Phi(K) \le \Phi(L)$. -/
theorem le_iff_radstromEmbedding_le {K L : ConvexBody V} :
    K ≤ L ↔ radstromEmbedding K ≤ radstromEmbedding L := by
  rw [le_iff_forall_supportFun_le]
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · change K.radstromEmbedding f ≤ L.radstromEmbedding f
    simpa using h f.val
  · by_cases hf : f = 0
    · simp [hf]
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
      set g : StrongDual ℝ V := ‖f‖⁻¹ • f
      have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℝ V) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hf_pos.ne']
      have hgle_bcf : K.radstromEmbedding ⟨g, hg_mem⟩ ≤ L.radstromEmbedding ⟨g, hg_mem⟩ :=
        h ⟨g, hg_mem⟩
      rw [show f = ‖f‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hf_pos.ne'],
        K.supportFun_smul_of_nonneg g hf_pos.le, L.supportFun_smul_of_nonneg g hf_pos.le]
      exact mul_le_mul_of_nonneg_left (by simpa using hgle_bcf) hf_pos.le

end NormedSpace

/-! ### Constant-width closed balls and two-dimensional Euclidean witnesses -/

section FiniteDimensionalBalls

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Definitional unfolding of `ConvexBody.closedBall`. -/
theorem closedBall_def (x₀ : V) {r : ℝ} (hr : 0 ≤ r) :
    closedBall x₀ r hr = ⟨Metric.closedBall x₀ r, convex_closedBall x₀ r,
      isCompact_closedBall x₀ r, Metric.nonempty_closedBall.mpr hr⟩ :=
  SetLike.ext' (coe_closedBall x₀ r hr)

/-- Support function of a closed ball $\overline{B}(x_0, r)$:
$h_{\overline{B}(x_0, r)}(f) = f(x_0) + r \|f\|$. -/
@[simp, grind =]
theorem supportFun_closedBall (x₀ : V) {r : ℝ} (hr : 0 ≤ r) (f : StrongDual ℝ V) :
    (closedBall x₀ r hr).supportFun f = f x₀ + r * ‖f‖ := by
  let S₀ : ConvexBody V :=
    ⟨{x₀}, convex_singleton x₀, isCompact_singleton, singleton_nonempty x₀⟩
  have hS₀ : S₀.supportFun f = f x₀ := by
    rw [supportFun_def]
    change sSup (f '' {x₀}) = f x₀
    rw [image_singleton, csSup_singleton]
  have hB₁ : (closedBall (0 : V) 1 zero_le_one).supportFun f = ‖f‖ := by
    rw [supportFun_def, coe_closedBall]
    exact sSup_closedBall_zero_one_eq_norm f
  have hdecomp : closedBall x₀ r hr = S₀ + r • closedBall (0 : V) 1 zero_le_one := by
    apply SetLike.ext'
    rw [coe_closedBall, coe_add, coe_smul, coe_closedBall]
    ext x
    change x ∈ Metric.closedBall x₀ r ↔ x ∈ ({x₀} : Set V) + r • Metric.closedBall (0 : V) 1
    rw [Metric.mem_closedBall]
    constructor
    · intro hx
      rcases hr.eq_or_lt with rfl | hr_pos
      · have hx' : x = x₀ := by simpa [dist_le_zero] using hx
        exact ⟨x₀, rfl, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero _⟩, by simp [hx']⟩
      · refine ⟨x₀, rfl, x - x₀, ⟨r⁻¹ • (x - x₀), ?_, smul_inv_smul₀ hr_pos.ne' _⟩,
          add_sub_cancel _ _⟩
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_le_iff₀ hr_pos, mul_one, ← dist_eq_norm]
        exact hx
    · rintro ⟨_, rfl, _, ⟨z, hz, rfl⟩, rfl⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
      exact mul_le_of_le_one_right hr (mem_closedBall_zero_iff.mp hz)
  rw [hdecomp, supportFun_add, hS₀, supportFun_smul_eq_mul_of_nonneg hr, hB₁]

/-- Directional width of a closed ball $\overline{B}(x_0, r)$ along $f \in V^*$:
$w_{\overline{B}(x_0, r)}(f) = 2 r \|f\|$. -/
@[simp, grind =]
theorem width_closedBall (x₀ : V) {r : ℝ} (hr : 0 ≤ r) (f : StrongDual ℝ V) :
    (closedBall x₀ r hr).width f = 2 * r * ‖f‖ := by
  rw [width_def, supportFun_closedBall, supportFun_closedBall, neg_apply, norm_neg]
  ring

/-- Every closed ball $\overline{B}(x_0, r)$ ($r \ge 0$) in a finite-dimensional real normed space
has constant width $2 r$. -/
theorem hasConstantWidth_closedBall (x₀ : V) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall x₀ r hr).HasConstantWidth (2 * r) := by
  intro f hf
  rw [width_closedBall, hf, mul_one]

end FiniteDimensionalBalls

section EuclideanTwoWitnesses

/-- Positive witness: the closed unit ball $\overline{B}(0, 1)$ in two-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 2)` has constant width `2`. -/
theorem hasConstantWidth_unitBall_euclideanFinTwo :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).HasConstantWidth 2 := by
  simpa only [mul_one] using
    hasConstantWidth_closedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one

private lemma rectOneTwo_props :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 2} ∧
      IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 2} ∧
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 2}.Nonempty := by
  let f : Fin 2 → Set ℝ := ![Icc 0 1, Icc 0 2]
  have hS : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 2} =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm '' (univ.pi f) := by
    ext x
    refine ⟨fun hx ↦ ⟨x, fun i _ ↦ ?_, by simp⟩,
      fun ⟨y, hy, hxy⟩ ↦ hxy ▸ ⟨hy 0 trivial, hy 1 trivial⟩⟩
    fin_cases i
    · exact hx.1
    · exact hx.2
  refine ⟨?_, ?_, ⟨0, ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩⟩⟩
  · rw [hS]
    refine (convex_pi fun i _ ↦ ?_).linear_image _
    fin_cases i <;> exact convex_Icc _ _
  · rw [hS]
    refine (isCompact_univ_pi fun i ↦ ?_).image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    fin_cases i <;> exact isCompact_Icc

/-- The axis-aligned rectangle $[0, 1] \times [0, 2]$ in `EuclideanSpace ℝ (Fin 2)`, bundled as a
convex body. -/
def rectOneTwoEuclideanFinTwo : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 2}
  convex' := rectOneTwo_props.1
  isCompact' := rectOneTwo_props.2.1
  nonempty' := rectOneTwo_props.2.2

/-- The underlying set of `ConvexBody.rectOneTwoEuclideanFinTwo` is
$\{x \in \mathbb{R}^2 \mid x_0 \in [0, 1] \land x_1 \in [0, 2]\}$. -/
@[simp, grind =]
theorem coe_rectOneTwoEuclideanFinTwo :
    (rectOneTwoEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 2} :=
  (rfl)

/-- Membership criterion for `ConvexBody.rectOneTwoEuclideanFinTwo`: `x` belongs to the rectangle
if and only if `x 0 ∈ Icc 0 1` and `x 1 ∈ Icc 0 2`. -/
@[simp, grind =]
theorem mem_rectOneTwoEuclideanFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectOneTwoEuclideanFinTwo ↔ x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 2 :=
  Iff.rfl

private lemma norm_proj_euclideanFinTwo (i : Fin 2) :
    ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i‖ = 1 := by
  have heq : EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i =
      InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single i (1 : ℝ)) := by
    ext x
    simp [InnerProductSpace.toDualMap_apply_apply, EuclideanSpace.inner_single_left]
  rw [heq, LinearIsometry.norm_map]
  simp [PiLp.norm_single]

/-- Negative witness: the rectangle $[0, 1] \times [0, 2]$ in `EuclideanSpace ℝ (Fin 2)` does not
have constant width $w$ for any $w \in \mathbb{R}$. -/
theorem not_hasConstantWidth_rectOneTwoEuclideanFinTwo (w : ℝ) :
    ¬ rectOneTwoEuclideanFinTwo.HasConstantWidth w := by
  intro hw
  let e₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let e₁ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hw₀ := hw e₀ (norm_proj_euclideanFinTwo 0)
  have hw₁ := hw e₁ (norm_proj_euclideanFinTwo 1)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ rectOneTwoEuclideanFinTwo :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩
  have hv₀_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ rectOneTwoEuclideanFinTwo := by
    simp [mem_rectOneTwoEuclideanFinTwo]
  have hv₁_mem : EuclideanSpace.single (1 : Fin 2) (2 : ℝ) ∈ rectOneTwoEuclideanFinTwo := by
    simp [mem_rectOneTwoEuclideanFinTwo]
  have hsup_e₀ : rectOneTwoEuclideanFinTwo.supportFun e₀ = 1 :=
    le_antisymm (rectOneTwoEuclideanFinTwo.supportFun_le_iff.mpr fun _ hx ↦ hx.1.2)
      (by simpa [e₀] using rectOneTwoEuclideanFinTwo.apply_le_supportFun e₀ hv₀_mem)
  have hsup_neg_e₀ : rectOneTwoEuclideanFinTwo.supportFun (-e₀) = 0 :=
    le_antisymm
      (rectOneTwoEuclideanFinTwo.supportFun_le_iff.mpr fun _ hx ↦ by simpa [e₀] using hx.1.1)
      (by simpa [e₀] using rectOneTwoEuclideanFinTwo.apply_le_supportFun (-e₀) h0_mem)
  have hsup_e₁ : rectOneTwoEuclideanFinTwo.supportFun e₁ = 2 :=
    le_antisymm (rectOneTwoEuclideanFinTwo.supportFun_le_iff.mpr fun _ hx ↦ hx.2.2)
      (by simpa [e₁] using rectOneTwoEuclideanFinTwo.apply_le_supportFun e₁ hv₁_mem)
  have hsup_neg_e₁ : rectOneTwoEuclideanFinTwo.supportFun (-e₁) = 0 :=
    le_antisymm
      (rectOneTwoEuclideanFinTwo.supportFun_le_iff.mpr fun _ hx ↦ by simpa [e₁] using hx.2.1)
      (by simpa [e₁] using rectOneTwoEuclideanFinTwo.apply_le_supportFun (-e₁) h0_mem)
  rw [width_def, hsup_e₀, hsup_neg_e₀] at hw₀
  rw [width_def, hsup_e₁, hsup_neg_e₁] at hw₁
  linarith

end EuclideanTwoWitnesses

end ConvexBody
