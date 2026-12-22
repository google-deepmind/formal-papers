module

public import PaperLib.Dynamics.Circle.Lamination.Defs
public import PaperLib.Dynamics.Circle.MonotoneMap
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Geodesic Laminations, Convex Hull Boundaries, and Upper-Half-Plane Ideal Geodesics

This module bridges circle laminations on `Symm2 S` to geodesic laminations in an ambient space `H`
via abstract ideal geodesic parametrizations (`Order.Circular.IsIdealGeodesicParametrization`,
`Order.Circular.geodesicLaminationOfCircle`, `Order.Circular.circleLaminationOfEndpointPairs`),
constructs complementary gaps and convex hull boundaries (`Order.Circular.ClosedArc.endpointPair`,
`Order.Circular.IsComplementaryGap`, `Order.Circular.convexHullBoundary`) with their pairwise
unlinkedness and homeomorphism naturality, and instantiates ideal geodesics on `UpperHalfPlane`
over the projective boundary `OnePoint ℝ` (`UpperHalfPlane.idealGeodesicBetween`,
`UpperHalfPlane.idealGeodesic`, `UpperHalfPlane.instIsIdealGeodesicParametrization`).

## Main declarations

- `Order.Circular.geodesicLaminationOfCircle`, `Order.Circular.circleLaminationOfEndpointPairs`,
  `Order.Circular.IsIdealGeodesicParametrization`,
  `Order.Circular.IsIdealGeodesicParametrization.leafEquiv`,
  `Order.Circular.IsIdealGeodesicParametrization.geodesicLaminationOfCircle_inj`: geodesic
  laminations associated to circle laminations, endpoint-pair families, and leaf-endpoint
  equivalences.
- `Order.Circular.ClosedArc.endpointPair`, `Order.Circular.IsComplementaryGap`,
  `Order.Circular.convexHullBoundary`, `Order.Circular.isPairwiseUnlinked_convexHullBoundary`,
  `Order.Circular.isCircleLamination_convexHullBoundary_of_isClosed`,
  `Order.Circular.image_convexHullBoundary`: endpoint pairs of proper closed arcs, complementary
  gaps, and convex hull boundaries.
- `UpperHalfPlane.idealGeodesicBetween`, `UpperHalfPlane.idealGeodesic`,
  `UpperHalfPlane.idealGeodesic_infty_coe`, `UpperHalfPlane.idealGeodesic_coe_coe`,
  `UpperHalfPlane.instIsIdealGeodesicParametrization`: complete hyperbolic geodesics in
  `UpperHalfPlane` parametrized by `Symm2 (OnePoint ℝ)`.

## References

* John C. Mayer, Michael J. Moorman, Gabriel B. Quijano, Matthew C. Williams, *Counting
  Rotational Sets for Laminations of the Unit Disk from First Principles*, arXiv:2309.11660
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order.Circular
section GeodesicLaminationsAndConvexHull
variable {S S₁ S₂ H Leaf : Type*}

/-- Geodesic lamination `⋃ p ∈ Ξ, geodesic p ⊆ H` associated to a subset `Ξ ⊆ Symm2 S`. -/
def geodesicLaminationOfCircle (geodesic : Symm2 S → Set H) (Ξ : Set (Symm2 S)) : Set H :=
  ⋃ p ∈ Ξ, geodesic p

/-- Definitional equality for `geodesicLaminationOfCircle`. -/
lemma geodesicLaminationOfCircle_def (geodesic : Symm2 S → Set H) (Ξ : Set (Symm2 S)) :
    geodesicLaminationOfCircle geodesic Ξ = ⋃ p ∈ Ξ, geodesic p := rfl

/-- Membership criterion for `geodesicLaminationOfCircle`. -/
@[simp, grind =] lemma mem_geodesicLaminationOfCircle (geodesic : Symm2 S → Set H)
    (Ξ : Set (Symm2 S)) (x : H) :
    x ∈ geodesicLaminationOfCircle geodesic Ξ ↔ ∃ p ∈ Ξ, x ∈ geodesic p := by
  simp [geodesicLaminationOfCircle_def]

/-- Circle lamination of endpoint pairs `Set.range endpointPair ⊆ Symm2 S`. -/
def circleLaminationOfEndpointPairs (endpointPair : Leaf → Symm2 S) : Set (Symm2 S) :=
  Set.range endpointPair

/-- Definitional equality for `circleLaminationOfEndpointPairs`. -/
lemma circleLaminationOfEndpointPairs_def (endpointPair : Leaf → Symm2 S) :
    circleLaminationOfEndpointPairs endpointPair = Set.range endpointPair := rfl

/-- Membership criterion for `circleLaminationOfEndpointPairs`. -/
@[simp, grind =] lemma mem_circleLaminationOfEndpointPairs (endpointPair : Leaf → Symm2 S)
    (p : Symm2 S) :
    p ∈ circleLaminationOfEndpointPairs endpointPair ↔ ∃ ℓ : Leaf, endpointPair ℓ = p :=
  Set.mem_range

/-- The geodesic union of `circleLaminationOfEndpointPairs` is `⋃ ℓ, geodesic (endpointPair ℓ)`. -/
@[simp, grind =] theorem geodesicLaminationOfCircle_circleLaminationOfEndpointPairs
    (geodesic : Symm2 S → Set H) (endpointPair : Leaf → Symm2 S) :
    geodesicLaminationOfCircle geodesic (circleLaminationOfEndpointPairs endpointPair) =
      ⋃ ℓ : Leaf, geodesic (endpointPair ℓ) := by
  ext x; simp [geodesicLaminationOfCircle_def, circleLaminationOfEndpointPairs_def]

/-- Indexing `Ξ ⊆ Symm2 S` by its subtype recovers `Ξ` under `circleLaminationOfEndpointPairs`. -/
@[simp] theorem circleLaminationOfEndpointPairs_subtype (Ξ : Set (Symm2 S)) :
    circleLaminationOfEndpointPairs (Subtype.val : Ξ → Symm2 S) = Ξ := Subtype.range_coe

/-- Pairwise unlinked endpoint pairs yield a pairwise unlinked `circleLaminationOfEndpointPairs`. -/
theorem isPairwiseUnlinked_circleLaminationOfEndpointPairs [CircularOrder S]
    {endpointPair : Leaf → Symm2 S}
    (hunlinked : ∀ ℓ₁ ℓ₂ : Leaf, AreUnlinked (endpointPair ℓ₁) (endpointPair ℓ₂)) :
    IsPairwiseUnlinked (circleLaminationOfEndpointPairs endpointPair) :=
  isPairwiseUnlinked_iff.mpr fun _ h₁ _ h₂ ↦ by
    rcases (mem_circleLaminationOfEndpointPairs endpointPair _).mp h₁ with ⟨ℓ₁, rfl⟩
    rcases (mem_circleLaminationOfEndpointPairs endpointPair _).mp h₂ with ⟨ℓ₂, rfl⟩
    exact hunlinked ℓ₁ ℓ₂

/-- Mixin asserting that `geodesic : Symm2 S → Set H` assigns nonempty leaves and is injective. -/
class IsIdealGeodesicParametrization (geodesic : Symm2 S → Set H) : Prop where
  /-- Every unordered pair of distinct boundary points spans a nonempty geodesic leaf. -/
  nonempty_geodesic : ∀ p : Symm2 S, (geodesic p).Nonempty
  /-- Distinct unordered endpoint pairs span distinct geodesic leaves in `H`. -/
  geodesic_injective : Function.Injective geodesic

/-- Canonical bijection `Symm2 S ≃ Set.range geodesic` between ideal endpoint pairs and leaves. -/
noncomputable def IsIdealGeodesicParametrization.leafEquiv (geodesic : Symm2 S → Set H)
    [IsIdealGeodesicParametrization geodesic] : Symm2 S ≃ Set.range geodesic :=
  Equiv.ofInjective geodesic IsIdealGeodesicParametrization.geodesic_injective

/-- Definitional equality for `IsIdealGeodesicParametrization.leafEquiv`. -/
lemma IsIdealGeodesicParametrization.leafEquiv_def (geodesic : Symm2 S → Set H)
    [IsIdealGeodesicParametrization geodesic] : IsIdealGeodesicParametrization.leafEquiv geodesic =
    Equiv.ofInjective geodesic IsIdealGeodesicParametrization.geodesic_injective := rfl

/-- Underlying leaf set of `IsIdealGeodesicParametrization.leafEquiv geodesic p`. -/
@[simp, grind =] theorem IsIdealGeodesicParametrization.leafEquiv_apply_coe
    (geodesic : Symm2 S → Set H) [IsIdealGeodesicParametrization geodesic] (p : Symm2 S) :
    (IsIdealGeodesicParametrization.leafEquiv geodesic p : Set H) = geodesic p := rfl

/-- The inverse of `leafEquiv` sends the leaf `geodesic p` back to its endpoint pair `p`. -/
@[simp, grind =] theorem IsIdealGeodesicParametrization.leafEquiv_symm_apply
    (geodesic : Symm2 S → Set H) [IsIdealGeodesicParametrization geodesic] (p : Symm2 S)
    (hp : geodesic p ∈ Set.range geodesic) :
    (IsIdealGeodesicParametrization.leafEquiv geodesic).symm ⟨geodesic p, hp⟩ = p :=
  (Subtype.ext rfl : (⟨geodesic p, hp⟩ : Set.range geodesic) =
    IsIdealGeodesicParametrization.leafEquiv geodesic p) ▸ Equiv.symm_apply_apply _ p

/-- Applying `geodesic` to the inverse endpoint pair of a geodesic leaf recovers the leaf. -/
theorem IsIdealGeodesicParametrization.geodesic_leafEquiv_symm
    (geodesic : Symm2 S → Set H) [IsIdealGeodesicParametrization geodesic]
    (γ : Set.range geodesic) :
    geodesic ((IsIdealGeodesicParametrization.leafEquiv geodesic).symm γ) = (γ : Set H) :=
  congrArg Subtype.val ((IsIdealGeodesicParametrization.leafEquiv geodesic).apply_symm_apply γ)

/-- When distinct geodesic leaves are pairwise disjoint, `geodesicLaminationOfCircle geodesic` is
injective on `Set (Symm2 S)`. -/
theorem IsIdealGeodesicParametrization.geodesicLaminationOfCircle_inj
    {geodesic : Symm2 S → Set H} [IsIdealGeodesicParametrization geodesic]
    (hdisj : Pairwise (Function.onFun Disjoint geodesic)) :
    Function.Injective (geodesicLaminationOfCircle geodesic) := fun Ξ₁ Ξ₂ heq ↦ Set.ext fun p ↦ by
  obtain ⟨x, hx⟩ := IsIdealGeodesicParametrization.nonempty_geodesic (geodesic := geodesic) p
  have hmem (Ξ : Set (Symm2 S)) : x ∈ geodesicLaminationOfCircle geodesic Ξ ↔ p ∈ Ξ :=
    (mem_geodesicLaminationOfCircle geodesic Ξ x).trans
      ⟨fun ⟨q, hq, hxq⟩ ↦ (by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) hx hxq : p = q) ▸
        hq, fun hp ↦ ⟨p, hp, hx⟩⟩
  rw [← hmem Ξ₁, ← hmem Ξ₂, heq]

/-- Endpoint pair `{G.leftEndpoint, G.rightEndpoint} ∈ Symm2 S` of a proper closed arc `G`. -/
def ClosedArc.endpointPair {G : ClosedArc S} (hG : G.IsProper) : Symm2 S :=
  Symm2.mkOfNe (G.isProper_iff.mp hG)

/-- Definitional equality for `ClosedArc.endpointPair`. -/
lemma ClosedArc.endpointPair_def {G : ClosedArc S} (hG : G.IsProper) :
    G.endpointPair hG = Symm2.mkOfNe (G.isProper_iff.mp hG) := rfl

/-- Coercion of `G.endpointPair hG` to `Sym2 S` is `s(G.leftEndpoint, G.rightEndpoint)`. -/
@[simp, grind =] theorem ClosedArc.coe_endpointPair {G : ClosedArc S} (hG : G.IsProper) :
    (G.endpointPair hG : Sym2 S) = s(G.leftEndpoint, G.rightEndpoint) := rfl

variable [CircularOrder S] [CircularOrder S₁] [CircularOrder S₂]

/-- Complementary gap of `B ⊆ S`: proper arc `G` with endpoints in `B` and interior avoiding `B`. -/
def IsComplementaryGap (B : Set S) (G : ClosedArc S) : Prop :=
  G.IsProper ∧ G.leftEndpoint ∈ B ∧ G.rightEndpoint ∈ B ∧ Disjoint G.interiorSet B

/-- Definitional equality for `IsComplementaryGap`. -/
lemma isComplementaryGap_def (B : Set S) (G : ClosedArc S) : IsComplementaryGap B G =
    (G.IsProper ∧ G.leftEndpoint ∈ B ∧ G.rightEndpoint ∈ B ∧ Disjoint G.interiorSet B) := rfl

/-- Characterization of `IsComplementaryGap` via properness, endpoints in `B`, and disjointness. -/
@[simp, grind =] lemma isComplementaryGap_iff {B : Set S} {G : ClosedArc S} :
    IsComplementaryGap B G ↔
      G.IsProper ∧ G.leftEndpoint ∈ B ∧ G.rightEndpoint ∈ B ∧ Disjoint G.interiorSet B := Iff.rfl

/-- Any two complementary gaps `G₁, G₂` of the same subset `B ⊆ S` have unlinked endpoint pairs. -/
theorem areUnlinked_endpointPair_of_isComplementaryGap {B : Set S} {G₁ G₂ : ClosedArc S}
    (hG₁ : IsComplementaryGap B G₁) (hG₂ : IsComplementaryGap B G₂) :
    AreUnlinked (G₁.endpointPair hG₁.1) (G₂.endpointPair hG₂.1) := by
  rcases hG₁, hG₂ with ⟨⟨_, _, _, hd₁⟩, _, hl₂, hr₂, _⟩
  rw [ClosedArc.endpointPair_def, ClosedArc.endpointPair_def, areUnlinked_iff_areUnlinkedSide,
    areUnlinkedSide_mkOfNe_iff_notMem_cIoo]
  refine Or.inr ⟨?_, ?_⟩ <;> rw [Set.mem_cIoo, ← G₁.mem_interiorSet_iff]
  exacts [Set.disjoint_right.mp hd₁ hl₂, Set.disjoint_right.mp hd₁ hr₂]

/-- Convex hull boundary `∂CH(A) ⊆ Symm2 S` of endpoint pairs of gaps of `closure A`. -/
def convexHullBoundary [TopologicalSpace S] (A : Set S) : Set (Symm2 S) :=
  { p : Symm2 S | ∃ (G : ClosedArc S) (hG : IsComplementaryGap (closure A) G),
      G.endpointPair hG.1 = p }

/-- Definitional equality for `convexHullBoundary`. -/
lemma convexHullBoundary_def [TopologicalSpace S] (A : Set S) : convexHullBoundary A =
    { p : Symm2 S | ∃ (G : ClosedArc S) (hG : IsComplementaryGap (closure A) G),
        G.endpointPair hG.1 = p } := rfl

/-- Membership criterion for `convexHullBoundary A` via complementary gaps of `closure A`. -/
@[simp, grind =] lemma mem_convexHullBoundary [TopologicalSpace S] (A : Set S) (p : Symm2 S) :
    p ∈ convexHullBoundary A ↔
      ∃ (G : ClosedArc S) (hG : IsComplementaryGap (closure A) G),
        G.endpointPair hG.1 = p := Iff.rfl

/-- For every subset `A ⊆ S`, `convexHullBoundary A` is pairwise unlinked. -/
theorem isPairwiseUnlinked_convexHullBoundary [TopologicalSpace S] (A : Set S) :
    IsPairwiseUnlinked (convexHullBoundary A) :=
  isPairwiseUnlinked_iff.mpr fun _ h₁ _ h₂ ↦ by
    rcases (mem_convexHullBoundary A _).mp h₁ with ⟨G₁, hG₁, rfl⟩
    rcases (mem_convexHullBoundary A _).mp h₂ with ⟨G₂, hG₂, rfl⟩
    exact areUnlinked_endpointPair_of_isComplementaryGap hG₁ hG₂

/-- Whenever `convexHullBoundary A` is closed in `Symm2 S`, it is a circle lamination. -/
theorem isCircleLamination_convexHullBoundary_of_isClosed [TopologicalSpace S] {A : Set S}
    (hcl : IsClosed (convexHullBoundary A)) : IsCircleLamination (convexHullBoundary A) :=
  isCircleLamination_iff.mpr ⟨hcl, isPairwiseUnlinked_convexHullBoundary A⟩

/-- Every `CircleOrderEquiv` maps complementary gaps of `B` to complementary gaps of `e '' B`. -/
theorem CircleOrderEquiv.isComplementaryGap_map (e : CircleOrderEquiv S₁ S₂)
    {B : Set S₁} {G : ClosedArc S₁} (hG : IsComplementaryGap B G) :
    IsComplementaryGap ((e : S₁ → S₂) '' B) (G.map e) := by
  rcases hG with ⟨hprop, hl, hr, hdisj⟩
  refine ⟨(ClosedArc.isProper_iff _).mpr ((EquivLike.injective e).ne (G.isProper_iff.mp hprop)),
    Set.mem_image_of_mem e hl, Set.mem_image_of_mem e hr, ?_⟩
  rw [← e.image_interiorSet G]; exact Set.disjoint_image_of_injective (EquivLike.injective e) hdisj

/-- Any cyclic-order-preserving homeomorphism `h : S₁ ≃ₜ S₂` commutes with `convexHullBoundary`. -/
theorem image_convexHullBoundary [TopologicalSpace S₁] [TopologicalSpace S₂] (h : S₁ ≃ₜ S₂)
    (he : PreservesCyclicOrder h) (A : Set S₁) :
    Symm2.map h.injective '' convexHullBoundary A = convexHullBoundary (h '' A) := by
  let e : CircleOrderEquiv S₁ S₂ := CircleOrderEquiv.ofPreservesCyclicOrder h.toEquiv he
  have hcoe : (e : S₁ → S₂) = h := funext (CircleOrderEquiv.ofPreservesCyclicOrder_apply _ _)
  have hsymm : (e.symm : S₂ → S₁) = h.symm :=
    funext (CircleOrderEquiv.ofPreservesCyclicOrder_symm_apply _ _)
  ext q; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩; refine ⟨G.map e, ?_, ?_⟩
    · simpa only [hcoe, ← h.image_closure A] using e.isComplementaryGap_map hG
    · rw [ClosedArc.endpointPair_def, ClosedArc.endpointPair_def, Symm2.map_mkOfNe,
        Symm2.mkOfNe_eq_mkOfNe_iff, hcoe]; exact Or.inl ⟨rfl, rfl⟩
  · rintro ⟨G', hG', rfl⟩
    have hG : IsComplementaryGap (closure A) (G'.map e.symm) := by
      have himg := e.symm.isComplementaryGap_map hG'
      rwa [hsymm, h.symm.image_closure (h '' A), ← Set.image_comp, h.symm_comp_self,
        Set.image_id] at himg
    refine ⟨(G'.map e.symm).endpointPair hG.1, ⟨G'.map e.symm, hG, rfl⟩, ?_⟩
    rw [ClosedArc.endpointPair_def, ClosedArc.endpointPair_def, Symm2.map_mkOfNe,
      Symm2.mkOfNe_eq_mkOfNe_iff]; exact Or.inl ⟨by simp [hsymm], by simp [hsymm]⟩
end GeodesicLaminationsAndConvexHull
end Order.Circular

namespace UpperHalfPlane

/-- Complete hyperbolic geodesic in `UpperHalfPlane` joining two points on `OnePoint ℝ`
($\widehat{\mathbb{R}} = \mathbb{R} \cup \{\infty\}$), equal to `∅` when they coincide. -/
noncomputable def idealGeodesicBetween : OnePoint ℝ → OnePoint ℝ → Set UpperHalfPlane
  | OnePoint.infty, OnePoint.infty => ∅
  | OnePoint.infty, OnePoint.some a => {z : UpperHalfPlane | z.re = a}
  | OnePoint.some a, OnePoint.infty => {z : UpperHalfPlane | z.re = a}
  | OnePoint.some a, OnePoint.some b =>
      if a = b then ∅ else {z : UpperHalfPlane | (z.re - a) * (z.re - b) + z.im ^ 2 = 0}

/-- Definitional case split for `UpperHalfPlane.idealGeodesicBetween`. -/
lemma idealGeodesicBetween_def (ξ₁ ξ₂ : OnePoint ℝ) :
    idealGeodesicBetween ξ₁ ξ₂ = match ξ₁, ξ₂ with
      | OnePoint.infty, OnePoint.infty => ∅
      | OnePoint.infty, OnePoint.some a => {z : UpperHalfPlane | z.re = a}
      | OnePoint.some a, OnePoint.infty => {z : UpperHalfPlane | z.re = a}
      | OnePoint.some a, OnePoint.some b =>
          if a = b then ∅ else {z : UpperHalfPlane | (z.re - a) * (z.re - b) + z.im ^ 2 = 0} := by
  cases ξ₁ <;> cases ξ₂ <;> rfl

/-- The geodesic between a boundary point and itself is empty. -/
@[simp, grind =] lemma idealGeodesicBetween_self (ξ : OnePoint ℝ) :
    idealGeodesicBetween ξ ξ = ∅ := by
  cases ξ with | infty => rfl | coe a => simp [idealGeodesicBetween_def]

/-- Geodesic from `OnePoint.infty` to a finite boundary point `(a : ℝ)` is the vertical ray
`z.re = a`. -/
@[simp, grind =] lemma idealGeodesicBetween_infty_coe (a : ℝ) :
    idealGeodesicBetween OnePoint.infty (a : OnePoint ℝ) = {z : UpperHalfPlane | z.re = a} := rfl

/-- Geodesic from a finite boundary point `(a : ℝ)` to `OnePoint.infty` is the vertical ray
`z.re = a`. -/
@[simp, grind =] lemma idealGeodesicBetween_coe_infty (a : ℝ) :
    idealGeodesicBetween (a : OnePoint ℝ) OnePoint.infty = {z : UpperHalfPlane | z.re = a} := rfl

/-- Geodesic between two finite boundary points `a, b : ℝ` is the orthogonal semicircle when `a ≠ b`
and empty when `a = b`. -/
@[simp, grind =] lemma idealGeodesicBetween_coe_coe (a b : ℝ) :
    idealGeodesicBetween (a : OnePoint ℝ) (b : OnePoint ℝ) =
      if a = b then ∅ else {z : UpperHalfPlane | (z.re - a) * (z.re - b) + z.im ^ 2 = 0} := rfl

/-- Symmetry of `UpperHalfPlane.idealGeodesicBetween` in its two boundary arguments. -/
theorem idealGeodesicBetween_symm (ξ₁ ξ₂ : OnePoint ℝ) :
    idealGeodesicBetween ξ₁ ξ₂ = idealGeodesicBetween ξ₂ ξ₁ := by
  cases ξ₁ with
  | infty => cases ξ₂ <;> rfl
  | coe a =>
    cases ξ₂ with
    | infty => rfl
    | coe b =>
      rcases eq_or_ne a b with rfl | hab; · rfl
      simp only [idealGeodesicBetween_coe_coe, hab, hab.symm, ite_false]
      ext z; simp only [Set.mem_ofPred_eq, mul_comm (z.re - a) (z.re - b)]

/-- Complete hyperbolic geodesic in `UpperHalfPlane` connecting an unordered pair `p` of distinct
ideal boundary points on `OnePoint ℝ` ($\widehat{\mathbb{R}} = \mathbb{R} \cup \{\infty\}$). -/
noncomputable def idealGeodesic (p : Symm2 (OnePoint ℝ)) : Set UpperHalfPlane :=
  Sym2.lift ⟨idealGeodesicBetween, idealGeodesicBetween_symm⟩ p.val

/-- Definitional equality for `UpperHalfPlane.idealGeodesic`. -/
lemma idealGeodesic_def (p : Symm2 (OnePoint ℝ)) :
    idealGeodesic p = Sym2.lift ⟨idealGeodesicBetween, idealGeodesicBetween_symm⟩ p.val := rfl

/-- Evaluation of `UpperHalfPlane.idealGeodesic` on an explicit distinct pair `Symm2.mkOfNe h`. -/
@[simp, grind =] theorem idealGeodesic_mkOfNe {ξ₁ ξ₂ : OnePoint ℝ} (h : ξ₁ ≠ ξ₂) :
    idealGeodesic (Symm2.mkOfNe h) = idealGeodesicBetween ξ₁ ξ₂ := rfl

/-- Vertical hyperbolic geodesic ray in `UpperHalfPlane` from `OnePoint.infty` to `(a : ℝ)`. -/
theorem idealGeodesic_infty_coe (a : ℝ) (h : (OnePoint.infty : OnePoint ℝ) ≠ (a : OnePoint ℝ)) :
    idealGeodesic (Symm2.mkOfNe h) = {z : UpperHalfPlane | z.re = a} := rfl

/-- Orthogonal hyperbolic semicircle in `UpperHalfPlane` between distinct `(a : ℝ)` and `(b : ℝ)`.
-/
theorem idealGeodesic_coe_coe {a b : ℝ} (hab : a ≠ b) (h : (a : OnePoint ℝ) ≠ (b : OnePoint ℝ)) :
    idealGeodesic (Symm2.mkOfNe h) =
      {z : UpperHalfPlane | (z.re - a) * (z.re - b) + z.im ^ 2 = 0} := by
  rw [idealGeodesic_mkOfNe, idealGeodesicBetween_coe_coe]
  exact ite_eq_right_iff.mpr fun h' ↦ (hab h').elim

private lemma mem_idealGeodesicBetween_vert (a t : ℝ) (ht : 0 < t) :
    (⟨⟨a, t⟩, ht⟩ : UpperHalfPlane) ∈ idealGeodesicBetween OnePoint.infty (a : OnePoint ℝ) := rfl

private lemma mem_idealGeodesicBetween_semi {a b : ℝ} (hab : a ≠ b) :
    (⟨⟨(a + b) / 2, |a - b| / 2⟩, half_pos (abs_pos.mpr (sub_ne_zero.mpr hab))⟩ :
      UpperHalfPlane) ∈ idealGeodesicBetween (a : OnePoint ℝ) (b : OnePoint ℝ) := by
  simp only [idealGeodesicBetween_coe_coe, hab, ite_false, Set.mem_ofPred_eq,
    UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, div_pow, sq_abs]; ring

private lemma idealGeodesicBetween_vert_ne_semi (c a b : ℝ) (hab : a ≠ b) :
    idealGeodesicBetween OnePoint.infty (c : OnePoint ℝ) ≠
      idealGeodesicBetween (a : OnePoint ℝ) (b : OnePoint ℝ) := fun heq ↦ by
  have h1 : (⟨⟨c, 1⟩, zero_lt_one⟩ : UpperHalfPlane) ∈ idealGeodesicBetween ↑a ↑b :=
    heq ▸ mem_idealGeodesicBetween_vert c 1 zero_lt_one
  have h2 : (⟨⟨c, 2⟩, by norm_num⟩ : UpperHalfPlane) ∈ idealGeodesicBetween ↑a ↑b :=
    heq ▸ mem_idealGeodesicBetween_vert c 2 (by norm_num)
  simp only [idealGeodesicBetween_coe_coe, hab, ite_false, Set.mem_ofPred_eq,
    UpperHalfPlane.mk_re, UpperHalfPlane.mk_im] at h1 h2; linarith

private lemma idealGeodesicBetween_semi_inj {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (heq : idealGeodesicBetween (a : OnePoint ℝ) (b : OnePoint ℝ) =
      idealGeodesicBetween (c : OnePoint ℝ) (d : OnePoint ℝ)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hm1 := heq ▸ mem_idealGeodesicBetween_semi hab
  have hm2 := heq.symm ▸ mem_idealGeodesicBetween_semi hcd
  simp only [idealGeodesicBetween_coe_coe, hab, hcd, ite_false, Set.mem_ofPred_eq,
    UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, div_pow, sq_abs] at hm1 hm2
  have hsum : a + b = c + d := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [hm1, hm2]))
  have hroot : (a - c) * (a - d) = 0 := by linear_combination hm1 + ((a - b) / 2) * hsum
  exact (mul_eq_zero.mp hroot).imp
    (fun hac ↦ ⟨sub_eq_zero.mp hac, by linarith [sub_eq_zero.mp hac]⟩)
    (fun had ↦ ⟨sub_eq_zero.mp had, by linarith [sub_eq_zero.mp had]⟩)

private lemma idealGeodesicBetween_eq_iff {ξ₁ ξ₂ η₁ η₂ : OnePoint ℝ} (h₁ : ξ₁ ≠ ξ₂) (h₂ : η₁ ≠ η₂)
    (heq : idealGeodesicBetween ξ₁ ξ₂ = idealGeodesicBetween η₁ η₂) :
    (ξ₁ = η₁ ∧ ξ₂ = η₂) ∨ (ξ₁ = η₂ ∧ ξ₂ = η₁) := by
  have hv {c d : ℝ} (hcd : idealGeodesicBetween OnePoint.infty ↑c =
      idealGeodesicBetween OnePoint.infty ↑d) : c = d :=
    show (⟨⟨c, 1⟩, zero_lt_one⟩ : UpperHalfPlane) ∈ idealGeodesicBetween OnePoint.infty ↑d from
      hcd ▸ mem_idealGeodesicBetween_vert c 1 zero_lt_one
  have hvs {a : ℝ} {u₁ u₂ : OnePoint ℝ} (hu : u₁ ≠ u₂)
      (h : idealGeodesicBetween OnePoint.infty ↑a = idealGeodesicBetween u₁ u₂) :
      (OnePoint.infty = u₁ ∧ (a : OnePoint ℝ) = u₂) ∨
        (OnePoint.infty = u₂ ∧ (a : OnePoint ℝ) = u₁) := by
    cases u₁ with
    | infty =>
      cases u₂ with
      | infty => exact (hu rfl).elim
      | coe c => exact Or.inl ⟨rfl, congrArg OnePoint.some (hv h)⟩
    | coe c =>
      cases u₂ with
      | infty =>
        exact Or.inr ⟨rfl, congrArg OnePoint.some (hv (h.trans (idealGeodesicBetween_symm _ _)))⟩
      | coe d => exact (idealGeodesicBetween_vert_ne_semi a c d (fun e ↦ hu (congrArg _ e)) h).elim
  cases ξ₁ with
  | infty =>
    cases ξ₂ with
    | infty => exact (h₁ rfl).elim
    | coe a => exact hvs h₂ heq
  | coe a =>
    cases ξ₂ with
    | infty => exact (hvs h₂ ((idealGeodesicBetween_symm _ _).trans heq)).symm.imp And.symm And.symm
    | coe b =>
      cases η₁ with
      | infty =>
        cases η₂ with
        | infty => exact (h₂ rfl).elim
        | coe c =>
          exact (idealGeodesicBetween_vert_ne_semi c a b
            (fun e ↦ h₁ (congrArg _ e)) heq.symm).elim
      | coe c =>
        cases η₂ with
        | infty =>
          exact (idealGeodesicBetween_vert_ne_semi c a b (fun e ↦ h₁ (congrArg _ e))
            ((idealGeodesicBetween_symm _ _).trans heq.symm)).elim
        | coe d =>
          exact (idealGeodesicBetween_semi_inj (fun e ↦ h₁ (congrArg _ e))
            (fun e ↦ h₂ (congrArg _ e)) heq).imp
            (fun ⟨e1, e2⟩ ↦ ⟨congrArg _ e1, congrArg _ e2⟩)
            (fun ⟨e1, e2⟩ ↦ ⟨congrArg _ e1, congrArg _ e2⟩)

/-- Complete hyperbolic geodesics in `UpperHalfPlane` form an ideal geodesic parametrization over
the projective boundary `OnePoint ℝ`. -/
instance instIsIdealGeodesicParametrization :
    Order.Circular.IsIdealGeodesicParametrization idealGeodesic where
  nonempty_geodesic p := by
    rcases Symm2.exists_mkOfNe p with ⟨ξ₁, ξ₂, h, rfl⟩; rw [idealGeodesic_mkOfNe]
    cases ξ₁ with
    | infty =>
      cases ξ₂ with
      | infty => exact (h rfl).elim
      | coe a => exact ⟨⟨⟨a, 1⟩, zero_lt_one⟩, mem_idealGeodesicBetween_vert a 1 zero_lt_one⟩
    | coe a =>
      cases ξ₂ with
      | infty =>
        exact idealGeodesicBetween_symm (a : OnePoint ℝ) OnePoint.infty ▸
          ⟨⟨⟨a, 1⟩, zero_lt_one⟩, mem_idealGeodesicBetween_vert a 1 zero_lt_one⟩
      | coe b => exact ⟨_, mem_idealGeodesicBetween_semi fun hab ↦ h (congrArg OnePoint.some hab)⟩
  geodesic_injective p₁ p₂ heq := by
    rcases Symm2.exists_mkOfNe p₁ with ⟨ξ₁, ξ₂, h₁, rfl⟩
    rcases Symm2.exists_mkOfNe p₂ with ⟨η₁, η₂, h₂, rfl⟩
    exact (Symm2.mkOfNe_eq_mkOfNe_iff h₁ h₂).mpr (idealGeodesicBetween_eq_iff h₁ h₂ heq)
end UpperHalfPlane
