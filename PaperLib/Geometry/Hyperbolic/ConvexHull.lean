module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.MargulisLemma
public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.Geometry.Metric.Hadamard

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Closed Geodesic Convex Hulls, Margulis Numbers, and Loxodromic Axes

General Layer 3 metric and hyperbolic convex-hull infrastructure on `Mathlib`, `TauCeti`, and
`PaperLib`:

1. **Closed geodesic convex hulls & `cthickening` convexity in $\mathrm{CAT}(0)$ spaces**
   (`Metric`): `Metric.closedGeodesicConvexHull` (closure, convexity, minimality, monotonicity,
   idempotence, singletons, isometry equivariance), diameter invariance
   (`Metric.forall_dist_le_closedGeodesicConvexHull`, `Metric.diam_closedGeodesicConvexHull`), and
   `Metric.isGeodesicallyConvex_cthickening`, `Metric.smul_cthickening`,
   `Metric.closedGeodesicConvexHull_subset_cthickening`, `Metric.forall_dist_le_of_mem_cthickening`.
2. **Margulis numbers, thin parts, and $\varepsilon$-thickened convex hulls** (`Metric`):
   `Metric.thinPart`, `Metric.IsMargulisNumber`, `Metric.minInvariantClosedConvexHull`,
   `Metric.thickenedConvexHull`, and `Metric.relThickenedConvexHull` with monotonicity, invariance,
   and $A$-neighborhood absorption inequalities.
3. **Hyperboloid Lorentz action, loxodromic axes, and axis-stabilizer rigidity** (`TauCeti`):
   `MulAction` and `IsIsometricSMul` of `TauCeti.OrthochronousLorentz V` on
   `HyperboloidSpace V`, `TauCeti.loxodromicAxis`, `TauCeti.loxAxisStab`,
   `TauCeti.isCyclic_loxAxisStab`, `TauCeti.isCyclic_closure_pair_of_isCyclic_zpow_conj`,
   `TauCeti.not_isCyclic_closure_pair_zpow`, and nontrivial Margulis witnesses on $\mathbb{R}$ and
   `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section
open PaperLib.Geometry.Hyperbolic PaperLib.Geometry.Hyperbolic.HyperboloidSpace

open Filter Set
open scoped InnerProductSpace Pointwise Topology

/-! ### 1. Closed geodesic convex hull and `cthickening` convexity in $\mathrm{CAT}(0)$ spaces -/

namespace Metric

section ClosedGeodesicConvexHull

variable {X : Type*} [PseudoMetricSpace X]

/-- The closed geodesic convex hull of $S \subseteq X$. -/
def closedGeodesicConvexHull (S : Set X) : Set X :=
  ⋂ (C : Set X) (_ : IsClosed C) (_ : IsGeodesicallyConvex C) (_ : S ⊆ C), C

/-- Definitional equality for `Metric.closedGeodesicConvexHull`. -/
theorem closedGeodesicConvexHull_def (S : Set X) :
    closedGeodesicConvexHull S =
      ⋂ (C : Set X) (_ : IsClosed C) (_ : IsGeodesicallyConvex C) (_ : S ⊆ C), C := rfl

/-- Characterization of membership in `Metric.closedGeodesicConvexHull S`. -/
theorem mem_closedGeodesicConvexHull_iff {S : Set X} {x : X} :
    x ∈ closedGeodesicConvexHull S ↔
      ∀ C : Set X, IsClosed C → IsGeodesicallyConvex C → S ⊆ C → x ∈ C := by
  simp only [closedGeodesicConvexHull_def, mem_iInter]

/-- Every subset is contained in its closed geodesic convex hull. -/
theorem subset_closedGeodesicConvexHull (S : Set X) : S ⊆ closedGeodesicConvexHull S :=
  fun _ hx ↦ mem_closedGeodesicConvexHull_iff.2 fun _ _ _ hSC ↦ hSC hx

/-- The closed geodesic convex hull of any subset is closed. -/
theorem isClosed_closedGeodesicConvexHull (S : Set X) : IsClosed (closedGeodesicConvexHull S) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun hC ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    hC

/-- The closed geodesic convex hull of any subset is geodesically convex. -/
theorem isGeodesicallyConvex_closedGeodesicConvexHull (S : Set X) :
    IsGeodesicallyConvex (closedGeodesicConvexHull S) :=
  isGeodesicallyConvex_iInter fun _ ↦ isGeodesicallyConvex_iInter fun _ ↦
    isGeodesicallyConvex_iInter fun hconv ↦ isGeodesicallyConvex_iInter fun _ ↦ hconv

/-- Minimality of `Metric.closedGeodesicConvexHull S`. -/
theorem closedGeodesicConvexHull_min {S C : Set X} (hC : IsClosed C)
    (hconv : IsGeodesicallyConvex C) (hSC : S ⊆ C) : closedGeodesicConvexHull S ⊆ C :=
  fun _ hx ↦ mem_closedGeodesicConvexHull_iff.1 hx C hC hconv hSC

/-- Monotonicity of `Metric.closedGeodesicConvexHull`. -/
theorem closedGeodesicConvexHull_mono {S T : Set X} (hST : S ⊆ T) :
    closedGeodesicConvexHull S ⊆ closedGeodesicConvexHull T :=
  closedGeodesicConvexHull_min (isClosed_closedGeodesicConvexHull T)
    (isGeodesicallyConvex_closedGeodesicConvexHull T)
    (hST.trans (subset_closedGeodesicConvexHull T))

/-- The closed geodesic convex hull of the empty set is empty. -/
@[simp, grind =] theorem closedGeodesicConvexHull_empty :
    closedGeodesicConvexHull (∅ : Set X) = ∅ :=
  subset_antisymm (closedGeodesicConvexHull_min isClosed_empty isGeodesicallyConvex_empty
    subset_rfl) (empty_subset _)

/-- A closed geodesically convex set equals its own closed geodesic convex hull. -/
theorem closedGeodesicConvexHull_eq_self {C : Set X} (hC : IsClosed C)
    (hconv : IsGeodesicallyConvex C) : closedGeodesicConvexHull C = C :=
  subset_antisymm (closedGeodesicConvexHull_min hC hconv subset_rfl)
    (subset_closedGeodesicConvexHull C)

/-- Idempotence of `Metric.closedGeodesicConvexHull`. -/
@[simp, grind =] theorem closedGeodesicConvexHull_idem (S : Set X) :
    closedGeodesicConvexHull (closedGeodesicConvexHull S) = closedGeodesicConvexHull S :=
  closedGeodesicConvexHull_eq_self (isClosed_closedGeodesicConvexHull S)
    (isGeodesicallyConvex_closedGeodesicConvexHull S)

/-- A surjective isometry preserves geodesic convexity of subsets. -/
theorem isGeodesicallyConvex_isometryEquiv_image {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {C : Set X} (hC : IsGeodesicallyConvex C) : IsGeodesicallyConvex (e '' C) := by
  rw [isGeodesicallyConvex_iff]; rintro γ _ _ hγ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ t ht
  have hseg : TauCeti.IsGeodesicSegment (e.symm ∘ γ) x₁ x₂ := by
    simpa only [IsometryEquiv.symm_apply_apply] using hγ.comp_isometry e.symm.isometry
  exact ⟨e.symm (γ t), isGeodesicallyConvex_iff.1 hC hseg hx₁ hx₂ t ht, e.apply_symm_apply (γ t)⟩

/-- A surjective isometry commutes with `Metric.closedGeodesicConvexHull`. -/
theorem isometryEquiv_image_closedGeodesicConvexHull {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (S : Set X) :
    e '' closedGeodesicConvexHull S = closedGeodesicConvexHull (e '' S) := by
  refine subset_antisymm ?_ (closedGeodesicConvexHull_min
    (e.toHomeomorph.isClosedMap _ (isClosed_closedGeodesicConvexHull S))
    (isGeodesicallyConvex_isometryEquiv_image e (isGeodesicallyConvex_closedGeodesicConvexHull S))
    (image_mono (subset_closedGeodesicConvexHull S)))
  rw [image_subset_iff]
  refine closedGeodesicConvexHull_min ((isClosed_closedGeodesicConvexHull (e '' S)).preimage
    e.continuous) ?_ (fun x hx ↦ subset_closedGeodesicConvexHull (e '' S) ⟨x, hx, rfl⟩)
  have hpre : e ⁻¹' closedGeodesicConvexHull (e '' S) =
      e.symm '' closedGeodesicConvexHull (e '' S) := by
    ext x; exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, heq⟩ ↦ by rw [mem_preimage, ← heq, e.apply_symm_apply]; exact hy⟩
  rw [hpre]
  exact isGeodesicallyConvex_isometryEquiv_image e.symm
    (isGeodesicallyConvex_closedGeodesicConvexHull (e '' S))

/-- An isometric group action commutes with `Metric.closedGeodesicConvexHull`. -/
theorem smul_closedGeodesicConvexHull {G : Type*} [Group G] [MulAction G X]
    [IsIsometricSMul G X] (g : G) (S : Set X) :
    g • closedGeodesicConvexHull S = closedGeodesicConvexHull (g • S) :=
  isometryEquiv_image_closedGeodesicConvexHull (IsometryEquiv.constSMul g) S

end ClosedGeodesicConvexHull

section CATZeroConvexHull

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- In a $\mathrm{CAT}(0)$ metric space, every singleton is geodesically convex. -/
private theorem isGeodesicallyConvex_singleton (x : X) : IsGeodesicallyConvex ({x} : Set X) := by
  rw [isGeodesicallyConvex_iff]; intro γ a b hγ ha hb t ht
  rw [mem_singleton_iff] at ha hb ⊢; rw [ha, hb] at hγ
  exact hγ.eqOn (TauCeti.isGeodesicSegment_const x) ht

/-- In a $\mathrm{CAT}(0)$ metric space, the closed convex hull of a singleton is itself. -/
@[simp, grind =] theorem closedGeodesicConvexHull_singleton (x : X) :
    closedGeodesicConvexHull ({x} : Set X) = {x} :=
  closedGeodesicConvexHull_eq_self isClosed_singleton (isGeodesicallyConvex_singleton x)

/-- In a $\mathrm{CAT}(0)$ space, the closed convex hull preserves pairwise distance bounds. -/
theorem forall_dist_le_closedGeodesicConvexHull {S : Set X} {D : ℝ}
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∀ x ∈ closedGeodesicConvexHull S, ∀ y ∈ closedGeodesicConvexHull S, dist x y ≤ D := by
  have h1 : ∀ y ∈ S, ∀ x ∈ closedGeodesicConvexHull S, dist x y ≤ D := fun y hy x hx ↦
    mem_closedBall.1 (closedGeodesicConvexHull_min isClosed_closedBall
      (isGeodesicallyConvex_closedBall y D) (fun z hz ↦ mem_closedBall.2 (hD z hz y hy)) hx)
  intro x hx y hy; rw [dist_comm]
  exact mem_closedBall.1 (closedGeodesicConvexHull_min isClosed_closedBall
    (isGeodesicallyConvex_closedBall x D)
    (fun z hz ↦ by rw [mem_closedBall, dist_comm]; exact h1 z hz x hx) hy)

/-- The closed geodesic convex hull of a bounded subset of a $\mathrm{CAT}(0)$ space is bounded. -/
theorem _root_.Bornology.IsBounded.closedGeodesicConvexHull {S : Set X}
    (hS : Bornology.IsBounded S) : Bornology.IsBounded (closedGeodesicConvexHull S) := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hS
  exact Metric.isBounded_iff.2 ⟨D, forall_dist_le_closedGeodesicConvexHull hD⟩

/-- In a $\mathrm{CAT}(0)$ space, the closed convex hull of a bounded set preserves diameter. -/
theorem diam_closedGeodesicConvexHull {S : Set X} (hS : Bornology.IsBounded S) :
    diam (closedGeodesicConvexHull S) = diam S :=
  le_antisymm (diam_le_of_forall_dist_le diam_nonneg (forall_dist_le_closedGeodesicConvexHull
    fun _ hx _ hy ↦ dist_le_diam_of_mem hS hx hy))
    (diam_mono (subset_closedGeodesicConvexHull S) hS.closedGeodesicConvexHull)

private lemma infDist_le_of_mem_cthickening {Y : Type*} [PseudoMetricSpace Y] {S : Set Y}
    {R : ℝ} (hR : 0 ≤ R) {z : Y} (hz : z ∈ cthickening R S) : infDist z S ≤ R := by
  rw [infDist, ← ENNReal.toReal_ofReal hR]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.1 hz)

/-- In a $\mathrm{CAT}(0)$ space, `Metric.cthickening R C` ($R \ge 0$) is geodesically convex
whenever $C$ is geodesically convex. -/
theorem isGeodesicallyConvex_cthickening {C : Set X} (hC : IsGeodesicallyConvex C)
    {R : ℝ} (hR : 0 ≤ R) : IsGeodesicallyConvex (cthickening R C) := by
  rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp only [cthickening_empty, mem_empty_iff_false] at hx
  have hle_inf : infDist (γ t) C ≤ R := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c₁, hc₁, hxc₁⟩ := (infDist_lt_iff hCne).1
      (lt_of_le_of_lt (infDist_le_of_mem_cthickening hR hx) (lt_add_of_pos_right R hε))
    obtain ⟨c₂, hc₂, hyc₂⟩ := (infDist_lt_iff hCne).1
      (lt_of_le_of_lt (infDist_le_of_mem_cthickening hR hy) (lt_add_of_pos_right R hε))
    obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment c₁ c₂
    have hdist : dist (γ t) (σ t) ≤ (1 - t) * dist x c₁ + t * dist y c₂ := hγ.dist_le_add hσ ht
    have hlin : (1 - t) * dist x c₁ + t * dist y c₂ ≤ R + ε := by
      have ha := mul_le_mul_of_nonneg_left hxc₁.le (sub_nonneg.2 ht.2)
      have hb := mul_le_mul_of_nonneg_left hyc₂.le ht.1; linarith
    exact (infDist_le_dist_of_mem (isGeodesicallyConvex_iff.1 hC hσ hc₁ hc₂ t ht)).trans
      (hdist.trans hlin)
  rw [mem_cthickening_iff, ← ENNReal.ofReal_toReal (infEDist_ne_top hCne)]
  exact ENNReal.ofReal_le_ofReal hle_inf

/-- Closed convex hull containment inside a closed $R$-neighborhood of a convex set. -/
theorem closedGeodesicConvexHull_subset_cthickening {S C : Set X}
    (hC : IsGeodesicallyConvex C) {R : ℝ} (hR : 0 ≤ R) (hSC : S ⊆ cthickening R C) :
    closedGeodesicConvexHull S ⊆ cthickening R C :=
  closedGeodesicConvexHull_min isClosed_cthickening (isGeodesicallyConvex_cthickening hC hR) hSC

end CATZeroConvexHull

section ThickeningHelpers

variable {X : Type*} [PseudoMetricSpace X]

/-- An isometric group action commutes with `Metric.cthickening`. -/
theorem smul_cthickening {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (g : G) (R : ℝ) (S : Set X) : g • cthickening R S = cthickening R (g • S) := by
  ext y
  have hinf : ∀ z : X, infEDist (g • z) (g • S) = infEDist z S := fun z ↦
    infEDist_image (isometry_smul X g)
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩⟩
  · rw [← hxy, mem_cthickening_iff, hinf]; exact mem_cthickening_iff.1 hx
  · rw [mem_cthickening_iff] at hy ⊢
    have h1 := hinf (g⁻¹ • y); rw [smul_inv_smul] at h1; exact h1 ▸ hy

/-- Pairwise distances on `Metric.cthickening R S` ($R \ge 0$) grow by at most $2 R$. -/
theorem forall_dist_le_of_mem_cthickening {S : Set X} {D R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∀ x ∈ cthickening R S, ∀ y ∈ cthickening R S, dist x y ≤ D + 2 * R := by
  intro x hx y hy
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [cthickening_empty, mem_empty_iff_false] at hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a, ha, hxa⟩ := (infDist_lt_iff hSne).1
    (lt_of_le_of_lt (infDist_le_of_mem_cthickening hR hx) (lt_add_of_pos_right R (half_pos hε)))
  obtain ⟨b, hb, hyb⟩ := (infDist_lt_iff hSne).1
    (lt_of_le_of_lt (infDist_le_of_mem_cthickening hR hy) (lt_add_of_pos_right R (half_pos hε)))
  have htri : dist x y ≤ dist x a + dist a b + dist b y := dist_triangle4 x a b y
  rw [dist_comm b y] at htri; linarith [hD a ha b hb]

end ThickeningHelpers

/-! ### 2. Margulis numbers, thin parts, and $\varepsilon$-thickened convex hulls -/

section MargulisAndThickenedHulls

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

/-- The $\varepsilon$-thin part of $\Gamma \le G$ acting on $X$. -/
def thinPart (Γ : Subgroup G) (ε : ℝ) : Set X :=
  {x : X | ∃ γ ∈ Γ, γ ≠ 1 ∧ dist x (γ • x) ≤ ε}

/-- Definitional equality for `Metric.thinPart`. -/
theorem thinPart_def (Γ : Subgroup G) (ε : ℝ) :
    thinPart (X := X) Γ ε = {x : X | ∃ γ ∈ Γ, γ ≠ 1 ∧ dist x (γ • x) ≤ ε} := rfl

/-- Membership characterization for `Metric.thinPart`. -/
@[simp, grind =] theorem mem_thinPart_iff {Γ : Subgroup G} {ε : ℝ} {x : X} :
    x ∈ thinPart Γ ε ↔ ∃ γ ∈ Γ, γ ≠ 1 ∧ dist x (γ • x) ≤ ε := Iff.rfl

/-- Monotonicity of `Metric.thinPart` in $\varepsilon$. -/
theorem thinPart_mono (Γ : Subgroup G) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    thinPart (X := X) Γ ε₁ ⊆ thinPart (X := X) Γ ε₂ :=
  fun _ ⟨γ, hγ, hne, hd⟩ ↦ ⟨γ, hγ, hne, hd.trans hε⟩

/-- Monotonicity of `Metric.thinPart` in $\Gamma$. -/
theorem thinPart_le_mono {Λ Γ : Subgroup G} (hΛ : Λ ≤ Γ) (ε : ℝ) :
    thinPart (X := X) Λ ε ⊆ thinPart (X := X) Γ ε :=
  fun _ ⟨γ, hγ, hne, hd⟩ ↦ ⟨γ, hΛ hγ, hne, hd⟩

/-- The thin part of the trivial subgroup is empty. -/
@[simp, grind =] theorem thinPart_bot (ε : ℝ) : thinPart (X := X) (⊥ : Subgroup G) ε = ∅ := by
  ext x; simp only [mem_thinPart_iff, Subgroup.mem_bot, mem_empty_iff_false, iff_false]
  rintro ⟨γ, rfl, hne, _⟩; exact hne rfl

/-- Conjugation equivariance of `Metric.thinPart`. -/
theorem conj_thinPart [IsIsometricSMul G X] (g : G) (Γ : Subgroup G) (ε : ℝ) :
    g • thinPart (X := X) Γ ε = thinPart (X := X) (Γ.map (MulAut.conj g).toMonoidHom) ε := by
  ext y
  refine ⟨fun ⟨x, ⟨γ, hγ, hne, hd⟩, hxy⟩ ↦ ?_, fun ⟨_, ⟨γ, hγ, rfl⟩, hne, hd⟩ ↦ ?_⟩
  · refine ⟨g * γ * g⁻¹, ⟨γ, hγ, rfl⟩, fun h1 ↦ hne ?_, ?_⟩
    · have h2 := congrArg (fun u ↦ g⁻¹ * u * g) h1; simpa [mul_assoc] using h2
    · rw [← hxy, show (g * γ * g⁻¹) • (g • x) = g • (γ • x) by simp [mul_smul], dist_smul]
      exact hd
  · refine ⟨g⁻¹ • y, ⟨γ, hγ, fun h1 ↦ hne (by simp [h1]), ?_⟩, smul_inv_smul g y⟩
    rw [← dist_smul g, smul_inv_smul,
      show g • (γ • (g⁻¹ • y)) = (MulAut.conj g γ) • y by simp [MulAut.conj_apply, mul_smul]]
    exact hd

/-- $\Gamma$-invariance of `Metric.thinPart Γ ε`. -/
theorem smul_thinPart_eq [IsIsometricSMul G X] {Γ : Subgroup G} {γ : G} (hγ : γ ∈ Γ) (ε : ℝ) :
    γ • thinPart (X := X) Γ ε = thinPart (X := X) Γ ε := by
  rw [conj_thinPart]; congr 1; ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨a, ha, hga⟩ ↦ hga ▸ Γ.mul_mem (Γ.mul_mem hγ ha) (Γ.inv_mem hγ),
    fun hg ↦ ⟨γ⁻¹ * g * γ, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hg) hγ, by group⟩⟩

/-- A Margulis number $\delta > 0$ for $\Gamma \le G$ acting on $X$. -/
def IsMargulisNumber (Γ : Subgroup G) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ x : X, IsCyclic (Subgroup.closure {γ ∈ Γ | dist x (γ • x) ≤ δ})

/-- Definitional equality for `Metric.IsMargulisNumber`. -/
theorem isMargulisNumber_def (Γ : Subgroup G) (δ : ℝ) :
    IsMargulisNumber (X := X) Γ δ =
      (0 < δ ∧ ∀ x : X, IsCyclic (Subgroup.closure {γ ∈ Γ | dist x (γ • x) ≤ δ})) := rfl

/-- Characterization of `Metric.IsMargulisNumber`. -/
@[simp, grind =] theorem isMargulisNumber_iff {Γ : Subgroup G} {δ : ℝ} :
    IsMargulisNumber (X := X) Γ δ ↔
      0 < δ ∧ ∀ x : X, IsCyclic (Subgroup.closure {γ ∈ Γ | dist x (γ • x) ≤ δ}) := Iff.rfl

/-- Every Margulis number is strictly positive. -/
theorem IsMargulisNumber.pos {Γ : Subgroup G} {δ : ℝ} (h : IsMargulisNumber (X := X) Γ δ) :
    0 < δ := h.1

/-- Antitonicity of `Metric.IsMargulisNumber` in $\delta > 0$. -/
theorem IsMargulisNumber.anti {Γ : Subgroup G} {δ₁ δ₂ : ℝ} (hpos : 0 < δ₁) (hle : δ₁ ≤ δ₂)
    (h : IsMargulisNumber (X := X) Γ δ₂) : IsMargulisNumber (X := X) Γ δ₁ :=
  ⟨hpos, fun x ↦ @Subgroup.isCyclic_of_le _ _ _ (Subgroup.closure {γ ∈ Γ | dist x (γ • x) ≤ δ₂})
    (Subgroup.closure_mono fun _ ⟨hγ, hd⟩ ↦ ⟨hγ, hd.trans hle⟩) (h.2 x)⟩

/-- Inheritance of a Margulis number by subgroups $\Lambda \le \Gamma$. -/
theorem IsMargulisNumber.of_le {Λ Γ : Subgroup G} {δ : ℝ} (hΛ : Λ ≤ Γ)
    (h : IsMargulisNumber (X := X) Γ δ) : IsMargulisNumber (X := X) Λ δ :=
  ⟨h.1, fun x ↦ @Subgroup.isCyclic_of_le _ _ _ (Subgroup.closure {γ ∈ Γ | dist x (γ • x) ≤ δ})
    (Subgroup.closure_mono fun _ ⟨hγ, hd⟩ ↦ ⟨hΛ hγ, hd⟩) (h.2 x)⟩

/-- Minimal nonempty $\Gamma$-invariant closed geodesically convex hull ($\emptyset$ if
$\Gamma = \bot$). -/
def minInvariantClosedConvexHull (Γ : Subgroup G) : Set X :=
  @ite _ (Γ = ⊥) (Classical.propDecidable _) ∅
    (⋂ (C : Set X) (_ : C.Nonempty) (_ : IsClosed C) (_ : IsGeodesicallyConvex C)
      (_ : ∀ γ ∈ Γ, (γ • ·) '' C ⊆ C), C)

/-- Definitional equality for `Metric.minInvariantClosedConvexHull`. -/
theorem minInvariantClosedConvexHull_def (Γ : Subgroup G) :
    minInvariantClosedConvexHull (X := X) Γ =
      @ite _ (Γ = ⊥) (Classical.propDecidable _) ∅
        (⋂ (C : Set X) (_ : C.Nonempty) (_ : IsClosed C) (_ : IsGeodesicallyConvex C)
          (_ : ∀ γ ∈ Γ, (γ • ·) '' C ⊆ C), C) := rfl

/-- The minimal invariant closed convex hull of the trivial subgroup is empty. -/
@[simp, grind =] theorem minInvariantClosedConvexHull_bot :
    minInvariantClosedConvexHull (X := X) (⊥ : Subgroup G) = ∅ := by
  rw [minInvariantClosedConvexHull_def]
  exact (@ite_eq_left_iff _ (⊥ = (⊥ : Subgroup G)) (Classical.propDecidable _) _ _).2
    fun h ↦ (h rfl).elim

/-- Minimality of `Metric.minInvariantClosedConvexHull Γ`. -/
theorem minInvariantClosedConvexHull_subset {Γ : Subgroup G} {C : Set X} (hne : C.Nonempty)
    (hC : IsClosed C) (hconv : IsGeodesicallyConvex C) (hinv : ∀ γ ∈ Γ, (γ • ·) '' C ⊆ C) :
    minInvariantClosedConvexHull Γ ⊆ C := by
  rw [minInvariantClosedConvexHull_def]; split_ifs
  · exact empty_subset C
  · intro x hx; simp only [mem_iInter] at hx; exact hx C hne hC hconv hinv

/-- `Metric.minInvariantClosedConvexHull Γ` is closed. -/
theorem isClosed_minInvariantClosedConvexHull (Γ : Subgroup G) :
    IsClosed (minInvariantClosedConvexHull (X := X) Γ) := by
  rw [minInvariantClosedConvexHull_def]; split_ifs
  · exact isClosed_empty
  · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun hC ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ hC

/-- `Metric.minInvariantClosedConvexHull Γ` is geodesically convex. -/
theorem isGeodesicallyConvex_minInvariantClosedConvexHull (Γ : Subgroup G) :
    IsGeodesicallyConvex (minInvariantClosedConvexHull (X := X) Γ) := by
  rw [minInvariantClosedConvexHull_def]; split_ifs
  · exact isGeodesicallyConvex_empty
  · exact isGeodesicallyConvex_iInter fun _ ↦ isGeodesicallyConvex_iInter fun _ ↦
      isGeodesicallyConvex_iInter fun _ ↦ isGeodesicallyConvex_iInter fun hconv ↦
        isGeodesicallyConvex_iInter fun _ ↦ hconv

/-- $\Gamma$-invariance of `Metric.minInvariantClosedConvexHull Γ`. -/
theorem smul_minInvariantClosedConvexHull_eq {Γ : Subgroup G} {γ : G} (hγ : γ ∈ Γ) :
    γ • minInvariantClosedConvexHull (X := X) Γ = minInvariantClosedConvexHull (X := X) Γ := by
  have hsub : ∀ g ∈ Γ, (g • ·) '' minInvariantClosedConvexHull (X := X) Γ ⊆
      minInvariantClosedConvexHull (X := X) Γ := fun g hg ↦ by
    rw [minInvariantClosedConvexHull_def]; split_ifs
    · simp
    · rintro _ ⟨x, hx, rfl⟩; simp only [mem_iInter] at hx ⊢
      exact fun C hne hC hconv hinv ↦ hinv g hg ⟨x, hx C hne hC hconv hinv, rfl⟩
  exact subset_antisymm (hsub γ hγ)
    fun x hx ↦ ⟨γ⁻¹ • x, hsub γ⁻¹ (Γ.inv_mem hγ) ⟨x, hx, rfl⟩, smul_inv_smul γ x⟩

/-- Monotonicity of `Metric.minInvariantClosedConvexHull`. -/
theorem minInvariantClosedConvexHull_mono {Λ Γ : Subgroup G} (hΛ : Λ ≤ Γ)
    (hne : Λ = ⊥ ∨ (minInvariantClosedConvexHull (X := X) Γ).Nonempty) :
    minInvariantClosedConvexHull (X := X) Λ ⊆ minInvariantClosedConvexHull (X := X) Γ := by
  rcases hne with rfl | hΓne
  · simp
  · exact minInvariantClosedConvexHull_subset hΓne (isClosed_minInvariantClosedConvexHull Γ)
      (isGeodesicallyConvex_minInvariantClosedConvexHull Γ)
      fun _ hγ ↦ (smul_minInvariantClosedConvexHull_eq (X := X) (hΛ hγ)).subset

/-- The $\varepsilon$-thickened convex hull of $\Gamma \le G$ acting on $X$. -/
def thickenedConvexHull (Γ : Subgroup G) (ε : ℝ) : Set X :=
  closedGeodesicConvexHull (minInvariantClosedConvexHull Γ ∪ thinPart Γ ε)

/-- Definitional equality for `Metric.thickenedConvexHull`. -/
theorem thickenedConvexHull_def (Γ : Subgroup G) (ε : ℝ) :
    thickenedConvexHull (X := X) Γ ε =
      closedGeodesicConvexHull (minInvariantClosedConvexHull Γ ∪ thinPart Γ ε) := rfl

/-- The $\varepsilon$-thickened convex hull of the trivial subgroup is empty. -/
@[simp, grind =] theorem thickenedConvexHull_bot (ε : ℝ) :
    thickenedConvexHull (X := X) (⊥ : Subgroup G) ε = ∅ := by simp [thickenedConvexHull_def]

/-- The thin part is contained in `Metric.thickenedConvexHull`. -/
theorem thinPart_subset_thickenedConvexHull (Γ : Subgroup G) (ε : ℝ) :
    thinPart (X := X) Γ ε ⊆ thickenedConvexHull (X := X) Γ ε :=
  subset_union_right.trans (subset_closedGeodesicConvexHull _)

/-- The minimal invariant hull is contained in `Metric.thickenedConvexHull`. -/
theorem minInvariantClosedConvexHull_subset_thickenedConvexHull (Γ : Subgroup G) (ε : ℝ) :
    minInvariantClosedConvexHull (X := X) Γ ⊆ thickenedConvexHull (X := X) Γ ε :=
  subset_union_left.trans (subset_closedGeodesicConvexHull _)

/-- `Metric.thickenedConvexHull Γ ε` is closed. -/
theorem isClosed_thickenedConvexHull (Γ : Subgroup G) (ε : ℝ) :
    IsClosed (thickenedConvexHull (X := X) Γ ε) := isClosed_closedGeodesicConvexHull _

/-- `Metric.thickenedConvexHull Γ ε` is geodesically convex. -/
theorem isGeodesicallyConvex_thickenedConvexHull (Γ : Subgroup G) (ε : ℝ) :
    IsGeodesicallyConvex (thickenedConvexHull (X := X) Γ ε) :=
  isGeodesicallyConvex_closedGeodesicConvexHull _

/-- $\Gamma$-invariance of `Metric.thickenedConvexHull Γ ε`. -/
theorem smul_thickenedConvexHull [IsIsometricSMul G X] {Γ : Subgroup G} {γ : G} (hγ : γ ∈ Γ)
    (ε : ℝ) : γ • thickenedConvexHull (X := X) Γ ε = thickenedConvexHull (X := X) Γ ε := by
  rw [thickenedConvexHull_def, smul_closedGeodesicConvexHull, smul_set_union,
    smul_minInvariantClosedConvexHull_eq hγ, smul_thinPart_eq hγ]

/-- The relative $\varepsilon$-thickened convex hull of $S \subseteq X$ with respect to $\Gamma$. -/
def relThickenedConvexHull (S : Set X) (Γ : Subgroup G) (ε : ℝ) : Set X :=
  closedGeodesicConvexHull (S ∪ thickenedConvexHull Γ ε)

/-- Definitional equality for `Metric.relThickenedConvexHull`. -/
theorem relThickenedConvexHull_def (S : Set X) (Γ : Subgroup G) (ε : ℝ) :
    relThickenedConvexHull S Γ ε = closedGeodesicConvexHull (S ∪ thickenedConvexHull Γ ε) := rfl

/-- Relative to $\bot$, `Metric.relThickenedConvexHull` reduces to `closedGeodesicConvexHull`. -/
@[simp, grind =] theorem relThickenedConvexHull_bot (S : Set X) (ε : ℝ) :
    relThickenedConvexHull S (⊥ : Subgroup G) ε = closedGeodesicConvexHull S := by
  simp [relThickenedConvexHull_def]

/-- $S$ is contained in `Metric.relThickenedConvexHull S Γ ε`. -/
theorem subset_relThickenedConvexHull (S : Set X) (Γ : Subgroup G) (ε : ℝ) :
    S ⊆ relThickenedConvexHull S Γ ε := subset_union_left.trans (subset_closedGeodesicConvexHull _)

/-- `Metric.thickenedConvexHull Γ ε` lies inside `Metric.relThickenedConvexHull S Γ ε`. -/
theorem thickenedConvexHull_subset_relThickenedConvexHull (S : Set X) (Γ : Subgroup G) (ε : ℝ) :
    thickenedConvexHull Γ ε ⊆ relThickenedConvexHull S Γ ε :=
  subset_union_right.trans (subset_closedGeodesicConvexHull _)

/-- `Metric.relThickenedConvexHull S Γ ε` is closed. -/
theorem isClosed_relThickenedConvexHull (S : Set X) (Γ : Subgroup G) (ε : ℝ) :
    IsClosed (relThickenedConvexHull S Γ ε) := isClosed_closedGeodesicConvexHull _

/-- `Metric.relThickenedConvexHull S Γ ε` is geodesically convex. -/
theorem isGeodesicallyConvex_relThickenedConvexHull (S : Set X) (Γ : Subgroup G) (ε : ℝ) :
    IsGeodesicallyConvex (relThickenedConvexHull S Γ ε) :=
  isGeodesicallyConvex_closedGeodesicConvexHull _

/-- $\Gamma$-equivariance of `Metric.relThickenedConvexHull S Γ ε`. -/
theorem smul_relThickenedConvexHull [IsIsometricSMul G X] (S : Set X) {Γ : Subgroup G} {γ : G}
    (hγ : γ ∈ Γ) (ε : ℝ) :
    γ • relThickenedConvexHull S Γ ε = relThickenedConvexHull (γ • S) Γ ε := by
  rw [relThickenedConvexHull_def, relThickenedConvexHull_def, smul_closedGeodesicConvexHull,
    smul_set_union, smul_thickenedConvexHull hγ]

/-- Monotonicity of `Metric.relThickenedConvexHull` in $S$ and $\Lambda \le \Gamma$. -/
theorem relThickenedConvexHull_mono {S S' : Set X} {Λ Γ : Subgroup G} (hS : S ⊆ S')
    (hΛ : Λ ≤ Γ) (hne : Λ = ⊥ ∨ (minInvariantClosedConvexHull (X := X) Γ).Nonempty) (ε : ℝ) :
    relThickenedConvexHull S Λ ε ⊆ relThickenedConvexHull S' Γ ε :=
  closedGeodesicConvexHull_mono (union_subset_union hS (closedGeodesicConvexHull_mono
    (union_subset_union (minInvariantClosedConvexHull_mono hΛ hne) (thinPart_le_mono hΛ ε))))

/-- $A$-neighborhood absorption for `Metric.relThickenedConvexHull` in $\mathrm{CAT}(0)$ spaces. -/
theorem relThickenedConvexHull_subset_cthickening_relThickenedConvexHull
    [TauCeti.IsCATZeroSpace X] {S S' : Set X} {Γ : Subgroup G} {ε A : ℝ} (hA : 0 ≤ A)
    (hS : S ⊆ cthickening A (relThickenedConvexHull S' Γ ε)) :
    relThickenedConvexHull S Γ ε ⊆ cthickening A (relThickenedConvexHull S' Γ ε) :=
  closedGeodesicConvexHull_subset_cthickening (isGeodesicallyConvex_relThickenedConvexHull S' Γ ε)
    hA (union_subset hS ((thickenedConvexHull_subset_relThickenedConvexHull S' Γ ε).trans
      (self_subset_cthickening _)))

/-- $C$-neighborhood absorption into `Metric.thickenedConvexHull` in $\mathrm{CAT}(0)$ spaces. -/
theorem relThickenedConvexHull_subset_cthickening_thickenedConvexHull
    [TauCeti.IsCATZeroSpace X] {S : Set X} {Γ : Subgroup G} {ε C : ℝ} (hC : 0 ≤ C)
    (hS : S ⊆ cthickening C (thickenedConvexHull Γ ε)) :
    relThickenedConvexHull S Γ ε ⊆ cthickening C (thickenedConvexHull Γ ε) :=
  closedGeodesicConvexHull_subset_cthickening (isGeodesicallyConvex_thickenedConvexHull Γ ε) hC
    (union_subset hS (self_subset_cthickening _))

end MargulisAndThickenedHulls

end Metric

/-! ### 3. Orthochronous Lorentz action on `HyperboloidSpace`, loxodromic axes, and rigidity -/

namespace TauCeti

namespace HyperboloidSpace

section LorentzAction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Group action of `TauCeti.OrthochronousLorentz V` on `HyperboloidSpace V`. -/
instance instMulActionOrthochronousLorentz :
    MulAction (OrthochronousLorentz V) (HyperboloidSpace V) where
  smul g p := ofHyperboloid (g • p.toHyperboloid)
  one_smul p := by
    change ofHyperboloid ((1 : OrthochronousLorentz V) • p.toHyperboloid) = p
    rw [one_smul, ofHyperboloid_toHyperboloid]
  mul_smul g₁ g₂ p := by
    change ofHyperboloid ((g₁ * g₂) • p.toHyperboloid) =
      ofHyperboloid (g₁ • (ofHyperboloid (g₂ • p.toHyperboloid)).toHyperboloid)
    rw [toHyperboloid_ofHyperboloid, mul_smul]

/-- Evaluation of `OrthochronousLorentz` action on `HyperboloidSpace`. -/
@[simp, grind =] theorem toHyperboloid_smul (g : OrthochronousLorentz V) (p : HyperboloidSpace V) :
    (g • p).toHyperboloid = g • p.toHyperboloid := rfl

/-- Equivariance of `HyperboloidSpace.ofHyperboloid` under `OrthochronousLorentz V`. -/
@[simp, grind =] theorem ofHyperboloid_smul (g : OrthochronousLorentz V) (p : hyperboloid V) :
    ofHyperboloid (g • p) = g • ofHyperboloid p := rfl

/-- `TauCeti.OrthochronousLorentz V` acts by isometries on `HyperboloidSpace V`. -/
instance instIsIsometricSMulOrthochronousLorentz :
    IsIsometricSMul (OrthochronousLorentz V) (HyperboloidSpace V) where
  isometry_smul g := Isometry.of_dist_eq fun p q ↦ by
    rw [dist_eq, dist_eq, toHyperboloid_smul, toHyperboloid_smul,
      OrthochronousLorentz.hyperboloidDist_smul]

end LorentzAction

end HyperboloidSpace

section LoxodromicAxis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The loxodromic axis $\{x \mid d(x, g \cdot x) = \ell(g)\}$ of $g \in O^+(V)$. -/
def loxodromicAxis (g : OrthochronousLorentz V) : Set (HyperboloidSpace V) :=
  {x : HyperboloidSpace V | dist x (g • x) = translationLength g}

/-- Definitional equality for `TauCeti.loxodromicAxis`. -/
theorem loxodromicAxis_def (g : OrthochronousLorentz V) :
    loxodromicAxis g = {x : HyperboloidSpace V | dist x (g • x) = translationLength g} := rfl

/-- Membership characterization for `TauCeti.loxodromicAxis`. -/
@[simp, grind =] theorem mem_loxodromicAxis_iff {g : OrthochronousLorentz V}
    {x : HyperboloidSpace V} :
    x ∈ loxodromicAxis g ↔ dist x (g • x) = translationLength g := Iff.rfl

/-- Every `TauCeti.loxodromicAxis g` is closed. -/
theorem isClosed_loxodromicAxis (g : OrthochronousLorentz V) : IsClosed (loxodromicAxis g) :=
  isClosed_eq (continuous_id.dist (IsometryEquiv.constSMul g).continuous) continuous_const

/-- Every `TauCeti.loxodromicAxis g` is geodesically convex. -/
theorem isGeodesicallyConvex_loxodromicAxis (g : OrthochronousLorentz V) :
    Metric.IsGeodesicallyConvex (loxodromicAxis g) := by
  rw [Metric.isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
  rw [mem_loxodromicAxis_iff] at hx hy ⊢
  have hle : dist (γ t) (g • γ t) ≤ (1 - t) * dist x (g • x) + t * dist y (g • y) :=
    hγ.dist_le_add (hγ.comp_isometry (isometry_smul (HyperboloidSpace V) g)) ht
  rw [hx, hy] at hle; exact le_antisymm (by linarith) (translationLength_le g (γ t).toHyperboloid)

/-- Conjugation equivariance of `TauCeti.loxodromicAxis`. -/
theorem smul_loxodromicAxis_conj (h g : OrthochronousLorentz V) :
    h • loxodromicAxis g = loxodromicAxis (h * g * h⁻¹) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨h⁻¹ • y, ?_, smul_inv_smul h y⟩⟩
  · rw [← hxy, mem_loxodromicAxis_iff, translationLength_conj,
      show (h * g * h⁻¹) • (h • x) = h • (g • x) by simp [mul_smul], dist_smul]; exact hx
  · rw [mem_loxodromicAxis_iff, ← dist_smul h, smul_inv_smul,
      show h • (g • (h⁻¹ • y)) = (h * g * h⁻¹) • y by simp [mul_smul], hy, translationLength_conj]

/-- Every `TauCeti.loxodromicAxis g` is $g$-invariant. -/
theorem smul_loxodromicAxis_eq (g : OrthochronousLorentz V) :
    g • loxodromicAxis g = loxodromicAxis g := by
  simpa only [mul_inv_cancel_right] using smul_loxodromicAxis_conj g g

/-- Every `TauCeti.loxodromicAxis g` is $g^{-1}$-invariant. -/
theorem inv_smul_loxodromicAxis_eq (g : OrthochronousLorentz V) :
    g⁻¹ • loxodromicAxis g = loxodromicAxis g := by
  simpa only [inv_smul_smul] using (congrArg (g⁻¹ • ·) (smul_loxodromicAxis_eq g)).symm

end LoxodromicAxis

section LoxodromicAxisFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every loxodromic isometry has a nonempty axis on `HyperboloidSpace`. -/
theorem nonempty_loxodromicAxis {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsLoxodromic g) : (loxodromicAxis g).Nonempty := by
  obtain ⟨h, A, hconj⟩ := hg.exists_conj_similarity
  let p₀ : HyperboloidSpace (WithLp 2 (E × ℝ)) :=
    HyperboloidSpace.ofHyperboloid (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
  refine ⟨h⁻¹ • p₀, ?_⟩
  rw [mem_loxodromicAxis_iff, ← dist_smul h, smul_inv_smul,
    show h • (g • (h⁻¹ • p₀)) = (h * g * h⁻¹) • p₀ by simp [mul_smul], hconj]
  refine Real.cosh_injOn dist_nonneg hg.2.le ?_
  rw [HyperboloidSpace.dist_eq, HyperboloidSpace.toHyperboloid_smul,
    HyperboloidSpace.toHyperboloid_ofHyperboloid, cosh_hyperboloidDist_lorentzSimilarity_eq]
  simp [Real.log_exp]

/-- For a loxodromic isometry $g$, the minimal $\langle g \rangle$-invariant closed convex hull
lies inside `TauCeti.loxodromicAxis g`. -/
theorem minInvariantClosedConvexHull_zpowers_subset_loxodromicAxis
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hg : IsLoxodromic g) :
    Metric.minInvariantClosedConvexHull (Subgroup.zpowers g) ⊆ loxodromicAxis g := by
  refine Metric.minInvariantClosedConvexHull_subset (nonempty_loxodromicAxis hg)
    (isClosed_loxodromicAxis g) (isGeodesicallyConvex_loxodromicAxis g) ?_
  rintro _ ⟨k, rfl⟩
  exact (Int.induction_on k (by simp)
    (fun _ ih ↦ by rw [zpow_add, zpow_one, mul_smul, smul_loxodromicAxis_eq, ih])
    (fun _ ih ↦ by rw [zpow_sub, zpow_one, mul_smul, inv_smul_loxodromicAxis_eq, ih]) :
      (g ^ k) • loxodromicAxis g = loxodromicAxis g).subset

end LoxodromicAxisFiniteDim

/-! ### 4. Loxodromic axis-stabilizer cyclicity and common-axis rigidity -/

section LoxodromicRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The axis stabilizer of $(\xi_1, \xi_2)$ in $\Gamma \le O^+(\mathrm{WithLp}\,2\,(E \times
\mathbb{R}))$. -/
def loxAxisStab (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))))
    (ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) :
    Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))) where
  carrier := {γ ∈ Γ | γ • ξ₁ = ξ₁ ∧ γ • ξ₂ = ξ₂}
  one_mem' := ⟨Γ.one_mem, one_smul _ _, one_smul _ _⟩
  mul_mem' := fun ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩ ↦
    ⟨Γ.mul_mem ha hb, by rw [mul_smul, hb1, ha1], by rw [mul_smul, hb2, ha2]⟩
  inv_mem' := fun ⟨ha, ha1, ha2⟩ ↦
    ⟨Γ.inv_mem ha, by rw [← ha1, inv_smul_smul, ha1], by rw [← ha2, inv_smul_smul, ha2]⟩

/-- Definitional equality for `TauCeti.loxAxisStab`. -/
theorem loxAxisStab_def (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))))
    (ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) :
    (loxAxisStab Γ ξ₁ ξ₂ : Set (OrthochronousLorentz (WithLp 2 (E × ℝ)))) =
      {γ ∈ Γ | γ • ξ₁ = ξ₁ ∧ γ • ξ₂ = ξ₂} := rfl

/-- Membership characterization for `TauCeti.loxAxisStab`. -/
@[simp, grind =] theorem mem_loxAxisStab_iff
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
    {ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    {γ : OrthochronousLorentz (WithLp 2 (E × ℝ))} :
    γ ∈ loxAxisStab Γ ξ₁ ξ₂ ↔ γ ∈ Γ ∧ γ • ξ₁ = ξ₁ ∧ γ • ξ₂ = ξ₂ := Iff.rfl

/-- `TauCeti.loxAxisStab Γ ξ₁ ξ₂` is a subgroup of $\Gamma$. -/
theorem loxAxisStab_le (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ))))
    (ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : loxAxisStab Γ ξ₁ ξ₂ ≤ Γ := fun _ h ↦ h.1

private lemma lorentzSimilarity_zpow_zero (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (k : ℤ) :
    lorentzSimilarity c hc A 0 ^ k = lorentzSimilarity (c ^ k) (zpow_pos hc k) (A ^ k) 0 := by
  refine Int.induction_on k
    (by simp only [zpow_zero, lorentzSimilarity_one_zero]
        exact OrthochronousLorentz.ext fun _ ↦ rfl)
    (fun _ ih ↦ by
      rw [zpow_add, zpow_one, ih, lorentzSimilarity_mul]
      simp only [zpow_add₀ hc.ne', zpow_one, map_zero, smul_zero, add_zero]; congr 1)
    (fun _ ih ↦ by
      have hinv : (lorentzSimilarity c hc A 0)⁻¹ =
          lorentzSimilarity c⁻¹ (inv_pos.mpr hc) A⁻¹ 0 := by rw [lorentzSimilarity_inv]; simp; rfl
      rw [zpow_sub, zpow_one, ih, hinv, lorentzSimilarity_mul]
      simp only [zpow_sub₀ hc.ne', zpow_one, div_eq_mul_inv, map_zero, smul_zero, add_zero]
      congr 1; rw [zpow_sub, zpow_one]; rfl)

variable [FiniteDimensional ℝ E]

private lemma isCyclic_loxAxisStab_zero_infinity
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) :
    IsCyclic (loxAxisStab Γ (sphereZero (E := E)) (sphereInfinity (E := E))) := by
  let L := loxAxisStab Γ (sphereZero (E := E)) (sphereInfinity (E := E))
  by_cases hbot : L = ⊥
  · rw [Subgroup.isCyclic_iff_exists_zpowers_eq]
    exact ⟨1, by rw [Subgroup.zpowers_one_eq_bot]; exact hbot.symm⟩
  obtain ⟨γ_ex, hγ_ex, hγ_ne⟩ : ∃ γ ∈ L, γ ≠ 1 := by
    by_contra hall; push Not at hall
    exact hbot (le_antisymm (fun g hg ↦ Subgroup.mem_bot.2 (hall g hg)) bot_le)
  have hsim_all : ∀ η ∈ L, ∃ (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E),
      η = lorentzSimilarity c hc A 0 := fun η hη ↦ by
    obtain ⟨c, hc, A, b, hη_eq⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hη.2.2
    have h1 : stereoToSphere b = sphereZero (E := E) := by
      simpa only [hη_eq, lorentzSimilarity_smul_sphereZero] using hη.2.1
    exact ⟨c, hc, A, (stereoToSphere_injective (h1.trans stereoToSphere_zero.symm)) ▸ hη_eq⟩
  have hlog_pos : ∀ η ∈ L, η ≠ 1 → 0 < translationLength η := fun η hη hne ↦ by
    obtain ⟨c, hc, A, rfl⟩ := hsim_all η hη
    rw [translationLength_lorentzSimilarity]; refine abs_pos.2 fun h0 ↦ ?_
    have hc1 : c = 1 := by rw [← Real.exp_log hc, h0, Real.exp_zero]
    subst hc1
    refine hΓ.smul_hyperboloid_ne hη.1 hne
      (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))) ?_
    rw [← cayleyToHyperboloid_similarity]; congr 1
    exact UpperHalfSpace.ext_fst_height (by simp) (by simp)
  have hF_fin : ({η ∈ L | translationLength η ≤ translationLength γ_ex} \ {1}).Finite := by
    have hK : IsCompact ((lorentzBoost (E := E) '' Icc (-translationLength γ_ex)
        (translationLength γ_ex)) * (lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _)) :=
      (isCompact_Icc.image continuous_lorentzBoost).mul isCompact_lorentzBaseStabilizer
    have hsub : {η ∈ L | translationLength η ≤ translationLength γ_ex} ⊆
        ((lorentzBoost (E := E) '' Icc (-translationLength γ_ex) (translationLength γ_ex)) *
          (lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _)) ∩ (Γ : Set _) := fun η ⟨hηL, hle⟩ ↦ by
      refine ⟨?_, hηL.1⟩; obtain ⟨c, hc, A, rfl⟩ := hsim_all η hηL
      rw [translationLength_lorentzSimilarity] at hle
      have heq : lorentzSimilarity c hc A 0 = lorentzBoost (Real.log c) *
          lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId A) := by
        rw [lorentzBoost_eq_similarity, ← lorentzSimilarity_one_zero, lorentzSimilarity_mul]
        simp [Real.exp_log hc]
      rw [heq]; exact mul_mem_mul ⟨Real.log c, abs_le.1 hle, rfl⟩
        (lorentzOfLinearIsometryEquiv_mem_baseStabilizer _)
    exact ((finite_inter_of_isCompact_discrete Γ hK).subset hsub).sdiff
  obtain ⟨η₁, hη₁_fin, hη₁_min⟩ := Finset.exists_min_image hF_fin.toFinset translationLength
    ⟨γ_ex, hF_fin.mem_toFinset.2 ⟨⟨hγ_ex, le_rfl⟩, hγ_ne⟩⟩
  have hη₁F := hF_fin.mem_toFinset.1 hη₁_fin
  have hℓ₀_pos : 0 < translationLength η₁ := hlog_pos η₁ hη₁F.1.1 hη₁F.2
  have hℓ₀_le : ∀ η ∈ L, η ≠ 1 → translationLength η₁ ≤ translationLength η := fun η hη hne ↦ by
    by_cases hle : translationLength η ≤ translationLength γ_ex
    · exact hη₁_min η (hF_fin.mem_toFinset.2 ⟨⟨hη, hle⟩, hne⟩)
    · push Not at hle; exact hη₁F.1.2.trans hle.le
  obtain ⟨c₁, hc₁, A₁, hη₁_eq⟩ := hsim_all η₁ hη₁F.1.1
  obtain ⟨η₀, c₀, hc₀, A₀, hη₀L, hη₀_eq, hη₀_len⟩ :
      ∃ (η₀ : OrthochronousLorentz (WithLp 2 (E × ℝ))) (c₀ : ℝ) (hc₀ : 1 < c₀)
        (A₀ : E ≃ₗᵢ[ℝ] E), η₀ ∈ L ∧ η₀ = lorentzSimilarity c₀ (zero_lt_one.trans hc₀) A₀ 0 ∧
        translationLength η₀ = translationLength η₁ := by
    rcases lt_trichotomy c₁ 1 with hlt | rfl | hgt
    · exact ⟨η₁⁻¹, c₁⁻¹, (one_lt_inv₀ hc₁).2 hlt, A₁.symm, L.inv_mem hη₁F.1.1,
        by rw [hη₁_eq, lorentzSimilarity_inv]; simp, by rw [translationLength_inv]⟩
    · exfalso; rw [hη₁_eq, translationLength_lorentzSimilarity, Real.log_one, abs_zero] at hℓ₀_pos
      exact lt_irrefl 0 hℓ₀_pos
    · exact ⟨η₁, c₁, hgt, A₁, hη₁F.1.1, hη₁_eq, rfl⟩
  have hlog_c₀ : Real.log c₀ = translationLength η₁ := by
    rw [← hη₀_len, hη₀_eq, translationLength_lorentzSimilarity, abs_of_pos (Real.log_pos hc₀)]
  rw [Subgroup.isCyclic_iff_exists_zpowers_eq]
  refine ⟨η₀, le_antisymm (Subgroup.zpowers_le.2 hη₀L) fun η hηL ↦ ?_⟩
  obtain ⟨c, hc, A, hη_eq⟩ := hsim_all η hηL
  let k : ℤ := Int.floor (Real.log c / Real.log c₀)
  refine ⟨k, Eq.symm ?_⟩; by_contra hne
  have hrem_eq : η * (η₀ ^ k)⁻¹ = lorentzSimilarity (c * (c₀ ^ k)⁻¹)
      (mul_pos hc (inv_pos.2 (zpow_pos (zero_lt_one.trans hc₀) k))) (A * (A₀ ^ k)⁻¹) 0 := by
    rw [hη_eq, hη₀_eq, lorentzSimilarity_zpow_zero, lorentzSimilarity_inv]
    simp only [map_zero, smul_zero, neg_zero]; rw [lorentzSimilarity_mul]; simp; rfl
  have hrem_len : translationLength (η * (η₀ ^ k)⁻¹) < translationLength η₁ := by
    rw [hrem_eq, translationLength_lorentzSimilarity,
      Real.log_mul hc.ne' (inv_pos.2 (zpow_pos (zero_lt_one.trans hc₀) k)).ne',
      Real.log_inv, Real.log_zpow, ← sub_eq_add_neg]
    have h1 := (le_div_iff₀ (Real.log_pos hc₀)).1 (Int.floor_le (Real.log c / Real.log c₀))
    have h2 := (div_lt_iff₀ (Real.log_pos hc₀)).1 (Int.lt_floor_add_one (Real.log c / Real.log c₀))
    rw [abs_of_nonneg (by linarith), ← hlog_c₀]; linarith
  linarith [hℓ₀_le _ (L.mul_mem hηL (L.inv_mem (L.zpow_mem hη₀L k)))
    (fun h1 ↦ hne (mul_inv_eq_one.1 h1))]

/-- **Loxodromic axis-stabilizer cyclicity**: for discrete torsion-free $\Gamma$ and distinct
boundary points $\xi_1 \ne \xi_2$, `TauCeti.loxAxisStab Γ ξ₁ ξ₂` is cyclic. -/
theorem isCyclic_loxAxisStab
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {ξ₁ ξ₂ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1} (hne : ξ₁ ≠ ξ₂) :
    IsCyclic (loxAxisStab Γ ξ₁ ξ₂) := by
  obtain ⟨g₀, hg₀_1, hg₀_2⟩ :=
    OrthochronousLorentz.exists_smul_pair_eq_sphereZero_sphereInfinity hne
  let Γ' := conjSubgroup g₀ Γ
  have hcyc' := @isCyclic_loxAxisStab_zero_infinity _ _ _ _ Γ' (discreteTopology_conj g₀ Γ)
    (isTorsionFree_conj g₀ hΓ)
  let e : loxAxisStab Γ' (sphereZero (E := E)) (sphereInfinity (E := E)) ≃*
      loxAxisStab Γ ξ₁ ξ₂ :=
    { toFun := fun x ↦ ⟨g₀⁻¹ * x.val * g₀, mem_conjSubgroup_iff.1 x.property.1,
        by rw [mul_smul, mul_smul, hg₀_1, x.property.2.1, ← hg₀_1, inv_smul_smul],
        by rw [mul_smul, mul_smul, hg₀_2, x.property.2.2, ← hg₀_2, inv_smul_smul]⟩
      invFun := fun y ↦ ⟨g₀ * y.val * g₀⁻¹,
        mem_conjSubgroup_iff.2 (by simpa [mul_assoc] using y.property.1),
        by rw [← hg₀_1, mul_smul, mul_smul, inv_smul_smul, y.property.2.1],
        by rw [← hg₀_2, mul_smul, mul_smul, inv_smul_smul, y.property.2.2]⟩
      left_inv := fun _ ↦ Subtype.ext (by group)
      right_inv := fun _ ↦ Subtype.ext (by group)
      map_mul' := fun x y ↦ Subtype.ext (by
        change g₀⁻¹ * (x.val * y.val) * g₀ = (g₀⁻¹ * x.val * g₀) * (g₀⁻¹ * y.val * g₀); group) }
  obtain ⟨u, hu⟩ := hcyc'.exists_generator; refine ⟨⟨e u, fun y ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := hu (e.symm y); refine ⟨k, ?_⟩
  change e u ^ k = y; rw [← map_zpow, show u ^ k = e.symm y from hk, e.apply_symm_apply]

/-- Every nonzero integer power of a loxodromic element is loxodromic. -/
theorem IsLoxodromic.zpow {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsLoxodromic g) {k : ℤ} (hk : k ≠ 0) : IsLoxodromic (g ^ k) := by
  obtain ⟨h, A, hconj⟩ := hg.exists_conj_similarity
  have hconj_k : h * g ^ k * h⁻¹ =
      lorentzSimilarity (Real.exp ((k : ℝ) * translationLength g)) (Real.exp_pos _) (A ^ k) 0 := by
    have hexp : Real.exp (translationLength g) ^ k = Real.exp ((k : ℝ) * translationLength g) := by
      rw [← Real.exp_log (zpow_pos (Real.exp_pos _) k), Real.log_zpow, Real.log_exp]
    rw [show h * g ^ k * h⁻¹ = (h * g * h⁻¹) ^ k by rw [conj_zpow], hconj,
      lorentzSimilarity_zpow_zero]; congr 1
  rw [← isLoxodromic_conj h (g ^ k), hconj_k]
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · rw [← isLoxodromic_inv, lorentzSimilarity_inv]
    exact isLoxodromic_iff_exists_conj_similarity.2
      ⟨1, (-(k : ℝ)) * translationLength g, (A ^ k).symm,
        mul_pos (by have : (k : ℝ) < 0 := Int.cast_lt_zero.2 hneg; linarith) hg.2,
        by simp only [one_mul, inv_one, mul_one, map_zero, smul_zero, neg_zero, ← Real.exp_neg,
          neg_mul]⟩
  · exact isLoxodromic_iff_exists_conj_similarity.2
      ⟨1, (k : ℝ) * translationLength g, A ^ k, mul_pos (Int.cast_pos.2 hpos) hg.2, by simp⟩

private lemma fixed_sphere_zpow_iff_of_isLoxodromic
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hg : IsLoxodromic g) {k : ℤ} (hk : k ≠ 0)
    (ξ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) : (g ^ k) • ξ = ξ ↔ g • ξ = ξ := by
  obtain ⟨ξ₁, ξ₂, hne12, hg1, hg2, _⟩ := hg.exists_two_fixed_sphere
  obtain ⟨_, _, _, _, _, hgk_only⟩ := (hg.zpow hk).exists_two_fixed_sphere
  have hfix : ∀ ζ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1, g • ζ = ζ → (g ^ k) • ζ = ζ :=
    fun ζ hζ ↦ Int.induction_on k (one_smul _ ζ)
      (fun _ ih ↦ by rw [zpow_add, zpow_one, mul_smul, hζ, ih])
      (fun _ ih ↦ by
        rw [zpow_sub, zpow_one, mul_smul, show g⁻¹ • ζ = ζ by rw [← hζ, inv_smul_smul, hζ], ih])
  refine ⟨fun hξ ↦ ?_, hfix ξ⟩
  rcases hgk_only ξ₁ (hfix ξ₁ hg1) with h1 | h1 <;> rcases hgk_only ξ₂ (hfix ξ₂ hg2) with h2 | h2
  · exact (hne12 (h1.trans h2.symm)).elim
  · rcases hgk_only ξ hξ with h3 | h3
    · exact (h3.trans h1.symm) ▸ hg1
    · exact (h3.trans h2.symm) ▸ hg2
  · rcases hgk_only ξ hξ with h3 | h3
    · exact (h3.trans h2.symm) ▸ hg2
    · exact (h3.trans h1.symm) ▸ hg1
  · exact (hne12 (h1.trans h2.symm)).elim

private lemma commute_of_isCyclic_closure_pair {G : Type*} [Group G] {a b : G}
    (hcyc : IsCyclic (Subgroup.closure ({a, b} : Set G))) : a * b = b * a := by
  obtain ⟨⟨g, _⟩, hg⟩ := hcyc.exists_generator
  obtain ⟨m, hm⟩ := hg ⟨a, Subgroup.subset_closure (Or.inl rfl)⟩
  obtain ⟨n, hn⟩ := hg ⟨b, Subgroup.subset_closure (Or.inr rfl)⟩
  have ha : g ^ m = a := congrArg Subtype.val hm; have hb : g ^ n = b := congrArg Subtype.val hn
  rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm]

/-- **Common-axis rigidity for conjugate powers**: if $\langle \gamma^m, \psi \gamma^i
\psi^{-1} \rangle$ is cyclic ($m, i \ne 0$) for loxodromic $\gamma \in \Gamma$ and $\psi \in
\Gamma$ in discrete torsion-free $\Gamma$, then $\langle \gamma, \psi \rangle$ is cyclic. -/
theorem isCyclic_closure_pair_of_isCyclic_zpow_conj
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {γ ψ : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hγ : γ ∈ Γ) (hψ : ψ ∈ Γ) (hlox : IsLoxodromic γ) {m i : ℤ} (hm : m ≠ 0) (hi : i ≠ 0)
    (hcyc : IsCyclic (Subgroup.closure ({γ ^ m, ψ * γ ^ i * ψ⁻¹} : Set _))) :
    IsCyclic (Subgroup.closure ({γ, ψ} : Set _)) := by
  have hcomm := commute_of_isCyclic_closure_pair hcyc
  obtain ⟨ξ₁, ξ₂, hne12, hγ1, hγ2, hγ_only⟩ := hlox.exists_two_fixed_sphere
  have honly_c : ∀ η, (ψ * γ ^ i * ψ⁻¹) • η = η → η = ψ • ξ₁ ∨ η = ψ • ξ₂ := fun η hη ↦ by
    have hgi' : (γ ^ i) • (ψ⁻¹ • η) = ψ⁻¹ • η := by
      simpa only [mul_smul, inv_smul_smul] using congrArg (ψ⁻¹ • ·) hη
    rcases hγ_only _ ((fixed_sphere_zpow_iff_of_isLoxodromic hlox hi _).1 hgi') with h1 | h1
    · exact Or.inl (by rw [← h1, smul_inv_smul])
    · exact Or.inr (by rw [← h1, smul_inv_smul])
  have hconj_fix : ∀ ζ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1,
      γ • ζ = ζ → (ψ * γ ^ i * ψ⁻¹) • (ψ • ζ) = ψ • ζ := fun ζ hζ ↦ by
    rw [mul_smul, mul_smul, inv_smul_smul, (fixed_sphere_zpow_iff_of_isLoxodromic hlox hi ζ).2 hζ]
  have hboth := hΓ.fix_both_of_preserve_pair (Γ.zpow_mem hγ m)
    (fun h ↦ hne12 (MulAction.injective ψ h))
    (honly_c _ (by rw [← mul_smul, ← hcomm, mul_smul, hconj_fix ξ₁ hγ1]))
    (honly_c _ (by rw [← mul_smul, ← hcomm, mul_smul, hconj_fix ξ₂ hγ2]))
  have hψ_both := hΓ.fix_both_of_preserve_pair hψ hne12
    (hγ_only _ ((fixed_sphere_zpow_iff_of_isLoxodromic hlox hm _).1 hboth.1))
    (hγ_only _ ((fixed_sphere_zpow_iff_of_isLoxodromic hlox hm _).1 hboth.2))
  refine @Subgroup.isCyclic_of_le _ _ _ (loxAxisStab Γ ξ₁ ξ₂) ?_ (isCyclic_loxAxisStab hΓ hne12)
  rw [Subgroup.closure_le]; rintro x (rfl | rfl)
  · exact ⟨hγ, hγ1, hγ2⟩
  · exact ⟨hψ, hψ_both.1, hψ_both.2⟩

/-- **Non-cyclicity persistence under nonzero integer powers**: if $\gamma_1, \gamma_2 \in \Gamma$
are loxodromic with $\langle \gamma_1, \gamma_2 \rangle$ non-cyclic and $j \ne 0$, then
$\langle \gamma_1, \gamma_2^j \rangle$ is non-cyclic. -/
theorem not_isCyclic_closure_pair_zpow
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ : IsTorsionFree Γ) {γ₁ γ₂ : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hγ₁ : γ₁ ∈ Γ) (hγ₂ : γ₂ ∈ Γ) (hlox₁ : IsLoxodromic γ₁) (hlox₂ : IsLoxodromic γ₂)
    {j : ℤ} (hj : j ≠ 0) (hncyc : ¬ IsCyclic (Subgroup.closure ({γ₁, γ₂} : Set _))) :
    ¬ IsCyclic (Subgroup.closure ({γ₁, γ₂ ^ j} : Set _)) := by
  intro hcyc; have hcomm := commute_of_isCyclic_closure_pair hcyc
  obtain ⟨ξ₁, ξ₂, hne12, h1_1, h1_2, h1_only⟩ := hlox₁.exists_two_fixed_sphere
  have hγ₂j_pres := hΓ.fix_both_of_preserve_pair (Γ.zpow_mem hγ₂ j) hne12
    (h1_only _ (by rw [← mul_smul, hcomm, mul_smul, h1_1]))
    (h1_only _ (by rw [← mul_smul, hcomm, mul_smul, h1_2]))
  refine hncyc (@Subgroup.isCyclic_of_le _ _ _ (loxAxisStab Γ ξ₁ ξ₂) ?_
    (isCyclic_loxAxisStab hΓ hne12))
  rw [Subgroup.closure_le]; rintro x (rfl | rfl)
  · exact ⟨hγ₁, h1_1, h1_2⟩
  · exact ⟨hγ₂, (fixed_sphere_zpow_iff_of_isLoxodromic hlox₂ hj ξ₁).1 hγ₂j_pres.1,
      (fixed_sphere_zpow_iff_of_isLoxodromic hlox₂ hj ξ₂).1 hγ₂j_pres.2⟩

end LoxodromicRigidity

end TauCeti

/-! ### 5. Nontrivial Margulis and non-Margulis witnesses on $\mathbb{R}$ and $\mathbb{R}^2$ -/

namespace Metric

namespace MargulisWitnessActions

/-- Scoped integer translation action of $\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{R}$. -/
scoped instance instSMulMultiplicativeIntReal : SMul (Multiplicative ℤ) ℝ :=
  ⟨fun g x ↦ ((Multiplicative.toAdd g : ℤ) : ℝ) + x⟩

/-- Group action of $\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{R}$. -/
scoped instance instMulActionMultiplicativeIntReal : MulAction (Multiplicative ℤ) ℝ where
  one_smul x := by change ((0 : ℤ) : ℝ) + x = x; simp
  mul_smul g₁ g₂ x := by
    change ((Multiplicative.toAdd (g₁ * g₂) : ℤ) : ℝ) + x =
      ((Multiplicative.toAdd g₁ : ℤ) : ℝ) + (((Multiplicative.toAdd g₂ : ℤ) : ℝ) + x)
    simp [toAdd_mul, add_assoc]

/-- Integer translations on $\mathbb{R}$ are isometric. -/
scoped instance instIsIsometricSMulMultiplicativeIntReal :
    IsIsometricSMul (Multiplicative ℤ) ℝ :=
  ⟨fun _ ↦ Isometry.of_dist_eq fun x y ↦ dist_add_left _ x y⟩

/-- Scoped $\mathbb{Z}^2$-lattice translation action on `EuclideanSpace ℝ (Fin 2)`. -/
scoped instance instSMulMultiplicativeIntProdPlane :
    SMul (Multiplicative (ℤ × ℤ)) (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun g x ↦ x + WithLp.toLp 2
    ![((Multiplicative.toAdd g).1 : ℝ), ((Multiplicative.toAdd g).2 : ℝ)]⟩

/-- Group action of $\mathrm{Multiplicative}(\mathbb{Z} \times \mathbb{Z})$ on
`EuclideanSpace ℝ (Fin 2)`. -/
scoped instance instMulActionMultiplicativeIntProdPlane :
    MulAction (Multiplicative (ℤ × ℤ)) (EuclideanSpace ℝ (Fin 2)) where
  one_smul x := by ext i; fin_cases i <;> (change x _ + _ = x _; simp)
  mul_smul g₁ g₂ x := by
    ext i; fin_cases i <;> (change x _ + _ = (x _ + _) + _; simp [toAdd_mul]; ring)

/-- Lattice translations on `EuclideanSpace ℝ (Fin 2)` are isometric. -/
scoped instance instIsIsometricSMulMultiplicativeIntProdPlane :
    IsIsometricSMul (Multiplicative (ℤ × ℤ)) (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun _ ↦ Isometry.of_dist_eq fun x y ↦ dist_add_right x y _⟩

end MargulisWitnessActions

open scoped MargulisWitnessActions in
/-- Positive Margulis witness: every $\delta > 0$ is a Margulis number for $\mathbb{Z}$ acting
by translations on $\mathbb{R}$. -/
theorem isMargulisNumber_int_real {δ : ℝ} (hδ : 0 < δ) :
    IsMargulisNumber (X := ℝ) (⊤ : Subgroup (Multiplicative ℤ)) δ :=
  ⟨hδ, fun _ ↦ @Subgroup.isCyclic _ _ ⟨⟨Multiplicative.ofAdd (1 : ℤ), fun g ↦
    ⟨Multiplicative.toAdd g, by
      change (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g) = g
      rw [← ofAdd_zsmul, zsmul_one]; exact ofAdd_toAdd g⟩⟩⟩ _⟩

open scoped MargulisWitnessActions in
/-- Negative Margulis witness: $\delta = 1$ is not a Margulis number for $\mathbb{Z}^2$ acting
by lattice translations on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isMargulisNumber_intProdInt_plane :
    ¬ IsMargulisNumber (X := EuclideanSpace ℝ (Fin 2))
      (⊤ : Subgroup (Multiplicative (ℤ × ℤ))) 1 := by
  intro hM
  have hmem : ∀ a b : ℤ, a ^ 2 + b ^ 2 = 1 →
      Multiplicative.ofAdd (a, b) ∈ Subgroup.closure
        {γ ∈ (⊤ : Subgroup (Multiplicative (ℤ × ℤ))) |
          dist (0 : EuclideanSpace ℝ (Fin 2)) (γ • (0 : EuclideanSpace ℝ (Fin 2))) ≤ 1} := by
    intro a b hab; refine Subgroup.subset_closure ⟨trivial, ?_⟩; rw [dist_zero_left]
    change ‖(0 : EuclideanSpace ℝ (Fin 2)) + WithLp.toLp 2 ![(a : ℝ), (b : ℝ)]‖ ≤ 1
    rw [zero_add, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 1 := by exact_mod_cast hab
    simp [hsq]
  obtain ⟨⟨g, _⟩, hg⟩ := (hM.2 0).exists_generator
  let v := Multiplicative.toAdd g
  obtain ⟨m, hm⟩ := hg ⟨Multiplicative.ofAdd (1, 0), hmem 1 0 (by decide)⟩
  obtain ⟨n, hn⟩ := hg ⟨Multiplicative.ofAdd (0, 1), hmem 0 1 (by decide)⟩
  have h1 : m • v = (1, 0) := by
    simpa [toAdd_zpow] using congrArg Multiplicative.toAdd (congrArg Subtype.val hm)
  have h2 : n • v = (0, 1) := by
    simpa [toAdd_zpow] using congrArg Multiplicative.toAdd (congrArg Subtype.val hn)
  have h1a : m * v.1 = 1 := by simpa [Prod.smul_fst] using congrArg Prod.fst h1
  have h1b : m * v.2 = 0 := by simpa [Prod.smul_snd] using congrArg Prod.snd h1
  have h2b : n * v.2 = 1 := by simpa [Prod.smul_snd] using congrArg Prod.snd h2
  have hv2 : v.2 = 0 := (mul_eq_zero.1 h1b).resolve_left fun h ↦ by simp [h] at h1a
  simp [hv2] at h2b

end Metric

end
