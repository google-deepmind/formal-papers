module

public import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology
public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.Geometry.Group.AcylindricalBoundaryRay
public import PaperLib.Geometry.Group.AcylindricalTrichotomy
public import PaperLib.Geometry.Group.CayleyAction
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.FineGraph
public import PaperLib.GroupTheory.Monoid.Rewriting.DehnAlgorithm
public import PaperLib.GroupTheory.SmallCancellation.FreeGroupMetric
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Gromov-Hyperbolic Groups, Boundary Invariance, and Word-Quasiconvex Subgroups

This module develops foundational results on Gromov-hyperbolic groups, sequential Gromov
boundaries, and word-quasiconvex subgroups under standard Lean axioms:

1. **Quasi-isometry and generator invariance of sequential Gromov boundaries**:
   every $(L, C)$-quasi-isometric embedding between roughly geodesic Gromov-hyperbolic
   pseudometric spaces satisfies a two-sided linear Gromov-product bound and induces a topological
   embedding on sequential Gromov boundaries (a closed topological embedding when the domain is
   proper and roughly radially geodesic); for any word-hyperbolic group $G$ and any two finite
   symmetric generating sets $S_1, S_2 \ni 1$, the boundaries $\partial_\infty(G, d_{S_1})$ and
   $\partial_\infty(G, d_{S_2})$ are compact and canonically $G$-equivariantly homeomorphic.
2. **Word-quasiconvex subgroups, Short's intersection theorem, and limit set embeddings**:
   word-quasiconvexity forces finite generation and quasi-isometric embedding into $(G, d_S)$, is
   independent of the finite symmetric generating set in word-hyperbolic groups, transfers
   word-hyperbolicity to $H \le G$, is preserved under binary subgroup intersections (Short's
   intersection theorem) and satisfied by all finite and finite-index subgroups, and induces a
   closed topological embedding $\partial_\infty H \hookrightarrow \partial_\infty G$ with image
   equal to the orbital limit set $\Lambda(H)$.

## Main declarations

- `Group.IsFiniteSymmGenSet.properSpace_wordMetricSpace`,
  `Group.IsFiniteSymmGenSet.isRoughlyGeodesicFromWith_one`,
  `Group.IsFiniteSymmGenSet.compactSpace_gromovCompactification`,
  `Group.IsFiniteSymmGenSet.compactSpace_gromovBoundary`,
  `Group.IsFiniteSymmGenSet.gromovBoundaryHomeomorph`,
  `Group.IsFiniteSymmGenSet.gromovBoundaryHomeomorph_smul`,
  `Group.IsFiniteSymmGenSet.gromovBoundaryHomeomorph_mk`,
  `Group.IsFiniteSymmGenSet.gromovBoundaryHomeomorph_symm`,
  `Group.IsFiniteSymmGenSet.gromovBoundaryHomeomorph_self`,
  `Group.IsFiniteSymmGenSet.gromovBoundaryHomeomorph_trans`
- `Metric.IsQuasiIsometricEmbedding.exists_gromovProduct_linear_upper_bound_at`,
  `Metric.gromovBoundaryMap_injective`, `Metric.isEmbedding_gromovBoundaryMap`,
  `Metric.isClosedEmbedding_gromovBoundaryMap`
- `Subgroup.IsWordQuasiconvexWith`, `Subgroup.IsWordQuasiconvex`, `Subgroup.quasiconvexGenBall`,
  `Subgroup.IsWordQuasiconvexWith.isFiniteSymmGenSet_quasiconvexGenBall`,
  `Subgroup.IsWordQuasiconvexWith.isQuasiIsometricEmbedding_quasiconvexGenBall`,
  `Subgroup.IsWordQuasiconvex.iff_of_isFiniteSymmGenSet`,
  `Subgroup.IsWordQuasiconvex.fg_and_exists_isQuasiIsometricEmbedding`,
  `Subgroup.IsWordQuasiconvex.isWordHyperbolicGroup`,
  `Subgroup.IsWordQuasiconvexWith.inf`, `Subgroup.IsWordQuasiconvex.inf`,
  `Subgroup.gromovBoundaryEmbeddingOfQIE`, `Subgroup.gromovBoundaryEmbeddingOfQIE_mk`,
  `Subgroup.isEmbedding_gromovBoundaryEmbeddingOfQIE`,
  `Subgroup.gromovBoundaryEmbeddingOfQIE_injective`,
  `Subgroup.isClosedEmbedding_and_range_gromovBoundaryEmbeddingOfQIE`
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Pointwise

/-! ### 1. Properness, Compactness, and Equivariant Generator Independence of Gromov Boundaries -/

namespace Group

section WordMetricBoundary

variable {G : Type*} [Group G]

/-- Left multiplication of `G` on `(G, hS.wordMetricSpace)` is isometric. -/
theorem IsFiniteSymmGenSet.isIsometricSMul_wordMetricSpace {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    let _ : MetricSpace G := hS.wordMetricSpace
    IsIsometricSMul G G := by
  let _ : MetricSpace G := hS.wordMetricSpace
  refine ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ ?_⟩
  change (cayleyWordDist S (g * x) (g * y) : ℝ) = (cayleyWordDist S x y : ℝ)
  rw [cayleyWordDist_def, cayleyWordDist_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Every closed ball in `(G, hS.wordMetricSpace)` is finite. -/
theorem IsFiniteSymmGenSet.finite_closedBall_wordMetricSpace {S : Set G}
    (hS : IsFiniteSymmGenSet S) (x : G) (r : ℝ) :
    (@Metric.closedBall G hS.wordMetricSpace.toPseudoMetricSpace x r).Finite := by
  let _ : MetricSpace G := hS.wordMetricSpace
  by_cases hr : r < 0
  · refine Set.finite_empty.subset fun y hy ↦ ?_
    rw [Metric.mem_closedBall] at hy
    have h0 : 0 ≤ dist y x := dist_nonneg
    linarith
  · push Not at hr
    refine ((finite_cayleyBall hS.finite ⌊r⌋₊).image (fun z ↦ x * z)).subset fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_comm] at hy
    change (cayleyWordDist S x y : ℝ) ≤ r at hy
    rw [cayleyWordDist_def] at hy
    have hle : cayleyWordLength S (x⁻¹ * y) ≤ ⌊r⌋₊ := (Nat.le_floor_iff hr).mpr hy
    exact ⟨x⁻¹ * y, hS.cayleyWordLength_le_iff.mp hle, mul_inv_cancel_left x y⟩

/-- `(G, hS.wordMetricSpace)` is a proper metric space. -/
theorem IsFiniteSymmGenSet.properSpace_wordMetricSpace {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    @ProperSpace G hS.wordMetricSpace.toPseudoMetricSpace :=
  @Metric.properSpace_of_finite_closedBall G hS.wordMetricSpace.toPseudoMetricSpace
    hS.finite_closedBall_wordMetricSpace

/-- `(G, hS.wordMetricSpace)` is $1$-roughly radially geodesic from every basepoint $o \in G$. -/
theorem IsFiniteSymmGenSet.isRoughlyGeodesicFromWith_one {S : Set G}
    (hS : IsFiniteSymmGenSet S) (o : G) :
    @Metric.IsRoughlyGeodesicFromWith G hS.wordMetricSpace.toPseudoMetricSpace o 1 := by
  let _ : MetricSpace G := hS.wordMetricSpace
  refine Metric.IsRoughlyGeodesicFromWith.of_between zero_le_one fun x r hr hrx ↦ ?_
  obtain ⟨N, γ, h0, hN, hγ⟩ := hS.isRoughlyGeodesicWith_zero.2 o x
  have hdist_eq : ∀ i j : ℕ, i ≤ j → j ≤ N → dist (γ i) (γ j) = (j : ℝ) - (i : ℝ) := by
    intro i j hij hjN
    have habs := hγ hij hjN
    linarith [abs_nonneg ((j : ℝ) - (i : ℝ) - dist (γ i) (γ j)), abs_le.mp habs]
  have hdN : dist o x = (N : ℝ) := by
    have h := hdist_eq 0 N (Nat.zero_le N) le_rfl
    rwa [h0, hN, Nat.cast_zero, sub_zero] at h
  let k : ℕ := ⌊r⌋₊
  have hk_le_r : (k : ℝ) ≤ r := Nat.floor_le hr
  have hr_lt_k : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r
  have hkN : k ≤ N := by exact_mod_cast (show (k : ℝ) ≤ (N : ℝ) by linarith)
  refine ⟨γ k, ?_, ?_, ?_⟩
  · have h1 := hdist_eq 0 k (Nat.zero_le k) hkN
    rw [h0, Nat.cast_zero, sub_zero] at h1; linarith
  · have h1 := hdist_eq 0 k (Nat.zero_le k) hkN
    rw [h0, Nat.cast_zero, sub_zero] at h1; linarith
  · have h1 := hdist_eq 0 k (Nat.zero_le k) hkN
    have h2 := hdist_eq k N hkN le_rfl
    rw [h0, Nat.cast_zero, sub_zero] at h1; rw [hN] at h2; linarith

/-- `(G, hS.wordMetricSpace)` satisfies `Metric.IsRoughlyGeodesicFrom o`. -/
theorem IsFiniteSymmGenSet.isRoughlyGeodesicFrom {S : Set G}
    (hS : IsFiniteSymmGenSet S) (o : G) :
    @Metric.IsRoughlyGeodesicFrom G hS.wordMetricSpace.toPseudoMetricSpace o :=
  @Metric.IsRoughlyGeodesicFrom.mk G hS.wordMetricSpace.toPseudoMetricSpace o
    ⟨1, hS.isRoughlyGeodesicFromWith_one o⟩

/-- Compactness of the sequential Gromov compactification of `(G, hS.wordMetricSpace)` for any
word-hyperbolic group $G$. -/
theorem IsFiniteSymmGenSet.compactSpace_gromovCompactification {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) (o : G) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    CompactSpace (Metric.GromovCompactification o) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have _ : ProperSpace G := hS.properSpace_wordMetricSpace
  have _ : Metric.IsRoughlyGeodesicFrom o := hS.isRoughlyGeodesicFrom o
  exact Metric.compactSpace_gromovCompactification o

/-- Compactness of the sequential Gromov boundary of `(G, hS.wordMetricSpace)` for any
word-hyperbolic group $G$. -/
theorem IsFiniteSymmGenSet.compactSpace_gromovBoundary {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) (o : G) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    CompactSpace (Metric.GromovBoundary o) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have _ : ProperSpace G := hS.properSpace_wordMetricSpace
  exact Metric.compactSpace_gromovBoundary (hS.isRoughlyGeodesicFromWith_one o)

/-- Explicit $(K, 0)$-quasi-isometry constants for the identity map between two finite symmetric
generating sets $S_1, S_2 \ni 1$ of $G$. -/
theorem IsFiniteSymmGenSet.exists_isQuasiIsometry_id {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    ∃ K : ℝ, 1 ≤ K ∧
      @Metric.IsQuasiIsometry G G hS₁.wordMetricSpace.toPseudoMetricSpace
        hS₂.wordMetricSpace.toPseudoMetricSpace K 0 id := by
  classical
  let m₁ : ℕ := max (hS₁.finite.toFinset.sup (cayleyWordLength S₂)) 1
  let m₂ : ℕ := max (hS₂.finite.toFinset.sup (cayleyWordLength S₁)) 1
  let K_nat : ℕ := max m₁ m₂
  have hK1 : (1 : ℝ) ≤ (K_nat : ℝ) := by
    exact_mod_cast (le_max_right _ 1).trans (le_max_left m₁ m₂)
  have hK_pos : (0 : ℝ) < (K_nat : ℝ) := zero_lt_one.trans_le hK1
  have hbound : ∀ {A B : Set G} (hA : IsFiniteSymmGenSet A) (hB : IsFiniteSymmGenSet B),
      ∀ g : G, cayleyWordLength B g ≤
        max (hA.finite.toFinset.sup (cayleyWordLength B)) 1 * cayleyWordLength A g := by
    intro A B hA hB g
    set M := max (hA.finite.toFinset.sup (cayleyWordLength B)) 1
    have hsub : ∀ k : ℕ, cayleyBall A k ⊆ cayleyBall B (M * k) := fun k ↦ by
      induction k with
      | zero => simp [cayleyBall_zero]
      | succ k ih =>
        rw [cayleyBall_succ, Nat.mul_succ, cayleyBall_add]
        refine Set.mul_subset_mul ih fun a ha ↦ hB.cayleyWordLength_le_iff.mp ?_
        exact (Finset.le_sup (f := cayleyWordLength B)
          (hA.finite.mem_toFinset.mpr ha)).trans (le_max_left _ 1)
    exact cayleyWordLength_le_of_mem (hsub _ (hA.mem_cayleyBall_cayleyWordLength g))
  refine ⟨(K_nat : ℝ), hK1, ⟨⟨hK1, le_rfl, fun x y ↦ ?_⟩, fun y ↦ ⟨y, by
    change (cayleyWordDist S₂ y y : ℝ) ≤ 0; simp⟩⟩⟩
  change (K_nat : ℝ)⁻¹ * (cayleyWordDist S₁ x y : ℝ) - 0 ≤ (cayleyWordDist S₂ x y : ℝ) ∧
    (cayleyWordDist S₂ x y : ℝ) ≤ (K_nat : ℝ) * (cayleyWordDist S₁ x y : ℝ) + 0
  rw [sub_zero, add_zero, cayleyWordDist_def, cayleyWordDist_def]
  have h1 : (cayleyWordLength S₂ (x⁻¹ * y) : ℝ) ≤
      (K_nat : ℝ) * (cayleyWordLength S₁ (x⁻¹ * y) : ℝ) := by
    have hle := hbound hS₁ hS₂ (x⁻¹ * y)
    have hm : (m₁ : ℝ) ≤ (K_nat : ℝ) := Nat.cast_le.mpr (le_max_left m₁ m₂)
    exact (by exact_mod_cast hle : (cayleyWordLength S₂ (x⁻¹ * y) : ℝ) ≤
      (m₁ : ℝ) * _).trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  have h2 : (cayleyWordLength S₁ (x⁻¹ * y) : ℝ) ≤
      (K_nat : ℝ) * (cayleyWordLength S₂ (x⁻¹ * y) : ℝ) := by
    have hle := hbound hS₂ hS₁ (x⁻¹ * y)
    have hm : (m₂ : ℝ) ≤ (K_nat : ℝ) := Nat.cast_le.mpr (le_max_right m₁ m₂)
    exact (by exact_mod_cast hle : (cayleyWordLength S₁ (x⁻¹ * y) : ℝ) ≤
      (m₂ : ℝ) * _).trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  refine ⟨?_, h1⟩
  have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hK_pos.le)
  rwa [inv_mul_cancel_left₀ hK_pos.ne'] at hmul

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Canonical $G$-equivariant homeomorphism between the sequential Gromov boundaries
`∂_∞(G, d_{S_1}) ≃ₜ ∂_∞(G, d_{S_2})` induced by the identity map on $G$. -/
noncomputable abbrev IsFiniteSymmGenSet.gromovBoundaryHomeomorph {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂)
    (hG : TauCeti.IsWordHyperbolicGroup G) (o₁ o₂ : G) :
    let m₁ := hS₁.wordMetricSpace.toPseudoMetricSpace
    let m₂ := hS₂.wordMetricSpace.toPseudoMetricSpace
    let h₁ := hG.isGromovHyperbolic hS₁
    let h₂ := hG.isGromovHyperbolic hS₂
    @Homeomorph (@Metric.GromovBoundary G m₁ o₁ h₁) (@Metric.GromovBoundary G m₂ o₂ h₂)
      (@Metric.instTopologicalSpaceGromovBoundary G m₁ h₁ o₁)
      (@Metric.instTopologicalSpaceGromovBoundary G m₂ h₂ o₂) :=
  @Metric.gromovBoundaryHomeomorph G G
    hS₁.wordMetricSpace.toPseudoMetricSpace hS₂.wordMetricSpace.toPseudoMetricSpace
    (hG.isGromovHyperbolic hS₁) (hG.isGromovHyperbolic hS₂)
    hS₁.isRoughlyGeodesic hS₂.isRoughlyGeodesic _ 0 id
    (hS₁.exists_isQuasiIsometry_id hS₂).choose_spec.2 o₁ o₂

/-- The boundary homeomorphism `IsFiniteSymmGenSet.gromovBoundaryHomeomorph` is strictly
$G$-equivariant for left multiplication. -/
theorem IsFiniteSymmGenSet.gromovBoundaryHomeomorph_smul {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂)
    (hG : TauCeti.IsWordHyperbolicGroup G) (o₁ o₂ : G) (g : G) :
    let m₁ := hS₁.wordMetricSpace.toPseudoMetricSpace
    let m₂ := hS₂.wordMetricSpace.toPseudoMetricSpace
    let h₁ := hG.isGromovHyperbolic hS₁
    let h₂ := hG.isGromovHyperbolic hS₂
    let act₁ := @MulAction.instMulActionGromovBoundary G G _ m₁ _
      hS₁.isIsometricSMul_wordMetricSpace h₁ o₁
    let act₂ := @MulAction.instMulActionGromovBoundary G G _ m₂ _
      hS₂.isIsometricSMul_wordMetricSpace h₂ o₂
    ∀ ξ : @Metric.GromovBoundary G m₁ o₁ h₁,
      hS₁.gromovBoundaryHomeomorph hS₂ hG o₁ o₂ (act₁.smul g ξ) =
        act₂.smul g (hS₁.gromovBoundaryHomeomorph hS₂ hG o₁ o₂ ξ) := by
  intro m₁ m₂ h₁ h₂ act₁ act₂ ξ
  obtain ⟨u, hu, rfl⟩ := @Metric.GromovBoundary.exists_rep G m₁ h₁ o₁ ξ
  rfl

/-- Evaluation of `IsFiniteSymmGenSet.gromovBoundaryHomeomorph` on a `Metric.GromovBoundary.mk`
representative. -/
theorem IsFiniteSymmGenSet.gromovBoundaryHomeomorph_mk {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂)
    (hG : TauCeti.IsWordHyperbolicGroup G) (o₁ o₂ : G) {u : ℕ → G}
    (hu : @Metric.IsGromovSeq G hS₁.wordMetricSpace.toPseudoMetricSpace o₁ u)
    (hu' : @Metric.IsGromovSeq G hS₂.wordMetricSpace.toPseudoMetricSpace o₂ u) :
    let m₁ := hS₁.wordMetricSpace.toPseudoMetricSpace
    let m₂ := hS₂.wordMetricSpace.toPseudoMetricSpace
    let h₁ := hG.isGromovHyperbolic hS₁
    let h₂ := hG.isGromovHyperbolic hS₂
    hS₁.gromovBoundaryHomeomorph hS₂ hG o₁ o₂ (@Metric.GromovBoundary.mk G m₁ h₁ o₁ u hu) =
      @Metric.GromovBoundary.mk G m₂ h₂ o₂ u hu' := rfl

/-- The inverse of `IsFiniteSymmGenSet.gromovBoundaryHomeomorph` swaps the two generating sets and
basepoints. -/
theorem IsFiniteSymmGenSet.gromovBoundaryHomeomorph_symm {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂)
    (hG : TauCeti.IsWordHyperbolicGroup G) (o₁ o₂ : G) :
    (hS₁.gromovBoundaryHomeomorph hS₂ hG o₁ o₂).symm =
      hS₂.gromovBoundaryHomeomorph hS₁ hG o₂ o₁ := by
  let m₂ := hS₂.wordMetricSpace.toPseudoMetricSpace
  let h₂ := hG.isGromovHyperbolic hS₂
  ext η
  apply (hS₁.gromovBoundaryHomeomorph hS₂ hG o₁ o₂).injective
  rw [Homeomorph.apply_symm_apply]
  obtain ⟨u, hu, rfl⟩ := @Metric.GromovBoundary.exists_rep G m₂ h₂ o₂ η
  rfl

/-- For identical generating sets and basepoints, `IsFiniteSymmGenSet.gromovBoundaryHomeomorph` is
the identity homeomorphism. -/
theorem IsFiniteSymmGenSet.gromovBoundaryHomeomorph_self {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) (o : G) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    hS.gromovBoundaryHomeomorph hS hG o o = Homeomorph.refl _ := by
  let m := hS.wordMetricSpace.toPseudoMetricSpace
  let h := hG.isGromovHyperbolic hS
  ext ξ
  obtain ⟨u, hu, rfl⟩ := @Metric.GromovBoundary.exists_rep G m h o ξ
  rfl

/-- Transitivity of `IsFiniteSymmGenSet.gromovBoundaryHomeomorph` across three generating sets
and basepoints. -/
theorem IsFiniteSymmGenSet.gromovBoundaryHomeomorph_trans {S₁ S₂ S₃ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) (hS₃ : IsFiniteSymmGenSet S₃)
    (hG : TauCeti.IsWordHyperbolicGroup G) (o₁ o₂ o₃ : G) :
    (hS₁.gromovBoundaryHomeomorph hS₂ hG o₁ o₂).trans
        (hS₂.gromovBoundaryHomeomorph hS₃ hG o₂ o₃) =
      hS₁.gromovBoundaryHomeomorph hS₃ hG o₁ o₃ := by
  let m₁ := hS₁.wordMetricSpace.toPseudoMetricSpace
  let h₁ := hG.isGromovHyperbolic hS₁
  ext ξ
  obtain ⟨u, hu, rfl⟩ := @Metric.GromovBoundary.exists_rep G m₁ h₁ o₁ ξ
  rfl

end WordMetricBoundary

end Group

/-! ### 2. Word-Quasiconvex Subgroups, Švarc–Milnor QI Embedding, and Limit Set Embedding -/

namespace Subgroup

section WordQuasiconvex

variable {G : Type*} [Group G]

/-- A subgroup $H \le G$ is $\sigma$-word-quasiconvex with respect to a finite symmetric generating
set $S \ni 1$ if $\sigma \ge 0$ and every geodesic walk in `SimpleGraph.mulCayley S` between two
elements of $H$ stays within word distance $\sigma$ of $H$. -/
def IsWordQuasiconvexWith (H : Subgroup G) (S : Set G) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ ⦃h₁ h₂ : G⦄, h₁ ∈ H → h₂ ∈ H →
    ∀ p : (SimpleGraph.mulCayley S).Walk h₁ h₂, p.IsGeodesic →
      ∀ v ∈ p.support, ∃ h ∈ H, (Group.cayleyWordDist S v h : ℝ) ≤ σ

/-- Definitional unfolding of `Subgroup.IsWordQuasiconvexWith`. -/
theorem isWordQuasiconvexWith_def (H : Subgroup G) (S : Set G) (σ : ℝ) :
    H.IsWordQuasiconvexWith S σ =
      (0 ≤ σ ∧ ∀ ⦃h₁ h₂ : G⦄, h₁ ∈ H → h₂ ∈ H →
        ∀ p : (SimpleGraph.mulCayley S).Walk h₁ h₂, p.IsGeodesic →
          ∀ v ∈ p.support, ∃ h ∈ H, (Group.cayleyWordDist S v h : ℝ) ≤ σ) := rfl

/-- Logical characterization of `Subgroup.IsWordQuasiconvexWith`. -/
@[simp, grind =]
theorem isWordQuasiconvexWith_iff {H : Subgroup G} {S : Set G} {σ : ℝ} :
    H.IsWordQuasiconvexWith S σ ↔
      0 ≤ σ ∧ ∀ ⦃h₁ h₂ : G⦄, h₁ ∈ H → h₂ ∈ H →
        ∀ p : (SimpleGraph.mulCayley S).Walk h₁ h₂, p.IsGeodesic →
          ∀ v ∈ p.support, ∃ h ∈ H, (Group.cayleyWordDist S v h : ℝ) ≤ σ := Iff.rfl

/-- Monotonicity of `Subgroup.IsWordQuasiconvexWith` in $\sigma$. -/
theorem IsWordQuasiconvexWith.mono {H : Subgroup G} {S : Set G} {σ₁ σ₂ : ℝ}
    (h : H.IsWordQuasiconvexWith S σ₁) (hle : σ₁ ≤ σ₂) :
    H.IsWordQuasiconvexWith S σ₂ :=
  ⟨h.1.trans hle, fun _ _ hh₁ hh₂ p hp v hv ↦
    let ⟨x, hx, hd⟩ := h.2 hh₁ hh₂ p hp v hv; ⟨x, hx, hd.trans hle⟩⟩

/-- Left-translation reduction: $H$ is $\sigma$-word-quasiconvex with respect to $S$ iff every
geodesic walk in `SimpleGraph.mulCayley S` from $1$ to $h \in H$ stays within word distance
$\sigma$ of $H$. -/
theorem isWordQuasiconvexWith_iff_one_left {H : Subgroup G} {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) {σ : ℝ} :
    H.IsWordQuasiconvexWith S σ ↔
      0 ≤ σ ∧ ∀ ⦃h : G⦄, h ∈ H →
        ∀ p : (SimpleGraph.mulCayley S).Walk 1 h, p.IsGeodesic →
          ∀ v ∈ p.support, ∃ x ∈ H, (Group.cayleyWordDist S v x : ℝ) ≤ σ := by
  refine ⟨fun ⟨h0, hqc⟩ ↦ ⟨h0, fun h hh p hp v hv ↦ hqc H.one_mem hh p hp v hv⟩,
    fun ⟨h0, h1⟩ ↦ ⟨h0, fun h₁ h₂ hh₁ hh₂ p hp v hv ↦ ?_⟩⟩
  let φ : SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S :=
    SimpleGraph.mulCayleyLeftIso S h₁⁻¹
  have hφ1 : φ.toHom h₁ = 1 := inv_mul_cancel h₁
  have hφ2 : φ.toHom h₂ = h₁⁻¹ * h₂ := rfl
  let q : (SimpleGraph.mulCayley S).Walk 1 (h₁⁻¹ * h₂) :=
    (p.map φ.toHom).copy hφ1 hφ2
  have hq_geo : q.IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff] at hp ⊢
    change ((p.map φ.toHom).copy hφ1 hφ2).length = _
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hp,
      hS.dist_mulCayley_eq_cayleyWordDist, hS.dist_mulCayley_eq_cayleyWordDist,
      Group.cayleyWordDist_def, Group.cayleyWordDist_def, inv_one, one_mul]
  have hv_mem : h₁⁻¹ * v ∈ q.support := by
    change h₁⁻¹ * v ∈ ((p.map φ.toHom).copy hφ1 hφ2).support
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
    exact List.mem_map_of_mem hv
  obtain ⟨x, hx, hdx⟩ := h1 (H.mul_mem (H.inv_mem hh₁) hh₂) q hq_geo (h₁⁻¹ * v) hv_mem
  refine ⟨h₁ * x, H.mul_mem hh₁ hx, ?_⟩
  simpa only [Group.cayleyWordDist_def, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel_left] using hdx

/-- A subgroup $H \le G$ is **word-quasiconvex** if there exist a finite symmetric generating set
$S \ni 1$ of $G$ and $\sigma \ge 0$ such that $H$ is $\sigma$-word-quasiconvex with respect to
$S$. -/
def IsWordQuasiconvex (H : Subgroup G) : Prop :=
  ∃ (S : Set G) (_ : Group.IsFiniteSymmGenSet S) (σ : ℝ), H.IsWordQuasiconvexWith S σ

/-- Definitional unfolding of `Subgroup.IsWordQuasiconvex`. -/
theorem isWordQuasiconvex_def (H : Subgroup G) :
    H.IsWordQuasiconvex =
      ∃ (S : Set G) (_ : Group.IsFiniteSymmGenSet S) (σ : ℝ), H.IsWordQuasiconvexWith S σ := rfl

/-- Logical characterization of `Subgroup.IsWordQuasiconvex`. -/
@[simp, grind =]
theorem isWordQuasiconvex_iff {H : Subgroup G} :
    H.IsWordQuasiconvex ↔
      ∃ (S : Set G) (_ : Group.IsFiniteSymmGenSet S) (σ : ℝ), H.IsWordQuasiconvexWith S σ :=
  Iff.rfl

/-- Every finite subgroup of a finitely generated group is word-quasiconvex. -/
theorem isWordQuasiconvex_of_finite [Group.FG G] (H : Subgroup G) [Finite H] :
    H.IsWordQuasiconvex := by
  classical
  obtain ⟨S, hS⟩ := Group.exists_isFiniteSymmGenSet G
  let _ : Fintype H := Fintype.ofFinite H
  let M : ℕ := Finset.univ.sup fun h : H ↦ Group.cayleyWordLength S h.val
  refine ⟨S, hS, M, Nat.cast_nonneg M, fun h₁ h₂ hh₁ hh₂ p hp v hv ↦ ?_⟩
  obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hv
  have hi_le : i ≤ p.length := by rw [SimpleGraph.Walk.length_support] at hi_lt; omega
  rw [← p.getVert_eq_support_getElem hi_le]
  have hd1 := hp.dist_getVert (Nat.zero_le i) hi_le
  simp only [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] at hd1
  have hlen : p.length = Group.cayleyWordDist S h₁ h₂ := by
    rw [hp, hS.dist_mulCayley_eq_cayleyWordDist]
  have h12 : Group.cayleyWordDist S h₁ h₂ ≤ M := by
    rw [Group.cayleyWordDist_def]
    exact Finset.le_sup (f := fun h : H ↦ Group.cayleyWordLength S h.val)
      (Finset.mem_univ (⟨h₁⁻¹ * h₂, H.mul_mem (H.inv_mem hh₁) hh₂⟩ : H))
  refine ⟨h₁, hh₁, ?_⟩
  rw [hS.cayleyWordDist_comm, ← hS.dist_mulCayley_eq_cayleyWordDist, hd1]
  exact_mod_cast hi_le.trans (hlen.le.trans h12)

/-- Every finite-index subgroup of a finitely generated group is word-quasiconvex. -/
theorem isWordQuasiconvex_of_finiteIndex [Group.FG G] (H : Subgroup G) [H.FiniteIndex] :
    H.IsWordQuasiconvex := by
  classical
  obtain ⟨S, hS⟩ := Group.exists_isFiniteSymmGenSet G
  have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let R : ℕ := Finset.univ.sup fun q : G ⧸ H ↦ Group.cayleyWordLength S (Quotient.out q)
  refine ⟨S, hS, R, Nat.cast_nonneg R, fun _ _ _ _ _ _ v _ ↦ ?_⟩
  let q : G ⧸ H := QuotientGroup.mk (v⁻¹)
  let r : G := Quotient.out q
  have hmem : v * r ∈ H := by
    have hq := QuotientGroup.eq.mp (Quotient.out_eq' q)
    simpa [r, q] using H.inv_mem hq
  refine ⟨v * r, hmem, ?_⟩
  rw [Group.cayleyWordDist_def, inv_mul_cancel_left]
  exact_mod_cast Finset.le_sup (f := fun q' : G ⧸ H ↦ Group.cayleyWordLength S (Quotient.out q'))
    (Finset.mem_univ q)

/-- Explicit Švarc–Milnor generating ball `{h : H | Group.cayleyWordLength S h.1 ≤ 2 * ⌊σ⌋₊ + 1}`
of a `σ`-word-quasiconvex subgroup `H ≤ G` with respect to `S`. -/
def quasiconvexGenBall (H : Subgroup G) (S : Set G) (σ : ℝ) : Set H :=
  {h : H | Group.cayleyWordLength S h.val ≤ 2 * ⌊σ⌋₊ + 1}

/-- Definitional unfolding of `Subgroup.quasiconvexGenBall`. -/
theorem quasiconvexGenBall_def (H : Subgroup G) (S : Set G) (σ : ℝ) :
    H.quasiconvexGenBall S σ = {h : H | Group.cayleyWordLength S h.val ≤ 2 * ⌊σ⌋₊ + 1} :=
  rfl

/-- Membership characterization for `Subgroup.quasiconvexGenBall`. -/
@[simp, grind =]
theorem mem_quasiconvexGenBall_iff {H : Subgroup G} {S : Set G} {σ : ℝ} {h : H} :
    h ∈ H.quasiconvexGenBall S σ ↔ Group.cayleyWordLength S h.val ≤ 2 * ⌊σ⌋₊ + 1 :=
  Iff.rfl

private theorem reach_quasiconvexGenBall {H : Subgroup G} {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) {σ : ℝ} (hqc : H.IsWordQuasiconvexWith S σ) (h : H) :
    h ∈ Group.cayleyBall (H.quasiconvexGenBall S σ) (Group.cayleyWordLength S h.val) := by
  let K : ℕ := ⌊σ⌋₊
  have hK_nn : 0 ≤ σ := hqc.1
  let R : ℕ := 2 * K + 1
  set n := Group.cayleyWordLength S h.val
  obtain ⟨p, hp_len⟩ := hS.connected_mulCayley.exists_walk_length_eq_dist 1 h.val
  have hp_geo : p.IsGeodesic := hp_len
  have hn_eq : p.length = n := by
    rw [hp_len, hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_one_left]
  classical
  let g : ℕ → H := fun i ↦
    if i = 0 then 1
    else if hi : i < n then
      let hv := hqc.2 H.one_mem h.property p hp_geo (p.getVert i) (p.getVert_mem_support i)
      ⟨hv.choose, hv.choose_spec.1⟩
    else h
  have hg0 : g 0 = 1 := by simp [g]
  have hgn : g n = h := by
    by_cases hn0 : n = 0
    · rw [hn0, hg0]
      have hh1 : h.val = 1 := (hS.cayleyWordLength_eq_zero_iff h.val).mp hn0
      exact Subtype.ext hh1.symm
    · simp [g, hn0]
  have hg_dist : ∀ i ≤ n, Group.cayleyWordDist S (p.getVert i) (g i).val ≤ K := fun i hi ↦ by
    by_cases hi0 : i = 0
    · subst hi0; simp [g]
    · by_cases hilt : i < n
      · simp only [g, hi0, ↓reduceIte, hilt, ↓reduceDIte]
        have hspec := (hqc.2 H.one_mem h.property p hp_geo (p.getVert i)
          (p.getVert_mem_support i)).choose_spec.2
        exact (Nat.le_floor_iff hK_nn).mpr hspec
      · have hin : i = n := by omega
        subst hin
        simp only [g, hi0, lt_irrefl, ↓reduceIte, ↓reduceDIte]
        rw [← hn_eq, SimpleGraph.Walk.getVert_length]
        simp
  have hstep_mem : ∀ i < n, (g i)⁻¹ * g (i + 1) ∈ H.quasiconvexGenBall S σ := fun i hi ↦ by
    have hd_step : Group.cayleyWordDist S (p.getVert i) (p.getVert (i + 1)) = 1 := by
      rw [← hS.dist_mulCayley_eq_cayleyWordDist,
        hp_geo.dist_getVert (Nat.le_succ i) (by omega)]
      omega
    have hd1 := hg_dist i hi.le
    have hd2 := hg_dist (i + 1) (Nat.succ_le_of_lt hi)
    have htri1 := hS.cayleyWordDist_triangle (g i).val (p.getVert i) (g (i + 1)).val
    have htri2 := hS.cayleyWordDist_triangle (p.getVert i) (p.getVert (i + 1)) (g (i + 1)).val
    rw [hS.cayleyWordDist_comm (g i).val (p.getVert i)] at htri1
    have htot : Group.cayleyWordDist S (g i).val (g (i + 1)).val ≤ R := by omega
    rw [mem_quasiconvexGenBall_iff]
    exact htot
  have hind : ∀ k ≤ n, g k ∈ Group.cayleyBall (H.quasiconvexGenBall S σ) k := fun k ↦ by
    induction k with
    | zero => intro _; rw [hg0, Group.cayleyBall_zero]; rfl
    | succ k ih =>
      intro hk
      rw [Group.cayleyBall_succ]
      exact ⟨g k, ih (Nat.le_of_succ_le hk), (g k)⁻¹ * g (k + 1),
        hstep_mem k (Nat.lt_of_succ_le hk), mul_inv_cancel_left (g k) (g (k + 1))⟩
  exact hgn ▸ hind n le_rfl

/-- **Explicit Švarc–Milnor Finite Symmetric Generation of Word-Quasiconvex Subgroups**:
if $H \le G$ is $\sigma$-word-quasiconvex with respect to $S$, then
`H.quasiconvexGenBall S σ = {h : H | Group.cayleyWordLength S h.1 ≤ 2 * ⌊σ⌋₊ + 1}` is a finite
symmetric generating set of $H$ containing `1`. -/
theorem IsWordQuasiconvexWith.isFiniteSymmGenSet_quasiconvexGenBall
    {H : Subgroup G} {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {σ : ℝ}
    (hqc : H.IsWordQuasiconvexWith S σ) :
    Group.IsFiniteSymmGenSet (H.quasiconvexGenBall S σ) := by
  let R : ℕ := 2 * ⌊σ⌋₊ + 1
  have hT_fin : (H.quasiconvexGenBall S σ).Finite := by
    refine ((Group.finite_cayleyBall hS.finite R).preimage
      (Subtype.val_injective.injOn)).subset fun x hx ↦
      hS.cayleyWordLength_le_iff.mp (mem_quasiconvexGenBall_iff.mp hx)
  have hT_one : (1 : H) ∈ H.quasiconvexGenBall S σ := by
    rw [mem_quasiconvexGenBall_iff, Subgroup.coe_one, Group.cayleyWordLength_one]
    exact Nat.zero_le R
  have hT_symm : (H.quasiconvexGenBall S σ)⁻¹ = H.quasiconvexGenBall S σ := by
    ext x
    simp only [Set.mem_inv, mem_quasiconvexGenBall_iff, Subgroup.coe_inv]
    rw [hS.cayleyWordLength_inv]
  have hT_cl : Subgroup.closure (H.quasiconvexGenBall S σ) = ⊤ := by
    rw [eq_top_iff]
    intro h _
    have hcl_ball : ∀ k : ℕ, Group.cayleyBall (H.quasiconvexGenBall S σ) k ⊆
        (Subgroup.closure (H.quasiconvexGenBall S σ) : Set H) := fun k ↦ by
      induction k with
      | zero => simp [Group.cayleyBall_zero]
      | succ k ih =>
        rw [Group.cayleyBall_succ]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact mul_mem (ih ha) (Subgroup.subset_closure hb)
    exact hcl_ball _ (reach_quasiconvexGenBall hS hqc h)
  exact ⟨hT_fin, hT_one, hT_symm, hT_cl⟩

/-- **Quantitative Quasi-Isometric Embedding for Word-Quasiconvex Subgroups**:
if $H \le G$ is $\sigma$-word-quasiconvex with respect to $S$, then the inclusion
$(H, d_T) \hookrightarrow (G, d_S)$ for `T = H.quasiconvexGenBall S σ` is an explicit
`(2 * (⌊σ⌋₊ : ℝ) + 1, 0)`-quasi-isometric embedding. -/
theorem IsWordQuasiconvexWith.isQuasiIsometricEmbedding_quasiconvexGenBall
    {H : Subgroup G} {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {σ : ℝ}
    (hqc : H.IsWordQuasiconvexWith S σ) :
    @Metric.IsQuasiIsometricEmbedding H G
      (hqc.isFiniteSymmGenSet_quasiconvexGenBall hS).wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace (2 * (⌊σ⌋₊ : ℝ) + 1) 0 Subtype.val := by
  let R : ℕ := 2 * ⌊σ⌋₊ + 1
  let T : Set H := H.quasiconvexGenBall S σ
  let hT : Group.IsFiniteSymmGenSet T := hqc.isFiniteSymmGenSet_quasiconvexGenBall hS
  have hR_eq : (2 * (⌊σ⌋₊ : ℝ) + 1) = (R : ℝ) := by push_cast [R]; ring
  rw [hR_eq]
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := zero_lt_one.trans_le hR1
  have hball_le : ∀ k : ℕ, ∀ x : H, x ∈ Group.cayleyBall T k →
      Group.cayleyWordLength S x.val ≤ R * k := fun k ↦ by
    induction k with
    | zero =>
      intro x hx; rw [Group.cayleyBall_zero, Set.mem_singleton_iff] at hx
      subst hx; simp
    | succ k ih =>
      intro x hx
      rw [Group.cayleyBall_succ] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      have h1 := ih a ha
      have h2 : Group.cayleyWordLength S b.val ≤ R := mem_quasiconvexGenBall_iff.mp hb
      have hmul := hS.cayleyWordLength_mul_le a.val b.val
      rw [Subgroup.coe_mul, Nat.mul_succ]
      omega
  refine ⟨hR1, le_rfl, fun x y ↦ ?_⟩
  change (R : ℝ)⁻¹ * (Group.cayleyWordDist T x y : ℝ) - 0 ≤
      (Group.cayleyWordDist S x.val y.val : ℝ) ∧
    (Group.cayleyWordDist S x.val y.val : ℝ) ≤ (R : ℝ) * (Group.cayleyWordDist T x y : ℝ) + 0
  rw [sub_zero, add_zero, Group.cayleyWordDist_def, Group.cayleyWordDist_def]
  have hlo_nat : Group.cayleyWordLength T (x⁻¹ * y) ≤ Group.cayleyWordLength S (x⁻¹ * y).val :=
    Group.cayleyWordLength_le_of_mem (reach_quasiconvexGenBall hS hqc (x⁻¹ * y))
  have hhi_nat : Group.cayleyWordLength S (x⁻¹ * y).val ≤ R * Group.cayleyWordLength T (x⁻¹ * y) :=
    hball_le _ (x⁻¹ * y) (hT.mem_cayleyBall_cayleyWordLength (x⁻¹ * y))
  have hcoe : (x⁻¹ * y).val = x.val⁻¹ * y.val := rfl
  rw [← hcoe]
  refine ⟨?_, by exact_mod_cast hhi_nat⟩
  have hloR : (Group.cayleyWordLength T (x⁻¹ * y) : ℝ) ≤
      (R : ℝ) * (Group.cayleyWordLength S (x⁻¹ * y).val : ℝ) := by
    calc (Group.cayleyWordLength T (x⁻¹ * y) : ℝ)
        ≤ (Group.cayleyWordLength S (x⁻¹ * y).val : ℝ) := by exact_mod_cast hlo_nat
      _ = 1 * (Group.cayleyWordLength S (x⁻¹ * y).val : ℝ) := (one_mul _).symm
      _ ≤ (R : ℝ) * (Group.cayleyWordLength S (x⁻¹ * y).val : ℝ) :=
          mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hloR (inv_nonneg.mpr hR_pos.le)
  rwa [inv_mul_cancel_left₀ hR_pos.ne'] at hmul

/-- Existential wrapper for Švarc–Milnor finite symmetric generation and `(L, 0)`-quasi-isometric
embedding of a `σ`-word-quasiconvex subgroup `H ≤ G`. -/
theorem IsWordQuasiconvexWith.exists_isFiniteSymmGenSet_and_isQuasiIsometricEmbedding
    {H : Subgroup G} {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {σ : ℝ}
    (hqc : H.IsWordQuasiconvexWith S σ) :
    ∃ (T : Set H) (hT : Group.IsFiniteSymmGenSet T) (L : ℝ),
      1 ≤ L ∧
      @Metric.IsQuasiIsometricEmbedding H G hT.wordMetricSpace.toPseudoMetricSpace
        hS.wordMetricSpace.toPseudoMetricSpace L 0 Subtype.val :=
  ⟨H.quasiconvexGenBall S σ, hqc.isFiniteSymmGenSet_quasiconvexGenBall hS,
    2 * (⌊σ⌋₊ : ℝ) + 1, le_add_of_nonneg_of_le (by positivity) le_rfl,
    hqc.isQuasiIsometricEmbedding_quasiconvexGenBall hS⟩

private lemma isWordQuasiconvexWith_of_hom
    {K : Type*} [Group K] {H : Subgroup G} (φ : K →* G) (hφ : ∀ k : K, φ k ∈ H)
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G)
    {T : Set K} (hT : Group.IsFiniteSymmGenSet T) {L C : ℝ}
    (hf : @Metric.IsQuasiIsometricEmbedding K G hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L C φ)
    (hsurj : ∀ h ∈ H, ∃ k : K, φ k = h) :
    ∃ σ : ℝ, H.IsWordQuasiconvexWith S σ := by
  let _ : MetricSpace K := hT.wordMetricSpace
  let _ : MetricSpace G := hS.wordMetricSpace
  have hhypG : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := G)
  obtain ⟨σ, hσ, hmorse⟩ := hδ.exists_morse_bound le_rfl hf.one_le hf.nonneg
  refine ⟨σ, hσ, fun h₁ h₂ hh₁ hh₂ p hp v hv ↦ ?_⟩
  obtain ⟨k₁, rfl⟩ := hsurj h₁ hh₁
  obtain ⟨k₂, rfl⟩ := hsurj h₂ hh₂
  obtain ⟨N_K, β_K, hβ0, hβN, hβ_geo⟩ := hT.isRoughlyGeodesicWith_zero.2 k₁ k₂
  have hα_geo : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ p.length →
      |(j : ℝ) - (i : ℝ) - dist (p.getVert i) (p.getVert j)| ≤ 0 := fun i j hij hj ↦ by
    have hd : dist (p.getVert i) (p.getVert j) = (j : ℝ) - (i : ℝ) := by
      change (Group.cayleyWordDist S (p.getVert i) (p.getVert j) : ℝ) = _
      rw [← hS.dist_mulCayley_eq_cayleyWordDist, hp.dist_getVert hij hj, Nat.cast_sub hij]
    rw [hd, sub_self, abs_zero]
  have hβ_qg : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N_K →
      L⁻¹ * ((j : ℝ) - (i : ℝ)) - C ≤ dist (φ (β_K i)) (φ (β_K j)) ∧
        dist (φ (β_K i)) (φ (β_K j)) ≤ L * ((j : ℝ) - (i : ℝ)) + C := fun i j hij hj ↦ by
    have hK_eq : dist (β_K i) (β_K j) = (j : ℝ) - (i : ℝ) := by
      have habs := hβ_geo hij hj
      linarith [abs_nonneg ((j : ℝ) - (i : ℝ) - dist (β_K i) (β_K j)), abs_le.mp habs]
    have hq := hf.2.2 (β_K i) (β_K j)
    rwa [hK_eq] at hq
  obtain ⟨t, ht_lt, rfl⟩ := List.mem_iff_getElem.mp hv
  have ht_le : t ≤ p.length := by rw [SimpleGraph.Walk.length_support] at ht_lt; omega
  rw [← p.getVert_eq_support_getElem ht_le]
  obtain ⟨s, _, hds⟩ := hmorse p.length N_K p.getVert (fun i ↦ φ (β_K i))
    (by simp [hβ0]) (by simp [hβN]) hα_geo hβ_qg t ht_le
  exact ⟨φ (β_K s), hφ (β_K s), hds⟩

/-- Conversely, in a Gromov word-hyperbolic group $(G, d_S)$, any subgroup $H \le G$ admitting a
finite symmetric generating set $T$ whose inclusion $(H, d_T) \to (G, d_S)$ is a quasi-isometric
embedding is word-quasiconvex with respect to $S$. -/
theorem isWordQuasiconvexWith_of_isQuasiIsometricEmbedding
    {H : Subgroup G} {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G)
    {T : Set H} (hT : Group.IsFiniteSymmGenSet T) {L C : ℝ}
    (hf : @Metric.IsQuasiIsometricEmbedding H G hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L C Subtype.val) :
    ∃ σ : ℝ, H.IsWordQuasiconvexWith S σ :=
  isWordQuasiconvexWith_of_hom H.subtype (fun k ↦ k.property) hS hG hT hf
    (fun h hh ↦ ⟨⟨h, hh⟩, rfl⟩)

/-- **Generator Independence of `Subgroup.IsWordQuasiconvex`**: in a word-hyperbolic group $G$, a
subgroup $H \le G$ is word-quasiconvex iff it is $\sigma$-word-quasiconvex with respect to *every*
(or any fixed) finite symmetric generating set $S \ni 1$ of $G$. -/
theorem IsWordQuasiconvex.iff_of_isFiniteSymmGenSet {H : Subgroup G}
    (hG : TauCeti.IsWordHyperbolicGroup G) {S : Set G} (hS : Group.IsFiniteSymmGenSet S) :
    H.IsWordQuasiconvex ↔ ∃ σ : ℝ, H.IsWordQuasiconvexWith S σ := by
  refine ⟨fun ⟨S₀, hS₀, σ₀, hqc₀⟩ ↦ ?_, fun ⟨σ, hqc⟩ ↦ ⟨S, hS, σ, hqc⟩⟩
  obtain ⟨T, hT, L₀, _, hqie₀⟩ := hqc₀.exists_isFiniteSymmGenSet_and_isQuasiIsometricEmbedding hS₀
  obtain ⟨K, _, hqi_id⟩ := hS₀.exists_isQuasiIsometry_id hS
  have hqie_S := @Metric.IsQuasiIsometricEmbedding.comp H G G
    hT.wordMetricSpace.toPseudoMetricSpace hS₀.wordMetricSpace.toPseudoMetricSpace
    hS.wordMetricSpace.toPseudoMetricSpace L₀ 0 K 0 id Subtype.val
    hqi_id.1 hqie₀
  exact isWordQuasiconvexWith_of_isQuasiIsometricEmbedding hS hG hT hqie_S

/-- Every word-quasiconvex subgroup $H$ of $G$ is finitely generated and admits a finite symmetric
generating set $T \ni 1$ whose inclusion $(H, d_T) \to (G, d_S)$ is a quasi-isometric embedding. -/
theorem IsWordQuasiconvex.fg_and_exists_isQuasiIsometricEmbedding {H : Subgroup G}
    (hG : TauCeti.IsWordHyperbolicGroup G) (hH : H.IsWordQuasiconvex)
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S) :
    Group.FG H ∧ ∃ (T : Set H) (hT : Group.IsFiniteSymmGenSet T) (L : ℝ),
      1 ≤ L ∧
      @Metric.IsQuasiIsometricEmbedding H G hT.wordMetricSpace.toPseudoMetricSpace
        hS.wordMetricSpace.toPseudoMetricSpace L 0 Subtype.val := by
  obtain ⟨σ, hqc⟩ := (IsWordQuasiconvex.iff_of_isFiniteSymmGenSet hG hS).mp hH
  obtain ⟨T, hT, L, hL, hqie⟩ := hqc.exists_isFiniteSymmGenSet_and_isQuasiIsometricEmbedding hS
  exact ⟨hT.fg, T, hT, L, hL, hqie⟩

/-- Every word-quasiconvex subgroup of a word-hyperbolic group is itself a word-hyperbolic group. -/
theorem IsWordQuasiconvex.isWordHyperbolicGroup {H : Subgroup G}
    (hG : TauCeti.IsWordHyperbolicGroup G) (hH : H.IsWordQuasiconvex) :
    TauCeti.IsWordHyperbolicGroup H := by
  rcases hG with ⟨_, S, hS, hS_hyp⟩
  have hG' : TauCeti.IsWordHyperbolicGroup G := ⟨hS.fg, S, hS, hS_hyp⟩
  obtain ⟨hfg, T, hT, L, _, hqie⟩ := hH.fg_and_exists_isQuasiIsometricEmbedding hG' hS
  have hhypH : @Metric.IsGromovHyperbolic H hT.wordMetricSpace.toPseudoMetricSpace :=
    @Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic H G
      hT.wordMetricSpace.toPseudoMetricSpace hS.wordMetricSpace.toPseudoMetricSpace
      hT.isRoughlyGeodesic hS.isRoughlyGeodesic hS_hyp L 0 Subtype.val hqie
  exact ⟨hfg, T, hT, hhypH⟩

/-- **Short's Intersection Theorem** (with respect to a fixed finite symmetric generating set $S$):
if $H_1, H_2 \le G$ are word-quasiconvex with respect to $S$, then $H_1 \cap H_2$ is
word-quasiconvex with respect to $S$. -/
theorem IsWordQuasiconvexWith.inf {H₁ H₂ : Subgroup G} {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) {σ₁ σ₂ : ℝ}
    (h₁ : H₁.IsWordQuasiconvexWith S σ₁) (h₂ : H₂.IsWordQuasiconvexWith S σ₂) :
    ∃ σ : ℝ, (H₁ ⊓ H₂).IsWordQuasiconvexWith S σ := by
  classical
  let K₁ : ℕ := ⌊σ₁⌋₊
  let K₂ : ℕ := ⌊σ₂⌋₊
  let B₁ : Finset G := (Group.finite_cayleyBall hS.finite K₁).toFinset
  let B₂ : Finset G := (Group.finite_cayleyBall hS.finite K₂).toFinset
  let P : G × G → Prop := fun ab ↦ ∃ w : G, w * ab.1⁻¹ ∈ H₁ ∧ w * ab.2⁻¹ ∈ H₂
  let wit : G × G → G := fun ab ↦ if h : P ab then h.choose else 1
  let M : ℕ := (B₁ ×ˢ B₂).sup fun ab ↦ Group.cayleyWordLength S (wit ab)
  refine ⟨M, Nat.cast_nonneg M, fun x₁ x₂ hx₁ hx₂ p hp v hv ↦ ?_⟩
  obtain ⟨u₁, hu₁, hd₁⟩ := h₁.2 hx₁.1 hx₂.1 p hp v hv
  obtain ⟨u₂, hu₂, hd₂⟩ := h₂.2 hx₁.2 hx₂.2 p hp v hv
  let a : G := u₁⁻¹ * v
  let b : G := u₂⁻¹ * v
  have ha_len : Group.cayleyWordLength S a ≤ K₁ := by
    have hd : Group.cayleyWordDist S u₁ v ≤ K₁ := by
      rw [hS.cayleyWordDist_comm u₁ v]
      exact (Nat.le_floor_iff h₁.1).mpr hd₁
    exact hd
  have hb_len : Group.cayleyWordLength S b ≤ K₂ := by
    have hd : Group.cayleyWordDist S u₂ v ≤ K₂ := by
      rw [hS.cayleyWordDist_comm u₂ v]
      exact (Nat.le_floor_iff h₂.1).mpr hd₂
    exact hd
  have hab_mem : (a, b) ∈ B₁ ×ˢ B₂ := Finset.mem_product.mpr
    ⟨(Group.finite_cayleyBall hS.finite K₁).mem_toFinset.mpr
      (hS.cayleyWordLength_le_iff.mp ha_len),
     (Group.finite_cayleyBall hS.finite K₂).mem_toFinset.mpr
      (hS.cayleyWordLength_le_iff.mp hb_len)⟩
  have hva : v * a⁻¹ = u₁ := by simp [a]
  have hvb : v * b⁻¹ = u₂ := by simp [b]
  have hP : P (a, b) := ⟨v, hva.symm ▸ hu₁, hvb.symm ▸ hu₂⟩
  have hwit : wit (a, b) * a⁻¹ ∈ H₁ ∧ wit (a, b) * b⁻¹ ∈ H₂ := by
    simp only [wit, hP, ↓reduceDIte]
    exact hP.choose_spec
  refine ⟨v * (wit (a, b))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · have heq : v * (wit (a, b))⁻¹ = (v * a⁻¹) * (wit (a, b) * a⁻¹)⁻¹ := by group
    rw [heq, hva]
    exact H₁.mul_mem hu₁ (H₁.inv_mem hwit.1)
  · have heq : v * (wit (a, b))⁻¹ = (v * b⁻¹) * (wit (a, b) * b⁻¹)⁻¹ := by group
    rw [heq, hvb]
    exact H₂.mul_mem hu₂ (H₂.inv_mem hwit.2)
  · rw [Group.cayleyWordDist_def, inv_mul_cancel_left, hS.cayleyWordLength_inv]
    exact_mod_cast Finset.le_sup (f := fun ab ↦ Group.cayleyWordLength S (wit ab)) hab_mem

/-- **Short's Intersection Theorem** in word-hyperbolic groups: the intersection $H_1 \cap H_2$ of
any two word-quasiconvex subgroups of a word-hyperbolic group $G$ is word-quasiconvex. -/
theorem IsWordQuasiconvex.inf {H₁ H₂ : Subgroup G}
    (hG : TauCeti.IsWordHyperbolicGroup G)
    (h₁ : H₁.IsWordQuasiconvex) (h₂ : H₂.IsWordQuasiconvex) :
    (H₁ ⊓ H₂).IsWordQuasiconvex := by
  rcases hG with ⟨_, S, hS, hS_hyp⟩
  have hG' : TauCeti.IsWordHyperbolicGroup G := ⟨hS.fg, S, hS, hS_hyp⟩
  obtain ⟨σ₁, hqc₁⟩ := (IsWordQuasiconvex.iff_of_isFiniteSymmGenSet hG' hS).mp h₁
  obtain ⟨σ₂, hqc₂⟩ := (IsWordQuasiconvex.iff_of_isFiniteSymmGenSet hG' hS).mp h₂
  obtain ⟨σ, hqc⟩ := hqc₁.inf hS hqc₂
  exact ⟨S, hS, σ, hqc⟩

end WordQuasiconvex

end Subgroup

namespace Metric

private lemma exists_roughGeodesic_point_dist_le_gromovProduct
    {X : Type*} [PseudoMetricSpace X] {cX δX : ℝ}
    (hcX : Metric.IsRoughlyGeodesicWith cX X) (hδX : Metric.IsGromovHyperbolicWith δX X)
    (oX a b : X) {Nab : ℕ} {σ : ℕ → X} (hσ0 : σ 0 = a) (hσN : σ Nab = b)
    (hσ : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nab → |(j : ℝ) - (i : ℝ) - dist (σ i) (σ j)| ≤ cX) :
    ∃ sX ≤ Nab, dist oX (σ sX) ≤ Metric.gromovProduct oX a b + (8 * δX + 23 * cX + 1) := by
  have hcX0 : 0 ≤ cX := hcX.1
  have hδX0 : 0 ≤ δX := hδX.nonneg
  obtain ⟨Nao, σao, hσao0, hσaoN, hσao⟩ := hcX.2 a oX
  let sX : ℕ := min ⌊Metric.gromovProduct a oX b⌋₊ Nab
  have hsX_le : sX ≤ Nab := min_le_right _ _
  have hgp_nn : 0 ≤ Metric.gromovProduct a oX b := Metric.gromovProduct_nonneg _ _ _
  have hgp_le_Nab : Metric.gromovProduct a oX b ≤ (Nab : ℝ) + cX := by
    have h1 := (abs_sub_le_iff.mp (hσ (Nat.zero_le Nab) le_rfl)).2
    rw [hσ0, hσN, Nat.cast_zero, sub_zero] at h1
    exact (Metric.gromovProduct_le_dist_right a oX b).trans (by linarith)
  have hsX_hi : (sX : ℝ) ≤ Metric.gromovProduct a oX b + cX := by
    have h1 : (sX : ℝ) ≤ ⌊Metric.gromovProduct a oX b⌋₊ := Nat.cast_le.mpr (min_le_left _ _)
    linarith [Nat.floor_le hgp_nn]
  have hsX_lo : Metric.gromovProduct a oX b - cX - 1 ≤ (sX : ℝ) := by
    rcases le_total ⌊Metric.gromovProduct a oX b⌋₊ Nab with hle | hle
    · rw [show sX = ⌊Metric.gromovProduct a oX b⌋₊ from min_eq_left hle]
      linarith [Nat.lt_floor_add_one (Metric.gromovProduct a oX b)]
    · rw [show sX = Nab from min_eq_right hle]; linarith
  let rX : ℕ := min sX Nao
  have hrX_le : rX ≤ Nao := min_le_right sX Nao
  have hrX_lo : (sX : ℝ) - 2 * cX ≤ (rX : ℝ) := by
    rcases le_total sX Nao with hle | hle
    · rw [show rX = sX from min_eq_left hle]; linarith
    · rw [show rX = Nao from min_eq_right hle]
      have h1 := (abs_sub_le_iff.mp (hσao (Nat.zero_le Nao) le_rfl)).2
      rw [hσao0, hσaoN, Nat.cast_zero, sub_zero] at h1
      linarith [Metric.gromovProduct_le_dist_left a oX b]
  have hrX_hi : (rX : ℝ) ≤ (sX : ℝ) := by exact_mod_cast min_le_left sX Nao
  have hd_a_sX := abs_sub_le_iff.mp (hσ (Nat.zero_le sX) hsX_le)
  have hd_sX_b := abs_sub_le_iff.mp (hσ hsX_le le_rfl)
  have hd_a_b := abs_sub_le_iff.mp (hσ (Nat.zero_le Nab) le_rfl)
  have hd_a_rX := abs_sub_le_iff.mp (hσao (Nat.zero_le rX) hrX_le)
  have hd_rX_o := abs_sub_le_iff.mp (hσao hrX_le le_rfl)
  have hd_a_o := abs_sub_le_iff.mp (hσao (Nat.zero_le Nao) le_rfl)
  rw [hσ0, Nat.cast_zero, sub_zero] at hd_a_sX hd_a_b
  rw [hσN] at hd_sX_b hd_a_b
  rw [hσao0, Nat.cast_zero, sub_zero] at hd_a_rX hd_a_o
  rw [hσaoN] at hd_rX_o hd_a_o
  have hgp_asb : (sX : ℝ) - (3 / 2) * cX ≤ Metric.gromovProduct a (σ sX) b := by
    linarith [Metric.gromovProduct_eq a (σ sX) b]
  have hgp_aro : (sX : ℝ) - (7 / 2) * cX ≤ Metric.gromovProduct a (σao rX) oX := by
    linarith [Metric.gromovProduct_eq a (σao rX) oX]
  have hgp_arb : (sX : ℝ) - (7 / 2) * cX - δX ≤ Metric.gromovProduct a (σao rX) b := by
    linarith [hδX.le_gromovProduct a (σao rX) oX b,
      le_min hgp_aro (show (sX : ℝ) - (7 / 2) * cX ≤ Metric.gromovProduct a oX b by linarith)]
  have hgp_ars : (sX : ℝ) - (7 / 2) * cX - 2 * δX ≤ Metric.gromovProduct a (σao rX) (σ sX) := by
    have h := hδX.le_gromovProduct a (σao rX) b (σ sX)
    rw [Metric.gromovProduct_comm a b (σ sX)] at h
    linarith [le_min hgp_arb (show (sX : ℝ) - (7 / 2) * cX - δX ≤
      Metric.gromovProduct a (σ sX) b by linarith)]
  have hdist_rs : dist (σ sX) (σao rX) ≤ 4 * δX + 9 * cX := by
    linarith [Metric.gromovProduct_eq a (σao rX) (σ sX), dist_comm (σao rX) (σ sX)]
  refine ⟨sX, hsX_le, ?_⟩
  have hgp_id : Metric.gromovProduct oX a b = dist a oX - Metric.gromovProduct a oX b := by
    linarith [Metric.gromovProduct_eq oX a b, Metric.gromovProduct_eq a oX b,
      dist_comm oX a, dist_comm oX b]
  linarith [dist_triangle a (σao rX) (σ sX), dist_triangle oX (σao rX) (σ sX),
    dist_comm (σ sX) (σao rX), dist_comm oX (σao rX)]

private lemma exists_reverse_morse_step {Y : Type*} [PseudoMetricSpace Y]
    {L C' cY H : ℝ} (hL : 1 ≤ L) (hC' : 0 ≤ C') (hcY : 0 ≤ cY) (hH : 0 ≤ H)
    {Mab Nab : ℕ} {γY β : ℕ → Y} (h0 : γY 0 = β 0) (hN : γY Mab = β Nab)
    (hγY : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Mab → |(j : ℝ) - (i : ℝ) - dist (γY i) (γY j)| ≤ cY)
    (hβ : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nab →
      L⁻¹ * ((j : ℝ) - (i : ℝ)) - C' ≤ dist (β i) (β j) ∧
        dist (β i) (β j) ≤ L * ((j : ℝ) - (i : ℝ)) + C')
    (hmorse : ∀ t ≤ Mab, ∃ s ≤ Nab, dist (γY t) (β s) ≤ H)
    {sX : ℕ} (hsX_le : sX ≤ Nab) :
    ∃ tY ≤ Mab,
      dist (β sX) (γY tY) ≤ H + L * (L * (2 * H + cY + C' + 1)) + C' := by
  classical
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  set J : ℝ := L * (2 * H + cY + C' + 1)
  have hJ : 0 ≤ J := by positivity
  set H' : ℝ := H + L * J + C'
  have hH' : 0 ≤ H' := by positivity
  by_cases hM0 : Mab = 0
  · refine ⟨0, Nat.zero_le Mab, ?_⟩
    have hlo := (hβ (Nat.zero_le Nab) le_rfl).1
    have heq_f : β 0 = β Nab := by rw [← h0, ← hN, hM0]
    rw [heq_f, dist_self, Nat.cast_zero, sub_zero] at hlo
    have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * (Nab : ℝ) ≤ C' by linarith) hLpos.le
    rw [mul_inv_cancel_left₀ hLpos.ne'] at hmul
    have hs_le_J : (sX : ℝ) ≤ J :=
      (Nat.cast_le.mpr hsX_le).trans (hmul.trans (by dsimp only [J]; nlinarith))
    have hd_β : dist (β 0) (β sX) ≤ L * (sX : ℝ) + C' := by
      simpa using (hβ (Nat.zero_le sX) hsX_le).2
    rw [h0, dist_comm]; dsimp only [H']; nlinarith
  · let φ : ℕ → ℕ := fun u ↦
      if u = 0 then 0 else if u = Mab then Nab else
        if hu : u ≤ Mab then Classical.choose (hmorse u hu) else 0
    have hφN : ∀ u ≤ Mab, φ u ≤ Nab := fun u hu ↦ by
      by_cases hu0 : u = 0
      · simp [φ, hu0]
      · by_cases huM : u = Mab
        · subst huM; simp [φ, hM0]
        · simp only [φ, hu0, huM, ↓reduceIte, hu, ↓reduceDIte]
          exact (Classical.choose_spec (hmorse u hu)).1
    have hφ_dist : ∀ u ≤ Mab, dist (γY u) (β (φ u)) ≤ H := fun u hu ↦ by
      by_cases hu0 : u = 0
      · simp [φ, hu0, h0, hH]
      · by_cases huM : u = Mab
        · subst huM; simp [φ, hM0, hN, hH]
        · simp only [φ, hu0, huM, ↓reduceIte, hu, ↓reduceDIte]
          exact (Classical.choose_spec (hmorse u hu)).2
    by_cases hsN : sX = Nab
    · exact ⟨Mab, le_rfl, by rw [hsN, hN, dist_self]; exact hH'⟩
    · have hex_u : ∃ u < Mab, φ u ≤ sX ∧ ¬ (φ (u + 1) ≤ sX) := by
        by_contra! hall
        have hind : ∀ u ≤ Mab, φ u ≤ sX := fun u ↦ by
          induction u with
          | zero => intro _; simp [φ]
          | succ u ih =>
            intro hu
            exact hall u (Nat.lt_of_succ_le hu) (ih (Nat.le_of_succ_le hu))
        have hbad := hind Mab le_rfl
        simp only [φ, hM0, ↓reduceIte] at hbad; omega
      obtain ⟨u, huM, hlo_u, hhi_not⟩ := hex_u
      have hhi_u : sX < φ (u + 1) := not_le.mp hhi_not
      have hd_γ : dist (γY u) (γY (u + 1)) ≤ 1 + cY := by
        have h := (abs_sub_le_iff.mp (hγY (Nat.le_succ u) huM)).2
        push_cast at h; linarith
      have hd_f : dist (β (φ u)) (β (φ (u + 1))) ≤ 2 * H + cY + 1 := by
        linarith [dist_triangle4 (β (φ u)) (γY u) (γY (u + 1)) (β (φ (u + 1))),
          hφ_dist u huM.le, hφ_dist (u + 1) huM, dist_comm (β (φ u)) (γY u)]
      have hjump_inv := (hβ (hlo_u.trans hhi_u.le) (hφN (u + 1) huM)).1
      have hmul := mul_le_mul_of_nonneg_left
        (show L⁻¹ * ((φ (u + 1) : ℝ) - (φ u : ℝ)) ≤ 2 * H + cY + C' + 1 by linarith) hLpos.le
      rw [mul_inv_cancel_left₀ hLpos.ne'] at hmul
      have hs_diff : (sX : ℝ) - (φ u : ℝ) ≤ J := by
        have hltR : (sX : ℝ) ≤ (φ (u + 1) : ℝ) := Nat.cast_le.mpr hhi_u.le
        dsimp only [J]; linarith
      have hd1 : dist (β (φ u)) (β sX) ≤ L * J + C' := by
        have h2 := (hβ hlo_u hsX_le).2
        have hlemul : L * ((sX : ℝ) - (φ u : ℝ)) ≤ L * J :=
          mul_le_mul_of_nonneg_left hs_diff hLpos.le
        linarith
      refine ⟨u, huM.le, ?_⟩
      have htri := dist_triangle (β sX) (β (φ u)) (γY u)
      have hdu := hφ_dist u huM.le
      rw [dist_comm (γY u) (β (φ u))] at hdu
      rw [dist_comm (β (φ u)) (β sX)] at hd1
      dsimp only [H']
      linarith

/-- Quantitative upper bound on image Gromov products under any $(L, C)$-quasi-isometric embedding
between roughly geodesic Gromov hyperbolic spaces: there exists $B \ge 0$ such that
$(f(a) \mid f(b))_{o_Y} \le L \cdot (a \mid b)_{o_X} + B$ for all $a, b \in X$. -/
theorem IsQuasiIsometricEmbedding.exists_gromovProduct_linear_upper_bound_at
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    [Metric.IsRoughlyGeodesic X] [Metric.IsRoughlyGeodesic Y]
    {L C : ℝ} {f : X → Y} (hf : Metric.IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : X,
      Metric.gromovProduct oY (f a) (f b) ≤ L * Metric.gromovProduct oX a b + B := by
  obtain ⟨cX, hcX⟩ := Metric.IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := X)
  obtain ⟨cY, hcY⟩ := Metric.IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := Y)
  obtain ⟨δX, hδX⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨δY, hδY⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := Y)
  have hcX0 : 0 ≤ cX := hcX.1
  have hcY0 : 0 ≤ cY := hcY.1
  have hδX0 : 0 ≤ δX := hδX.nonneg
  have hL : 1 ≤ L := hf.one_le
  have hLpos : 0 < L := hf.pos
  have hC : 0 ≤ C := hf.nonneg
  let C' : ℝ := L * cX + C
  have hC' : 0 ≤ C' := by positivity
  obtain ⟨H, hH, hmorse⟩ := hδY.exists_morse_bound hcY0 hL hC'
  let H' : ℝ := H + L * (L * (2 * H + cY + C' + 1)) + C'
  have hH' : 0 ≤ H' := by positivity
  let KX : ℝ := 8 * δX + 23 * cX + 1
  have hKX : 0 ≤ KX := by positivity
  let B : ℝ := L * KX + C + dist oY (f oX) + H' + (3 / 2) * cY
  refine ⟨B, by positivity, fun a b ↦ ?_⟩
  obtain ⟨Nab, σ, hσ0, hσN, hσ⟩ := hcX.2 a b
  obtain ⟨sX, hsX_le, hdist_oX_sX⟩ :=
    exists_roughGeodesic_point_dist_le_gromovProduct hcX hδX oX a b hσ0 hσN hσ
  obtain ⟨Mab, γY, hγY0, hγYM, hγY⟩ := hcY.2 (f a) (f b)
  have hfσ : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nab →
      L⁻¹ * ((j : ℝ) - (i : ℝ)) - C' ≤ dist (f (σ i)) (f (σ j)) ∧
        dist (f (σ i)) (f (σ j)) ≤ L * ((j : ℝ) - (i : ℝ)) + C' := fun i j hij hjN ↦ by
    obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp (hσ hij hjN)
    have hinv_c : L⁻¹ * cX ≤ L * cX :=
      mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hL).trans hL) hcX0
    have hmul_lo := mul_le_mul_of_nonneg_left
      (show (j : ℝ) - (i : ℝ) - cX ≤ dist (σ i) (σ j) by linarith) (inv_nonneg.mpr hLpos.le)
    have hmul_hi := mul_le_mul_of_nonneg_left
      (show dist (σ i) (σ j) ≤ (j : ℝ) - (i : ℝ) + cX by linarith) hLpos.le
    exact ⟨by dsimp only [C']; linarith [hf.le_dist (σ i) (σ j)],
      by dsimp only [C']; linarith [hf.dist_le (σ i) (σ j)]⟩
  obtain ⟨tY, htY, hd_tY⟩ := exists_reverse_morse_step hL hC' hcY0 hH
    (hγY0.trans (congrArg f hσ0.symm)) (hγYM.trans (congrArg f hσN.symm)) hγY hfσ
    (hmorse Mab Nab γY (f ∘ σ) (hγY0.trans (congrArg f hσ0.symm))
      (hγYM.trans (congrArg f hσN.symm)) hγY hfσ) hsX_le
  have hgp_Y : Metric.gromovProduct oY (f a) (f b) ≤ dist oY (γY tY) + (3 / 2) * cY := by
    have h1 := (abs_sub_le_iff.mp (hγY (Nat.zero_le tY) htY)).2
    have h2 := (abs_sub_le_iff.mp (hγY htY le_rfl)).2
    have h3 := (abs_sub_le_iff.mp (hγY (Nat.zero_le Mab) le_rfl)).1
    rw [hγY0, Nat.cast_zero, sub_zero] at h1 h3
    rw [hγYM] at h2 h3
    linarith [Metric.gromovProduct_eq oY (f a) (f b),
      dist_triangle oY (γY tY) (f a), dist_triangle oY (γY tY) (f b),
      dist_comm (γY tY) (f a)]
  have hd_foX_fsX : dist (f oX) (f (σ sX)) ≤ L * (Metric.gromovProduct oX a b + KX) + C := by
    have h := hf.dist_le oX (σ sX)
    have hm := mul_le_mul_of_nonneg_left hdist_oX_sX hLpos.le
    dsimp only [KX]; linarith
  have hd_oY_tY : dist oY (γY tY) ≤
      dist oY (f oX) + (L * (Metric.gromovProduct oX a b + KX) + C) + H' := by
    dsimp only [H']
    linarith [dist_triangle4 oY (f oX) (f (σ sX)) (γY tY)]
  dsimp only [B]
  linarith

/-- Every quasi-isometric embedding between roughly geodesic Gromov hyperbolic spaces induces an
injective map on sequential Gromov boundaries. -/
theorem gromovBoundaryMap_injective
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    [Metric.IsRoughlyGeodesic X] [Metric.IsRoughlyGeodesic Y]
    {L C : ℝ} {f : X → Y} (hf : Metric.IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) :
    Function.Injective (Metric.gromovBoundaryMap hf oX oY) := by
  obtain ⟨B, _, hbd⟩ := hf.exists_gromovProduct_linear_upper_bound_at oX oY
  have hLpos : 0 < L := hf.pos
  intro ξ η hξη
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep
  obtain ⟨v, hv, rfl⟩ := η.exists_rep
  rw [Metric.gromovBoundaryMap_mk, Metric.gromovBoundaryMap_mk,
    Metric.GromovBoundary.mk_eq_mk_iff] at hξη
  rw [Metric.GromovBoundary.mk_eq_mk_iff]
  intro M
  obtain ⟨N, hN⟩ := hξη (L * M + B)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 : L * M + B ≤ Metric.gromovProduct oY (f (u m)) (f (v n)) := hN m hm n hn
  have h2 := hbd (u m) (v n)
  have h3 : L * M ≤ L * Metric.gromovProduct oX (u m) (v n) := by linarith
  exact le_of_mul_le_mul_left h3 hLpos

/-- Every quasi-isometric embedding between roughly geodesic Gromov hyperbolic spaces induces a
topological embedding on sequential Gromov boundaries. -/
theorem isEmbedding_gromovBoundaryMap
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    [Metric.IsRoughlyGeodesic X] [Metric.IsRoughlyGeodesic Y]
    {L C : ℝ} {f : X → Y} (hf : Metric.IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) :
    Topology.IsEmbedding (Metric.gromovBoundaryMap hf oX oY) := by
  rw [Topology.isEmbedding_iff, Topology.isInducing_iff_nhds]
  refine ⟨fun ξ ↦ le_antisymm ?_ ?_, gromovBoundaryMap_injective hf oX oY⟩
  · exact Filter.tendsto_iff_comap.mp
      ((Metric.continuous_gromovBoundaryMap hf oX oY).tendsto ξ)
  · change Tendsto id (Filter.comap (Metric.gromovBoundaryMap hf oX oY)
      (𝓝 (Metric.gromovBoundaryMap hf oX oY ξ))) (𝓝 ξ)
    rw [Metric.tendsto_gromovBoundary_iff, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro r
    obtain ⟨δY, hδY⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := Y)
    obtain ⟨B, hB, hbd⟩ := hf.exists_gromovProduct_linear_upper_bound_at oX oY
    have hLpos : 0 < L := hf.pos
    have hδY0 : 0 ≤ δY := hδY.nonneg
    have hr0 : (0 : ℝ) ≤ r := NNReal.coe_nonneg r
    let M : ℝ := L * ((r : ℝ) + 1) + B + 2 * δY + 1
    have hM0 : 0 ≤ M := by positivity
    let Mnn : NNReal := ⟨M, hM0⟩
    have htendY : Tendsto (fun η ↦ Metric.boundaryGromovProduct oY
          (Metric.gromovBoundaryMap hf oX oY η) (Metric.gromovBoundaryMap hf oX oY ξ))
        (Filter.comap (Metric.gromovBoundaryMap hf oX oY)
          (𝓝 (Metric.gromovBoundaryMap hf oX oY ξ))) (𝓝 ⊤) :=
      Metric.tendsto_gromovBoundary_iff.mp Filter.tendsto_comap
    filter_upwards [(ENNReal.tendsto_nhds_top_iff_nnreal.mp htendY) Mnn] with η hη
    obtain ⟨u, hu, rfl⟩ := η.exists_rep
    obtain ⟨v, hv, rfl⟩ := ξ.exists_rep
    simp only [Metric.gromovBoundaryMap_mk] at hη
    have hη' : ENNReal.ofReal M ≤ Metric.boundaryGromovProduct oY
        (Metric.GromovBoundary.mk (f ∘ u) (hf.isGromovSeq_comp oX oY hu))
        (Metric.GromovBoundary.mk (f ∘ v) (hf.isGromovSeq_comp oX oY hv)) := by
      change ENNReal.ofReal (Mnn : ℝ) ≤ _; rw [ENNReal.ofReal_coe_nnreal]; exact hη.le
    have hlow := Metric.boundaryGromovProduct_le_seqPairLiminf_add hδY
      (hf.isGromovSeq_comp oX oY hu) (hf.isGromovSeq_comp oX oY hv)
    have hLr_nn : 0 ≤ L * ((r : ℝ) + 1) := mul_nonneg hLpos.le (by linarith)
    have hM2_pos : 0 < M - 2 * δY := by dsimp only [M]; linarith
    have hle_lim : ENNReal.ofReal (M - 2 * δY) ≤ Metric.seqPairLiminf oY (f ∘ u) (f ∘ v) := by
      refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (2 * δY))
        ENNReal.ofReal_ne_top).mp ?_
      rw [← ENNReal.ofReal_add hM2_pos.le (by linarith), sub_add_cancel]
      exact hη'.trans hlow
    have hlt_lim : ENNReal.ofReal (M - 2 * δY - 1) <
        Metric.seqPairLiminf oY (f ∘ u) (f ∘ v) := by
      refine lt_of_lt_of_le ?_ hle_lim
      rw [ENNReal.ofReal_lt_ofReal_iff hM2_pos]
      linarith
    obtain ⟨N, hN⟩ := Metric.exists_nat_of_lt_seqPairLiminf hlt_lim
    have hlimX : ENNReal.ofReal ((r : ℝ) + 1) ≤ Metric.seqPairLiminf oX u v := by
      refine Metric.le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn : M - 2 * δY - 1 ≤ Metric.gromovProduct oY (f (u m)) (f (v n)) := by
        by_contra hlt'
        exact (hN m hm n hn).not_ge (ENNReal.ofReal_le_ofReal (lt_of_not_ge hlt').le)
      have hup := hbd (u m) (v n)
      have hLr : L * ((r : ℝ) + 1) ≤ L * Metric.gromovProduct oX (u m) (v n) := by
        dsimp only [M] at hmn; linarith
      exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left hLr hLpos)
    have hboundX : ENNReal.ofReal ((r : ℝ) + 1) ≤
        Metric.boundaryGromovProduct oX (Metric.GromovBoundary.mk u hu)
          (Metric.GromovBoundary.mk v hv) :=
      hlimX.trans (Metric.seqPairLiminf_le_boundaryGromovProduct hu hv)
    refine lt_of_lt_of_le ?_ hboundX
    rw [← ENNReal.ofReal_coe_nnreal (p := r)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

/-- Every quasi-isometric embedding from a proper roughly geodesic Gromov hyperbolic space
(satisfying `IsRoughlyGeodesicFrom oX`) into a roughly geodesic Gromov hyperbolic space induces a
closed topological embedding on sequential Gromov boundaries. -/
theorem isClosedEmbedding_gromovBoundaryMap
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [ProperSpace X] [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    [Metric.IsRoughlyGeodesic X] [Metric.IsRoughlyGeodesic Y]
    {L C : ℝ} {f : X → Y} (hf : Metric.IsQuasiIsometricEmbedding L C f)
    (oX : X) [Metric.IsRoughlyGeodesicFrom oX] (oY : Y) :
    Topology.IsClosedEmbedding (Metric.gromovBoundaryMap hf oX oY) := by
  have _ : CompactSpace (Metric.GromovCompactification oX) :=
    Metric.compactSpace_gromovCompactification oX
  have _ : CompactSpace (Metric.GromovBoundary oX) :=
    (Metric.isClosedEmbedding_inr oX).compactSpace
  exact (Metric.continuous_gromovBoundaryMap hf oX oY).isClosedEmbedding
    (gromovBoundaryMap_injective hf oX oY)

end Metric

namespace Subgroup

section WordQuasiconvex

variable {G : Type*} [Group G]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Induced boundary map `∂_∞(H, d_T) → ∂_∞(G, d_S)` for a quasi-isometrically embedded subgroup
$H \le G$ in a word-hyperbolic group. -/
noncomputable abbrev gromovBoundaryEmbeddingOfQIE {H : Subgroup G}
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    {T : Set H} (hT : Group.IsFiniteSymmGenSet T)
    (hG : TauCeti.IsWordHyperbolicGroup G) {L C : ℝ}
    (hqie : @Metric.IsQuasiIsometricEmbedding H G hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L C Subtype.val)
    (oH : H) (oG : G) :
    let mH := hT.wordMetricSpace.toPseudoMetricSpace
    let mG := hS.wordMetricSpace.toPseudoMetricSpace
    let hhypG := hG.isGromovHyperbolic hS
    let hhypH := @Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic H G
      mH mG hT.isRoughlyGeodesic hS.isRoughlyGeodesic hhypG L C Subtype.val hqie
    @Metric.GromovBoundary H mH oH hhypH → @Metric.GromovBoundary G mG oG hhypG :=
  @Metric.gromovBoundaryMap H G hT.wordMetricSpace.toPseudoMetricSpace
    hS.wordMetricSpace.toPseudoMetricSpace
    (@Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic H G
      hT.wordMetricSpace.toPseudoMetricSpace hS.wordMetricSpace.toPseudoMetricSpace
      hT.isRoughlyGeodesic hS.isRoughlyGeodesic (hG.isGromovHyperbolic hS) L C Subtype.val hqie)
    (hG.isGromovHyperbolic hS) hT.isRoughlyGeodesic hS.isRoughlyGeodesic
    L C Subtype.val hqie oH oG

/-- Evaluation of `Subgroup.gromovBoundaryEmbeddingOfQIE` on a `Metric.GromovBoundary.mk`
representative. -/
theorem gromovBoundaryEmbeddingOfQIE_mk {H : Subgroup G}
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    {T : Set H} (hT : Group.IsFiniteSymmGenSet T)
    (hG : TauCeti.IsWordHyperbolicGroup G) {L C : ℝ}
    (hqie : @Metric.IsQuasiIsometricEmbedding H G hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L C Subtype.val)
    (oH : H) (oG : G) {u : ℕ → H}
    (hu : @Metric.IsGromovSeq H hT.wordMetricSpace.toPseudoMetricSpace oH u)
    (hu' : @Metric.IsGromovSeq G hS.wordMetricSpace.toPseudoMetricSpace oG
      (fun n ↦ (u n : G))) :
    let mH := hT.wordMetricSpace.toPseudoMetricSpace
    let mG := hS.wordMetricSpace.toPseudoMetricSpace
    let hhypG := hG.isGromovHyperbolic hS
    let hhypH := @Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic H G
      mH mG hT.isRoughlyGeodesic hS.isRoughlyGeodesic hhypG L C Subtype.val hqie
    gromovBoundaryEmbeddingOfQIE hS hT hG hqie oH oG
        (@Metric.GromovBoundary.mk H mH hhypH oH u hu) =
      @Metric.GromovBoundary.mk G mG hhypG oG (fun n ↦ (u n : G)) hu' := rfl

/-- `Subgroup.gromovBoundaryEmbeddingOfQIE` is a topological embedding
`∂_∞(H, d_T) ↪ ∂_∞(G, d_S)`. -/
theorem isEmbedding_gromovBoundaryEmbeddingOfQIE {H : Subgroup G}
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    {T : Set H} (hT : Group.IsFiniteSymmGenSet T)
    (hG : TauCeti.IsWordHyperbolicGroup G) {L C : ℝ}
    (hqie : @Metric.IsQuasiIsometricEmbedding H G hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L C Subtype.val)
    (oH : H) (oG : G) :
    let mH := hT.wordMetricSpace.toPseudoMetricSpace
    let mG := hS.wordMetricSpace.toPseudoMetricSpace
    let hhypG := hG.isGromovHyperbolic hS
    let hhypH := @Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic H G
      mH mG hT.isRoughlyGeodesic hS.isRoughlyGeodesic hhypG L C Subtype.val hqie
    @Topology.IsEmbedding
      (@Metric.GromovBoundary H mH oH hhypH) (@Metric.GromovBoundary G mG oG hhypG)
      (@Metric.instTopologicalSpaceGromovBoundary H mH hhypH oH)
      (@Metric.instTopologicalSpaceGromovBoundary G mG hhypG oG)
      (gromovBoundaryEmbeddingOfQIE hS hT hG hqie oH oG) :=
  @Metric.isEmbedding_gromovBoundaryMap H G
    hT.wordMetricSpace.toPseudoMetricSpace hS.wordMetricSpace.toPseudoMetricSpace
    (@Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic H G
      hT.wordMetricSpace.toPseudoMetricSpace hS.wordMetricSpace.toPseudoMetricSpace
      hT.isRoughlyGeodesic hS.isRoughlyGeodesic (hG.isGromovHyperbolic hS) L C Subtype.val hqie)
    (hG.isGromovHyperbolic hS) hT.isRoughlyGeodesic hS.isRoughlyGeodesic L C Subtype.val hqie oH oG

private theorem isClosedEmbedding_and_range_hom {K : Type*} [Group K]
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    {T : Set K} (hT : Group.IsFiniteSymmGenSet T)
    (hG : TauCeti.IsWordHyperbolicGroup G) (φ : K →* G)
    {L C : ℝ}
    (hqie : @Metric.IsQuasiIsometricEmbedding K G hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L C φ)
    (oK : K) (oG : G) :
    let mK := hT.wordMetricSpace.toPseudoMetricSpace
    let mG := hS.wordMetricSpace.toPseudoMetricSpace
    let hhypG := hG.isGromovHyperbolic hS
    let hhypK := @Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic K G
      mK mG hT.isRoughlyGeodesic hS.isRoughlyGeodesic hhypG L C φ hqie
    let actKG : MulAction K G := MulAction.compHom G φ
    let bmap := @Metric.gromovBoundaryMap K G mK mG hhypK hhypG
      hT.isRoughlyGeodesic hS.isRoughlyGeodesic L C φ hqie oK oG
    @Topology.IsClosedEmbedding
      (@Metric.GromovBoundary K mK oK hhypK) (@Metric.GromovBoundary G mG oG hhypG)
      (@Metric.instTopologicalSpaceGromovBoundary K mK hhypK oK)
      (@Metric.instTopologicalSpaceGromovBoundary G mG hhypG oG) bmap ∧
    Set.range bmap = @MulAction.limitSet K G _ mG actKG hhypG oG := by
  let _ : MetricSpace K := hT.wordMetricSpace
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have _ : Metric.IsRoughlyGeodesic K := hT.isRoughlyGeodesic
  have _ : Metric.IsRoughlyGeodesic G := hS.isRoughlyGeodesic
  let _ : Metric.IsGromovHyperbolic K :=
    Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic hqie
  have _ : ProperSpace K := hT.properSpace_wordMetricSpace
  have _ : Metric.IsRoughlyGeodesicFrom oK := hT.isRoughlyGeodesicFrom oK
  let _ : MulAction K G := MulAction.compHom G φ
  refine ⟨Metric.isClosedEmbedding_gromovBoundaryMap hqie oK oG, ?_⟩
  obtain ⟨B, _, hbd_up⟩ := hqie.exists_gromovProduct_linear_upper_bound_at oK oG
  have hLpos : 0 < L := hqie.pos
  ext ξ
  rw [Set.mem_range, MulAction.mem_limitSet_iff_exists_seq]
  constructor
  · rintro ⟨η, rfl⟩
    obtain ⟨u, hu, rfl⟩ := η.exists_rep
    have hu_G : Metric.IsGromovSeq oG (fun n ↦ φ (u n)) := hqie.isGromovSeq_comp oK oG hu
    have heq_seq : Metric.GromovSeqEquiv oG (fun n ↦ u n • oG) (fun n ↦ φ (u n)) := by
      intro M
      obtain ⟨N, hN⟩ := hu_G (M + dist (1 : G) oG)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd : dist (φ (u m)) (u m • oG) = dist (1 : G) oG := by
        change (Group.cayleyWordDist S (φ (u m)) (φ (u m) * oG) : ℝ) =
          (Group.cayleyWordDist S 1 oG : ℝ)
        rw [Group.cayleyWordDist_def, Group.cayleyWordDist_def, inv_mul_cancel_left,
          inv_one, one_mul]
      have hsub := Metric.gromovProduct_sub_le_dist oG (φ (u m)) (u m • oG) (φ (u n))
      rw [hd] at hsub
      have hNm := hN m hm n hn
      dsimp only at hNm
      linarith
    have hmk : Metric.GromovBoundary.mk (fun n ↦ u n • oG) heq_seq.isGromovSeq_left =
        Metric.gromovBoundaryMap hqie oK oG (Metric.GromovBoundary.mk u hu) :=
      (Metric.GromovBoundary.mk_eq_mk_iff heq_seq.isGromovSeq_left hu_G).mpr heq_seq
    exact ⟨u, Metric.tendsto_inl_inr_iff.mpr ⟨heq_seq.isGromovSeq_left, hmk⟩⟩
  · rintro ⟨u, hu_tend⟩
    obtain ⟨hu_orb, hmk_orb⟩ := Metric.tendsto_inl_inr_iff.mp hu_tend
    have heq_G : Metric.GromovSeqEquiv oG (fun n ↦ φ (u n)) (fun n ↦ u n • oG) := by
      intro M
      obtain ⟨N, hN⟩ := hu_orb (M + dist (1 : G) oG)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd : dist (u m • oG) (φ (u m)) = dist (1 : G) oG := by
        rw [dist_comm]
        change (Group.cayleyWordDist S (φ (u m)) (φ (u m) * oG) : ℝ) =
          (Group.cayleyWordDist S 1 oG : ℝ)
        rw [Group.cayleyWordDist_def, Group.cayleyWordDist_def, inv_mul_cancel_left,
          inv_one, one_mul]
      have hsub := Metric.gromovProduct_sub_le_dist oG (u m • oG) (φ (u m)) (u n • oG)
      rw [hd] at hsub
      have hNm := hN m hm n hn
      dsimp only at hNm
      linarith
    have hu_G : Metric.IsGromovSeq oG (fun n ↦ φ (u n)) := heq_G.isGromovSeq_left
    have hu_K : Metric.IsGromovSeq oK u := fun M ↦ by
      obtain ⟨N, hN⟩ := hu_G (L * M + B)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hN m hm n hn
      have h2 := hbd_up (u m) (u n)
      exact le_of_mul_le_mul_left (show L * M ≤ L * Metric.gromovProduct oK (u m) (u n) by
        linarith) hLpos
    refine ⟨Metric.GromovBoundary.mk u hu_K, ?_⟩
    change Metric.GromovBoundary.mk (fun n ↦ φ (u n)) (hqie.isGromovSeq_comp oK oG hu_K) = ξ
    rw [← hmk_orb, Metric.GromovBoundary.mk_eq_mk_iff]
    exact heq_G

/-- Injectivity of `Subgroup.gromovBoundaryEmbeddingOfQIE`. -/
theorem gromovBoundaryEmbeddingOfQIE_injective {H : Subgroup G}
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    {T : Set H} (hT : Group.IsFiniteSymmGenSet T)
    (hG : TauCeti.IsWordHyperbolicGroup G) {L C : ℝ}
    (hqie : @Metric.IsQuasiIsometricEmbedding H G hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L C Subtype.val)
    (oH : H) (oG : G) :
    Function.Injective (gromovBoundaryEmbeddingOfQIE hS hT hG hqie oH oG) :=
  @Metric.gromovBoundaryMap_injective H G
    hT.wordMetricSpace.toPseudoMetricSpace hS.wordMetricSpace.toPseudoMetricSpace
    (@Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic H G
      hT.wordMetricSpace.toPseudoMetricSpace hS.wordMetricSpace.toPseudoMetricSpace
      hT.isRoughlyGeodesic hS.isRoughlyGeodesic (hG.isGromovHyperbolic hS) L C Subtype.val hqie)
    (hG.isGromovHyperbolic hS) hT.isRoughlyGeodesic hS.isRoughlyGeodesic L C Subtype.val hqie oH oG

/-- `Subgroup.gromovBoundaryEmbeddingOfQIE` is a closed topological embedding
`∂_∞(H, d_T) ↪ ∂_∞(G, d_S)` whose image equals the orbital limit set $\Lambda(H) \subseteq
\partial_\infty(G, d_S)$. -/
theorem isClosedEmbedding_and_range_gromovBoundaryEmbeddingOfQIE {H : Subgroup G}
    {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    {T : Set H} (hT : Group.IsFiniteSymmGenSet T)
    (hG : TauCeti.IsWordHyperbolicGroup G) {L C : ℝ}
    (hqie : @Metric.IsQuasiIsometricEmbedding H G hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L C Subtype.val)
    (oH : H) (oG : G) :
    let actHG : MulAction H G := MulAction.compHom G H.subtype
    let mH := hT.wordMetricSpace.toPseudoMetricSpace
    let mG := hS.wordMetricSpace.toPseudoMetricSpace
    let hhypG := hG.isGromovHyperbolic hS
    let hhypH := @Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic H G
      mH mG hT.isRoughlyGeodesic hS.isRoughlyGeodesic hhypG L C Subtype.val hqie
    @Topology.IsClosedEmbedding
      (@Metric.GromovBoundary H mH oH hhypH) (@Metric.GromovBoundary G mG oG hhypG)
      (@Metric.instTopologicalSpaceGromovBoundary H mH hhypH oH)
      (@Metric.instTopologicalSpaceGromovBoundary G mG hhypG oG)
      (gromovBoundaryEmbeddingOfQIE hS hT hG hqie oH oG) ∧
    Set.range (gromovBoundaryEmbeddingOfQIE hS hT hG hqie oH oG) =
      @MulAction.limitSet H G _ mG actHG hhypG oG :=
  isClosedEmbedding_and_range_hom hS hT hG H.subtype hqie oH oG

end WordQuasiconvex

end Subgroup
