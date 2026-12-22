module

public import PaperLib.Analysis.Complex.Fuchsian.LimitSet
public import PaperLib.Topology.SurfaceMappingClass.BoundaryHalfPlanes
public import PaperLib.Topology.SurfaceMappingClass.TeichmullerInvariants
public import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane

import PaperLib.Analysis.Complex.Fuchsian.NonElementary
import PaperLib.Geometry.Hyperbolic.CollarInequality
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCollar
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.FromTo

/-!
# Complementary Regions of Simple Geodesics, Boundary Edges, and Adjacent Regions

This module develops the hyperbolic geometry of complementary regions of lifts of a simple closed
geodesic, region stabilizers, boundary edges, and adjacent regions on `ℍ`, proved entirely under
standard Lean axioms:

1. **Complementary regions and stabilizers**:
   * `liftAxesSet`, `complementaryRegion`, `regionStabilizer`, `isOpen_compl_liftAxesSet`,
     `isOpen_complementaryRegion`, `isConnected_complementaryRegion`, `smul_complementaryRegion`,
     `regionStabilizer_smul`, `complementaryRegion_eq_of_mem`,
     `closure_complementaryRegion_inter_compl`.
2. **Boundary edges and adjacent regions**:
   * `IsBoundaryEdge` (`exists_isBoundaryEdge_of_complementaryRegion`, `.collar_subset`,
     `.range_subset_closure`, `.edgeStabilizer_eq_twistShear`,
     `.edgeStabilizer_mem_regionStabilizer`, `.disjoint_closure_boundaryRightHalfPlane_of_ne`).
   * `adjacentRegion` (`adjacentRegion_subset_rightHalfPlane`, `disjoint_adjacentRegion`,
     `isConnected_adjacentRegion`, `isBoundaryEdge_adjacentRegion`).

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric MulAction OnePoint Real Set Subgroup TauCeti TauCeti.SurfaceGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real Topology

namespace Fuchsian

open PaperLib.Fuchsian

namespace TeichmullerSpace

section ComplementaryRegions

/-- Union of all lifts in `ℍ` of the closed geodesic for `a` under `r`. -/
def liftAxesSet {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) : Set ℍ := by
  classical
  exact if ha : a ≠ 1 then
    ⋃ c : Orientable g 0,
      (r.val c) • Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha)))
  else ∅

/-- Definitional unfolding of `liftAxesSet`. -/
theorem liftAxesSet_def {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) :
    liftAxesSet r a = by
      classical
      exact if ha : a ≠ 1 then
        ⋃ c : Orientable g 0,
          (r.val c) • Set.range (geodesicLine (hyperbolicAxis
              (r.property.isHyperbolic_of_ne_one ha)))
      else ∅ := by rfl

/-- Membership characterization for `liftAxesSet`. -/
@[simp, grind =]
theorem mem_liftAxesSet_iff {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} {z : ℍ} :
    z ∈ liftAxesSet r a ↔
      ∃ (ha : a ≠ 1) (c : Orientable g 0),
        z ∈ (r.val c) • Set.range (geodesicLine
          (hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha))) := by
  rw [liftAxesSet_def]; split_ifs with ha
  · simp [ha]
  · simp [ha]

/-- `liftAxesSet r a` is invariant under the deck group `r.1`. -/
theorem smul_liftAxesSet_eq {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a γ : Orientable g 0) : r.val γ • liftAxesSet r a = liftAxesSet r a := by
  ext z; rw [Set.mem_smul_set_iff_inv_smul_mem, mem_liftAxesSet_iff, mem_liftAxesSet_iff]
  constructor
  · rintro ⟨ha, c, hc⟩
    refine ⟨ha, γ * c, ?_⟩
    have hc' := Set.smul_mem_smul_set (a := r.val γ) hc
    simpa [map_mul, mul_smul, smul_inv_smul] using hc'
  · rintro ⟨ha, c, hc⟩
    refine ⟨ha, γ⁻¹ * c, ?_⟩
    have hc' := Set.smul_mem_smul_set (a := (r.val γ)⁻¹) hc
    simpa [map_mul, map_inv, mul_smul] using hc'

/-- Complementary region (connected component of `(liftAxesSet r a)ᶜ`) containing `x₀`. -/
def complementaryRegion {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (x₀ : ℍ) : Set ℍ :=
  connectedComponentIn (liftAxesSet r a)ᶜ x₀

/-- Definitional unfolding of `complementaryRegion`. -/
theorem complementaryRegion_def {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (x₀ : ℍ) :
    complementaryRegion r a x₀ = connectedComponentIn (liftAxesSet r a)ᶜ x₀ := by rfl

/-- Every complementary region is disjoint from `liftAxesSet r a`. -/
theorem complementaryRegion_subset_compl {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (x₀ : ℍ) :
    complementaryRegion r a x₀ ⊆ (liftAxesSet r a)ᶜ := by
  rw [complementaryRegion_def]; exact connectedComponentIn_subset _ _

/-- `x₀` belongs to `complementaryRegion r a x₀` whenever `x₀ ∉ liftAxesSet r a`. -/
theorem mem_complementaryRegion_self {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) :
    x₀ ∈ complementaryRegion r a x₀ := by
  rw [complementaryRegion_def]; exact mem_connectedComponentIn hx₀

/-- Stabilizer subgroup of a region `P ⊆ ℍ` inside the image `r.1.range`. -/
def regionStabilizer {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (P : Set ℍ) : Subgroup PSL(2, ℝ) where
  carrier := {γ : PSL(2, ℝ) | γ ∈ r.val.range ∧ γ • P = P}
  mul_mem' := fun ⟨h1m, h1p⟩ ⟨h2m, h2p⟩ ↦ ⟨r.val.range.mul_mem h1m h2m, by rw [mul_smul, h2p, h1p]⟩
  one_mem' := ⟨r.val.range.one_mem, one_smul _ _⟩
  inv_mem' := fun ⟨hm, hp⟩ ↦ ⟨r.val.range.inv_mem hm, by rw [inv_smul_eq_iff, hp]⟩

/-- Membership characterization for `regionStabilizer`. -/
@[simp, grind =]
theorem mem_regionStabilizer_iff {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {P : Set ℍ} {γ : PSL(2, ℝ)} :
    γ ∈ regionStabilizer r P ↔ γ ∈ r.val.range ∧ γ • P = P := Iff.rfl

/-- `regionStabilizer r P` is a subgroup of `r.1.range`. -/
theorem regionStabilizer_le {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (P : Set ℍ) : regionStabilizer r P ≤ r.val.range := fun _ h ↦ h.1

private lemma rep_torsionFree {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }) :
    ∀ u ∈ r.val.range, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1 := by
  rintro u ⟨a, rfl⟩ n hn hpow; by_cases ha : a = 1
  · subst ha; simp
  · exact absurd (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
      (TauCeti.UpperHalfPlane.not_isOfFinOrder_of_isHyperbolic
          (r.property.isHyperbolic_of_ne_one ha))

private lemma isClosed_range_geodesicLine (h : PSL(2, ℝ)) :
    IsClosed (Set.range (geodesicLine h)) :=
  (isometry_geodesicLine h).isClosedEmbedding.isClosed_range

private lemma isClosed_smul_range_geodesicLine (γ h : PSL(2, ℝ)) :
    IsClosed (γ • Set.range (geodesicLine h)) := by
  rw [smul_range_geodesicLine]; exact isClosed_range_geodesicLine _

private lemma collarRadius_pos {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : a ≠ 1) :
    0 < Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2)) :=
  Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (lengthFn_pos (mk r) ha))))

private lemma collar_disjoint_translate {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) (h_e δ : PSL(2, ℝ))
    (h_e_lift : ∃ c : Orientable g 0, Set.range (geodesicLine h_e) =
      (r.val c) • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha.ne_one))))
    (hδ : δ ∈ r.val.range)
    (hne : δ • Set.range (geodesicLine h_e) ≠ Set.range (geodesicLine h_e)) :
    let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
    let C : Set ℍ := {z : ℍ | ∃ p ∈ Set.range (geodesicLine h_e), dist z p < w}
    Disjoint (δ • C) C := by
  intro w C
  obtain ⟨c, hc⟩ := h_e_lift
  have ha1 := ha.ne_one
  have hrc : r.val (c * a * c⁻¹) ∈ r.val.range := ⟨_, rfl⟩
  have hcac : c * a * c⁻¹ ≠ 1 := fun h ↦ ha1 (by
    simpa [mul_assoc] using congrArg (fun x ↦ c⁻¹ * x * c) h)
  have hhyp := r.property.isHyperbolic_of_ne_one hcac
  have hsimple : UpperHalfPlane.IsSimpleAxis r.val.range hhyp := by
    have hs := ((isSimpleElt_iff_simpleAxis_rep r (c * a * c⁻¹)).mp
      ((isSimpleElt_conj hg c a).mpr ha)).2
    convert hs
  have hL : Set.range (geodesicLine (hyperbolicAxis hhyp)) = Set.range (geodesicLine h_e) := by
    rw [hc, ← range_geodesicLine_hyperbolicAxis_conj (r.val c)
        (r.property.isHyperbolic_of_ne_one ha1)]
    congr 3; simp [map_mul, map_inv]
  have hw_eq : w = Real.arsinh (1 / Real.sinh
      (Matrix.ProjectiveSpecialLinearGroup.translationLength (r.val (c * a * c⁻¹)) / 2)) := by
    dsimp [w]; rw [← lengthFn_mk_eq_pslTranslationLength r, lengthFn_conj]
  have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
  have hdisj := UpperHalfPlane.disjoint_collar_translate_of_isSimpleAxis r.val.range
    (rep_torsionFree r) hrc hhyp hsimple hδ (by rwa [hL])
  simpa only [← hw_eq, ← hL, w, C] using hdisj

/-- For every simple element `a`, the complement `(liftAxesSet r a)ᶜ` is open in `ℍ`. -/
theorem isOpen_compl_liftAxesSet {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) : IsOpen (liftAxesSet r a)ᶜ := by
  rw [isOpen_compl_iff, ← closure_subset_iff_isClosed]
  intro z₀ hz₀; by_contra hz₀_not
  have ha1 := ha.ne_one
  let h_a := hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha1)
  let L₀ := Set.range (geodesicLine h_a)
  let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
  have hw_pos : 0 < w := collarRadius_pos r ha1
  obtain ⟨z₁, hz₁_mem, hz₁_ball⟩ := Metric.mem_closure_iff.mp hz₀ (w / 2) (half_pos hw_pos)
  obtain ⟨_, c₁, p₁, hp₁, hzp₁⟩ := (mem_liftAxesSet_iff).mp hz₁_mem
  have hcl₁ : IsClosed ((r.val c₁) • L₀) := isClosed_smul_range_geodesicLine _ _
  have hnot₁ : z₀ ∉ (r.val c₁) • L₀ := fun h ↦ hz₀_not (mem_liftAxesSet_iff.mpr ⟨ha1, c₁, h⟩)
  obtain ⟨z₂, ⟨hz₂_ball, hz₂_not₁⟩, hz₂_mem⟩ := mem_closure_iff.mp hz₀
    (Metric.ball z₀ (w / 2) ∩ ((r.val c₁) • L₀)ᶜ)
    (Metric.isOpen_ball.inter hcl₁.isOpen_compl) ⟨Metric.mem_ball_self (half_pos hw_pos), hnot₁⟩
  obtain ⟨_, c₂, p₂, hp₂, hzp₂⟩ := (mem_liftAxesSet_iff).mp hz₂_mem
  have hne : (r.val (c₁⁻¹ * c₂)) • L₀ ≠ L₀ := fun heq ↦ hz₂_not₁ (by
    have hmem : (r.val c₂) • p₂ ∈ (r.val c₁) • L₀ := by
      have : (r.val (c₁⁻¹ * c₂)) • p₂ ∈ L₀ := heq ▸ Set.smul_mem_smul_set hp₂
      simpa [map_mul, map_inv, mul_smul] using Set.smul_mem_smul_set (a := r.val c₁) this
    have hz₂_eq : r.val c₂ • p₂ = z₂ := hzp₂
    rwa [hz₂_eq] at hmem)
  have hdisj := collar_disjoint_translate r ha h_a (r.val (c₁⁻¹ * c₂)) ⟨1, by simp [h_a]⟩ ⟨_, rfl⟩
    (by simpa [L₀] using hne)
  rw [Set.disjoint_left] at hdisj
  refine hdisj (a := (r.val c₁)⁻¹ • z₀) ?_ ?_
  · refine ⟨(r.val c₂)⁻¹ • z₀, ⟨p₂, hp₂, ?_⟩, ?_⟩
    · rw [← (isometry_smul ℍ (r.val c₂)).dist_eq ((r.val c₂)⁻¹ • z₀) p₂, smul_inv_smul,
        show r.val c₂ • p₂ = z₂ from hzp₂, dist_comm]
      exact (Metric.mem_ball.mp hz₂_ball).trans (half_lt_self hw_pos)
    · simp only [map_mul, map_inv, mul_smul, smul_inv_smul]
  · refine ⟨p₁, hp₁, ?_⟩
    rw [← (isometry_smul ℍ (r.val c₁)).dist_eq ((r.val c₁)⁻¹ • z₀) p₁, smul_inv_smul,
      show r.val c₁ • p₁ = z₁ from hzp₁]
    exact hz₁_ball.trans (half_lt_self hw_pos)

/-- For simple `a`, every complementary region `complementaryRegion r a x₀` is open in `ℍ`. -/
theorem isOpen_complementaryRegion {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) (x₀ : ℍ) :
    IsOpen (complementaryRegion r a x₀) := by
  rw [complementaryRegion_def]; exact (isOpen_compl_liftAxesSet r ha).connectedComponentIn

/-- For `x₀ ∉ liftAxesSet r a`, `complementaryRegion r a x₀` is connected. -/
theorem isConnected_complementaryRegion {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) :
    IsConnected (complementaryRegion r a x₀) :=
  ⟨⟨x₀, mem_complementaryRegion_self hx₀⟩, isPreconnected_connectedComponentIn⟩

/-- Equivariance of `complementaryRegion` under the deck group `r.1`. -/
theorem smul_complementaryRegion {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a γ : Orientable g 0) (x₀ : ℍ) :
    r.val γ • complementaryRegion r a x₀ = complementaryRegion r a (r.val γ • x₀) := by
  by_cases hx₀ : x₀ ∈ liftAxesSet r a
  · have hx₁ : r.val γ • x₀ ∈ liftAxesSet r a := by
      rw [← smul_liftAxesSet_eq r a γ]; exact Set.smul_mem_smul_set hx₀
    rw [complementaryRegion_def, complementaryRegion_def,
      connectedComponentIn_eq_empty (by simpa using hx₀),
      connectedComponentIn_eq_empty (by simpa using hx₁), Set.smul_set_empty]
  · have hx₁ : r.val γ • x₀ ∉ liftAxesSet r a := fun h ↦ hx₀ (by
      rw [← smul_liftAxesSet_eq r a γ, Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul] at h
      exact h)
    refine Set.Subset.antisymm ?_ ?_
    · have hconn : IsPreconnected (r.val γ • complementaryRegion r a x₀) :=
        ((isConnected_complementaryRegion r a hx₀).isPreconnected).image _
          (isometry_smul ℍ (r.val γ)).continuous.continuousOn
      have hsub : r.val γ • complementaryRegion r a x₀ ⊆ (liftAxesSet r a)ᶜ := by
        rintro _ ⟨z, hz, rfl⟩ hmem
        rw [← smul_liftAxesSet_eq r a γ, Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul] at hmem
        exact complementaryRegion_subset_compl r a x₀ hz hmem
      exact hconn.subset_connectedComponentIn ⟨x₀, mem_complementaryRegion_self hx₀, rfl⟩ hsub
    · have hconn : IsPreconnected ((r.val γ)⁻¹ • complementaryRegion r a (r.val γ • x₀)) :=
        ((isConnected_complementaryRegion r a hx₁).isPreconnected).image _
          (isometry_smul ℍ (r.val γ)⁻¹).continuous.continuousOn
      have hsub : (r.val γ)⁻¹ • complementaryRegion r a (r.val γ • x₀) ⊆ (liftAxesSet r a)ᶜ := by
        rintro _ ⟨z, hz, rfl⟩ hmem
        have hmem' : z ∈ liftAxesSet r a := by
          rw [← smul_liftAxesSet_eq r a γ, Set.mem_smul_set_iff_inv_smul_mem]
          exact hmem
        exact complementaryRegion_subset_compl r a _ hz hmem'
      have hs := hconn.subset_connectedComponentIn
        ⟨r.val γ • x₀, mem_complementaryRegion_self hx₁, inv_smul_smul _ _⟩ hsub
      rintro z hz; exact ⟨(r.val γ)⁻¹ • z, hs ⟨z, hz, rfl⟩, smul_inv_smul _ _⟩

private lemma notMem_liftAxesSet_collar {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {h_e : PSL(2, ℝ)}
    (h_e_lift : ∃ c : Orientable g 0, Set.range (geodesicLine h_e) =
      (r.val c) • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha.ne_one))))
    {t s : ℝ} (hs0 : s ≠ 0)
    (hsw : |s| < Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))) :
    fermiCoord h_e (t, s) ∉ liftAxesSet r a := by
  intro hz
  obtain ⟨_, c', p', hp', hzp⟩ := (mem_liftAxesSet_iff).mp hz
  obtain ⟨c, hc⟩ := h_e_lift
  let L₀ := Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha.ne_one)))
  by_cases heq : (r.val c') • L₀ = Set.range (geodesicLine h_e)
  · have hp_in : fermiCoord h_e (t, s) ∈ Set.range (geodesicLine h_e) := by
      rw [← hzp, ← heq]; exact Set.smul_mem_smul_set hp'
    have hinf := infDist_fermiCoord_range_geodesicLine h_e t s
    rw [Metric.infDist_zero_of_mem hp_in] at hinf
    exact hs0 (abs_eq_zero.mp hinf.symm)
  · have hne : (r.val (c' * c⁻¹)) • Set.range (geodesicLine h_e) ≠ Set.range
      (geodesicLine h_e) := by
      intro h; apply heq
      rw [hc, map_mul, map_inv, mul_smul, inv_smul_smul, ← hc] at h
      exact h
    have hdisj := collar_disjoint_translate r ha h_e (r.val (c' * c⁻¹)) ⟨c, hc⟩ ⟨_, rfl⟩ hne
    rw [Set.disjoint_left] at hdisj
    refine hdisj (a := fermiCoord h_e (t, s)) ?_ ?_
    · refine Set.mem_smul_set_iff_inv_smul_mem.mpr
        ⟨(r.val (c' * c⁻¹))⁻¹ • fermiCoord h_e (t, s), ?_, by
          rw [dist_self]; exact collarRadius_pos r ha.ne_one⟩
      rw [← hzp, ← mul_smul, ← map_inv, ← map_mul, show (c' * c⁻¹)⁻¹ * c' = c by group, hc]
      exact Set.smul_mem_smul_set hp'
    · have hinf : Metric.infDist (fermiCoord h_e (t, s)) (Set.range (geodesicLine h_e)) <
          Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2)) := by
        rw [infDist_fermiCoord_range_geodesicLine]; exact hsw
      exact (Metric.infDist_lt_iff (Set.range_nonempty _)).mp hinf

/-- Equivariance of `regionStabilizer` under `r.1 γ`. -/
theorem regionStabilizer_smul {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (P : Set ℍ) (γ : Orientable g 0) :
    regionStabilizer r (r.val γ • P) = ConjAct.toConjAct (r.val γ) • regionStabilizer r P := by
  ext δ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_regionStabilizer_iff,
    ← map_inv, ConjAct.toConjAct_smul, inv_inv]
  constructor
  · rintro ⟨⟨c, hc⟩, hP⟩
    refine ⟨⟨γ⁻¹ * c * γ, ?_⟩, ?_⟩
    · simp only [map_mul, map_inv, hc]
    · rw [mul_smul, mul_smul, hP, inv_smul_smul]
  · rintro ⟨⟨c, hc⟩, hP⟩
    refine ⟨⟨γ * c * γ⁻¹, ?_⟩, ?_⟩
    · simp only [map_mul, map_inv, hc]; group
    · have h1 : (r.val γ)⁻¹ • (δ • (r.val γ • P)) = P := by
        rw [← mul_smul, ← mul_smul, hP]
      simpa [smul_inv_smul] using congrArg (r.val γ • ·) h1

/-- Two points in the same complementary region determine the same region. -/
theorem complementaryRegion_eq_of_mem {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} {x₀ z : ℍ} (hz : z ∈ complementaryRegion r a x₀) :
    complementaryRegion r a z = complementaryRegion r a x₀ :=
  (connectedComponentIn_eq hz).symm

/-- Every complementary region is relatively closed in `(liftAxesSet r a)ᶜ`. -/
theorem closure_complementaryRegion_inter_compl {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) (x₀ : ℍ) :
    closure (complementaryRegion r a x₀) ∩ (liftAxesSet r a)ᶜ = complementaryRegion r a x₀ := by
  refine subset_antisymm (fun z ⟨hzcl, hzc⟩ ↦ ?_)
    (subset_inter subset_closure (complementaryRegion_subset_compl r a x₀))
  obtain ⟨y, hyz, hyP⟩ := mem_closure_iff.mp hzcl (complementaryRegion r a z)
    (isOpen_complementaryRegion r ha z) (mem_complementaryRegion_self hzc)
  have hzeq : z ∈ complementaryRegion r a z := mem_complementaryRegion_self hzc
  rwa [← complementaryRegion_eq_of_mem hyz, complementaryRegion_eq_of_mem hyP] at hzeq

/-- `h_e : PSL(2, ℝ)` is a **boundary edge** of complementary region `P` for simple `a`
(oriented so `P ⊆ leftHalfPlane h_e`). -/
def IsBoundaryEdge {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (P : Set ℍ) (h_e : PSL(2, ℝ)) : Prop :=
  ∃ ha : a ≠ 1,
    (∃ c : Orientable g 0, Set.range (geodesicLine h_e) =
      (r.val c) • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha)))) ∧
    P ⊆ leftHalfPlane h_e ∧
    (Set.range (geodesicLine h_e) ∩ closure P).Nonempty

/-- Definitional unfolding of `IsBoundaryEdge`. -/
theorem isBoundaryEdge_def {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (P : Set ℍ) (h_e : PSL(2, ℝ)) :
    IsBoundaryEdge r a P h_e ↔
      ∃ ha : a ≠ 1,
        (∃ c : Orientable g 0, Set.range (geodesicLine h_e) =
          (r.val c) • Set.range (geodesicLine (hyperbolicAxis
              (r.property.isHyperbolic_of_ne_one ha)))) ∧
        P ⊆ leftHalfPlane h_e ∧
        (Set.range (geodesicLine h_e) ∩ closure P).Nonempty := Iff.rfl

/-- Any boundary edge requires `a ≠ 1`. -/
theorem IsBoundaryEdge.ne_one {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} {P : Set ℍ} {h_e : PSL(2, ℝ)}
    (h : IsBoundaryEdge r a P h_e) : a ≠ 1 := h.1

/-- Any boundary edge `h_e` has `P ⊆ leftHalfPlane h_e`. -/
theorem IsBoundaryEdge.subset_leftHalfPlane {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} {P : Set ℍ} {h_e : PSL(2, ℝ)}
    (h : IsBoundaryEdge r a P h_e) : P ⊆ leftHalfPlane h_e := h.2.2.1

/-- Equivariance of `IsBoundaryEdge` under deck transformations `r.1 γ`. -/
theorem IsBoundaryEdge.smul {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} {P : Set ℍ} {h_e : PSL(2, ℝ)}
    (h : IsBoundaryEdge r a P h_e) (γ : Orientable g 0) :
    IsBoundaryEdge r a (r.val γ • P) (r.val γ * h_e) := by
  obtain ⟨ha, ⟨c, hc⟩, hsub, ⟨z, hzL, hzcl⟩⟩ := h
  let e : ℍ ≃ₜ ℍ :=
    { toFun := (r.val γ • ·), invFun := ((r.val γ)⁻¹ • ·)
      left_inv := inv_smul_smul _, right_inv := smul_inv_smul _
      continuous_toFun := (isometry_smul ℍ (r.val γ)).continuous
      continuous_invFun := (isometry_smul ℍ (r.val γ)⁻¹).continuous }
  have hcl : closure (r.val γ • P) = r.val γ • closure P := by
    have he1 : r.val γ • P = e '' P := by ext w; simp only [Set.mem_image, Set.mem_smul_set]; rfl
    have he2 : r.val γ • closure P = e '' closure P := by
      ext w; simp only [Set.mem_image, Set.mem_smul_set]; rfl
    rw [he1, ← e.image_closure, he2]
  refine ⟨ha, ⟨γ * c, ?_⟩, ?_, r.val γ • z, ?_, ?_⟩
  · rw [← smul_range_geodesicLine, hc, map_mul, mul_smul]
  · rw [← smul_leftHalfPlane]; exact Set.smul_set_mono hsub
  · rw [← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hzL
  · rw [hcl]; exact Set.smul_mem_smul_set hzcl

/-- Re-indexing `h_e` by a right dilation preserves `IsBoundaryEdge`. -/
theorem IsBoundaryEdge.mul_dilation {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} {P : Set ℍ} {h_e : PSL(2, ℝ)}
    (h : IsBoundaryEdge r a P h_e) (s : ℝ) :
    IsBoundaryEdge r a P (h_e * ↑(Matrix.SpecialLinearGroup.dilation s)) := by
  obtain ⟨ha, hc, hsub, hint⟩ := h
  rw [isBoundaryEdge_def, range_geodesicLine_mul_dilation, leftHalfPlane_mul_dilation]
  exact ⟨ha, hc, hsub, hint⟩

/-- Every boundary edge of `P = complementaryRegion r a x₀` has an interior collar strip
`fermiCoord h_e '' (univ ×ˢ Ioo 0 w)` contained inside `P`. -/
theorem IsBoundaryEdge.collar_subset {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} {h_e : PSL(2, ℝ)}
    (he : IsBoundaryEdge r a (complementaryRegion r a x₀) h_e) :
    fermiCoord h_e '' (Set.univ ×ˢ Set.Ioo 0
      (Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2)))) ⊆
      complementaryRegion r a x₀ := by
  let P := complementaryRegion r a x₀
  let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
  have hw_pos : 0 < w := collarRadius_pos r ha.ne_one
  obtain ⟨_, h_lift, hsub, z, hzL, hzcl⟩ := he
  obtain ⟨p, hpP, hpz⟩ := Metric.mem_closure_iff.mp hzcl (w / 2) (half_pos hw_pos)
  let q := (fermiCoord h_e).symm p
  have hqp : fermiCoord h_e q = p := (fermiCoord h_e).apply_symm_apply p
  have hq_pos : 0 < q.2 := by
    rw [← fermiCoord_mem_leftHalfPlane_iff h_e q.1 q.2]; convert hsub hpP
  have hq_abs : |q.2| < w := by
    rw [← infDist_fermiCoord_range_geodesicLine h_e q.1 q.2]
    calc Metric.infDist (fermiCoord h_e q) (Set.range (geodesicLine h_e))
        = Metric.infDist p (Set.range (geodesicLine h_e)) := by rw [hqp]
      _ ≤ dist p z := Metric.infDist_le_dist_of_mem hzL
      _ < w / 2 := by simpa [dist_comm] using hpz
      _ < w := half_lt_self hw_pos
  have hq_mem : q ∈ (Set.univ ×ˢ Set.Ioo 0 w : Set (ℝ × ℝ)) :=
    ⟨trivial, hq_pos, lt_of_abs_lt hq_abs⟩
  have hconn : IsPreconnected (fermiCoord h_e '' (Set.univ ×ˢ Set.Ioo 0 w)) :=
    (convex_univ.prod (convex_Ioo 0 w)).isPreconnected.image _
      (fermiCoord h_e).continuous.continuousOn
  have hcompl : fermiCoord h_e '' (Set.univ ×ˢ Set.Ioo 0 w) ⊆ (liftAxesSet r a)ᶜ := by
    rintro _ ⟨⟨t, s⟩, ⟨_, hs0, hsw⟩, rfl⟩
    exact notMem_liftAxesSet_collar r ha h_lift hs0.ne' (by rwa [abs_of_pos hs0])
  rw [← complementaryRegion_eq_of_mem hpP, complementaryRegion_def]
  exact hconn.subset_connectedComponentIn ⟨q, hq_mem, hqp⟩ hcompl

/-- The full geodesic `Set.range (geodesicLine h_e)` of a boundary edge of `P` is contained in
`closure P`. -/
theorem IsBoundaryEdge.range_subset_closure {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} {h_e : PSL(2, ℝ)}
    (he : IsBoundaryEdge r a (complementaryRegion r a x₀) h_e) :
    Set.range (geodesicLine h_e) ⊆ closure (complementaryRegion r a x₀) := by
  let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
  have hw_pos : 0 < w := collarRadius_pos r ha.ne_one
  rintro _ ⟨t, rfl⟩
  rw [← fermiCoord_zero_snd h_e t]
  have hlim : Tendsto (fun n : ℕ ↦ fermiCoord h_e (t, w / ((n : ℝ) + 2)))
      atTop (𝓝 (fermiCoord h_e (t, 0))) := by
    refine (fermiCoord h_e).continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds ?_)
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
  · refine he.collar_subset ha ⟨(t, w / ((n : ℝ) + 2)), ⟨trivial, ?_, ?_⟩, rfl⟩
    · positivity
    · have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
      exact div_lt_self hw_pos h1

/-- The edge stabilizer `r.1 (c * a * c⁻¹)` of a boundary edge `h_e` equals `twistShear h_e s`
for some nonzero `s : ℝ` (`±` the translation length). -/
theorem IsBoundaryEdge.edgeStabilizer_eq_twistShear {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : a ≠ 1) {h_e : PSL(2, ℝ)}
    {c : Orientable g 0}
    (hc : Set.range (geodesicLine h_e) =
      (r.val c) • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha)))) :
    ∃ s : ℝ, s ≠ 0 ∧ r.val (c * a * c⁻¹) = twistShear h_e s := by
  have hcac : c * a * c⁻¹ ≠ 1 := fun h ↦
    ha (by simpa [mul_assoc] using congrArg (fun x ↦ c⁻¹ * x * c) h)
  have hγ := r.property.isHyperbolic_of_ne_one hcac
  let ℓ := TauCeti.UpperHalfPlane.translationLength hγ
  have hℓ : 0 < ℓ := TauCeti.UpperHalfPlane.translationLength_pos hγ
  have hL_eq : Set.range (geodesicLine (hyperbolicAxis hγ)) = Set.range (geodesicLine h_e) := by
    rw [hc, ← range_geodesicLine_hyperbolicAxis_conj (r.val c)
        (r.property.isHyperbolic_of_ne_one ha)]
    congr 3; simp [map_mul, map_inv]
  have hdil : ∀ t₁ t₂ : ℝ, (↑(Matrix.SpecialLinearGroup.dilation t₁) : PSL(2, ℝ)) *
      ↑(Matrix.SpecialLinearGroup.dilation t₂) =
      ↑(Matrix.SpecialLinearGroup.dilation (t₁ + t₂)) := fun t₁ t₂ ↦ by
    rw [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add]
  rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hL_eq with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · refine ⟨ℓ, hℓ.ne', ?_⟩
    rw [twistShear_def, eq_conj_dilation_translationLength hγ, hs, mul_inv_rev,
      ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    calc hyperbolicAxis hγ * ↑(Matrix.SpecialLinearGroup.dilation ℓ) * (hyperbolicAxis hγ)⁻¹
        = hyperbolicAxis hγ * (↑(Matrix.SpecialLinearGroup.dilation s) *
            ↑(Matrix.SpecialLinearGroup.dilation ℓ) *
            ↑(Matrix.SpecialLinearGroup.dilation (-s))) * (hyperbolicAxis hγ)⁻¹ := by
          rw [hdil, hdil, show s + ℓ + -s = ℓ by ring]
      _ = _ := by group
  · refine ⟨-ℓ, neg_ne_zero.mpr hℓ.ne', ?_⟩
    have he : hyperbolicAxis hγ = h_e * (↑(Matrix.SpecialLinearGroup.dilation s))⁻¹ *
        TauCeti.pslS := by
      have := congrArg (· * (↑(Matrix.SpecialLinearGroup.dilation s))⁻¹ * TauCeti.pslS) hs
      simpa [mul_assoc, TauCeti.pslS_mul_self] using this.symm
    have hps : TauCeti.pslS⁻¹ = TauCeti.pslS :=
      inv_eq_of_mul_eq_one_right TauCeti.pslS_mul_self
    rw [twistShear_def, eq_conj_dilation_translationLength hγ,
      show TauCeti.UpperHalfPlane.translationLength hγ = ℓ from rfl, he]
    calc (h_e * (↑(Matrix.SpecialLinearGroup.dilation s))⁻¹ * TauCeti.pslS) *
          ↑(Matrix.SpecialLinearGroup.dilation ℓ) *
          (h_e * (↑(Matrix.SpecialLinearGroup.dilation s))⁻¹ * TauCeti.pslS)⁻¹
        = h_e * ((↑(Matrix.SpecialLinearGroup.dilation s))⁻¹ *
            (TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation ℓ) * TauCeti.pslS) *
            ↑(Matrix.SpecialLinearGroup.dilation s)) * h_e⁻¹ := by
          simp only [mul_inv_rev, hps, inv_inv, mul_assoc]
      _ = h_e * ↑(Matrix.SpecialLinearGroup.dilation (-ℓ)) * h_e⁻¹ := by
          rw [pslS_mul_dilation_mul_pslS, ← QuotientGroup.mk_inv,
            Matrix.SpecialLinearGroup.dilation_inv, hdil, hdil, show -s + -ℓ + s = -ℓ by ring]

/-- If `IsBoundaryEdge r a P h_e` with `Set.range (geodesicLine h_e) = (r.1 c) • L₀`, then
`r.1 (c * a * c⁻¹)` stabilizes `P`, and both ideal endpoints of `h_e` lie in
`limitSet (regionStabilizer r P)`. -/
theorem IsBoundaryEdge.edgeStabilizer_mem_regionStabilizer {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} {h_e : PSL(2, ℝ)}
    (he : IsBoundaryEdge r a (complementaryRegion r a x₀) h_e) {c : Orientable g 0}
    (hc : Set.range (geodesicLine h_e) =
      (r.val c) • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha.ne_one)))) :
    r.val (c * a * c⁻¹) ∈ regionStabilizer r (complementaryRegion r a x₀) ∧
      h_e • ((0 : ℝ) : OnePoint ℝ) ∈ limitSet (regionStabilizer r (complementaryRegion r a x₀)) ∧
      h_e • (∞ : OnePoint ℝ) ∈ limitSet (regionStabilizer r (complementaryRegion r a x₀)) := by
  let P := complementaryRegion r a x₀
  let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
  have hw_pos : 0 < w := collarRadius_pos r ha.ne_one
  have ha1 := ha.ne_one
  have hcac : c * a * c⁻¹ ≠ 1 := fun h ↦
    ha1 (by simpa [mul_assoc] using congrArg (fun x ↦ c⁻¹ * x * c) h)
  have hγ := r.property.isHyperbolic_of_ne_one hcac
  let γ := r.val (c * a * c⁻¹)
  have hP_smul : γ • P = P := by
    have hp0 : fermiCoord h_e (0, w / 2) ∈ P :=
      he.collar_subset ha ⟨(0, w / 2), ⟨trivial, half_pos hw_pos, half_lt_self hw_pos⟩, rfl⟩
    obtain ⟨s, _, hs⟩ := IsBoundaryEdge.edgeStabilizer_eq_twistShear ha1 hc
    have hγp0 : γ • fermiCoord h_e (0, w / 2) ∈ P := by
      change r.val (c * a * c⁻¹) • fermiCoord h_e (0, w / 2) ∈ P
      rw [hs, twistShear_def, ← fermiCoord_add_fst, zero_add]
      exact he.collar_subset ha ⟨_, ⟨trivial, half_pos hw_pos, half_lt_self hw_pos⟩, rfl⟩
    change γ • complementaryRegion r a x₀ = complementaryRegion r a x₀
    nth_rw 1 [← complementaryRegion_eq_of_mem hp0]
    rw [show γ = r.val (c * a * c⁻¹) from rfl, smul_complementaryRegion,
      complementaryRegion_eq_of_mem hγp0]
  have hmem : γ ∈ regionStabilizer r P := ⟨⟨c * a * c⁻¹, rfl⟩, hP_smul⟩
  have hL_eq : Set.range (geodesicLine (hyperbolicAxis hγ)) = Set.range (geodesicLine h_e) := by
    rw [hc, ← range_geodesicLine_hyperbolicAxis_conj (r.val c)
        (r.property.isHyperbolic_of_ne_one ha1)]
    congr 3; simp [map_mul, map_inv]
  refine ⟨hmem, ?_, ?_⟩
  · rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hL_eq with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs, mul_smul, dilation_smul_zero, hyperbolicAxis_smul_zero]
      exact repellingFixedPoint_mem_limitSet hmem hγ
    · rw [hs, mul_smul, mul_smul, dilation_smul_zero, pslS_smul_zero, hyperbolicAxis_smul_infty]
      exact attractingFixedPoint_mem_limitSet hmem hγ
  · rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hL_eq with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs, mul_smul, dilation_smul_infty, hyperbolicAxis_smul_infty]
      exact attractingFixedPoint_mem_limitSet hmem hγ
    · rw [hs, mul_smul, mul_smul, dilation_smul_infty, pslS_smul_infty, hyperbolicAxis_smul_zero]
      exact repellingFixedPoint_mem_limitSet hmem hγ

/-- Every nonempty complementary region `complementaryRegion r a x₀` (`x₀ ∉ liftAxesSet r a`)
admits at least one boundary edge. -/
theorem exists_isBoundaryEdge_of_complementaryRegion {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) :
    ∃ h_e : PSL(2, ℝ), IsBoundaryEdge r a (complementaryRegion r a x₀) h_e := by
  let ha1 := ha.ne_one
  let h_a := hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha1)
  let y₀ : ℍ := geodesicLine h_a 0
  have hy₀ : y₀ ∈ liftAxesSet r a :=
    mem_liftAxesSet_iff.mpr ⟨ha1, 1, by simp [y₀, h_a]⟩
  have hxy : x₀ ≠ y₀ := fun h ↦ hx₀ (h ▸ hy₀)
  let k := geodesicBetween x₀ y₀
  let D := dist x₀ y₀
  have hD : 0 < D := dist_pos.mpr hxy
  let S : Set ℝ := Set.Icc 0 D ∩ geodesicLine k ⁻¹' liftAxesSet r a
  have hS_cl : IsClosed S :=
    isClosed_Icc.inter ((isOpen_compl_iff.mp (isOpen_compl_liftAxesSet r ha)).preimage
      (isometry_geodesicLine k).continuous)
  have hS_ne : S.Nonempty := ⟨D, ⟨hD.le, le_rfl⟩, by
    simpa [S, k, D, geodesicLine_geodesicBetween_dist] using hy₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let t₁ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
    have : geodesicLine k t₁ ∈ liftAxesSet r a := ht₁_mem.2
    rw [← h0, geodesicLine_geodesicBetween_zero] at this
    exact hx₀ this
  have hIco_sub : geodesicLine k '' Set.Ico 0 t₁ ⊆ complementaryRegion r a x₀ := by
    have hconn : IsPreconnected (geodesicLine k '' Set.Ico 0 t₁) :=
      (convex_Ico 0 t₁).isPreconnected.image _ (isometry_geodesicLine k).continuous.continuousOn
    refine hconn.subset_connectedComponentIn ⟨0, ⟨le_rfl, ht₁_pos⟩,
      geodesicLine_geodesicBetween_zero _ _⟩ ?_
    rintro _ ⟨t, ht, rfl⟩ hmem
    have hnot : t ∉ S := fun htS ↦ (csInf_le hS_bdd htS).not_gt ht.2
    exact hnot ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hmem⟩
  have hz₁_cl : geodesicLine k t₁ ∈ closure (complementaryRegion r a x₀) := by
    have hdiv : Tendsto (fun n : ℕ ↦ t₁ / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_arg : Tendsto (fun n : ℕ ↦ t₁ - t₁ / ((n : ℝ) + 2)) atTop (𝓝 t₁) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    have hlim : Tendsto (fun n : ℕ ↦ geodesicLine k (t₁ - t₁ / ((n : ℝ) + 2)))
        atTop (𝓝 (geodesicLine k t₁)) :=
      (isometry_geodesicLine k).continuous.continuousAt.tendsto.comp hlim_arg
    refine mem_closure_of_tendsto hlim
      (Filter.Eventually.of_forall fun n ↦ hIco_sub ⟨t₁ - t₁ / ((n : ℝ) + 2), ?_, rfl⟩)
    · have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hdiv : t₁ / ((n : ℝ) + 2) ≤ t₁ / 2 :=
        div_le_div_of_nonneg_left ht₁_pos.le (by norm_num) hn
      have hpos : 0 < t₁ / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
  obtain ⟨_, c, hc_mem⟩ := mem_liftAxesSet_iff.mp ht₁_mem.2
  let h₀ := r.val c * hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha1)
  have hP_sub : complementaryRegion r a x₀ ⊆ leftHalfPlane h₀ ∪ rightHalfPlane h₀ := by
    intro z hzP
    have hneL : z ∉ Set.range (geodesicLine h₀) := fun hzL ↦
      complementaryRegion_subset_compl r a x₀ hzP (mem_liftAxesSet_iff.mpr ⟨ha1, c, by
        simpa [h₀, ← smul_range_geodesicLine] using hzL⟩)
    have hu :=
      (Set.ext_iff.mp (rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h₀) z).mpr
        (Set.mem_univ _)
    rcases hu with (hR | hL) | hL
    · exact Or.inr hR
    · exact absurd hL hneL
    · exact Or.inl hL
  have hP_conn : IsPreconnected (complementaryRegion r a x₀) :=
    (isConnected_complementaryRegion r a hx₀).isPreconnected
  have hz₁_L : geodesicLine k t₁ ∈ Set.range (geodesicLine h₀) := by
    simpa [h₀, ← smul_range_geodesicLine] using hc_mem
  by_cases hL : (complementaryRegion r a x₀ ∩ leftHalfPlane h₀).Nonempty
  · refine ⟨h₀, ha1, ⟨c, by simp [h₀, ← smul_range_geodesicLine]⟩, ?_,
      geodesicLine k t₁, hz₁_L, hz₁_cl⟩
    exact hP_conn.subset_left_of_subset_union (isOpen_leftHalfPlane h₀)
      (isOpen_rightHalfPlane h₀) (disjoint_rightHalfPlane_leftHalfPlane h₀).symm hP_sub hL
  · have hR : (complementaryRegion r a x₀ ∩ rightHalfPlane h₀).Nonempty := by
      rcases hP_sub (mem_complementaryRegion_self hx₀) with h1 | h2
      · exact False.elim (hL ⟨x₀, mem_complementaryRegion_self hx₀, h1⟩)
      · exact ⟨x₀, mem_complementaryRegion_self hx₀, h2⟩
    refine ⟨h₀ * TauCeti.pslS, ha1, ⟨c, by
      rw [range_geodesicLine_mul_pslS]; simp [h₀, ← smul_range_geodesicLine]⟩, ?_,
      geodesicLine k t₁, by rwa [range_geodesicLine_mul_pslS], hz₁_cl⟩
    rw [leftHalfPlane_mul_pslS]
    exact hP_conn.subset_left_of_subset_union (isOpen_rightHalfPlane h₀)
      (isOpen_leftHalfPlane h₀) (disjoint_rightHalfPlane_leftHalfPlane h₀)
      (fun z hz ↦ (hP_sub hz).symm) hR

end ComplementaryRegions

section ComplementaryRegionsDisjoint

/-- Two distinct boundary edges `h₁, h₂` of the same complementary region `P` have disjoint closed
external ideal boundary intervals, and
`closure (boundaryRightHalfPlane h₂) ⊆ boundaryLeftHalfPlane h₁`. -/
theorem IsBoundaryEdge.disjoint_closure_boundaryRightHalfPlane_of_ne {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} {h₁ h₂ : PSL(2, ℝ)}
    (he₁ : IsBoundaryEdge r a (complementaryRegion r a x₀) h₁)
    (he₂ : IsBoundaryEdge r a (complementaryRegion r a x₀) h₂)
    (hne : Set.range (geodesicLine h₁) ≠ Set.range (geodesicLine h₂)) :
    closure (boundaryRightHalfPlane h₂) ⊆ boundaryLeftHalfPlane h₁ ∧
      Disjoint (closure (boundaryRightHalfPlane h₂)) (closure (boundaryRightHalfPlane h₁)) := by
  let P := complementaryRegion r a x₀
  have ⟨ha1, ⟨c₁, hc₁⟩, hsub₁, _⟩ := he₁
  have ⟨_, ⟨c₂, hc₂⟩, hsub₂, _⟩ := he₂
  have hdisj_lines : Disjoint (Set.range (geodesicLine h₁)) (Set.range (geodesicLine h₂)) := by
    have hw : 0 < Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2)) := collarRadius_pos r ha1
    let δ := r.val (c₂ * c₁⁻¹)
    have hneδ : δ • Set.range (geodesicLine h₁) ≠ Set.range (geodesicLine h₁) := by
      have heq : δ • Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂) := by
        dsimp [δ]; rw [hc₁, hc₂, map_mul, map_inv, mul_smul, inv_smul_smul]
      exact heq.symm ▸ hne.symm
    have hdc := collar_disjoint_translate r ha h₁ δ ⟨c₁, hc₁⟩ ⟨_, rfl⟩ hneδ
    rw [Set.disjoint_left] at hdc ⊢
    intro z hz₁ hz₂
    have heq : δ • Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂) := by
      dsimp [δ]; rw [hc₁, hc₂, map_mul, map_inv, mul_smul, inv_smul_smul]
    rw [← heq] at hz₂
    obtain ⟨p, hp, hzp⟩ := hz₂
    exact hdc ⟨p, ⟨p, hp, by simpa using hw⟩, hzp⟩ ⟨z, hz₁, by simpa using hw⟩
  have h_range : Set.range (geodesicLine h₂) ⊆ leftHalfPlane h₁ := by
    have hsub_u : Set.range (geodesicLine h₂) ⊆ leftHalfPlane h₁ ∪ rightHalfPlane h₁ := by
      intro z hz
      have hne1 : z ∉ Set.range (geodesicLine h₁) := fun h ↦
        Set.disjoint_left.mp hdisj_lines h hz
      have hu :=
        (Set.ext_iff.mp (rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h₁) z).mpr
          (Set.mem_univ _)
      rcases hu with (hR | hL) | hL
      · exact Or.inr hR
      · exact absurd hL hne1
      · exact Or.inl hL
    have hconn : IsPreconnected (Set.range (geodesicLine h₂)) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image _ (isometry_geodesicLine h₂).continuous.continuousOn
    have hdisjR : Disjoint (closure P) (rightHalfPlane h₁) :=
      ((disjoint_rightHalfPlane_leftHalfPlane h₁).symm.mono_left hsub₁).closure_left
        (isOpen_rightHalfPlane h₁)
    exact hconn.subset_left_of_subset_union (isOpen_leftHalfPlane h₁)
      (isOpen_rightHalfPlane h₁) (disjoint_rightHalfPlane_leftHalfPlane h₁).symm hsub_u
      ⟨geodesicLine h₂ 0, ⟨0, rfl⟩, by
        rcases hsub_u ⟨0, rfl⟩ with hL | hR
        · exact hL
        · exact False.elim (Set.disjoint_left.mp hdisjR
            (IsBoundaryEdge.range_subset_closure ha he₂ ⟨0, rfl⟩) hR)⟩
  have h_right : rightHalfPlane h₂ ⊆ leftHalfPlane h₁ := by
    have hsub_u : rightHalfPlane h₂ ⊆ leftHalfPlane h₁ ∪ rightHalfPlane h₁ := by
      intro z hzR
      have hne1 : z ∉ Set.range (geodesicLine h₁) := fun hzL ↦ by
        have hdisjR : Disjoint (closure P) (rightHalfPlane h₂) :=
          ((disjoint_rightHalfPlane_leftHalfPlane h₂).symm.mono_left hsub₂).closure_left
            (isOpen_rightHalfPlane h₂)
        exact Set.disjoint_left.mp hdisjR
          (IsBoundaryEdge.range_subset_closure ha he₁ hzL) hzR
      have hu := (Set.ext_iff.mp
        (rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h₁) z).mpr (Set.mem_univ _)
      rcases hu with (hR | hL) | hL
      · exact Or.inr hR
      · exact absurd hL hne1
      · exact Or.inl hL
    have hR_eq : rightHalfPlane h₂ = fermiCoord (h₂ * TauCeti.pslS) '' (Set.univ ×ˢ Set.Ioi 0) := by
      ext z; constructor
      · intro hz
        refine ⟨(fermiCoord (h₂ * TauCeti.pslS)).symm z, ⟨trivial, ?_⟩,
          (fermiCoord (h₂ * TauCeti.pslS)).apply_symm_apply z⟩
        change 0 < ((fermiCoord (h₂ * TauCeti.pslS)).symm z).2
        rw [← fermiCoord_mem_leftHalfPlane_iff (h₂ * TauCeti.pslS)
            ((fermiCoord (h₂ * TauCeti.pslS)).symm z).1
            ((fermiCoord (h₂ * TauCeti.pslS)).symm z).2,
          Prod.mk.eta, Homeomorph.apply_symm_apply, leftHalfPlane_mul_pslS]
        exact hz
      · rintro ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
        rw [← leftHalfPlane_mul_pslS, fermiCoord_mem_leftHalfPlane_iff]
        exact hs
    have hconn : IsPreconnected (rightHalfPlane h₂) := by
      rw [hR_eq]
      exact (convex_univ.prod (convex_Ioi 0)).isPreconnected.image _
        (fermiCoord (h₂ * TauCeti.pslS)).continuous.continuousOn
    have hne_inter : (rightHalfPlane h₂ ∩ leftHalfPlane h₁).Nonempty := by
      have hz0 : geodesicLine h₂ 0 ∈ leftHalfPlane h₁ := h_range ⟨0, rfl⟩
      have hlim : Tendsto (fun n : ℕ ↦ fermiCoord (h₂ * TauCeti.pslS) (0, 1 / ((n : ℝ) + 2)))
          atTop (𝓝 (geodesicLine h₂ 0)) := by
        have h0 : fermiCoord (h₂ * TauCeti.pslS) (0, 0) = geodesicLine h₂ 0 := by
          rw [fermiCoord_zero_snd, geodesicLine_mul_pslS, neg_zero]
        rw [← h0]
        refine (fermiCoord (h₂ * TauCeti.pslS)).continuous.continuousAt.tendsto.comp
          (tendsto_const_nhds.prodMk_nhds ?_)
        exact tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      obtain ⟨n, hn⟩ := (hlim.eventually ((isOpen_leftHalfPlane h₁).mem_nhds hz0)).exists
      refine ⟨fermiCoord (h₂ * TauCeti.pslS) (0, 1 / ((n : ℝ) + 2)), ?_, hn⟩
      rw [← leftHalfPlane_mul_pslS, fermiCoord_mem_leftHalfPlane_iff]
      positivity
    exact hconn.subset_left_of_subset_union (isOpen_leftHalfPlane h₁)
      (isOpen_rightHalfPlane h₁) (disjoint_rightHalfPlane_leftHalfPlane h₁).symm hsub_u hne_inter
  have h_disj : Disjoint ({h₁ • ((0 : ℝ) : OnePoint ℝ), h₁ • ∞} : Set (OnePoint ℝ))
      {h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • ∞} := by
    rw [Set.disjoint_left]; intro ξ hξ₁ hξ₂
    have hcac1 : c₁ * a * c₁⁻¹ ≠ 1 := fun h ↦
      ha1 (by simpa [mul_assoc] using congrArg (fun x ↦ c₁⁻¹ * x * c₁) h)
    have hcac2 : c₂ * a * c₂⁻¹ ≠ 1 := fun h ↦
      ha1 (by simpa [mul_assoc] using congrArg (fun x ↦ c₂⁻¹ * x * c₂) h)
    let γ₁ : r.val.range := ⟨r.val (c₁ * a * c₁⁻¹), ⟨_, rfl⟩⟩
    let γ₂ : r.val.range := ⟨r.val (c₂ * a * c₂⁻¹), ⟨_, rfl⟩⟩
    have hinj : Function.Injective r.val := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.1
    have hγ₁1 : γ₁ ≠ 1 := fun h ↦
      hcac1 (hinj (by simpa [γ₁] using congrArg Subtype.val h))
    have hγ₂1 : γ₂ ≠ 1 := fun h ↦
      hcac2 (hinj (by simpa [γ₂] using congrArg Subtype.val h))
    obtain ⟨s₁, hs₁, htw₁⟩ := IsBoundaryEdge.edgeStabilizer_eq_twistShear ha1 hc₁
    obtain ⟨s₂, hs₂, htw₂⟩ := IsBoundaryEdge.edgeStabilizer_eq_twistShear ha1 hc₂
    have hfix₁ : ∀ η ∈ ({h₁ • ((0 : ℝ) : OnePoint ℝ), h₁ • ∞} : Set (OnePoint ℝ)),
        (γ₁ : PSL(2, ℝ)) • η = η := fun η hη ↦ by
      change r.val (c₁ * a * c₁⁻¹) • η = η
      rw [htw₁]
      rcases hη with rfl | rfl <;> simp
    have hfix₂ : ∀ η ∈ ({h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • ∞} : Set (OnePoint ℝ)),
        (γ₂ : PSL(2, ℝ)) • η = η := fun η hη ↦ by
      change r.val (c₂ * a * c₂⁻¹) • η = η
      rw [htw₂]
      rcases hη with rfl | rfl <;> simp
    have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
    have : IsCancelSMul r.val.range ℍ := r.property.isCancelSMul
    have : CompactSpace (MulAction.orbitRel.Quotient r.val.range ℍ) :=
      ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.2.1
    have hcomm := commute_and_eq_fixedPoints_of_shared_fixedPoint r.val.range hγ₁1 hγ₂1
      (hfix₁ ξ hξ₁) (hfix₂ ξ hξ₂)
    have hfp1 : ∀ η : OnePoint ℝ, (γ₁ : PSL(2, ℝ)) • η = η ↔
        η = h₁ • ((0 : ℝ) : OnePoint ℝ) ∨ η = h₁ • ∞ := fun η ↦ by
      have hne0i : h₁ • ((0 : ℝ) : OnePoint ℝ) ≠ h₁ • ∞ :=
        (MulAction.injective h₁).ne (OnePoint.coe_ne_infty 0)
      have hhyp1 : TauCeti.UpperHalfPlane.IsHyperbolic (γ₁ : PSL(2, ℝ)) :=
        r.property.isHyperbolic_of_ne_one hcac1
      rw [smul_eq_self_iff_of_isHyperbolic hhyp1]
      have hsub1 : ({h₁ • ((0 : ℝ) : OnePoint ℝ), h₁ • ∞} : Set (OnePoint ℝ)) ⊆
          {repellingFixedPoint hhyp1, attractingFixedPoint hhyp1} := by
        intro ζ hζ; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
          ← smul_eq_self_iff_of_isHyperbolic]
        exact hfix₁ ζ hζ
      have heq1 : ({h₁ • ((0 : ℝ) : OnePoint ℝ), h₁ • ∞} : Set (OnePoint ℝ)) =
          {repellingFixedPoint hhyp1, attractingFixedPoint hhyp1} := by
        refine Set.eq_of_subset_of_ncard_le hsub1 ?_ (Set.toFinite _)
        rw [Set.ncard_pair hne0i,
          Set.ncard_pair (attractingFixedPoint_ne_repellingFixedPoint _).symm]
      have := Set.ext_iff.mp heq1 η
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this.symm
    have hfp2 : ∀ η : OnePoint ℝ, (γ₂ : PSL(2, ℝ)) • η = η ↔
        η = h₂ • ((0 : ℝ) : OnePoint ℝ) ∨ η = h₂ • ∞ := fun η ↦ by
      have hne0i : h₂ • ((0 : ℝ) : OnePoint ℝ) ≠ h₂ • ∞ :=
        (MulAction.injective h₂).ne (OnePoint.coe_ne_infty 0)
      have hhyp2 : TauCeti.UpperHalfPlane.IsHyperbolic (γ₂ : PSL(2, ℝ)) :=
        r.property.isHyperbolic_of_ne_one hcac2
      rw [smul_eq_self_iff_of_isHyperbolic hhyp2]
      have hsub2 : ({h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • ∞} : Set (OnePoint ℝ)) ⊆
          {repellingFixedPoint hhyp2, attractingFixedPoint hhyp2} := by
        intro ζ hζ; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
          ← smul_eq_self_iff_of_isHyperbolic]
        exact hfix₂ ζ hζ
      have heq2 : ({h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • ∞} : Set (OnePoint ℝ)) =
          {repellingFixedPoint hhyp2, attractingFixedPoint hhyp2} := by
        refine Set.eq_of_subset_of_ncard_le hsub2 ?_ (Set.toFinite _)
        rw [Set.ncard_pair hne0i,
          Set.ncard_pair (attractingFixedPoint_ne_repellingFixedPoint _).symm]
      have := Set.ext_iff.mp heq2 η
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this.symm
    have heq_fp : ({h₁ • ((0 : ℝ) : OnePoint ℝ), h₁ • ∞} : Set (OnePoint ℝ)) =
        {h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • ∞} := by
      ext η
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← hfp1 η, ← hfp2 η,
        smul_eq_self_iff_of_isHyperbolic (isHyperbolic_of_cocompact_free r.val.range hγ₁1),
        smul_eq_self_iff_of_isHyperbolic (isHyperbolic_of_cocompact_free r.val.range hγ₂1)]
      have := Set.ext_iff.mp hcomm.2.1 η
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    let g := h₁⁻¹ * h₂
    have hg_set : ({g • ((0 : ℝ) : OnePoint ℝ), g • ∞} : Set (OnePoint ℝ)) =
        {((0 : ℝ) : OnePoint ℝ), ∞} := by
      have himg : h₁⁻¹ • ({h₁ • ((0 : ℝ) : OnePoint ℝ), h₁ • ∞} : Set (OnePoint ℝ)) =
          h₁⁻¹ • ({h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • ∞} : Set (OnePoint ℝ)) :=
        congrArg (h₁⁻¹ • ·) heq_fp
      simpa [g, Set.smul_set_insert, Set.smul_set_singleton, inv_smul_smul, ← mul_smul] using
        himg.symm
    have hL_eq : Set.range (geodesicLine g) = Set.range (geodesicLine 1) := by
      have hg0 : g • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) ∨
          g • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
        have := Set.ext_iff.mp hg_set (g • ((0 : ℝ) : OnePoint ℝ))
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this.mp (Or.inl rfl)
      have hgi : g • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) ∨
          g • (∞ : OnePoint ℝ) = ∞ := by
        have := Set.ext_iff.mp hg_set (g • (∞ : OnePoint ℝ))
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this.mp (Or.inr rfl)
      ext z; rw [mem_range_geodesicLine_iff_sideForm_eq_zero,
        mem_range_geodesicLine_iff_sideForm_eq_zero, sideForm_one]
      rcases hg0 with h0 | h0 <;> rcases hgi with hi | hi
      · exact False.elim (OnePoint.coe_ne_infty 0 (MulAction.injective g (h0.trans hi.symm)))
      · rw [sideForm_eq_of_smul_infty_eq_infty h0 hi, sub_zero]
      · rw [sideForm_eq_of_smul_zero_eq_infty h0 hi, zero_sub, neg_eq_zero]
      · exact False.elim (OnePoint.coe_ne_infty 0 (MulAction.injective g (h0.trans hi.symm)))
    apply hne
    calc Set.range (geodesicLine h₁) = h₁ • Set.range (geodesicLine 1) := by
          rw [smul_range_geodesicLine, mul_one]
      _ = h₁ • Set.range (geodesicLine g) := by rw [hL_eq]
      _ = Set.range (geodesicLine h₂) := by rw [smul_range_geodesicLine, mul_inv_cancel_left]
  have hcl : closure (boundaryRightHalfPlane h₂) ⊆ boundaryLeftHalfPlane h₁ :=
    closure_boundaryRightHalfPlane_subset_boundaryLeftHalfPlane_of_disjoint h_range h_right h_disj
  refine ⟨hcl, ?_⟩
  have hdisjL : Disjoint (boundaryLeftHalfPlane h₁) (closure (boundaryRightHalfPlane h₁)) :=
    (disjoint_boundaryLeftHalfPlane_boundaryRightHalfPlane h₁).closure_right
      (isOpen_boundaryLeftHalfPlane h₁)
  exact hdisjL.mono_left hcl

/-- Complementary region immediately adjacent to `P` across its boundary edge `h_e` (lying on
the `rightHalfPlane h_e` side of `h_e`). -/
def adjacentRegion {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (h_e : PSL(2, ℝ)) : Set ℍ :=
  complementaryRegion r a
    (fermiCoord h_e (0, -Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2)) / 2))

/-- Definitional unfolding of `adjacentRegion`. -/
theorem adjacentRegion_def {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (h_e : PSL(2, ℝ)) :
    adjacentRegion r a h_e =
      complementaryRegion r a
        (fermiCoord h_e (0, -Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2)) / 2)) := by
  rfl

private lemma adjacentPoint_notMem_liftAxesSet {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {P : Set ℍ} {h_e : PSL(2, ℝ)}
    (he : IsBoundaryEdge r a P h_e) :
    fermiCoord h_e (0, -Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2)) / 2) ∉
      liftAxesSet r a := by
  let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
  have hw_pos : 0 < w := collarRadius_pos r ha.ne_one
  refine notMem_liftAxesSet_collar r ha he.2.1 (by linarith : -w / 2 ≠ 0) ?_
  rw [abs_of_neg (by linarith)]
  linarith

/-- The adjacent complementary region `adjacentRegion r a h_e` is connected whenever `a` is simple
and `h_e` is a boundary edge. -/
theorem isConnected_adjacentRegion {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {P : Set ℍ} {h_e : PSL(2, ℝ)}
    (he : IsBoundaryEdge r a P h_e) :
    IsConnected (adjacentRegion r a h_e) :=
  isConnected_complementaryRegion r a (adjacentPoint_notMem_liftAxesSet ha he)

/-- `adjacentRegion r a h_e` is contained inside `rightHalfPlane h_e`. -/
theorem adjacentRegion_subset_rightHalfPlane {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {P : Set ℍ} {h_e : PSL(2, ℝ)}
    (he : IsBoundaryEdge r a P h_e) :
    adjacentRegion r a h_e ⊆ rightHalfPlane h_e := by
  let Q := adjacentRegion r a h_e
  let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
  have hw_pos : 0 < w := collarRadius_pos r ha.ne_one
  have hsub_u : Q ⊆ rightHalfPlane h_e ∪ leftHalfPlane h_e := by
    intro z hzQ
    have hneL : z ∉ Set.range (geodesicLine h_e) := fun hzL ↦ by
      obtain ⟨c, hc⟩ := he.2.1
      have hz_in : z ∈ liftAxesSet r a := mem_liftAxesSet_iff.mpr ⟨ha.ne_one, c, hc ▸ hzL⟩
      exact complementaryRegion_subset_compl r a _ hzQ hz_in
    have hu := (Set.ext_iff.mp
      (rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h_e) z).mpr (Set.mem_univ _)
    rcases hu with (hR | hL) | hL
    · exact Or.inl hR
    · exact absurd hL hneL
    · exact Or.inr hL
  have hQ_conn : IsPreconnected Q := (isConnected_adjacentRegion ha he).isPreconnected
  refine hQ_conn.subset_left_of_subset_union (isOpen_rightHalfPlane h_e)
    (isOpen_leftHalfPlane h_e) (disjoint_rightHalfPlane_leftHalfPlane h_e) hsub_u ?_
  refine ⟨fermiCoord h_e (0, -w / 2),
    mem_complementaryRegion_self (adjacentPoint_notMem_liftAxesSet ha he), ?_⟩
  have hnotL : fermiCoord h_e (0, -w / 2) ∉ leftHalfPlane h_e := by
    rw [fermiCoord_mem_leftHalfPlane_iff]; linarith
  have hnotR : fermiCoord h_e (0, -w / 2) ∉ Set.range (geodesicLine h_e) := fun h ↦ by
    have := infDist_fermiCoord_range_geodesicLine h_e 0 (-w / 2)
    rw [Metric.infDist_zero_of_mem h] at this
    linarith [abs_of_neg (by linarith : -w / 2 < 0)]
  have hu := (Set.ext_iff.mp (rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h_e)
    (fermiCoord h_e (0, -w / 2))).mpr (Set.mem_univ _)
  rcases hu with (hR | hL) | hL
  · exact hR
  · exact absurd hL hnotR
  · exact absurd hL hnotL

/-- `P` and `adjacentRegion r a h_e` are disjoint whenever `IsBoundaryEdge r a P h_e`. -/
theorem disjoint_adjacentRegion {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {P : Set ℍ} {h_e : PSL(2, ℝ)}
    (he : IsBoundaryEdge r a P h_e) :
    Disjoint P (adjacentRegion r a h_e) :=
  (disjoint_rightHalfPlane_leftHalfPlane h_e).symm.mono
    he.subset_leftHalfPlane (adjacentRegion_subset_rightHalfPlane ha he)

/-- `h_e * pslS` is a boundary edge of `adjacentRegion r a h_e`. -/
theorem isBoundaryEdge_adjacentRegion {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {P : Set ℍ} {h_e : PSL(2, ℝ)}
    (he : IsBoundaryEdge r a P h_e) :
    IsBoundaryEdge r a (adjacentRegion r a h_e) (h_e * TauCeti.pslS) := by
  let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
  have hw_pos : 0 < w := collarRadius_pos r ha.ne_one
  let S : Set ℍ := fermiCoord h_e '' (Set.univ ×ˢ Set.Ioo (-w) 0)
  have hS_conn : IsPreconnected S :=
    (convex_univ.prod (convex_Ioo (-w) 0)).isPreconnected.image _
      (fermiCoord h_e).continuous.continuousOn
  have hS_compl : S ⊆ (liftAxesSet r a)ᶜ := by
    rintro _ ⟨⟨t, s⟩, ⟨_, hsw, hs0⟩, rfl⟩
    exact notMem_liftAxesSet_collar r ha he.2.1 hs0.ne
      (by rw [abs_of_neg hs0]; linarith)
  have hS_sub : S ⊆ adjacentRegion r a h_e := by
    refine hS_conn.subset_connectedComponentIn ?_ hS_compl
    exact ⟨(0, -w / 2), ⟨trivial, by linarith, by linarith⟩, rfl⟩
  have hcl : geodesicLine h_e 0 ∈ closure (adjacentRegion r a h_e) := by
    rw [← fermiCoord_zero_snd h_e 0]
    have hlim : Tendsto (fun n : ℕ ↦ fermiCoord h_e (0, -w / ((n : ℝ) + 2)))
        atTop (𝓝 (fermiCoord h_e (0, 0))) := by
      refine (fermiCoord h_e).continuous.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds ?_)
      simpa using (tendsto_const_nhds (x := -w)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine mem_closure_of_tendsto hlim
      (Filter.Eventually.of_forall fun n ↦ hS_sub ⟨(0, -w / ((n : ℝ) + 2)), ⟨trivial, ?_, ?_⟩, rfl⟩)
    · have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
      have : w / ((n : ℝ) + 2) < w := div_lt_self hw_pos h1
      rw [neg_div]; linarith
    · rw [neg_div, neg_lt_zero]; positivity
  refine ⟨ha.ne_one, ?_, ?_, geodesicLine h_e 0, ?_, hcl⟩
  · rw [range_geodesicLine_mul_pslS]; exact he.2.1
  · rw [leftHalfPlane_mul_pslS]; exact adjacentRegion_subset_rightHalfPlane ha he
  · rw [range_geodesicLine_mul_pslS]; exact ⟨0, rfl⟩

end ComplementaryRegionsDisjoint

end TeichmullerSpace

end Fuchsian
