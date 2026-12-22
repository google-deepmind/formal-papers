module

public import PaperLib.Topology.SurfaceMappingClass.CellularSurface
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicSurface
public import PaperLib.Topology.SurfaceMappingClass.TriangulationToDisk
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

import PaperLib.Topology.SurfaceMappingClass.DiskPolygon
import PaperLib.Topology.SurfaceMappingClass.PolygonWordReduction
import PaperLib.Topology.SurfaceMappingClass.RegularPolygonEquiv
import PaperLib.Topology.SurfaceMappingClass.SurfaceOrientation

/-!
# Classification of Closed Orientable Cellular Surfaces

Proves the topological classification of closed orientable 2-manifolds equipped with a finite
polygonal cellular decomposition (`TopologicalSpace.CellularSurfaceComplex`): every such surface
is homeomorphic to the 2-sphere `S²`, the 2-torus `Circle × Circle`, or a closed hyperbolic
surface `HyperbolicSurface g hg` of genus `g ≥ 2`.

## Proof architecture

1. **Coning subdivision**: subdivides each regular `m`-gon (`3 ≤ m`) of `C` into `m` triangles
   meeting at the polygon center via `diskToRegularPolygon` and `diskPolarMap`, yielding an
   unoriented triangulation whose opposite darts always lie in distinct triangles.
2. **Homological orientation & dual connectivity** (`SurfaceOrientation.lean`): transports the
   manifold orientation `o : HomologicalOrientation S E 2` to model `ℂ`, flips negatively oriented
   triangles via complex conjugation, forces every side gluing to be orientation-reversing via open
   diamond embeddings, and deduces dual face-adjacency connectivity.
3. **Reduction & classification**: assembles `OrientedTriangulation`, passes to a single closed-disk
   polygon quotient via `triangulation_exists_diskPolyQuotient`, classifies via
   `diskPolyQuotient_classify`, and uniformizes genus `g ≥ 2` via
   `commPolygonQuotientHomeomorphHyperbolicSurface`.
-/

public section

noncomputable section

open Complex Module Real Set Topology unitInterval

namespace TopologicalSpace

/-! ### Section 1: Coning Subdivision of Regular Polygons -/

section PolygonConing

private lemma cellularSideRel_iff {face : Type} {sides : face → ℕ}
    {hsides : ∀ f, 3 ≤ sides f}
    {opp : Equiv.Perm (Σ f : face, Fin (sides f))}
    {sideSign : (Σ f : face, Fin (sides f)) → Bool}
    (p q : Σ f : face, regularPolygon (sides f)) :
    cellularSideRel sides hsides opp sideSign p q ↔
      ∃ (d : Σ f : face, Fin (sides f)) (s : I),
        have _ : NeZero (sides d.1) := ⟨by have := hsides d.1; omega⟩
        have _ : NeZero (sides (opp d).1) := ⟨by have := hsides (opp d).1; omega⟩
        p.1 = d.1 ∧ p.2.val = regularPolyParam (sides d.1) d.2 s ∧
        q.1 = (opp d).1 ∧
        q.2.val = regularPolyParam (sides (opp d).1) (opp d).2 (orientParam (sideSign d) s) :=
  Iff.rfl

private def triRad (z : stdTriangle) : I :=
  ⟨stdTriBary 0 z.val + stdTriBary 1 z.val, by
    have h := (mem_stdTriangle_iff z.val).mp z.property
    exact ⟨by linarith [h 0, h 1], by linarith [h 2, stdTriBary_sum z.val]⟩⟩

private def triEdgeParam (z : stdTriangle) : I :=
  ⟨if stdTriBary 0 z.val + stdTriBary 1 z.val = 0 then 0
    else stdTriBary 1 z.val / (stdTriBary 0 z.val + stdTriBary 1 z.val), by
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have h := (mem_stdTriangle_iff z.val).mp z.property
      have hpos : 0 < stdTriBary 0 z.val + stdTriBary 1 z.val :=
        lt_of_le_of_ne (by linarith [h 0, h 1]) (Ne.symm h0)
      exact ⟨div_nonneg (h 1) hpos.le, (div_le_one hpos).mpr (by linarith [h 0])⟩⟩

private def triSectorAng (m : ℕ) (hm : 3 ≤ m) (r : Fin m) (z : stdTriangle) : I :=
  ⟨((r.val : ℝ) + (triEdgeParam z : ℝ)) / m, by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hr : (r.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast r.isLt
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (triEdgeParam z).property.1) hmR.le,
      (div_le_one hmR).mpr (by linarith [(triEdgeParam z).property.2])⟩⟩

/-- Radial-sector map sending `stdTriangle` onto the `r`-th sector of the closed unit disk,
mapping side 0 to `diskArc m r`, vertex `v₂` to `0`, and sides 1, 2 to the bounding radii. -/
private def diskSector (m : ℕ) (hm : 3 ≤ m) (r : Fin m) (z : stdTriangle) :
    Metric.closedBall (0 : ℂ) 1 :=
  diskPolarMap (triRad z, triSectorAng m hm r z)

private lemma continuous_diskSector (m : ℕ) (hm : 3 ≤ m) (r : Fin m) :
    Continuous (diskSector m hm r) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_) _
  have hrad_cont : Continuous (fun z : stdTriangle ↦ stdTriBary 0 z.val + stdTriBary 1 z.val) :=
    ((continuous_stdTriBary 0).add (continuous_stdTriBary 1)).comp continuous_subtypeVal
  by_cases h0 : stdTriBary 0 z₀.val + stdTriBary 1 z₀.val = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hmem : {z : stdTriangle | stdTriBary 0 z.val + stdTriBary 1 z.val < ε} ∈ 𝓝 z₀ :=
      (isOpen_lt hrad_cont continuous_const).mem_nhds
        (by change stdTriBary 0 z₀.val + stdTriBary 1 z₀.val < ε; rw [h0]; exact hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hval0 : (diskSector m hm r z₀).val = 0 := by
      change (diskPolarMap (triRad z₀, triSectorAng m hm r z₀)).val = 0
      rw [diskPolarMap_val]; dsimp only [triRad]; rw [h0, zero_smul]
    have hval : (diskSector m hm r z).val =
        (stdTriBary 0 z.val + stdTriBary 1 z.val) •
          Complex.exp (2 * Real.pi * Complex.I * ((triSectorAng m hm r z : ℝ) : ℂ)) := by
      change (diskPolarMap (triRad z, triSectorAng m hm r z)).val = _
      rw [diskPolarMap_val]; rfl
    rw [dist_eq_norm]
    change ‖(diskSector m hm r z).val - (diskSector m hm r z₀).val‖ < ε
    rw [hval0, sub_zero, hval, norm_smul,
      Real.norm_of_nonneg (show 0 ≤
          stdTriBary 0 z.val + stdTriBary 1 z.val from (triRad z).property.1),
      norm_exp_two_pi_I_mul, mul_one]
    exact hball hz
  · let g : stdTriangle → ℂ := fun z ↦
      (stdTriBary 0 z.val + stdTriBary 1 z.val) •
        Complex.exp (2 * Real.pi * Complex.I *
          ((((r.val : ℝ) +
            stdTriBary 1 z.val / (stdTriBary 0 z.val + stdTriBary 1 z.val)) / m : ℝ) : ℂ))
    have hg_cont : ContinuousAt g z₀ := by
      have hb1 : ContinuousAt (fun z : stdTriangle ↦ stdTriBary 1 z.val) z₀ :=
        ((continuous_stdTriBary 1).comp continuous_subtypeVal).continuousAt
      have hdiv : ContinuousAt (fun z : stdTriangle ↦
          stdTriBary 1 z.val / (stdTriBary 0 z.val + stdTriBary 1 z.val)) z₀ :=
        hb1.div hrad_cont.continuousAt h0
      have hang : ContinuousAt (fun z : stdTriangle ↦
          ((((r.val : ℝ) +
            stdTriBary 1 z.val / (stdTriBary 0 z.val + stdTriBary 1 z.val)) / m : ℝ) : ℂ)) z₀ :=
        Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_const.add hdiv).div_const _)
      exact hrad_cont.continuousAt.smul
        (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hang))
    have hopen : IsOpen {z : stdTriangle | stdTriBary 0 z.val + stdTriBary 1 z.val ≠ 0} :=
      isOpen_ne.preimage hrad_cont
    refine hg_cont.congr (Filter.eventually_of_mem (hopen.mem_nhds h0) fun z hz ↦ ?_)
    have hne : stdTriBary 0 z.val + stdTriBary 1 z.val ≠ 0 := hz
    change g z = (diskPolarMap (triRad z, triSectorAng m hm r z)).val
    rw [diskPolarMap_val]
    simp only [g, triRad, triSectorAng, triEdgeParam, hne, ↓reduceIte]

private lemma diskSector_side0 (m : ℕ) (hm : 3 ≤ m) (r : Fin m) (s : I) :
    diskSector m hm r ⟨regularPolyParam 3 0 s, regularPolyParam_mem_regularPolygon 3 0 s⟩ =
      ⟨diskArc m r s, diskArc_mem_closedBall m r s⟩ := by
  have hb := stdTriBary_regularPolyParam_three 0 s
  have h0 : stdTriBary 0 (regularPolyParam 3 0 s) = 1 - (s : ℝ) := hb.1
  have h1 : stdTriBary 1 (regularPolyParam 3 0 s) = (s : ℝ) := hb.2.1
  apply Subtype.ext
  change (diskPolarMap _).val = diskArc m r s
  rw [diskPolarMap_val, diskArc_def]
  simp only [triRad, triSectorAng, triEdgeParam, h0, h1, sub_add_cancel, one_ne_zero, ↓reduceIte,
    div_one, one_smul]
  congr 1; push_cast; ring

private lemma diskSector_spoke_glue (m : ℕ) [NeZero m] (hm : 3 ≤ m) (r : Fin m) (s : I) :
    diskSector m hm r ⟨regularPolyParam 3 1 s, regularPolyParam_mem_regularPolygon 3 1 s⟩ =
    diskSector m hm (r + 1) ⟨regularPolyParam 3 2 (unitInterval.symm s),
      regularPolyParam_mem_regularPolygon 3 2 (unitInterval.symm s)⟩ := by
  have hb1 := stdTriBary_regularPolyParam_three 1 s
  have hb2 := stdTriBary_regularPolyParam_three 2 (unitInterval.symm s)
  have h10 : stdTriBary 0 (regularPolyParam 3 1 s) = 0 := by simpa using hb1.2.2
  have h11 : stdTriBary 1 (regularPolyParam 3 1 s) = 1 - (s : ℝ) := hb1.1
  have h20 : stdTriBary 0 (regularPolyParam 3 2 (unitInterval.symm s)) = 1 - (s : ℝ) := by
    simpa [unitInterval.coe_symm_eq] using hb2.2.1
  have h21 : stdTriBary 1 (regularPolyParam 3 2 (unitInterval.symm s)) = 0 := by
    simpa using hb2.2.2
  dsimp only [diskSector]
  rw [diskPolarMap_eq_iff]
  by_cases hs : 1 - (s : ℝ) = 0
  · left; exact ⟨Subtype.ext (by simp [triRad, h10, h11, hs]),
      Subtype.ext (by simp [triRad, h20, h21, hs])⟩
  · right
    refine ⟨Subtype.ext (by simp [triRad, h10, h11, h20, h21]), ?_⟩
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht1 : (triEdgeParam ⟨regularPolyParam 3 1 s,
        regularPolyParam_mem_regularPolygon 3 1 s⟩ : ℝ) = 1 := by
      dsimp only [triEdgeParam]; simp only [h10, h11, zero_add, hs, ↓reduceIte]; exact div_self hs
    have ht2 : (triEdgeParam ⟨regularPolyParam 3 2 (unitInterval.symm s),
        regularPolyParam_mem_regularPolygon 3 2 (unitInterval.symm s)⟩ : ℝ) = 0 := by
      dsimp only [triEdgeParam]; simp only [h20, h21, add_zero, hs, ↓reduceIte, zero_div]
    have hr1 : (r + 1).val = (r.val + 1) % m := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
    by_cases hlt : r.val + 1 < m
    · left; apply Subtype.ext
      simp only [triSectorAng, ht1, ht2, add_zero, hr1, Nat.mod_eq_of_lt hlt, Nat.cast_add,
        Nat.cast_one]
    · have heq : r.val + 1 = m := by omega
      right; right
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · simp only [triSectorAng, ht1]
        rw [← Nat.cast_one, ← Nat.cast_add, heq, div_self hm0]; rfl
      · simp only [triSectorAng, ht2, add_zero, hr1, heq, Nat.mod_self, Nat.cast_zero, zero_div]
        rfl

private lemma stdTriangle_eq_v2_of_rad_zero {z : stdTriangle}
    (h0 : stdTriBary 0 z.val + stdTriBary 1 z.val = 0) :
    z = ⟨regularPolyVertex 3 2, regularPolyVertex_mem_regularPolygon 3 2⟩ := by
  have h := (mem_stdTriangle_iff z.val).mp z.property
  have hb0 : stdTriBary 0 z.val = 0 := by linarith [h 0, h 1]
  have hb1 : stdTriBary 1 z.val = 0 := by linarith [h 0, h 1]
  have hb2 : stdTriBary 2 z.val = 1 := by linarith [stdTriBary_sum z.val]
  apply Subtype.ext
  rw [← stdTriBary_reconstruct z.val, hb0, hb1, hb2]; simp

private lemma stdTriangle_eq_side1_of_bary0_zero {z : stdTriangle}
    (h0 : stdTriBary 0 z.val = 0) :
    z.val = regularPolyParam 3 1 ⟨1 - stdTriBary 1 z.val, by
      have h := (mem_stdTriangle_iff z.val).mp z.property
      exact ⟨by linarith [h 2, stdTriBary_sum z.val], by linarith [h 1]⟩⟩ := by
  let s : I := ⟨1 - stdTriBary 1 z.val, by
    have h := (mem_stdTriangle_iff z.val).mp z.property
    exact ⟨by linarith [h 2, stdTriBary_sum z.val], by linarith [h 1]⟩⟩
  have hb := stdTriBary_regularPolyParam_three 1 s
  have hc0 : stdTriBary 0 (regularPolyParam 3 1 s) = 0 := by simpa using hb.2.2
  have hc1 : stdTriBary 1 (regularPolyParam 3 1 s) = stdTriBary 1 z.val := by
    simpa [s] using hb.1
  have hc2 : stdTriBary 2 (regularPolyParam 3 1 s) = stdTriBary 2 z.val := by
    have h1 : stdTriBary 2 (regularPolyParam 3 1 s) = 1 - stdTriBary 1 z.val := by
      simpa [s] using hb.2.1
    linarith [stdTriBary_sum z.val]
  have hL := stdTriBary_reconstruct z.val
  have hR := stdTriBary_reconstruct (regularPolyParam 3 1 s)
  rw [h0] at hL; rw [hc0, hc1, hc2] at hR
  exact hL.symm.trans hR

private lemma stdTriangle_eq_side2_of_bary1_zero {z : stdTriangle}
    (h1 : stdTriBary 1 z.val = 0) :
    z.val = regularPolyParam 3 2 ⟨stdTriBary 0 z.val, by
      have h := (mem_stdTriangle_iff z.val).mp z.property
      exact ⟨h 0, by linarith [h 2, stdTriBary_sum z.val]⟩⟩ := by
  let s : I := ⟨stdTriBary 0 z.val, by
    have h := (mem_stdTriangle_iff z.val).mp z.property
    exact ⟨h 0, by linarith [h 2, stdTriBary_sum z.val]⟩⟩
  have hb := stdTriBary_regularPolyParam_three 2 s
  have hc0 : stdTriBary 0 (regularPolyParam 3 2 s) = stdTriBary 0 z.val := by
    simpa [s] using hb.2.1
  have hc1 : stdTriBary 1 (regularPolyParam 3 2 s) = 0 := by simpa using hb.2.2
  have hc2 : stdTriBary 2 (regularPolyParam 3 2 s) = stdTriBary 2 z.val := by
    have h2 : stdTriBary 2 (regularPolyParam 3 2 s) = 1 - stdTriBary 0 z.val := by
      simpa [s] using hb.1
    linarith [stdTriBary_sum z.val]
  have hL := stdTriBary_reconstruct z.val
  have hR := stdTriBary_reconstruct (regularPolyParam 3 2 s)
  rw [h1] at hL; rw [hc0, hc1, hc2] at hR
  exact hL.symm.trans hR

private lemma diskSector_surj (m : ℕ) (hm : 3 ≤ m) (w : Metric.closedBall (0 : ℂ) 1) :
    ∃ (r : Fin m) (z : stdTriangle), diskSector m hm r z = w := by
  obtain ⟨⟨ρ, u⟩, rfl⟩ := diskPolarMap_surjective w
  by_cases hρ : (ρ : ℝ) = 0
  · refine ⟨⟨0, by omega⟩,
      ⟨regularPolyVertex 3 2, regularPolyVertex_mem_regularPolygon 3 2⟩, ?_⟩
    dsimp only [diskSector]; rw [diskPolarMap_eq_iff]; left
    have hc := stdTriBary_comb 0 (a := 0) (b := 0) (c := 1) (by ring)
    simp only [zero_smul, one_smul, zero_add] at hc
    exact ⟨Subtype.ext (by simp [triRad, hc.1, hc.2.1]), Subtype.ext hρ⟩
  · let u' : I := if (u : ℝ) = 1 then 0 else u
    have hu'_eq : diskPolarMap (ρ, u') = diskPolarMap (ρ, u) := by
      rw [diskPolarMap_eq_iff]; right; refine ⟨rfl, ?_⟩
      by_cases hu1 : (u : ℝ) = 1
      · right; left; exact ⟨by simp [u', hu1], Subtype.ext hu1⟩
      · left; simp [u', hu1]
    have hu'_lt : (u' : ℝ) < 1 := by
      by_cases hu1 : (u : ℝ) = 1
      · simp [u', hu1]
      · exact lt_of_le_of_ne (by simpa [u', hu1] using u.property.2) (by simp [u', hu1])
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let k : ℕ := Nat.floor ((u' : ℝ) * m)
    have hk_lt : k < m := (Nat.floor_lt (mul_nonneg u'.property.1 hmR.le)).mpr (by nlinarith)
    let r : Fin m := ⟨k, hk_lt⟩
    let t : ℝ := (u' : ℝ) * m - k
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (mul_nonneg u'.property.1 hmR.le))
    have ht1 : t ≤ 1 := by linarith [Nat.lt_floor_add_one ((u' : ℝ) * m)]
    let a : ℝ := (ρ : ℝ) * (1 - t)
    let b : ℝ := (ρ : ℝ) * t
    let c : ℝ := 1 - (ρ : ℝ)
    have habc : a + b + c = 1 := by dsimp only [a, b, c]; ring
    let zℂ : ℂ := a • regularPolyVertex 3 0 + b • regularPolyVertex 3 1 +
      c • regularPolyVertex 3 2
    have hbz := stdTriBary_comb 0 habc
    have hbz0 : stdTriBary 0 zℂ = a := hbz.1
    have hbz1 : stdTriBary 1 zℂ = b := hbz.2.1
    have hbz2 : stdTriBary 2 zℂ = c := hbz.2.2
    have hz_mem : zℂ ∈ stdTriangle := (mem_stdTriangle_iff zℂ).mpr fun j ↦ by
      rcases j with ⟨j, hj⟩; interval_cases j
      · change 0 ≤ stdTriBary 0 zℂ; rw [hbz0]; exact mul_nonneg ρ.property.1 (by linarith)
      · change 0 ≤ stdTriBary 1 zℂ; rw [hbz1]; exact mul_nonneg ρ.property.1 ht0
      · change 0 ≤ stdTriBary 2 zℂ; rw [hbz2]; linarith [ρ.property.2]
    refine ⟨r, ⟨zℂ, hz_mem⟩, ?_⟩
    rw [← hu'_eq]; dsimp only [diskSector]
    congr 1; apply Prod.ext
    · apply Subtype.ext; dsimp only [triRad]; rw [hbz0, hbz1]; dsimp only [a, b]; ring
    · apply Subtype.ext
      have hab : a + b = (ρ : ℝ) := by dsimp only [a, b]; ring
      dsimp only [triSectorAng, triEdgeParam, r]
      simp only [hbz0, hbz1, hab, hρ, ↓reduceIte]
      have hdiv : b / (ρ : ℝ) = t := mul_div_cancel_left₀ t hρ
      rw [hdiv]; dsimp only [t]; field_simp [hmR.ne']; ring

/-- Spoke-gluing equivalence on `Fin m × stdTriangle` inside a single coned `m`-gon (`3 ≤ m`). -/
private def spokeStep (m : ℕ) [NeZero m] (x y : Fin m × stdTriangle) : Prop :=
  ∃ (r : Fin m) (s : I),
    (x.1 = r ∧ x.2.val = regularPolyParam 3 1 s ∧
      y.1 = r + 1 ∧ y.2.val = regularPolyParam 3 2 (unitInterval.symm s)) ∨
    (x.1 = r ∧ x.2.val = regularPolyParam 3 2 s ∧
      y.1 = r - 1 ∧ y.2.val = regularPolyParam 3 1 (unitInterval.symm s))

private lemma spoke_center_eqv {m : ℕ} [NeZero m] (r₁ r₂ : Fin m) :
    Relation.EqvGen (spokeStep m)
      (r₁, ⟨regularPolyVertex 3 2, regularPolyVertex_mem_regularPolygon 3 2⟩)
      (r₂, ⟨regularPolyVertex 3 2, regularPolyVertex_mem_regularPolygon 3 2⟩) := by
  have hstep : ∀ r : Fin m, Relation.EqvGen (spokeStep m)
      (r, ⟨regularPolyVertex 3 2, regularPolyVertex_mem_regularPolygon 3 2⟩)
      (r + 1, ⟨regularPolyVertex 3 2, regularPolyVertex_mem_regularPolygon 3 2⟩) := fun r ↦
    Relation.EqvGen.rel _ _ ⟨r, 1, Or.inl ⟨rfl, by simp, rfl, by simp⟩⟩
  have hadd : ∀ (k : ℕ) (r : Fin m), Relation.EqvGen (spokeStep m)
      (r, ⟨regularPolyVertex 3 2, regularPolyVertex_mem_regularPolygon 3 2⟩)
      (r + Fin.ofNat m k,
        ⟨regularPolyVertex 3 2, regularPolyVertex_mem_regularPolygon 3 2⟩) := by
    intro k
    induction k with
    | zero => intro r; simpa using Relation.EqvGen.refl _
    | succ k ih =>
      intro r
      have hof : Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 := by
        apply Fin.ext; simp [Fin.val_add, Nat.add_mod]
      rw [hof, ← add_assoc]
      exact (ih r).trans _ _ _ (hstep (r + Fin.ofNat m k))
  have hcast : Fin.ofNat m (r₂ - r₁).val = r₂ - r₁ :=
    Fin.ext (Nat.mod_eq_of_lt (r₂ - r₁).isLt)
  simpa only [hcast, add_sub_cancel] using hadd (r₂ - r₁).val r₁

private lemma diskSector_eq_imp_spoke {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {r₁ r₂ : Fin m} {z₁ z₂ : stdTriangle}
    (heq : diskSector m hm r₁ z₁ = diskSector m hm r₂ z₂) :
    Relation.EqvGen (spokeStep m) (r₁, z₁) (r₂, z₂) := by
  dsimp only [diskSector] at heq
  rw [diskPolarMap_eq_iff] at heq
  rcases heq with ⟨hρ1, hρ2⟩ | ⟨hρ, hu⟩
  · rw [stdTriangle_eq_v2_of_rad_zero (congrArg Subtype.val hρ1),
      stdTriangle_eq_v2_of_rad_zero (congrArg Subtype.val hρ2)]
    exact spoke_center_eqv r₁ r₂
  · have hρval :
        stdTriBary 0 z₁.val + stdTriBary 1 z₁.val = stdTriBary 0 z₂.val + stdTriBary 1 z₂.val :=
      congrArg Subtype.val hρ
    by_cases hρ0 : stdTriBary 0 z₁.val + stdTriBary 1 z₁.val = 0
    · rw [stdTriangle_eq_v2_of_rad_zero hρ0,
        stdTriangle_eq_v2_of_rad_zero (hρval.symm.trans hρ0)]
      exact spoke_center_eqv r₁ r₂
    · have hρ0' : stdTriBary 0 z₂.val + stdTriBary 1 z₂.val ≠ 0 := hρval ▸ hρ0
      have hρpos : 0 < stdTriBary 0 z₁.val + stdTriBary 1 z₁.val :=
        lt_of_le_of_ne (triRad z₁).property.1 (Ne.symm hρ0)
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      set t₁ := (triEdgeParam z₁ : ℝ)
      set t₂ := (triEdgeParam z₂ : ℝ)
      have ht1_eq : t₁ = stdTriBary 1 z₁.val / (stdTriBary 0 z₁.val + stdTriBary 1 z₁.val) := by
        dsimp only [t₁, triEdgeParam]; simp only [hρ0, ↓reduceIte]
      have ht2_eq : t₂ = stdTriBary 1 z₂.val / (stdTriBary 0 z₂.val + stdTriBary 1 z₂.val) := by
        dsimp only [t₂, triEdgeParam]; simp only [hρ0', ↓reduceIte]
      have ht1_mem := (triEdgeParam z₁).property
      have ht2_mem := (triEdgeParam z₂).property
      have hstep12 : ∀ (hr : r₂ = r₁ + 1) (ht1 : t₁ = 1) (ht2 : t₂ = 0),
          Relation.EqvGen (spokeStep m) (r₁, z₁) (r₂, z₂) := fun hr ht1 ht2 ↦ by
        have hb1 : stdTriBary 1 z₁.val = stdTriBary 0 z₁.val + stdTriBary 1 z₁.val := by
          rw [ht1_eq] at ht1; exact (div_eq_one_iff_eq hρ0).mp ht1
        have ha1 : stdTriBary 0 z₁.val = 0 := by linarith
        have hb2 : stdTriBary 1 z₂.val = 0 := by
          rw [ht2_eq] at ht2; exact (div_eq_zero_iff.mp ht2).resolve_right hρ0'
        have ha2 : stdTriBary 0 z₂.val = stdTriBary 1 z₁.val := by linarith
        let s : I := ⟨1 - stdTriBary 1 z₁.val, by
          have h := (mem_stdTriangle_iff z₁.val).mp z₁.property
          exact ⟨by linarith [h 2, stdTriBary_sum z₁.val], by linarith [h 1]⟩⟩
        have hs1 : z₁.val = regularPolyParam 3 1 s := stdTriangle_eq_side1_of_bary0_zero ha1
        have hs2 : z₂.val = regularPolyParam 3 2 (unitInterval.symm s) := by
          have := stdTriangle_eq_side2_of_bary1_zero hb2
          convert this using 2; apply Subtype.ext; simp [s, unitInterval.coe_symm_eq, ha2]
        exact Relation.EqvGen.rel _ _ ⟨r₁, s, Or.inl ⟨rfl, hs1, hr, hs2⟩⟩
      have hstep21 : ∀ (hr : r₂ = r₁ - 1) (ht1 : t₁ = 0) (ht2 : t₂ = 1),
          Relation.EqvGen (spokeStep m) (r₁, z₁) (r₂, z₂) := fun hr ht1 ht2 ↦ by
        have hb1 : stdTriBary 1 z₁.val = 0 := by
          rw [ht1_eq] at ht1; exact (div_eq_zero_iff.mp ht1).resolve_right hρ0
        have hb2 : stdTriBary 1 z₂.val = stdTriBary 0 z₂.val + stdTriBary 1 z₂.val := by
          rw [ht2_eq] at ht2; exact (div_eq_one_iff_eq hρ0').mp ht2
        have ha2 : stdTriBary 0 z₂.val = 0 := by linarith
        have hb2' : stdTriBary 1 z₂.val = stdTriBary 0 z₁.val := by linarith
        let s : I := ⟨stdTriBary 0 z₁.val, by
          have h := (mem_stdTriangle_iff z₁.val).mp z₁.property
          exact ⟨h 0, by linarith [h 2, stdTriBary_sum z₁.val]⟩⟩
        have hs1 : z₁.val = regularPolyParam 3 2 s := stdTriangle_eq_side2_of_bary1_zero hb1
        have hs2 : z₂.val = regularPolyParam 3 1 (unitInterval.symm s) := by
          have := stdTriangle_eq_side1_of_bary0_zero ha2
          convert this using 2; apply Subtype.ext; simp [s, unitInterval.coe_symm_eq, hb2']
        exact Relation.EqvGen.rel _ _ ⟨r₁, s, Or.inr ⟨rfl, hs1, hr, hs2⟩⟩
      rcases hu with hu_eq | ⟨hu0, hu1⟩ | ⟨hu1, hu0⟩
      · have hval : ((r₁.val : ℝ) + t₁) / m = ((r₂.val : ℝ) + t₂) / m :=
          congrArg Subtype.val hu_eq
        have hsum : (r₁.val : ℝ) + t₁ = (r₂.val : ℝ) + t₂ :=
          (div_left_inj₀ hmR.ne').mp hval
        rcases lt_trichotomy r₁.val r₂.val with hlt | heqr | hgt
        · have hge : (r₁.val : ℝ) + 1 ≤ (r₂.val : ℝ) := by exact_mod_cast hlt
          have hrt : r₂.val = r₁.val + 1 := by
            have : (r₂.val : ℝ) ≤ (r₁.val : ℝ) + 1 := by linarith [ht1_mem.2, ht2_mem.1]
            have : r₂.val ≤ r₁.val + 1 := by exact_mod_cast this
            omega
          have ht1 : t₁ = 1 := by linarith [ht1_mem.2, ht2_mem.1]
          have ht2 : t₂ = 0 := by linarith [ht1_mem.2, ht2_mem.1]
          have hr2 : r₂ = r₁ + 1 := Fin.ext (by
            rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m),
              Nat.mod_eq_of_lt (by omega)]; exact hrt)
          exact hstep12 hr2 ht1 ht2
        · have hr : r₁ = r₂ := Fin.ext heqr
          subst hr
          have ht : t₁ = t₂ := by linarith
          rw [ht1_eq, ht2_eq, hρval] at ht
          have hb1 : stdTriBary 1 z₁.val = stdTriBary 1 z₂.val := (div_left_inj₀ hρ0').mp ht
          have hb0 : stdTriBary 0 z₁.val = stdTriBary 0 z₂.val := by linarith
          have hb2 : stdTriBary 2 z₁.val = stdTriBary 2 z₂.val := by
            linarith [stdTriBary_sum z₁.val, stdTriBary_sum z₂.val]
          have hz : z₁ = z₂ := Subtype.ext (by
            rw [← stdTriBary_reconstruct z₁.val, ← stdTriBary_reconstruct z₂.val,
              hb0, hb1, hb2])
          rw [hz]; exact Relation.EqvGen.refl _
        · have hge : (r₂.val : ℝ) + 1 ≤ (r₁.val : ℝ) := by exact_mod_cast hgt
          have hrt : r₁.val = r₂.val + 1 := by
            have : (r₁.val : ℝ) ≤ (r₂.val : ℝ) + 1 := by linarith [ht2_mem.2, ht1_mem.1]
            have : r₁.val ≤ r₂.val + 1 := by exact_mod_cast this
            omega
          have ht1 : t₁ = 0 := by linarith [ht2_mem.2, ht1_mem.1]
          have ht2 : t₂ = 1 := by linarith [ht2_mem.2, ht1_mem.1]
          have hr1 : r₁ = r₂ + 1 := Fin.ext (by
            rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m),
              Nat.mod_eq_of_lt (by omega)]; exact hrt)
          exact hstep21 (by rw [hr1, add_sub_cancel_right]) ht1 ht2
      · have h0 : ((r₁.val : ℝ) + t₁) / m = 0 := congrArg Subtype.val hu0
        have h1 : ((r₂.val : ℝ) + t₂) / m = 1 := congrArg Subtype.val hu1
        have hs0 : (r₁.val : ℝ) + t₁ = 0 := (div_eq_zero_iff.mp h0).resolve_right hmR.ne'
        have hs1 : (r₂.val : ℝ) + t₂ = m := (div_eq_one_iff_eq hmR.ne').mp h1
        have hr10 : r₁.val = 0 := by
          have : (r₁.val : ℝ) = 0 := by
            linarith [Nat.cast_nonneg (α := ℝ) r₁.val, ht1_mem.1]
          exact_mod_cast this
        have ht1 : t₁ = 0 := by linarith [Nat.cast_nonneg (α := ℝ) r₁.val, ht1_mem.1]
        have hr2_le : (r₂.val : ℝ) + 1 ≤ m := by exact_mod_cast r₂.isLt
        have hr2m : r₂.val + 1 = m := by
          have : (r₂.val : ℝ) + 1 = m := by linarith [ht2_mem.2]
          exact_mod_cast this
        have ht2 : t₂ = 1 := by linarith [ht2_mem.2]
        have hr1 : r₁ = r₂ + 1 := Fin.ext (by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), hr2m,
            Nat.mod_self, hr10])
        exact hstep21 (by rw [hr1, add_sub_cancel_right]) ht1 ht2
      · have h1 : ((r₁.val : ℝ) + t₁) / m = 1 := congrArg Subtype.val hu1
        have h0 : ((r₂.val : ℝ) + t₂) / m = 0 := congrArg Subtype.val hu0
        have hs1 : (r₁.val : ℝ) + t₁ = m := (div_eq_one_iff_eq hmR.ne').mp h1
        have hs0 : (r₂.val : ℝ) + t₂ = 0 := (div_eq_zero_iff.mp h0).resolve_right hmR.ne'
        have hr20 : r₂.val = 0 := by
          have : (r₂.val : ℝ) = 0 := by
            linarith [Nat.cast_nonneg (α := ℝ) r₂.val, ht2_mem.1]
          exact_mod_cast this
        have ht2 : t₂ = 0 := by linarith [Nat.cast_nonneg (α := ℝ) r₂.val, ht2_mem.1]
        have hr1_le : (r₁.val : ℝ) + 1 ≤ m := by exact_mod_cast r₁.isLt
        have hr1m : r₁.val + 1 = m := by
          have : (r₁.val : ℝ) + 1 = m := by linarith [ht1_mem.2]
          exact_mod_cast this
        have ht1 : t₁ = 1 := by linarith [ht1_mem.2]
        have hr2 : r₂ = r₁ + 1 := Fin.ext (by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), hr1m,
            Nat.mod_self, hr20])
        exact hstep12 hr2 ht1 ht2

/-- Coning map from `stdTriangle` onto the `r`-th sector of `regularPolygon m` (`3 ≤ m`). -/
private def coneMap (m : ℕ) (hm : 3 ≤ m) (r : Fin m) (z : stdTriangle) : regularPolygon m :=
  diskToRegularPolygon m hm (diskSector m hm r z)

private lemma continuous_coneMap (m : ℕ) (hm : 3 ≤ m) (r : Fin m) :
    Continuous (coneMap m hm r) :=
  (diskToRegularPolygon m hm).continuous.comp (continuous_diskSector m hm r)

private lemma coneMap_side0 (m : ℕ) [NeZero m] (hm : 3 ≤ m) (r : Fin m) (s : I) :
    coneMap m hm r ⟨regularPolyParam 3 0 s, regularPolyParam_mem_regularPolygon 3 0 s⟩ =
      ⟨regularPolyParam m r s, regularPolyParam_mem_regularPolygon m r s⟩ := by
  apply Subtype.ext
  dsimp only [coneMap]
  rw [diskSector_side0 m hm r s, diskToRegularPolygon_diskArc]

private lemma coneMap_spoke_glue (m : ℕ) [NeZero m] (hm : 3 ≤ m) (r : Fin m) (s : I) :
    coneMap m hm r ⟨regularPolyParam 3 1 s, regularPolyParam_mem_regularPolygon 3 1 s⟩ =
    coneMap m hm (r + 1) ⟨regularPolyParam 3 2 (unitInterval.symm s),
      regularPolyParam_mem_regularPolygon 3 2 (unitInterval.symm s)⟩ :=
  congrArg (diskToRegularPolygon m hm) (diskSector_spoke_glue m hm r s)

private lemma coneMap_surj (m : ℕ) (hm : 3 ≤ m) (w : regularPolygon m) :
    ∃ (r : Fin m) (z : stdTriangle), coneMap m hm r z = w := by
  obtain ⟨r, z, hz⟩ := diskSector_surj m hm ((diskToRegularPolygon m hm).symm w)
  exact ⟨r, z, by dsimp only [coneMap]; rw [hz, Homeomorph.apply_symm_apply]⟩

private lemma coneMap_eq_imp_spoke {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {r₁ r₂ : Fin m} {z₁ z₂ : stdTriangle}
    (heq : coneMap m hm r₁ z₁ = coneMap m hm r₂ z₂) :
    Relation.EqvGen (spokeStep m) (r₁, z₁) (r₂, z₂) :=
  diskSector_eq_imp_spoke hm ((diskToRegularPolygon m hm).injective heq)

/-- Triangle face index obtained by coning every polygonal face of `C`. -/
private abbrev ConeTriFace {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S) : Type :=
  Σ f : C.face, Fin (C.sides f)

/-- Side-pairing involution on the coned triangulation darts `ConeTriFace C × Fin 3`. -/
private def coneOpp {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S) :
    Equiv.Perm (ConeTriFace C × Fin 3) where
  toFun e :=
    let _ : NeZero (C.sides e.1.1) := ⟨by have := C.sides_ge e.1.1; omega⟩
    match e.2 with
    | 0 => (C.opp e.1, 0)
    | 1 => (⟨e.1.1, e.1.2 + 1⟩, 2)
    | 2 => (⟨e.1.1, e.1.2 - 1⟩, 1)
  invFun e :=
    let _ : NeZero (C.sides e.1.1) := ⟨by have := C.sides_ge e.1.1; omega⟩
    match e.2 with
    | 0 => (C.opp e.1, 0)
    | 1 => (⟨e.1.1, e.1.2 + 1⟩, 2)
    | 2 => (⟨e.1.1, e.1.2 - 1⟩, 1)
  left_inv e := by
    rcases e with ⟨⟨f, r⟩, ⟨j, hj⟩⟩
    have _ : NeZero (C.sides f) := ⟨by have := C.sides_ge f; omega⟩
    interval_cases j
    · exact Prod.ext (C.opp_invol ⟨f, r⟩) rfl
    · exact Prod.ext (Sigma.ext rfl (heq_of_eq (add_sub_cancel_right r 1))) rfl
    · exact Prod.ext (Sigma.ext rfl (heq_of_eq (sub_add_cancel r 1))) rfl
  right_inv e := by
    rcases e with ⟨⟨f, r⟩, ⟨j, hj⟩⟩
    have _ : NeZero (C.sides f) := ⟨by have := C.sides_ge f; omega⟩
    interval_cases j
    · exact Prod.ext (C.opp_invol ⟨f, r⟩) rfl
    · exact Prod.ext (Sigma.ext rfl (heq_of_eq (add_sub_cancel_right r 1))) rfl
    · exact Prod.ext (Sigma.ext rfl (heq_of_eq (sub_add_cancel r 1))) rfl

private lemma coneOpp_invol {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S) :
    Function.Involutive (coneOpp C) := fun e ↦ (coneOpp C).left_inv e

private lemma coneOpp_fst_ne {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S)
    (e : ConeTriFace C × Fin 3) : (coneOpp C e).1 ≠ e.1 := by
  rcases e with ⟨⟨f, r⟩, ⟨j, hj⟩⟩
  have hm := C.sides_ge f
  have _ : NeZero (C.sides f) := ⟨by omega⟩
  have h1ne : ∀ x : Fin (C.sides f), x + 1 ≠ x := fun x hx ↦ by
    have hv := congrArg Fin.val hx
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < C.sides f)] at hv
    by_cases hlt : x.val + 1 < C.sides f
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : x.val + 1 = C.sides f := by omega
      rw [this, Nat.mod_self] at hv; omega
  interval_cases j
  · exact C.opp_ne ⟨f, r⟩
  · intro h; exact h1ne r (eq_of_heq (Sigma.mk.inj h).2)
  · intro h
    have hr : r - 1 = r := eq_of_heq (Sigma.mk.inj h).2
    exact h1ne (r - 1) (by rw [sub_add_cancel]; exact hr.symm)

/-- Side-gluing orientation flags on the coned triangulation darts. -/
private def coneSign {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S)
    (e : ConeTriFace C × Fin 3) : Bool :=
  match e.2 with
  | 0 => C.sideSign e.1
  | 1 => false
  | 2 => false

private lemma coneSign_opp {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S)
    (e : ConeTriFace C × Fin 3) : coneSign C (coneOpp C e) = coneSign C e := by
  rcases e with ⟨⟨f, r⟩, ⟨j, hj⟩⟩
  interval_cases j
  · exact C.sideSign_opp ⟨f, r⟩
  · rfl
  · rfl

/-- Continuous map from the coned triangles `ConeTriFace C × stdTriangle` onto `S`. -/
private def coneTriMap {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S)
    (p : ConeTriFace C × stdTriangle) : S :=
  C.map p.1.1 (coneMap (C.sides p.1.1) (C.sides_ge p.1.1) p.1.2 p.2)

private lemma coneTriMap_continuous {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S)
    (t : ConeTriFace C) : Continuous (fun z : stdTriangle ↦ coneTriMap C (t, z)) :=
  (C.map_continuous t.1).comp (continuous_coneMap (C.sides t.1) (C.sides_ge t.1) t.2)

private lemma coneTriMap_surjective {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S) :
    Function.Surjective (coneTriMap C) := fun x ↦ by
  obtain ⟨f, w, rfl⟩ := C.map_surjective x
  obtain ⟨r, z, hz⟩ := coneMap_surj (C.sides f) (C.sides_ge f) w
  exact ⟨(⟨f, r⟩, z), congrArg (C.map f) hz⟩

private lemma spoke_to_coneRel {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S)
    (f : C.face) {a b : Fin (C.sides f) × stdTriangle}
    (h : @Relation.EqvGen _ (@spokeStep (C.sides f) ⟨by have := C.sides_ge f; omega⟩) a b) :
    Relation.EqvGen (unorientedTriRel (coneOpp C) (coneSign C))
      (⟨f, a.1⟩, a.2) (⟨f, b.1⟩, b.2) := by
  have _ : NeZero (C.sides f) := ⟨by have := C.sides_ge f; omega⟩
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
  | rel x y hxy =>
    rcases hxy with ⟨r, s, ⟨hx1, hx2, hy1, hy2⟩ | ⟨hx1, hx2, hy1, hy2⟩⟩
    · refine Relation.EqvGen.rel _ _
        ((unorientedTriRel_iff _ _ _ _).mpr ⟨⟨f, r⟩, 1, s, ?_, hx2, ?_, ?_⟩)
      · exact congrArg (Sigma.mk f) hx1
      · exact congrArg (Sigma.mk f) hy1
      · simpa only [coneOpp, coneSign, Equiv.coe_fn_mk, orientParam_false] using hy2
    · refine Relation.EqvGen.rel _ _
        ((unorientedTriRel_iff _ _ _ _).mpr ⟨⟨f, r⟩, 2, s, ?_, hx2, ?_, ?_⟩)
      · exact congrArg (Sigma.mk f) hx1
      · exact congrArg (Sigma.mk f) hy1
      · simpa only [coneOpp, coneSign, Equiv.coe_fn_mk, orientParam_false] using hy2

private lemma coneTriMap_eq_iff {S : Type} [TopologicalSpace S] (C : CellularSurfaceComplex S)
    (p q : ConeTriFace C × stdTriangle) :
    coneTriMap C p = coneTriMap C q ↔
      Relation.EqvGen (unorientedTriRel (coneOpp C) (coneSign C)) p q := by
  constructor
  · intro heq
    let pPoly : Σ f : C.face, regularPolygon (C.sides f) :=
      ⟨p.1.1, coneMap (C.sides p.1.1) (C.sides_ge p.1.1) p.1.2 p.2⟩
    let qPoly : Σ f : C.face, regularPolygon (C.sides f) :=
      ⟨q.1.1, coneMap (C.sides q.1.1) (C.sides_ge q.1.1) q.1.2 q.2⟩
    have hcell : Relation.EqvGen (cellularSideRel C.sides C.sides_ge C.opp C.sideSign)
        pPoly qPoly := (C.map_eq_iff pPoly qPoly).mp heq
    suffices ∀ a b : Σ f : C.face, regularPolygon (C.sides f),
        Relation.EqvGen (cellularSideRel C.sides C.sides_ge C.opp C.sideSign) a b →
        ∀ (ra : Fin (C.sides a.1)) (za : stdTriangle)
          (rb : Fin (C.sides b.1)) (zb : stdTriangle),
          coneMap (C.sides a.1) (C.sides_ge a.1) ra za = a.2 →
          coneMap (C.sides b.1) (C.sides_ge b.1) rb zb = b.2 →
          Relation.EqvGen (unorientedTriRel (coneOpp C) (coneSign C))
            (⟨a.1, ra⟩, za) (⟨b.1, rb⟩, zb) by
      exact this pPoly qPoly hcell p.1.2 p.2 q.1.2 q.2 rfl rfl
    intro a b hab
    induction hab with
    | refl x =>
      intro ra za rb zb ha hb
      have _ : NeZero (C.sides x.1) := ⟨by have := C.sides_ge x.1; omega⟩
      exact spoke_to_coneRel C x.1 (coneMap_eq_imp_spoke (C.sides_ge x.1) (ha.trans hb.symm))
    | symm _ _ _ ih =>
      intro ra za rb zb ha hb
      exact (ih rb zb ra za hb ha).symm
    | trans x y z _ _ ih1 ih2 =>
      intro rx zx rz zz hx hz
      obtain ⟨ry, zy, hy⟩ := coneMap_surj (C.sides y.1) (C.sides_ge y.1) y.2
      exact (ih1 rx zx ry zy hx hy).trans _ _ _ (ih2 ry zy rz zz hy hz)
    | rel x y hxy =>
      intro rx zx ry zy hx hy
      rcases (cellularSideRel_iff x y).mp hxy with ⟨d, s, hx1, hx2, hy1, hy2⟩
      rcases x with ⟨fx, wx⟩; rcases y with ⟨fy, wy⟩
      dsimp only at hx1 hx2 hy1 hy2 hx hy
      subst hx1; subst hy1
      have _ : NeZero (C.sides d.1) := ⟨by have := C.sides_ge d.1; omega⟩
      have _ : NeZero (C.sides (C.opp d).1) := ⟨by have := C.sides_ge (C.opp d).1; omega⟩
      let zs : stdTriangle :=
        ⟨regularPolyParam 3 0 s, regularPolyParam_mem_regularPolygon 3 0 s⟩
      let zt : stdTriangle :=
        ⟨regularPolyParam 3 0 (orientParam (C.sideSign d) s),
          regularPolyParam_mem_regularPolygon 3 0 _⟩
      have h1 : Relation.EqvGen (unorientedTriRel (coneOpp C) (coneSign C))
          (⟨d.1, rx⟩, zx) (d, zs) := by
        have hcm : coneMap (C.sides d.1) (C.sides_ge d.1) rx zx =
            coneMap (C.sides d.1) (C.sides_ge d.1) d.2 zs := by
          rw [coneMap_side0]; exact hx.trans (Subtype.ext hx2)
        exact spoke_to_coneRel C d.1 (coneMap_eq_imp_spoke (C.sides_ge d.1) hcm)
      have h2 : Relation.EqvGen (unorientedTriRel (coneOpp C) (coneSign C))
          (d, zs) (C.opp d, zt) :=
        Relation.EqvGen.rel _ _
          ((unorientedTriRel_iff _ _ _ _).mpr ⟨d, 0, s, rfl, rfl, rfl, rfl⟩)
      have h3 : Relation.EqvGen (unorientedTriRel (coneOpp C) (coneSign C))
          (C.opp d, zt) (⟨(C.opp d).1, ry⟩, zy) := by
        have hcm : coneMap (C.sides (C.opp d).1) (C.sides_ge (C.opp d).1) (C.opp d).2 zt =
            coneMap (C.sides (C.opp d).1) (C.sides_ge (C.opp d).1) ry zy := by
          rw [coneMap_side0]; exact (Subtype.ext hy2).symm.trans hy.symm
        exact spoke_to_coneRel C (C.opp d).1 (coneMap_eq_imp_spoke (C.sides_ge (C.opp d).1) hcm)
      exact (h1.trans _ _ _ h2).trans _ _ _ h3
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel x y hxy =>
      rcases (unorientedTriRel_iff _ _ _ _).mp hxy with ⟨t, i, s, hx1, hx2, hy1, hy2⟩
      rcases x with ⟨tx, zx⟩; rcases y with ⟨ty, zy⟩
      dsimp only at hx1 hx2 hy1 hy2
      subst hx1; subst hy1
      rcases tx with ⟨f, r⟩
      have _ : NeZero (C.sides f) := ⟨by have := C.sides_ge f; omega⟩
      rcases i with ⟨i, hi⟩; interval_cases i
      · have hglue := C.side_glue ⟨f, r⟩ s
        have _ : NeZero (C.sides (C.opp ⟨f, r⟩).1) :=
          ⟨by have := C.sides_ge (C.opp ⟨f, r⟩).1; omega⟩
        change C.map f (coneMap (C.sides f) (C.sides_ge f) r zx) =
          C.map (C.opp ⟨f, r⟩).1
            (coneMap (C.sides (C.opp ⟨f, r⟩).1) (C.sides_ge (C.opp ⟨f, r⟩).1)
              (C.opp ⟨f, r⟩).2 zy)
        have hzx : zx = ⟨regularPolyParam 3 0 s, regularPolyParam_mem_regularPolygon 3 0 s⟩ :=
          Subtype.ext hx2
        have hzy : zy = ⟨regularPolyParam 3 0 (orientParam (C.sideSign ⟨f, r⟩) s),
            regularPolyParam_mem_regularPolygon 3 0 _⟩ := Subtype.ext hy2
        rw [hzx, hzy, coneMap_side0, coneMap_side0]
        exact hglue
      · change C.map f (coneMap (C.sides f) (C.sides_ge f) r zx) =
          C.map f (coneMap (C.sides f) (C.sides_ge f) (r + 1) zy)
        have hzx : zx = ⟨regularPolyParam 3 1 s, regularPolyParam_mem_regularPolygon 3 1 s⟩ :=
          Subtype.ext hx2
        have hzy : zy = ⟨regularPolyParam 3 2 (unitInterval.symm s),
            regularPolyParam_mem_regularPolygon 3 2 _⟩ := Subtype.ext hy2
        rw [hzx, hzy, coneMap_spoke_glue]
      · change C.map f (coneMap (C.sides f) (C.sides_ge f) r zx) =
          C.map f (coneMap (C.sides f) (C.sides_ge f) (r - 1) zy)
        have hzx : zx = ⟨regularPolyParam 3 2 s, regularPolyParam_mem_regularPolygon 3 2 s⟩ :=
          Subtype.ext hx2
        have hzy : zy = ⟨regularPolyParam 3 1 (unitInterval.symm s),
            regularPolyParam_mem_regularPolygon 3 1 _⟩ := Subtype.ext hy2
        rw [hzx, hzy]
        have hgl := coneMap_spoke_glue (C.sides f) (C.sides_ge f) (r - 1) (unitInterval.symm s)
        simp only [sub_add_cancel, unitInterval.symm_symm] at hgl
        exact congrArg (C.map f) hgl.symm

end PolygonConing

/-! ### Section 2: Classification of Closed Orientable Cellular Surfaces -/

section Classification

/-- Every connected Hausdorff orientable 2-manifold equipped with a finite polygonal cellular
decomposition admits a finite connected `OrientedTriangulation` whose quotient is homeomorphic
to `S`. -/
theorem exists_orientedTriangulation_of_cellularSurfaceComplex
    {S E : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (C : CellularSurfaceComplex S) :
    ∃ (F : Type) (_ : Finite F) (_ : Nonempty F) (K : OrientedTriangulation F),
      Nonempty (TriangulationQuotient K ≃ₜ S) := by
  let _ : Finite C.face := C.finite_face
  have _ : Finite (ConeTriFace C) := inferInstance
  obtain ⟨f₀⟩ := C.nonempty_face
  have _ : Nonempty (ConeTriFace C) := ⟨⟨f₀, ⟨0, by have := C.sides_ge f₀; omega⟩⟩⟩
  obtain ⟨K, ⟨hK⟩⟩ := exists_orientedTriangulation_of_unoriented hE hO
    (coneOpp C) (coneOpp_invol C) (coneOpp_fst_ne C)
    (coneSign C) (coneSign_opp C)
    (coneTriMap C) (coneTriMap_continuous C) (coneTriMap_surjective C) (coneTriMap_eq_iff C)
  exact ⟨ConeTriFace C, inferInstance, inferInstance, K, ⟨hK⟩⟩

/-- Classification of finite connected oriented triangulations: every `TriangulationQuotient K` is
homeomorphic to the unit 2-sphere `S²`, the 2-torus `Circle × Circle`, or a closed hyperbolic
surface `HyperbolicSurface g hg` of genus `g ≥ 2`. -/
theorem orientedTriangulation_classification
    {F : Type} [Finite F] [Nonempty F] (K : OrientedTriangulation F) :
    Nonempty (TriangulationQuotient K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    Nonempty (TriangulationQuotient K ≃ₜ Circle × Circle) ∨
    ∃ (g : ℕ) (hg : 2 ≤ g),
      Nonempty (TriangulationQuotient K ≃ₜ HyperbolicSurface g hg) := by
  obtain ⟨N, _, hN2, p, hp, hne, ⟨hD⟩⟩ := triangulation_exists_diskPolyQuotient K
  rcases diskPolyQuotient_classify hN2 p hp hne with hS | hT | ⟨g, hg, hC⟩
  · obtain ⟨hS⟩ := hS; exact Or.inl ⟨hD.trans hS⟩
  · obtain ⟨hT⟩ := hT; exact Or.inr (Or.inl ⟨hD.trans hT⟩)
  · obtain ⟨hC⟩ := hC; have _ : NeZero g := ⟨by omega⟩
    exact Or.inr (Or.inr ⟨g, hg,
      ⟨(hD.trans hC).trans (commPolygonQuotientHomeomorphHyperbolicSurface g hg)⟩⟩)

/-- **Classification of closed orientable cellular surfaces**: every connected Hausdorff orientable
2-manifold equipped with a finite polygonal cellular decomposition (`CellularSurfaceComplex S`) is
homeomorphic to the unit 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, the 2-torus
`Circle × Circle`, or a closed hyperbolic surface `HyperbolicSurface g hg` of genus `g ≥ 2`. -/
theorem closed_orientable_cellular_surface_classification
    {S E : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (C : CellularSurfaceComplex S) :
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    Nonempty (S ≃ₜ Circle × Circle) ∨
    ∃ (g : ℕ) (hg : 2 ≤ g), Nonempty (S ≃ₜ HyperbolicSurface g hg) := by
  obtain ⟨F, hFin, hNe, K, ⟨hK⟩⟩ :=
    exists_orientedTriangulation_of_cellularSurfaceComplex hE hO C
  rcases orientedTriangulation_classification K with hS | hT | ⟨g, hg, hH⟩
  · obtain ⟨hS⟩ := hS; exact Or.inl ⟨hK.symm.trans hS⟩
  · obtain ⟨hT⟩ := hT; exact Or.inr (Or.inl ⟨hK.symm.trans hT⟩)
  · obtain ⟨hH⟩ := hH; exact Or.inr (Or.inr ⟨g, hg, ⟨hK.symm.trans hH⟩⟩)

end Classification

end TopologicalSpace
