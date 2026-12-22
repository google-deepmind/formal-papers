module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import PaperLib.Topology.SurfaceMappingClass.StdTriangleBary
public import PaperLib.Topology.SurfaceMappingClass.SurfaceClassification
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Product
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
import TauCeti.Analysis.Complex.Fuchsian.Polygon.EulerCharacteristic
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.Separation.InvFunOn

/-!
# Equilateral Surface Realization and Cellular Topology of Combinatorial Maps

Given a finite connected ribbon graph `M : PaperLib.RibbonGraph.{0}`, this module constructs the
closed orientable topological surface `TauCeti.EquilateralSurface M hconn` as the barycentric
triangulation quotient of `M`, proves its exact 5-stratum quotient characterization and finite
CW-complex structure, computes its Euler characteristic
`TauCeti.eulerChar (EquilateralSurface M hconn) = M.eulerChar`, and establishes the topological
classification (`S²`, `Circle × Circle`, or `HyperbolicSurface g hg`) together with the torus and
sphere theorems (`M.IsToroidal → Nonempty (EquilateralSurface M hconn ≃ₜ Circle × Circle)` and
`M.IsPlanar → Nonempty (EquilateralSurface M hconn ≃ₜ S²)`).

## Main declarations

- `TauCeti.barycentricOrientedTriangulation`: the barycentric oriented triangulation on `M.D`
  associated to a connected ribbon graph `M`.
- `TauCeti.EquilateralSurface`: the topological surface quotient of `M`, equipped with
  `TopologicalSpace`, `CompactSpace`, `T2Space`, `ConnectedSpace`, `PathConnectedSpace`,
  `SecondCountableTopology`, and `FiniteCWType`.
- `TauCeti.equilateralQuotMk`, `TauCeti.equilateralQuotMk_eq_iff`, `TauCeti.vertexPoint`,
  `TauCeti.faceCenter`, `TauCeti.dartCenter`, `TauCeti.centerHeight`: canonical quotient
  projection, exact 5-stratum fiber characterization, injective cell-center embeddings, and
  barycentric face-height invariant.
- `TauCeti.eulerChar_equilateralSurface`, `TauCeti.equilateralSurface_classification`,
  `TauCeti.nonempty_homeomorph_torus_of_isToroidal`,
  `TauCeti.nonempty_homeomorph_sphere_of_isPlanar`: Euler characteristic and topological surface
  classification for combinatorial maps.
-/

public section

open PaperLib
noncomputable section

open Complex Metric Real Set TopologicalSpace Topology unitInterval

namespace TauCeti

open PaperLib
/-! ### Part 1: Barycentric Oriented Triangulation and Exact 5-Stratum Quotient -/

section BarycentricTriangulation

variable (M : RibbonGraph.{0})

private def baryOppFun : M.D × Fin 3 → M.D × Fin 3
  | (d, 0) => (M.edgeRev d, 0)
  | (d, 1) => (M.facePerm d, 2)
  | (d, 2) => (M.facePerm⁻¹ d, 1)

private theorem baryOppFun_invol : Function.Involutive (baryOppFun M)
  | (d, 0) => Prod.ext (M.edgeRev_apply_apply d) rfl
  | (d, 1) => Prod.ext (M.facePerm.symm_apply_apply d) rfl
  | (d, 2) => Prod.ext (M.facePerm.apply_symm_apply d) rfl

private def baryOpp : Equiv.Perm (M.D × Fin 3) :=
  (baryOppFun_invol M).toPerm (baryOppFun M)

private theorem baryOpp_invol : Function.Involutive (baryOpp M) :=
  fun e ↦ (baryOpp M).left_inv e

private theorem baryOpp_ne (e : M.D × Fin 3) : baryOpp M e ≠ e := by
  rcases e with ⟨d, ⟨i, hi⟩⟩
  interval_cases i
  · exact fun h ↦ M.edgeRev_ne d (congrArg Prod.fst h)
  · exact fun h ↦ (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.snd h)
  · exact fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.snd h)

private theorem baryOpp_connected (hconn : M.IsConnected) (d₁ d₂ : M.D) :
    Relation.ReflTransGen (fun a b ↦ ∃ i : Fin 3, (baryOpp M (a, i)).1 = b) d₁ d₂ := by
  let adj : M.D → M.D → Prop := fun a b ↦ ∃ i : Fin 3, (baryOpp M (a, i)).1 = b
  have hedge : ∀ a : M.D, adj a (M.edgeRev a) := fun a ↦ ⟨0, rfl⟩
  have hfp : ∀ a : M.D, adj a (M.facePerm a) := fun a ↦ ⟨1, rfl⟩
  have hfpi : ∀ a : M.D, adj a (M.facePerm⁻¹ a) := fun a ↦ ⟨2, rfl⟩
  have hrot : ∀ a : M.D, Relation.ReflTransGen adj a (M.rot a) := fun a ↦ by
    have hstep : M.edgeRev (M.facePerm⁻¹ a) = M.rot a := by
      have hinv : M.facePerm⁻¹ = M.edgeRev * M.rot := by rw [M.facePerm_def, inv_inv]
      rw [hinv, Equiv.Perm.mul_apply, M.edgeRev_apply_apply]
    rw [← hstep]
    exact (Relation.ReflTransGen.single (hfpi a)).tail (hedge _)
  have hrot_inv : ∀ a : M.D, Relation.ReflTransGen adj a (M.rot⁻¹ a) := fun a ↦ by
    have hstep : M.facePerm (M.edgeRev a) = M.rot⁻¹ a := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, M.edgeRev_apply_apply]
    rw [← hstep]
    exact (Relation.ReflTransGen.single (hedge a)).tail (hfp _)
  let H : Subgroup (Equiv.Perm M.D) :=
    { carrier := {g : Equiv.Perm M.D |
        (∀ a, Relation.ReflTransGen adj a (g a)) ∧ (∀ a, Relation.ReflTransGen adj a (g⁻¹ a))}
      one_mem' := ⟨fun _ ↦ .refl, fun _ ↦ .refl⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦
        ⟨fun a ↦ (h₂.1 a).trans (h₁.1 (g₂ a)),
          fun a ↦ by rw [mul_inv_rev]; exact (h₁.2 a).trans (h₂.2 (g₁⁻¹ a))⟩
      inv_mem' := fun {g} h ↦ ⟨h.2, by simpa using h.1⟩ }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨hrot, hrot_inv⟩
    · refine ⟨fun a ↦ .single (hedge a), fun a ↦ ?_⟩
      rw [M.edgeRev_inv]; exact .single (hedge a)
  obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq d₁ d₂
  have hg_eq : (g : Equiv.Perm M.D) d₁ = d₂ := hg
  rw [← hg_eq]; exact (hle g.property).1 d₁

/-- The barycentric oriented triangulation on `M.D` associated to a connected finite ribbon graph
`M`: each dart `d : M.D` gives a triangle `[V_src(d), V_tgt(d), V_center(faceOf d)]`, glued across
map edges via `M.edgeRev` and across interior face spokes via `M.facePerm`. -/
def barycentricOrientedTriangulation (M : RibbonGraph.{0}) (hconn : M.IsConnected) :
    OrientedTriangulation M.D where
  opp := baryOpp M
  opp_invol := baryOpp_invol M
  opp_ne := baryOpp_ne M
  connected := baryOpp_connected M hconn

/-- The closed orientable topological surface associated to a connected finite ribbon graph `M`,
realized as the barycentric triangulation quotient of `M`. -/
@[expose] def EquilateralSurface (M : RibbonGraph.{0}) (hconn : M.IsConnected) : Type :=
  TriangulationQuotient (barycentricOrientedTriangulation M hconn)

/-- Definitional identification of `EquilateralSurface` with `TriangulationQuotient`. -/
theorem equilateralSurface_def (M : RibbonGraph.{0}) (hconn : M.IsConnected) :
    EquilateralSurface M hconn =
      TriangulationQuotient (barycentricOrientedTriangulation M hconn) := (rfl)

/-- Quotient topology on `EquilateralSurface M hconn`. -/
instance instTopologicalSpaceEquilateralSurface (M : RibbonGraph.{0}) (hconn : M.IsConnected) :
    TopologicalSpace (EquilateralSurface M hconn) :=
  inferInstanceAs
    (TopologicalSpace (TriangulationQuotient (barycentricOrientedTriangulation M hconn)))

/-- Compactness of the closed surface `EquilateralSurface M hconn`. -/
instance instCompactSpaceEquilateralSurface (M : RibbonGraph.{0}) (hconn : M.IsConnected) :
    CompactSpace (EquilateralSurface M hconn) :=
  inferInstanceAs (CompactSpace (TriangulationQuotient (barycentricOrientedTriangulation M hconn)))

/-- The quotient projection `M.D × stdTriangle → EquilateralSurface M hconn`. -/
@[expose] def equilateralQuotMk {M : RibbonGraph.{0}} {hconn : M.IsConnected}
    (d : M.D) (z : stdTriangle) : EquilateralSurface M hconn :=
  @Quotient.mk' _ (triangulationSetoid (barycentricOrientedTriangulation M hconn)) (d, z)

theorem equilateralQuotMk_surjective {M : RibbonGraph.{0}} {hconn : M.IsConnected}
    (x : EquilateralSurface M hconn) :
    ∃ (d : M.D) (z : stdTriangle), equilateralQuotMk (hconn := hconn) d z = x := by
  obtain ⟨⟨d, z⟩, rfl⟩ := Quotient.exists_rep x
  exact ⟨d, z, rfl⟩

theorem continuous_equilateralQuotMk {M : RibbonGraph.{0}} {hconn : M.IsConnected} (d : M.D) :
    Continuous (equilateralQuotMk (hconn := hconn) d) := by
  let _ : TopologicalSpace M.D := ⊥
  have _ : DiscreteTopology M.D := ⟨rfl⟩
  exact continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem equilateralQuotMk_side0 {M : RibbonGraph.{0}} {hconn : M.IsConnected} (d : M.D) (s : I) :
    equilateralQuotMk (hconn := hconn) d
        ⟨regularPolyParam 3 0 s, regularPolyParam_mem_regularPolygon 3 0 s⟩ =
      equilateralQuotMk (hconn := hconn) (M.edgeRev d)
        ⟨regularPolyParam 3 0 (unitInterval.symm s),
          regularPolyParam_mem_regularPolygon 3 0 _⟩ :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨d, 0, s, rfl, rfl, rfl, rfl⟩)

theorem equilateralQuotMk_side1 {M : RibbonGraph.{0}} {hconn : M.IsConnected} (d : M.D) (s : I) :
    equilateralQuotMk (hconn := hconn) d
        ⟨regularPolyParam 3 1 s, regularPolyParam_mem_regularPolygon 3 1 s⟩ =
      equilateralQuotMk (hconn := hconn) (M.facePerm d)
        ⟨regularPolyParam 3 2 (unitInterval.symm s),
          regularPolyParam_mem_regularPolygon 3 2 _⟩ :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨d, 1, s, rfl, rfl, rfl, rfl⟩)

/-- Vertex `0` of `stdTriangle` as a point of `stdTriangle`. -/
@[expose] def stdTriV0 : stdTriangle :=
  ⟨regularPolyVertex 3 0, regularPolyVertex_mem_regularPolygon 3 0⟩

/-- Vertex `1` of `stdTriangle` as a point of `stdTriangle`. -/
@[expose] def stdTriV1 : stdTriangle :=
  ⟨regularPolyVertex 3 1, regularPolyVertex_mem_regularPolygon 3 1⟩

/-- Vertex `2` of `stdTriangle` as a point of `stdTriangle`. -/
@[expose] def stdTriV2 : stdTriangle :=
  ⟨regularPolyVertex 3 2, regularPolyVertex_mem_regularPolygon 3 2⟩

/-- Barycenter `0` of `stdTriangle` as a point of `stdTriangle`. -/
@[expose] def stdTriBarycenter : stdTriangle :=
  ⟨0, (mem_stdTriangle_iff 0).mpr fun j ↦ by fin_cases j <;> simp⟩

private theorem stdTriBary_side0 (s : I) :
    stdTriBary 0 (regularPolyParam 3 0 s) = 1 - (s : ℝ) ∧
    stdTriBary 1 (regularPolyParam 3 0 s) = (s : ℝ) ∧
    stdTriBary 2 (regularPolyParam 3 0 s) = 0 :=
  stdTriBary_regularPolyParam_three 0 s

private theorem stdTriBary_side1 (s : I) :
    stdTriBary 0 (regularPolyParam 3 1 s) = 0 ∧
    stdTriBary 1 (regularPolyParam 3 1 s) = 1 - (s : ℝ) ∧
    stdTriBary 2 (regularPolyParam 3 1 s) = (s : ℝ) := by
  have h := stdTriBary_regularPolyParam_three 1 s
  exact ⟨by simpa using h.2.2, h.1, h.2.1⟩

private theorem stdTriBary_side2 (s : I) :
    stdTriBary 0 (regularPolyParam 3 2 s) = (s : ℝ) ∧
    stdTriBary 1 (regularPolyParam 3 2 s) = 0 ∧
    stdTriBary 2 (regularPolyParam 3 2 s) = 1 - (s : ℝ) := by
  have h := stdTriBary_regularPolyParam_three 2 s
  exact ⟨by simpa using h.2.1, by simpa using h.2.2, h.1⟩

theorem stdTriBary_v0 :
    stdTriBary 0 stdTriV0.val = 1 ∧ stdTriBary 1 stdTriV0.val = 0 ∧
        stdTriBary 2 stdTriV0.val = 0 := by
  have h := stdTriBary_side0 0
  have hv : regularPolyParam 3 0 0 = regularPolyVertex 3 0 := regularPolyParam_zero 3 0
  simpa [stdTriV0, hv] using h

theorem stdTriBary_v1 :
    stdTriBary 0 stdTriV1.val = 0 ∧ stdTriBary 1 stdTriV1.val = 1 ∧
        stdTriBary 2 stdTriV1.val = 0 := by
  have h := stdTriBary_side1 0
  have hv : regularPolyParam 3 1 0 = regularPolyVertex 3 1 := regularPolyParam_zero 3 1
  simpa [stdTriV1, hv] using h

theorem stdTriBary_v2 :
    stdTriBary 0 stdTriV2.val = 0 ∧ stdTriBary 1 stdTriV2.val = 0 ∧
        stdTriBary 2 stdTriV2.val = 1 := by
  have h := stdTriBary_side2 0
  have hv : regularPolyParam 3 2 0 = regularPolyVertex 3 2 := regularPolyParam_zero 3 2
  simpa [stdTriV2, hv] using h

/-- Two points of `stdTriangle` with equal barycentric coordinates are equal. -/
theorem stdTriangle_ext_bary {z w : stdTriangle}
    (h0 : stdTriBary 0 z.val = stdTriBary 0 w.val) (h1 : stdTriBary 1 z.val = stdTriBary 1 w.val)
    (h2 : stdTriBary 2 z.val = stdTriBary 2 w.val) : z = w := by
  apply Subtype.ext
  rw [← stdTriBary_reconstruct z.val, ← stdTriBary_reconstruct w.val, h0, h1, h2]

/-- Explicit 5-stratum equivalence relation on `M.D × stdTriangle` matching the barycentric
triangulation quotient: face centers (`c = 1`), map vertices (`c = 0`, `a = 1 ∨ b = 1`), open map
edges (`c = 0`, `0 < a, b`), open spokes (`0 < c < 1`, `a = 0 ∨ b = 0`), and open dart interiors
(`0 < a, b, c`). -/
@[expose] def baryEqv (x y : M.D × stdTriangle) : Prop :=
  (stdTriBary 2 x.2.val = 1 ∧ stdTriBary 2 y.2.val = 1 ∧ M.faceOf x.1 = M.faceOf y.1) ∨
  (stdTriBary 2 x.2.val = 0 ∧ stdTriBary 2 y.2.val = 0 ∧
    ((stdTriBary 0 x.2.val = 1 ∧ stdTriBary 0 y.2.val = 1 ∧ M.vertexOf x.1 = M.vertexOf y.1) ∨
     (stdTriBary 0 x.2.val = 1 ∧ stdTriBary 1 y.2.val = 1 ∧
        M.vertexOf x.1 = M.vertexOf (M.edgeRev y.1)) ∨
     (stdTriBary 1 x.2.val = 1 ∧ stdTriBary 0 y.2.val = 1 ∧
        M.vertexOf (M.edgeRev x.1) = M.vertexOf y.1) ∨
     (stdTriBary 1 x.2.val = 1 ∧ stdTriBary 1 y.2.val = 1 ∧
        M.vertexOf (M.edgeRev x.1) = M.vertexOf (M.edgeRev y.1)))) ∨
  (stdTriBary 2 x.2.val = 0 ∧ stdTriBary 2 y.2.val = 0 ∧
    0 < stdTriBary 0 x.2.val ∧ 0 < stdTriBary 1 x.2.val ∧
    ((x.1 = y.1 ∧ x.2 = y.2) ∨
     (y.1 = M.edgeRev x.1 ∧ stdTriBary 0 y.2.val = stdTriBary 1 x.2.val ∧
       stdTriBary 1 y.2.val = stdTriBary 0 x.2.val))) ∨
  (0 < stdTriBary 2 x.2.val ∧ stdTriBary 2 x.2.val < 1 ∧
      stdTriBary 2 y.2.val = stdTriBary 2 x.2.val ∧
    ((stdTriBary 0 x.2.val = 0 ∧ stdTriBary 0 y.2.val = 0 ∧ x.1 = y.1) ∨
     (stdTriBary 1 x.2.val = 0 ∧ stdTriBary 1 y.2.val = 0 ∧ x.1 = y.1) ∨
     (stdTriBary 0 x.2.val = 0 ∧ stdTriBary 1 y.2.val = 0 ∧ y.1 = M.facePerm x.1) ∨
     (stdTriBary 1 x.2.val = 0 ∧ stdTriBary 0 y.2.val = 0 ∧ x.1 = M.facePerm y.1))) ∨
  (0 < stdTriBary 0 x.2.val ∧ 0 < stdTriBary 1 x.2.val ∧ 0 < stdTriBary 2 x.2.val ∧ x = y)

private theorem vertexOf_facePerm (d : M.D) :
    M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
  simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm

private theorem baryEqv_refl (x : M.D × stdTriangle) : baryEqv M x x := by
  have hx := (mem_stdTriangle_iff x.2.val).mp x.2.property
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have hsum := stdTriBary_sum x.2.val
  by_cases hc1 : stdTriBary 2 x.2.val = 1
  · exact Or.inl ⟨hc1, hc1, rfl⟩
  by_cases hc0 : stdTriBary 2 x.2.val = 0
  · by_cases ha1 : stdTriBary 0 x.2.val = 1
    · exact Or.inr (Or.inl ⟨hc0, hc0, Or.inl ⟨ha1, ha1, rfl⟩⟩)
    by_cases hb1 : stdTriBary 1 x.2.val = 1
    · exact Or.inr (Or.inl ⟨hc0, hc0, Or.inr (Or.inr (Or.inr ⟨hb1, hb1, rfl⟩))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hc0, hc0, lt_of_le_of_ne h0 (fun h ↦ hb1 (by linarith)),
        lt_of_le_of_ne h1 (fun h ↦ ha1 (by linarith)), Or.inl ⟨rfl, rfl⟩⟩))
  · have hc_pos : 0 < stdTriBary 2 x.2.val := lt_of_le_of_ne h2 (Ne.symm hc0)
    have hc_lt : stdTriBary 2 x.2.val < 1 := lt_of_le_of_ne (by linarith) hc1
    by_cases ha0 : stdTriBary 0 x.2.val = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc_pos, hc_lt, rfl, Or.inl ⟨ha0, ha0, rfl⟩⟩)))
    by_cases hb0 : stdTriBary 1 x.2.val = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc_pos, hc_lt, rfl, Or.inr (Or.inl ⟨hb0, hb0, rfl⟩)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨lt_of_le_of_ne h0 (Ne.symm ha0), lt_of_le_of_ne h1 (Ne.symm hb0), hc_pos, rfl⟩)))

private theorem baryEqv_symm {x y : M.D × stdTriangle} (h : baryEqv M x y) : baryEqv M y x := by
  rcases h with ⟨hcx, hcy, hf⟩ | ⟨hcx, hcy, hv⟩ | ⟨hcx, hcy, ha, hb, he⟩ |
    ⟨hc_pos, hc_lt, hcy, hs⟩ | ⟨ha, hb, hc, rfl⟩
  · exact Or.inl ⟨hcy, hcx, hf.symm⟩
  · refine Or.inr (Or.inl ⟨hcy, hcx, ?_⟩)
    rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3.symm⟩))
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.symm⟩))
  · rcases he with ⟨hd, hz⟩ | ⟨hd, h0, h1⟩
    · rw [hz] at ha hb
      exact Or.inr (Or.inr (Or.inl ⟨hcy, hcx, ha, hb, Or.inl ⟨hd.symm, hz.symm⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hcy, hcx, h0 ▸ hb, h1 ▸ ha,
        Or.inr ⟨by rw [hd, M.edgeRev_apply_apply], h1.symm, h0.symm⟩⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hcy ▸ hc_pos, hcy ▸ hc_lt, hcy.symm, ?_⟩)))
    rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb, hc, rfl⟩)))

private theorem baryEqv_trans {x y z : M.D × stdTriangle}
    (hxy : baryEqv M x y) (hyz : baryEqv M y z) : baryEqv M x z := by
  have hy := (mem_stdTriangle_iff y.2.val).mp y.2.property; have hysum := stdTriBary_sum y.2.val
  rcases hxy with ⟨hcx, hcy, hfxy⟩ | ⟨hcx, hcy, hvxy⟩ | ⟨hcx, hcy, hax, hbx, hexy⟩ |
    ⟨hc_pos, hc_lt, hcy, hsxy⟩ | ⟨_, _, _, rfl⟩
  · rcases hyz with ⟨_, hcz, hfyz⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩
    · exact Or.inl ⟨hcx, hcz, hfxy.trans hfyz⟩
    all_goals linarith [hy 1]
  · rcases hyz with ⟨_, _⟩ | ⟨_, hcz, hvyz⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩
    · linarith
    · refine Or.inr (Or.inl ⟨hcx, hcz, ?_⟩)
      rcases hvxy with ⟨hx0, _, h1⟩ | ⟨hx0, _, h1⟩ | ⟨hx1, _, h1⟩ | ⟨hx1, _, h1⟩ <;>
      rcases hvyz with ⟨_, hz0, h2⟩ | ⟨_, hz1, h2⟩ | ⟨_, hz0, h2⟩ | ⟨_, hz1, h2⟩
      · exact Or.inl ⟨hx0, hz0, h1.trans h2⟩
      · exact Or.inr (Or.inl ⟨hx0, hz1, h1.trans h2⟩)
      case inl.inr.inr.inl | inl.inr.inr.inr | inr.inl.inl | inr.inl.inr.inl |
           inr.inr.inl.inr.inr.inl | inr.inr.inl.inr.inr.inr |
           inr.inr.inr.inl | inr.inr.inr.inr.inl => linarith
      · exact Or.inl ⟨hx0, hz0, h1.trans h2⟩
      · exact Or.inr (Or.inl ⟨hx0, hz1, h1.trans h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx1, hz0, h1.trans h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hx1, hz1, h1.trans h2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hx1, hz0, h1.trans h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hx1, hz1, h1.trans h2⟩))
    · rcases hvxy with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith
    all_goals linarith
  · rcases hyz with ⟨_, _⟩ | ⟨_, _, hvyz⟩ | ⟨_, hcz, _, _, heyz⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩
    · linarith
    · have hy_pos : 0 < stdTriBary 0 y.2.val ∧ 0 < stdTriBary 1 y.2.val := by
        rcases hexy with ⟨_, hz⟩ | ⟨_, h0, h1⟩
        · exact ⟨hz ▸ hax, hz ▸ hbx⟩
        · exact ⟨h0 ▸ hbx, h1 ▸ hax⟩
      rcases hvyz with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
        linarith [hy_pos.1, hy_pos.2]
    · refine Or.inr (Or.inr (Or.inl ⟨hcx, hcz, hax, hbx, ?_⟩))
      rcases hexy with ⟨hd1, hz1⟩ | ⟨hd1, h01, h11⟩ <;>
      rcases heyz with ⟨hd2, hz2⟩ | ⟨hd2, h02, h12⟩
      · exact Or.inl ⟨hd1.trans hd2, hz1.trans hz2⟩
      · exact Or.inr ⟨hd2.trans (congrArg M.edgeRev hd1.symm), hz1 ▸ h02, hz1 ▸ h12⟩
      · exact Or.inr ⟨hd2.symm.trans hd1, hz2 ▸ h01, hz2 ▸ h11⟩
      · refine Or.inl ⟨by rw [hd2, hd1, M.edgeRev_apply_apply],
          stdTriangle_ext_bary (by linarith) (by linarith) (by linarith)⟩
    all_goals linarith
  · rcases hyz with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, hcz, hsyz⟩ | ⟨_, _, _, _⟩
    · linarith
    · linarith
    · linarith
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hc_pos, hc_lt, hcz.trans hcy, ?_⟩)))
      rcases hsxy with ⟨hx0, _, h1⟩ | ⟨hx1, _, h1⟩ | ⟨hx0, _, h1⟩ | ⟨hx1, _, h1⟩ <;>
      rcases hsyz with ⟨_, hz0, h2⟩ | ⟨_, hz1, h2⟩ | ⟨_, hz1, h2⟩ | ⟨_, hz0, h2⟩ <;>
      first
      | linarith
      | exact Or.inl ⟨hx0, hz0, h1.trans h2⟩
      | exact Or.inr (Or.inl ⟨hx1, hz1, h1.trans h2⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨hx0, hz1, h2.trans (congrArg M.facePerm h1.symm)⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨hx1, hz0, h1.trans h2⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨hx0, hz1, h2.symm.trans h1⟩))
      | exact Or.inl ⟨hx0, hz0, M.facePerm.injective (h1.symm.trans h2)⟩
      | exact Or.inr (Or.inr (Or.inr ⟨hx1, hz0, h1.trans (congrArg M.facePerm h2)⟩))
      | exact Or.inr (Or.inl ⟨hx1, hz1, h1.trans h2.symm⟩)
    · rcases hsxy with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith
  · exact hyz

private theorem baryEqv_of_triangulationRel {hconn : M.IsConnected} {x y : M.D × stdTriangle}
    (h : triangulationRel (barycentricOrientedTriangulation M hconn) x y) :
    baryEqv M x y := by
  rcases h with ⟨d, ⟨i, hi⟩, s, hx1, hx2, hy1, hy2⟩
  have hsy : ((unitInterval.symm s : I) : ℝ) = 1 - (s : ℝ) := unitInterval.coe_symm_eq s
  interval_cases i
  · have hbx := stdTriBary_side0 s; have hby := stdTriBary_side0 (unitInterval.symm s)
    have hx_eq : x.2.val = regularPolyParam 3 0 s := hx2
    have hy1_eq : y.1 = M.edgeRev d := hy1
    have hy2_eq : y.2.val = regularPolyParam 3 0 (unitInterval.symm s) := hy2
    rw [← hx_eq] at hbx; rw [← hy2_eq, hsy] at hby
    by_cases hs0 : (s : ℝ) = 0
    · exact Or.inr (Or.inl ⟨hbx.2.2, hby.2.2, Or.inr (Or.inl ⟨by linarith, by linarith,
        by rw [hx1, hy1_eq, M.edgeRev_apply_apply]⟩)⟩)
    by_cases hs1 : (s : ℝ) = 1
    · exact Or.inr (Or.inl ⟨hbx.2.2, hby.2.2, Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith,
        by rw [hx1, hy1_eq]⟩))⟩)
    · have := lt_of_le_of_ne s.property.1 (Ne.symm hs0); have := lt_of_le_of_ne s.property.2 hs1
      exact Or.inr (Or.inr (Or.inl ⟨hbx.2.2, hby.2.2, by linarith, by linarith,
        Or.inr ⟨by rw [hx1, hy1_eq], by linarith, by linarith⟩⟩))
  · have hbx := stdTriBary_side1 s; have hby := stdTriBary_side2 (unitInterval.symm s)
    have hx_eq : x.2.val = regularPolyParam 3 1 s := hx2
    have hy1_eq : y.1 = M.facePerm d := hy1
    have hy2_eq : y.2.val = regularPolyParam 3 2 (unitInterval.symm s) := hy2
    rw [← hx_eq] at hbx; rw [← hy2_eq, hsy] at hby
    by_cases hs1 : (s : ℝ) = 1
    · exact Or.inl ⟨by linarith, by linarith, by rw [hx1, hy1_eq, M.faceOf_facePerm]⟩
    by_cases hs0 : (s : ℝ) = 0
    · exact Or.inr (Or.inl ⟨by linarith, by linarith, Or.inr (Or.inr (Or.inl ⟨by linarith,
        by linarith, by rw [hx1, hy1_eq, vertexOf_facePerm]⟩))⟩)
    · have := lt_of_le_of_ne s.property.1 (Ne.symm hs0); have := lt_of_le_of_ne s.property.2 hs1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith,
        Or.inr (Or.inr (Or.inl ⟨hbx.1, hby.2.1, by rw [hx1, hy1_eq]⟩))⟩)))
  · have hbx := stdTriBary_side2 s; have hby := stdTriBary_side1 (unitInterval.symm s)
    have hx_eq : x.2.val = regularPolyParam 3 2 s := hx2
    have hy1_eq : y.1 = M.facePerm⁻¹ d := hy1
    have hy2_eq : y.2.val = regularPolyParam 3 1 (unitInterval.symm s) := hy2
    rw [← hx_eq] at hbx; rw [← hy2_eq, hsy] at hby
    by_cases hs0 : (s : ℝ) = 0
    · exact Or.inl ⟨by linarith, by linarith, by
        rw [hx1, hy1_eq]; exact (by simpa using M.faceOf_facePerm (M.facePerm⁻¹ d))⟩
    by_cases hs1 : (s : ℝ) = 1
    · exact Or.inr (Or.inl ⟨by linarith, by linarith, Or.inr (Or.inl ⟨by linarith, by linarith,
        by rw [hx1, hy1_eq]; simpa using vertexOf_facePerm M (M.facePerm⁻¹ d)⟩)⟩)
    · have := lt_of_le_of_ne s.property.1 (Ne.symm hs0); have := lt_of_le_of_ne s.property.2 hs1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith,
        Or.inr (Or.inr (Or.inr ⟨hbx.2.1, hby.1, by rw [hx1, hy1_eq]; simp⟩))⟩)))

private theorem eqvGen_of_baryEqv {hconn : M.IsConnected} {x y : M.D × stdTriangle}
    (h : baryEqv M x y) :
    (triangulationSetoid (barycentricOrientedTriangulation M hconn)).r x y := by
  let K := barycentricOrientedTriangulation M hconn
  have hrel0 (d : M.D) (s : I) : Relation.EqvGen (triangulationRel K)
      (d, ⟨regularPolyParam 3 0 s, regularPolyParam_mem_regularPolygon 3 0 s⟩)
      (M.edgeRev d, ⟨regularPolyParam 3 0 (unitInterval.symm s),
        regularPolyParam_mem_regularPolygon 3 0 _⟩) :=
    Relation.EqvGen.rel _ _ ⟨d, 0, s, rfl, rfl, rfl, rfl⟩
  have hrel1 (d : M.D) (s : I) : Relation.EqvGen (triangulationRel K)
      (d, ⟨regularPolyParam 3 1 s, regularPolyParam_mem_regularPolygon 3 1 s⟩)
      (M.facePerm d, ⟨regularPolyParam 3 2 (unitInterval.symm s),
        regularPolyParam_mem_regularPolygon 3 2 _⟩) :=
    Relation.EqvGen.rel _ _ ⟨d, 1, s, rfl, rfl, rfl, rfl⟩
  have hv2_eq (z : stdTriangle) (hz : stdTriBary 2 z.val = 1) : z = stdTriV2 := by
    have hge := (mem_stdTriangle_iff z.val).mp z.property; have hsum := stdTriBary_sum z.val
    exact stdTriangle_ext_bary (by linarith [hge 0, hge 1, stdTriBary_v2.1])
      (by linarith [hge 0, hge 1, stdTriBary_v2.2.1]) (by linarith [stdTriBary_v2.2.2])
  have hv0_eq (z : stdTriangle) (hz : stdTriBary 0 z.val = 1) : z = stdTriV0 := by
    have hge := (mem_stdTriangle_iff z.val).mp z.property; have hsum := stdTriBary_sum z.val
    exact stdTriangle_ext_bary (by linarith [stdTriBary_v0.1])
      (by linarith [hge 1, hge 2, stdTriBary_v0.2.1])
      (by linarith [hge 1, hge 2, stdTriBary_v0.2.2])
  have hv1_eq (z : stdTriangle) (hz : stdTriBary 1 z.val = 1) : z = stdTriV1 := by
    have hge := (mem_stdTriangle_iff z.val).mp z.property; have hsum := stdTriBary_sum z.val
    exact stdTriangle_ext_bary (by linarith [hge 0, hge 2, stdTriBary_v1.1])
      (by linarith [stdTriBary_v1.2.1]) (by linarith [hge 0, hge 2, stdTriBary_v1.2.2])
  have hface_step (d : M.D) :
      Relation.EqvGen (triangulationRel K) (d, stdTriV2) (M.facePerm d, stdTriV2) := by
    simpa [stdTriV2, regularPolyParam_zero, regularPolyParam_one] using hrel1 d 1
  have hface_zpow (k : ℤ) : ∀ d : M.D,
      Relation.EqvGen (triangulationRel K) (d, stdTriV2) ((M.facePerm ^ k) d, stdTriV2) := by
    induction k using Int.induction_on with
    | zero => intro d; exact Relation.EqvGen.refl _
    | succ n ih =>
      intro d; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _ (hface_step d) (ih (M.facePerm d))
    | pred n ih =>
      intro d; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (by simpa using hface_step (M.facePerm⁻¹ d)))
        (ih (M.facePerm⁻¹ d))
  have hv0_v1 (d : M.D) :
      Relation.EqvGen (triangulationRel K) (d, stdTriV0) (M.edgeRev d, stdTriV1) := by
    simpa [stdTriV0, stdTriV1, regularPolyParam_zero, regularPolyParam_one] using hrel0 d 0
  have hv1_v0 (d : M.D) :
      Relation.EqvGen (triangulationRel K) (d, stdTriV1) (M.facePerm d, stdTriV0) := by
    simpa [stdTriV0, stdTriV1, regularPolyParam_zero, regularPolyParam_one] using hrel1 d 0
  have hrot_step (d : M.D) :
      Relation.EqvGen (triangulationRel K) (d, stdTriV0) (M.rot⁻¹ d, stdTriV0) := by
    have hstep : M.facePerm (M.edgeRev d) = M.rot⁻¹ d := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, M.edgeRev_apply_apply]
    rw [← hstep]; exact Relation.EqvGen.trans _ _ _ (hv0_v1 d) (hv1_v0 (M.edgeRev d))
  have hrot_zpow (k : ℤ) : ∀ d : M.D,
      Relation.EqvGen (triangulationRel K) (d, stdTriV0) ((M.rot ^ k) d, stdTriV0) := by
    induction k using Int.induction_on with
    | zero => intro d; exact Relation.EqvGen.refl _
    | succ n ih =>
      intro d; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (by simpa using hrot_step (M.rot d))) (ih (M.rot d))
    | pred n ih =>
      intro d; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _ (hrot_step d) (ih (M.rot⁻¹ d))
  have hv0_same (d₁ d₂ : M.D) (hv : M.vertexOf d₁ = M.vertexOf d₂) :
      Relation.EqvGen (triangulationRel K) (d₁, stdTriV0) (d₂, stdTriV0) := by
    obtain ⟨k, rfl⟩ := M.vertexOf_eq_vertexOf_iff.mp hv; exact hrot_zpow k d₁
  rcases x with ⟨d₁, z₁⟩; rcases y with ⟨d₂, z₂⟩
  rcases h with ⟨hcx, hcy, hf⟩ | ⟨hcx, hcy, hv⟩ | ⟨hcx, hcy, _, _, he⟩ |
    ⟨hc_pos, hc_lt, hcy, hs⟩ | ⟨_, _, _, heq⟩
  · rw [hv2_eq z₁ hcx, hv2_eq z₂ hcy]
    obtain ⟨k, rfl⟩ := M.faceOf_eq_faceOf_iff.mp hf; exact hface_zpow k d₁
  · rcases hv with ⟨hx0, hy0, hv⟩ | ⟨hx0, hy1, hv⟩ | ⟨hx1, hy0, hv⟩ | ⟨hx1, hy1, hv⟩
    · rw [hv0_eq z₁ hx0, hv0_eq z₂ hy0]; exact hv0_same d₁ d₂ hv
    · rw [hv0_eq z₁ hx0, hv1_eq z₂ hy1]
      exact Relation.EqvGen.trans _ _ _ (hv0_same d₁ (M.edgeRev d₂) hv)
        (by simpa using hv0_v1 (M.edgeRev d₂))
    · rw [hv1_eq z₁ hx1, hv0_eq z₂ hy0]
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (by simpa using hv0_v1 (M.edgeRev d₁)))
        (hv0_same (M.edgeRev d₁) d₂ hv)
    · rw [hv1_eq z₁ hx1, hv1_eq z₂ hy1]
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (by simpa using hv0_v1 (M.edgeRev d₁)))
        (Relation.EqvGen.trans _ _ _ (hv0_same (M.edgeRev d₁) (M.edgeRev d₂) hv)
          (by simpa using hv0_v1 (M.edgeRev d₂)))
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, h0, h1⟩
    · exact Relation.EqvGen.refl _
    · have hz1_mem := (mem_stdTriangle_iff z₁.val).mp z₁.property; have hsum1 :=
        stdTriBary_sum z₁.val
      let s : I := ⟨stdTriBary 1 z₁.val, hz1_mem 1, by linarith [hz1_mem 0]⟩
      have hz1_eq : z₁ = ⟨regularPolyParam 3 0 s, regularPolyParam_mem_regularPolygon 3 0 s⟩ :=
        stdTriangle_ext_bary (by linarith [(stdTriBary_side0 s).1])
          (by linarith [(stdTriBary_side0 s).2.1]) (by linarith [(stdTriBary_side0 s).2.2])
      have hz2_eq : z₂ = ⟨regularPolyParam 3 0 (unitInterval.symm s),
          regularPolyParam_mem_regularPolygon 3 0 _⟩ := by
        have hsy := unitInterval.coe_symm_eq s; have hb := stdTriBary_side0 (unitInterval.symm s)
        exact stdTriangle_ext_bary (by linarith [hb.1])
          (by linarith [hb.2.1]) (by linarith [hb.2.2])
      rw [hz1_eq, hz2_eq]; exact hrel0 d₁ s
  · have hsum1 := stdTriBary_sum z₁.val; have hsum2 := stdTriBary_sum z₂.val
    rcases hs with ⟨hx0, hy0, hdeq⟩ | ⟨hx1, hy1, hdeq⟩ | ⟨hx0, hy1, hdeq⟩ | ⟨hx1, hy0, hdeq⟩
    · dsimp only at hx0 hy0 hdeq hcy
      have hz : z₁ = z₂ := stdTriangle_ext_bary (by linarith) (by linarith) hcy.symm; rw [hdeq, hz]
    · dsimp only at hx1 hy1 hdeq hcy
      have hz : z₁ = z₂ := stdTriangle_ext_bary (by linarith) (by linarith) hcy.symm; rw [hdeq, hz]
    · dsimp only at hx0 hy1 hdeq hcy hc_pos hc_lt
      let s : I := ⟨stdTriBary 2 z₁.val, hc_pos.le, hc_lt.le⟩
      have hz1_eq : z₁ = ⟨regularPolyParam 3 1 s, regularPolyParam_mem_regularPolygon 3 1 s⟩ :=
        stdTriangle_ext_bary (by linarith [(stdTriBary_side1 s).1])
          (by linarith [(stdTriBary_side1 s).2.1]) (by linarith [(stdTriBary_side1 s).2.2])
      have hz2_eq : z₂ = ⟨regularPolyParam 3 2 (unitInterval.symm s),
          regularPolyParam_mem_regularPolygon 3 2 _⟩ := by
        have hsy := unitInterval.coe_symm_eq s; have hb := stdTriBary_side2 (unitInterval.symm s)
        exact stdTriangle_ext_bary (by linarith [hb.1])
          (by linarith [hb.2.1]) (by linarith [hb.2.2])
      rw [hdeq, hz1_eq, hz2_eq]; exact hrel1 d₁ s
    · dsimp only at hx1 hy0 hdeq hcy hc_pos hc_lt
      let s : I := ⟨stdTriBary 2 z₂.val, (hcy ▸ hc_pos).le, (hcy ▸ hc_lt).le⟩
      have hz2_eq : z₂ = ⟨regularPolyParam 3 1 s, regularPolyParam_mem_regularPolygon 3 1 s⟩ :=
        stdTriangle_ext_bary (by linarith [(stdTriBary_side1 s).1])
          (by linarith [(stdTriBary_side1 s).2.1]) (by linarith [(stdTriBary_side1 s).2.2])
      have hz1_eq : z₁ = ⟨regularPolyParam 3 2 (unitInterval.symm s),
          regularPolyParam_mem_regularPolygon 3 2 _⟩ := by
        have hsy := unitInterval.coe_symm_eq s; have hb := stdTriBary_side2 (unitInterval.symm s)
        exact stdTriangle_ext_bary (by linarith [hb.1])
          (by linarith [hb.2.1]) (by linarith [hb.2.2])
      rw [hdeq, hz1_eq, hz2_eq]; exact Relation.EqvGen.symm _ _ (hrel1 d₂ s)
  · rw [heq]

/-- Exact fiber characterization of `equilateralQuotMk`: two dart-triangle points represent the
same point of `EquilateralSurface M hconn` if and only if `baryEqv M (d₁, z₁) (d₂, z₂)`. -/
theorem equilateralQuotMk_eq_iff {M : RibbonGraph.{0}} {hconn : M.IsConnected}
    {d₁ d₂ : M.D} {z₁ z₂ : stdTriangle} :
    equilateralQuotMk (hconn := hconn) d₁ z₁ = equilateralQuotMk (hconn := hconn) d₂ z₂ ↔
      baryEqv M (d₁, z₁) (d₂, z₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ Quotient.sound (eqvGen_of_baryEqv M h)⟩
  have hgen : ∀ a b, Relation.EqvGen (triangulationRel (barycentricOrientedTriangulation M hconn))
      a b → baryEqv M a b := fun a b hab ↦ by
    induction hab with
    | rel _ _ hrel => exact baryEqv_of_triangulationRel M hrel
    | refl _ => exact baryEqv_refl M _
    | symm _ _ _ ih => exact baryEqv_symm M ih
    | trans _ _ _ _ _ ih1 ih2 => exact baryEqv_trans M ih1 ih2
  exact hgen _ _ ((triangulationSetoid_r _ _ _).mp (Quotient.exact h))

/-- Continuous face-height invariant `centerHeight : EquilateralSurface M hconn → ℝ`, descending
from `stdTriBary 2 z.1` (equals `1` at face centers, `0` on the `1`-skeleton of `M`). -/
@[expose] def centerHeight {M : RibbonGraph.{0}} {hconn : M.IsConnected} :
    EquilateralSurface M hconn → ℝ :=
  Quotient.lift (fun p : M.D × stdTriangle ↦ stdTriBary 2 p.2.val) fun a b hab ↦ by
    rcases (equilateralQuotMk_eq_iff (hconn := hconn)).mp (Quotient.sound hab) with
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h2, _⟩ | ⟨_, _, _, heq⟩
    · exact h1.trans h2.symm
    · exact h1.trans h2.symm
    · exact h1.trans h2.symm
    · exact h2.symm
    · exact congrArg (fun p : M.D × stdTriangle ↦ stdTriBary 2 p.2.val) heq

@[simp] theorem centerHeight_equilateralQuotMk {M : RibbonGraph.{0}} {hconn : M.IsConnected}
    (d : M.D) (z : stdTriangle) :
    centerHeight (equilateralQuotMk (hconn := hconn) d z) = stdTriBary 2 z.val := rfl

theorem continuous_centerHeight {M : RibbonGraph.{0}} {hconn : M.IsConnected} :
    Continuous (centerHeight (M := M) (hconn := hconn)) := by
  let _ : TopologicalSpace M.D := ⊥; have _ : DiscreteTopology M.D := ⟨rfl⟩
  exact ((continuous_stdTriBary 2).comp
    (continuous_subtypeVal.comp continuous_snd)).quotient_lift _

/-! ### Canonical Cell-Center Embeddings -/

/-- Canonical embedding of map vertices `M.Vertex` into `EquilateralSurface M hconn`. -/
@[expose] def vertexPoint {M : RibbonGraph.{0}} {hconn : M.IsConnected} :
    M.Vertex → EquilateralSurface M hconn :=
  Quotient.lift (fun d : M.D ↦ equilateralQuotMk (hconn := hconn) d stdTriV0) fun d₁ d₂ h ↦ by
    rw [equilateralQuotMk_eq_iff]
    exact Or.inr (Or.inl ⟨stdTriBary_v0.2.2, stdTriBary_v0.2.2,
      Or.inl ⟨stdTriBary_v0.1, stdTriBary_v0.1, M.vertexOf_eq_vertexOf_iff.mpr h⟩⟩)

@[simp] theorem vertexPoint_vertexOf {M : RibbonGraph.{0}} {hconn : M.IsConnected} (d : M.D) :
    vertexPoint (hconn := hconn) (M.vertexOf d) =
      equilateralQuotMk (hconn := hconn) d stdTriV0 := rfl

theorem equilateralQuotMk_stdTriV1 {M : RibbonGraph.{0}} {hconn : M.IsConnected} (d : M.D) :
    equilateralQuotMk (hconn := hconn) d stdTriV1 =
      vertexPoint (hconn := hconn) (M.vertexOf (M.edgeRev d)) := by
  rw [vertexPoint_vertexOf, equilateralQuotMk_eq_iff]
  exact Or.inr (Or.inl ⟨stdTriBary_v1.2.2, stdTriBary_v0.2.2,
    Or.inr (Or.inr (Or.inl ⟨stdTriBary_v1.2.1, stdTriBary_v0.1, rfl⟩))⟩)

theorem vertexPoint_injective {M : RibbonGraph.{0}} {hconn : M.IsConnected} :
    Function.Injective (vertexPoint (M := M) (hconn := hconn)) := by
  intro v₁ v₂ h
  obtain ⟨d₁, rfl⟩ := M.vertexOf_surjective v₁; obtain ⟨d₂, rfl⟩ := M.vertexOf_surjective v₂
  rw [vertexPoint_vertexOf, vertexPoint_vertexOf, equilateralQuotMk_eq_iff] at h
  have hv0 := stdTriBary_v0
  rcases h with ⟨_, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩
  · linarith
  · rcases hv with ⟨_, _, hEq⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    · exact hEq
    all_goals linarith
  all_goals linarith

/-- Canonical embedding of face centers `M.Face` into `EquilateralSurface M hconn`. -/
@[expose] def faceCenter {M : RibbonGraph.{0}} {hconn : M.IsConnected} :
    M.Face → EquilateralSurface M hconn :=
  Quotient.lift (fun d : M.D ↦ equilateralQuotMk (hconn := hconn) d stdTriV2) fun d₁ d₂ h ↦ by
    rw [equilateralQuotMk_eq_iff]
    exact Or.inl ⟨stdTriBary_v2.2.2, stdTriBary_v2.2.2, M.faceOf_eq_faceOf_iff.mpr h⟩

@[simp] theorem faceCenter_faceOf {M : RibbonGraph.{0}} {hconn : M.IsConnected} (d : M.D) :
    faceCenter (hconn := hconn) (M.faceOf d) =
      equilateralQuotMk (hconn := hconn) d stdTriV2 := rfl

theorem faceCenter_injective {M : RibbonGraph.{0}} {hconn : M.IsConnected} :
    Function.Injective (faceCenter (M := M) (hconn := hconn)) := by
  intro f₁ f₂ h
  obtain ⟨d₁, rfl⟩ := M.faceOf_surjective f₁; obtain ⟨d₂, rfl⟩ := M.faceOf_surjective f₂
  rw [faceCenter_faceOf, faceCenter_faceOf, equilateralQuotMk_eq_iff] at h
  have hv2 := stdTriBary_v2
  rcases h with ⟨_, _, hEq⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩
  · exact hEq
  all_goals linarith

theorem vertexPoint_ne_faceCenter {M : RibbonGraph.{0}} {hconn : M.IsConnected}
    (v : M.Vertex) (f : M.Face) :
    vertexPoint (hconn := hconn) v ≠ faceCenter (hconn := hconn) f := by
  obtain ⟨d₁, rfl⟩ := M.vertexOf_surjective v; obtain ⟨d₂, rfl⟩ := M.faceOf_surjective f
  intro h; have hc := congrArg (centerHeight (hconn := hconn)) h
  simp only [vertexPoint_vertexOf, faceCenter_faceOf, centerHeight_equilateralQuotMk] at hc
  linarith [stdTriBary_v0.2.2, stdTriBary_v2.2.2]

/-- Canonical interior barycenter of each dart triangle in `EquilateralSurface M hconn`. -/
@[expose] def dartCenter {M : RibbonGraph.{0}} {hconn : M.IsConnected} (d : M.D) :
    EquilateralSurface M hconn :=
  equilateralQuotMk (hconn := hconn) d stdTriBarycenter

theorem dartCenter_injective {M : RibbonGraph.{0}} {hconn : M.IsConnected} :
    Function.Injective (dartCenter (M := M) (hconn := hconn)) := by
  intro d₁ d₂ h; rw [dartCenter, dartCenter, equilateralQuotMk_eq_iff] at h
  have h0 : stdTriBary 0 stdTriBarycenter.val = 1 / 3 := by simp [stdTriBarycenter]
  have h1 : stdTriBary 1 stdTriBarycenter.val = 1 / 3 := by simp [stdTriBarycenter]
  have h2 : stdTriBary 2 stdTriBarycenter.val = 1 / 3 := by simp [stdTriBarycenter]
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, heq⟩
  · linarith
  · linarith
  · linarith
  · rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · exact congrArg Prod.fst heq

theorem dartCenter_ne_vertexPoint {M : RibbonGraph.{0}} {hconn : M.IsConnected}
    (d : M.D) (v : M.Vertex) :
    dartCenter (hconn := hconn) d ≠ vertexPoint (hconn := hconn) v := by
  obtain ⟨d', rfl⟩ := M.vertexOf_surjective v; intro h
  have hc := congrArg (centerHeight (hconn := hconn)) h
  simp only [dartCenter, vertexPoint_vertexOf, centerHeight_equilateralQuotMk] at hc
  have h2 : stdTriBary 2 stdTriBarycenter.val = 1 / 3 := by simp [stdTriBarycenter]
  linarith [stdTriBary_v0.2.2]

end BarycentricTriangulation

/-! ### Part 2: Classification, Topological Properties, and Euler Characteristic -/

section ClassificationAndEuler

private def hyperbolicSurfaceOrbitHomeomorph (g : ℕ) (hg : 2 ≤ g) :
    MulAction.orbitRel.Quotient (hyperbolicSurfaceGroup g hg) UpperHalfPlane ≃ₜ
      HyperbolicSurface g hg := by
  have hker : ∀ z w : UpperHalfPlane,
      hyperbolicSurfaceProj g hg z = hyperbolicSurfaceProj g hg w ↔
        (MulAction.orbitRel (hyperbolicSurfaceGroup g hg) UpperHalfPlane).r z w :=
    fun z w ↦ (hyperbolicSurfaceProj_eq_iff g hg z w).trans Iff.rfl
  let f : MulAction.orbitRel.Quotient (hyperbolicSurfaceGroup g hg) UpperHalfPlane →
      HyperbolicSurface g hg :=
    Quotient.lift (hyperbolicSurfaceProj g hg) fun _ _ h ↦ (hker _ _).mpr h
  have hf_cont : Continuous f :=
    (isCoveringMap_hyperbolicSurfaceProj g hg).continuous.quotient_lift _
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := Quotient.exists_rep a
      obtain ⟨w, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((hker z w).mp hab)
    · obtain ⟨z, rfl⟩ := hyperbolicSurfaceProj_surjective g hg y
      exact ⟨Quotient.mk _ z, rfl⟩
  have hopen : IsOpenMap f := fun U hU ↦ by
    have himg : f '' U = hyperbolicSurfaceProj g hg '' (Quotient.mk _ ⁻¹' U) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; obtain ⟨z, rfl⟩ := Quotient.exists_rep x; exact ⟨z, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨Quotient.mk _ z, hz, rfl⟩
    rw [himg]
    exact (isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap _ (hU.preimage continuous_quot_mk)
  let e := Equiv.ofBijective f hf_bij
  exact Homeomorph.mk e hf_cont <| continuous_def.mpr fun U hU ↦ by
    have : e.invFun ⁻¹' U = f '' U := by
      ext y; constructor
      · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa only [mem_preimage, show e.invFun (f x) = x from e.left_inv x]
    rw [this]; exact hopen U hU

private theorem finiteCWType_hyperbolicSurface (g : ℕ) (hg : 2 ≤ g) :
    FiniteCWType (HyperbolicSurface g hg) := by
  let _ : NeZero g := ⟨by omega⟩
  set sp := hyperbolicCommPairing g hg
  have hmap : ∀ i, sp.map i ∈ hyperbolicSurfaceGroup g hg := fun i ↦ by
    rw [hyperbolicSurfaceGroup_def g hg]; exact Subgroup.subset_closure (Set.mem_range_self i)
  have _ : FiniteCWType
      (MulAction.orbitRel.Quotient (hyperbolicSurfaceGroup g hg) UpperHalfPlane) :=
    sp.finiteCWType_orbitRel_quotient (Γ := hyperbolicSurfaceGroup g hg) hmap
      (hyperbolicSurfaceGroup_locallyFinite g hg)
      (hyperbolicSurfaceGroup_disjoint_interior g hg)
  exact (hyperbolicSurfaceOrbitHomeomorph g hg).symm.finiteCWType

private theorem eulerChar_hyperbolicSurface (g : ℕ) (hg : 2 ≤ g)
    [FiniteCWType (HyperbolicSurface g hg)] :
    TauCeti.eulerChar (HyperbolicSurface g hg) = 2 - 2 * (g : ℤ) := by
  let _ : NeZero g := ⟨by omega⟩
  set sp := hyperbolicCommPairing g hg
  have hmap : ∀ i, sp.map i ∈ hyperbolicSurfaceGroup g hg := fun i ↦ by
    rw [hyperbolicSurfaceGroup_def g hg]; exact Subgroup.subset_closure (Set.mem_range_self i)
  have _ : FiniteCWType
      (MulAction.orbitRel.Quotient (hyperbolicSurfaceGroup g hg) UpperHalfPlane) :=
    sp.finiteCWType_orbitRel_quotient (Γ := hyperbolicSurfaceGroup g hg) hmap
      (hyperbolicSurfaceGroup_locallyFinite g hg)
      (hyperbolicSurfaceGroup_disjoint_interior g hg)
  have hχ := sp.eulerChar_orbitRel_quotient (Γ := hyperbolicSurfaceGroup g hg) hmap
    (hyperbolicSurfaceGroup_locallyFinite g hg)
    (hyperbolicSurfaceGroup_disjoint_interior g hg)
  have hV : Nat.card sp.FiniteVertexCycle = 1 := by
    have hsub : Subsingleton sp.FiniteVertexCycle := ⟨fun a b ↦ by
      induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
      have hcov : ∀ j : Fin (4 * g), j ∈ sp.cycle 0 := fun j ↦ by
        rw [hyperbolicCommPairing_cycle_eq_univ g hg 0]; exact Finset.mem_univ j
      exact Quotient.sound ((sp.mem_cycle_iff_sameCycle a.val b.val).1 (sp.mem_cycle_trans
        (sp.mem_cycle_comm.1 (hcov a.val)) (hcov b.val)))⟩
    have hne : Nonempty sp.FiniteVertexCycle :=
      ⟨Quotient.mk'' ⟨0,
        by simp [TauCeti.UpperHalfPlane.CompactConvexPolygon.vertex_toConvexPolygon]⟩⟩
    exact Nat.card_unique
  have hk : Nat.card {i : Fin (4 * g) // sp.pair i = i} = 0 := by
    have : IsEmpty {i : Fin (4 * g) // sp.pair i = i} :=
      ⟨fun ⟨i, hi⟩ ↦ commPair_ne_self g i (by rwa [hyperbolicCommPairing_pair] at hi)⟩
    simp
  have hE : Nat.card sp.SideRepresentative = 2 * g := by
    have h2 := sp.two_mul_natCard_sideRepresentative; rw [hk, add_zero] at h2; omega
  rw [← (hyperbolicSurfaceOrbitHomeomorph g hg).toHomotopyEquiv.eulerChar_eq, hχ, hV, hk, hE]
  push_cast; ring

/-- **Topological classification of `EquilateralSurface M hconn`**: every connected finite ribbon
graph realizes a closed orientable surface homeomorphic to `S²`, `Circle × Circle`, or
`HyperbolicSurface g hg` (`g ≥ 2`). -/
theorem equilateralSurface_classification (M : RibbonGraph.{0}) (hconn : M.IsConnected) :
    Nonempty (EquilateralSurface M hconn ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    Nonempty (EquilateralSurface M hconn ≃ₜ Circle × Circle) ∨
    ∃ (g : ℕ) (hg : 2 ≤ g),
      Nonempty (EquilateralSurface M hconn ≃ₜ HyperbolicSurface g hg) := by
  have _ : Nonempty M.D := (M.isConnected_iff.mp hconn).1
  exact orientedTriangulation_classification (barycentricOrientedTriangulation M hconn)

/-- Hausdorff separation on `EquilateralSurface M hconn`. -/
instance instT2SpaceEquilateralSurface (M : RibbonGraph.{0}) (hconn : M.IsConnected) :
    T2Space (EquilateralSurface M hconn) := by
  rcases equilateralSurface_classification M hconn with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩ | ⟨_, _, ⟨h⟩⟩ <;>
    exact h.isEmbedding.t2Space

/-- Path-connectedness of `EquilateralSurface M hconn`. -/
instance instPathConnectedSpaceEquilateralSurface (M : RibbonGraph.{0}) (hconn : M.IsConnected) :
    PathConnectedSpace (EquilateralSurface M hconn) := by
  rcases equilateralSurface_classification M hconn with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩ | ⟨_, _, ⟨h⟩⟩
  · have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
    exact h.symm.surjective.pathConnectedSpace h.symm.continuous
  · exact h.symm.surjective.pathConnectedSpace h.symm.continuous
  · exact h.symm.surjective.pathConnectedSpace h.symm.continuous

/-- Connectedness of `EquilateralSurface M hconn`. -/
instance instConnectedSpaceEquilateralSurface (M : RibbonGraph.{0}) (hconn : M.IsConnected) :
    ConnectedSpace (EquilateralSurface M hconn) := inferInstance

/-- Second-countability of `EquilateralSurface M hconn`. -/
instance instSecondCountableTopologyEquilateralSurface (M : RibbonGraph.{0})
    (hconn : M.IsConnected) : SecondCountableTopology (EquilateralSurface M hconn) := by
  rcases equilateralSurface_classification M hconn with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩ | ⟨g, hg, ⟨h⟩⟩
  · exact h.isInducing.secondCountableTopology
  · exact h.isInducing.secondCountableTopology
  · have : SecondCountableTopology (HyperbolicSurface g hg) :=
      ((isCoveringMap_hyperbolicSurfaceProj g hg).isOpenQuotientMap
        (hyperbolicSurfaceProj_surjective g hg)).secondCountableTopology
    exact h.isInducing.secondCountableTopology

/-- Finite CW-homotopy type of `EquilateralSurface M hconn`. -/
instance instFiniteCWTypeEquilateralSurface (M : RibbonGraph.{0}) (hconn : M.IsConnected) :
    FiniteCWType (EquilateralSurface M hconn) := by
  rcases equilateralSurface_classification M hconn with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩ | ⟨g, hg, ⟨h⟩⟩
  · exact h.finiteCWType
  · exact h.finiteCWType
  · have _ := finiteCWType_hyperbolicSurface g hg; exact h.finiteCWType

/-! ### Finite CW-Complex Structure and Euler Characteristic Computation -/

section CWStructure

variable (M : RibbonGraph.{0}) (hconn : M.IsConnected)

private def closedBallFin2HomeoStdTriangle :
    Metric.closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ stdTriangle :=
  (closedBallHomeomorphOfFinrankEq (E := Fin 2 → ℝ) (F := ℂ) (by simp)).trans
    (diskToRegularPolygon 3 (by decide))

private theorem diskToRegularPolygon_mem_interior_iff (w : Metric.closedBall (0 : ℂ) 1) :
    w.val ∈ Metric.ball (0 : ℂ) 1 ↔
      0 < stdTriBary 0 (diskToRegularPolygon 3 (by decide) w).val ∧
      0 < stdTriBary 1 (diskToRegularPolygon 3 (by decide) w).val ∧
      0 < stdTriBary 2 (diskToRegularPolygon 3 (by decide) w).val := by
  have hpos_of_ball : w.val ∈ Metric.ball (0 : ℂ) 1 →
      ∀ j : Fin 3, 0 < stdTriBary j (diskToRegularPolygon 3 (by decide) w).val := fun hw j ↦ by
    set z0 := (diskToRegularPolygon 3 (by decide) w).val
    have hge := (mem_stdTriangle_iff z0).mp (diskToRegularPolygon 3 (by decide) w).property
    refine lt_of_le_of_ne (hge j) fun heq ↦ ?_
    have hsum := stdTriBary_sum z0
    have hside : ∃ (k : Fin 3) (s : I), z0 = regularPolyParam 3 k s := by
      rcases j with ⟨jv, hjv⟩; interval_cases jv
      · have heq' : stdTriBary 0 z0 = 0 := heq.symm
        let s : I := ⟨stdTriBary 2 z0, hge 2, by linarith [hge 1]⟩
        exact ⟨1, s, congrArg Subtype.val (stdTriangle_ext_bary
          (z := ⟨z0, (diskToRegularPolygon 3 (by decide) w).property⟩)
          (w := ⟨regularPolyParam 3 1 s, regularPolyParam_mem_regularPolygon 3 1 s⟩)
          (by linarith [(stdTriBary_side1 s).1]) (by linarith [(stdTriBary_side1 s).2.1])
          (by linarith [(stdTriBary_side1 s).2.2]))⟩
      · have heq' : stdTriBary 1 z0 = 0 := heq.symm
        let s : I := ⟨stdTriBary 0 z0, hge 0, by linarith [hge 2]⟩
        exact ⟨2, s, congrArg Subtype.val (stdTriangle_ext_bary
          (z := ⟨z0, (diskToRegularPolygon 3 (by decide) w).property⟩)
          (w := ⟨regularPolyParam 3 2 s, regularPolyParam_mem_regularPolygon 3 2 s⟩)
          (by linarith [(stdTriBary_side2 s).1]) (by linarith [(stdTriBary_side2 s).2.1])
          (by linarith [(stdTriBary_side2 s).2.2]))⟩
      · have heq' : stdTriBary 2 z0 = 0 := heq.symm
        let s : I := ⟨stdTriBary 1 z0, hge 1, by linarith [hge 0]⟩
        exact ⟨0, s, congrArg Subtype.val (stdTriangle_ext_bary
          (z := ⟨z0, (diskToRegularPolygon 3 (by decide) w).property⟩)
          (w := ⟨regularPolyParam 3 0 s, regularPolyParam_mem_regularPolygon 3 0 s⟩)
          (by linarith [(stdTriBary_side0 s).1]) (by linarith [(stdTriBary_side0 s).2.1])
          (by linarith [(stdTriBary_side0 s).2.2]))⟩
    obtain ⟨k, s, hz0_eq⟩ := hside
    have heq_w : diskToRegularPolygon 3 (by decide) w =
        diskToRegularPolygon 3 (by decide) ⟨diskArc 3 k s, diskArc_mem_closedBall 3 k s⟩ :=
      Subtype.ext (by rw [diskToRegularPolygon_diskArc 3 (by decide)]; exact hz0_eq)
    have hw_val : w.val = diskArc 3 k s :=
      congrArg Subtype.val ((diskToRegularPolygon 3 (by decide)).injective heq_w)
    have hnorm1 : ‖w.val‖ = 1 := by
      rw [hw_val, diskArc_def,
        show 2 * Real.pi * Complex.I * ((k.val : ℝ) + (s : ℝ)) / (3 : ℕ) =
          ((2 * Real.pi * ((k.val : ℝ) + (s : ℝ)) / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [Metric.mem_ball, dist_zero_right] at hw; linarith
  refine ⟨fun hw ↦ ⟨hpos_of_ball hw 0, hpos_of_ball hw 1, hpos_of_ball hw 2⟩, fun hpos ↦ ?_⟩
  by_contra hnot
  have hnorm1 : ‖w.val‖ = 1 := by
    have hle : ‖w.val‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp w.property
    rw [Metric.mem_ball, dist_zero_right] at hnot; linarith
  let θ : ℝ := Complex.arg w.val
  let a : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  have ha0 : 0 ≤ a := by
    dsimp only [a]; split_ifs with h
    · exact div_nonneg h hpi.le
    · exact div_nonneg (by linarith [Complex.neg_pi_lt_arg w.val]) hpi.le
  have ha1 : a < 1 := by
    dsimp only [a]; split_ifs with h
    · rw [div_lt_one hpi]; linarith [Complex.arg_le_pi w.val, Real.pi_pos]
    · push Not at h; rw [div_lt_one hpi]; linarith
  let n : ℕ := Nat.floor (3 * a)
  have hn : n < 3 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
  let t : I := ⟨3 * a - (n : ℝ), sub_nonneg.mpr (Nat.floor_le (by linarith)),
    by linarith [Nat.lt_floor_add_one (3 * a)]⟩
  have hwt : w.val = diskArc 3 ⟨n, hn⟩ t := by
    rw [diskArc_def]
    have hC : ((n : ℝ) : ℂ) + ((t : ℝ) : ℂ) = ((3 * a : ℝ) : ℂ) := by
      exact_mod_cast (show (n : ℝ) + (t : ℝ) = 3 * a by dsimp only [t]; ring)
    rw [show 2 * ↑Real.pi * Complex.I * (((n : ℝ) : ℂ) + ((t : ℝ) : ℂ)) / ((3 : ℕ) : ℂ) =
      ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I by rw [hC]; push_cast; ring]
    have hexp_a : Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [a]; split_ifs with h
      · rw [mul_div_cancel₀ _ hpi.ne']
      · rw [mul_div_cancel₀ _ hpi.ne', show (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp_a]
    have hnorm := Complex.norm_mul_exp_arg_mul_I w.val
    rw [hnorm1, Complex.ofReal_one, one_mul] at hnorm; exact hnorm.symm
  have hw' : w = ⟨diskArc 3 ⟨n, hn⟩ t, diskArc_mem_closedBall 3 ⟨n, hn⟩ t⟩ := Subtype.ext hwt
  rw [hw', diskToRegularPolygon_diskArc 3 (by decide) ⟨n, hn⟩ t] at hpos
  have hzero : ∀ (j : Fin 3) (s : I),
      stdTriBary 0 (regularPolyParam 3 j s) = 0 ∨ stdTriBary 1 (regularPolyParam 3 j s) = 0 ∨
      stdTriBary 2 (regularPolyParam 3 j s) = 0 := fun j s ↦ by
    fin_cases j
    · exact Or.inr (Or.inr (stdTriBary_side0 s).2.2)
    · exact Or.inl (stdTriBary_side1 s).1
    · exact Or.inr (Or.inl (stdTriBary_side2 s).2.1)
  rcases hzero ⟨n, hn⟩ t with h | h | h <;> linarith [hpos.1, hpos.2.1, hpos.2.2]

private theorem closedBallFin2HomeoStdTriangle_mem_interior_iff
    (x : Metric.closedBall (0 : Fin 2 → ℝ) 1) :
    x.val ∈ Metric.ball (0 : Fin 2 → ℝ) 1 ↔
      0 < stdTriBary 0 (closedBallFin2HomeoStdTriangle x).val ∧
      0 < stdTriBary 1 (closedBallFin2HomeoStdTriangle x).val ∧
      0 < stdTriBary 2 (closedBallFin2HomeoStdTriangle x).val := by
  have h1 : x.val ∈ Metric.ball (0 : Fin 2 → ℝ) 1 ↔
      (closedBallHomeomorphOfFinrankEq (E := Fin 2 → ℝ) (F := ℂ) (by simp) x).val ∈
        Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
      coe_closedBallHomeomorphOfFinrankEq_apply,
      ContinuousLinearEquiv.norm_unitBallHomeomorph_lt_one_iff]
  exact h1.trans (diskToRegularPolygon_mem_interior_iff _)

private def edgeRep (e : M.Edge) : M.D := (M.edgeOf_surjective e).choose

private theorem edgeOf_edgeRep (e : M.Edge) : M.edgeOf (edgeRep M e) = e :=
  (M.edgeOf_surjective e).choose_spec

private abbrev BaryCell : ℕ → Type
  | 0 => M.Vertex ⊕ M.Face
  | 1 => M.Edge ⊕ M.D
  | 2 => M.D
  | _ + 3 => PEmpty

private def fin1ToI (x : Fin 1 → ℝ) : I :=
  ⟨max 0 (min 1 ((x 0 + 1) / 2)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_fin1ToI : Continuous fin1ToI :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_const.min
      (((continuous_apply 0).add continuous_const).div_const 2))) _

private theorem fin1ToI_of_mem_closedBall {x : Fin 1 → ℝ}
    (hx : x ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1) :
    (fin1ToI x : ℝ) = (x 0 + 1) / 2 := by
  have hx' : |x 0| ≤ 1 := by
    have hnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans hnorm
  have ⟨hlo, hhi⟩ := abs_le.mp hx'
  dsimp only [fin1ToI]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem fin1ToI_mem_Ioo_iff {x : Fin 1 → ℝ}
    (hx : x ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1) :
    x ∈ Metric.ball (0 : Fin 1 → ℝ) 1 ↔ 0 < (fin1ToI x : ℝ) ∧ (fin1ToI x : ℝ) < 1 := by
  rw [fin1ToI_of_mem_closedBall hx, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
  refine ⟨fun h ↦ by have := h 0; rw [Real.norm_eq_abs, abs_lt] at this; constructor <;> linarith,
    fun h i ↦ by rw [Subsingleton.elim i 0, Real.norm_eq_abs, abs_lt]; constructor <;> linarith⟩

private theorem fin1ToI_sphere {x : Fin 1 → ℝ} (hx : x ∈ Metric.sphere (0 : Fin 1 → ℝ) 1) :
    (fin1ToI x : ℝ) = 0 ∨ (fin1ToI x : ℝ) = 1 := by
  rw [fin1ToI_of_mem_closedBall (Metric.sphere_subset_closedBall hx)]
  have hnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have h0 : |x 0| = 1 := by
    have hle : ‖x 0‖ ≤ 1 := hnorm ▸ norm_le_pi_norm x 0
    have hge : 1 ≤ ‖x 0‖ := by
      have : ‖x‖ ≤ ‖x 0‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by rw [Subsingleton.elim i 0]
      linarith
    rw [← Real.norm_eq_abs]; linarith
  rcases eq_or_eq_neg_of_abs_eq h0 with h | h; exacts [Or.inr (by linarith), Or.inl (by linarith)]

private def baryOneCellMap (c : M.Edge ⊕ M.D) (x : Fin 1 → ℝ) : EquilateralSurface M hconn :=
  match c with
  | Sum.inl e => equilateralQuotMk (hconn := hconn) (edgeRep M e)
      ⟨regularPolyParam 3 0 (fin1ToI x), regularPolyParam_mem_regularPolygon 3 0 _⟩
  | Sum.inr d => equilateralQuotMk (hconn := hconn) d
      ⟨regularPolyParam 3 1 (fin1ToI x), regularPolyParam_mem_regularPolygon 3 1 _⟩

private theorem continuous_baryOneCellMap (c : M.Edge ⊕ M.D) :
    Continuous (baryOneCellMap M hconn c) := by
  have hparam (k : Fin 3) : Continuous (fun s : I ↦ regularPolyParam 3 k s) := by
    change Continuous (fun s : I ↦
      (1 - (s : ℝ)) • regularPolyVertex 3 k + (s : ℝ) • regularPolyVertex 3 (k + 1))
    fun_prop
  cases c with
  | inl e =>
    exact (continuous_equilateralQuotMk (hconn := hconn) (edgeRep M e)).comp
      (Continuous.subtype_mk ((hparam 0).comp continuous_fin1ToI) _)
  | inr d =>
    exact (continuous_equilateralQuotMk (hconn := hconn) d).comp
      (Continuous.subtype_mk ((hparam 1).comp continuous_fin1ToI) _)

private def baryTwoCellMap (d : M.D) (x : Fin 2 → ℝ) : EquilateralSurface M hconn :=
  let proj : (Fin 2 → ℝ) → Metric.closedBall (0 : Fin 2 → ℝ) 1 := fun y ↦
    by classical exact if hy : y ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 then ⟨y, hy⟩
      else ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  equilateralQuotMk (hconn := hconn) d (closedBallFin2HomeoStdTriangle (proj x))

private theorem baryTwoCellMap_of_mem (d : M.D) {x : Fin 2 → ℝ}
    (hx : x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1) :
    baryTwoCellMap M hconn d x =
      equilateralQuotMk (hconn := hconn) d (closedBallFin2HomeoStdTriangle ⟨x, hx⟩) := by
  classical simp only [baryTwoCellMap, dite_eq_left hx]

private theorem continuousOn_baryTwoCellMap (d : M.D) :
    ContinuousOn (baryTwoCellMap M hconn d) (Metric.closedBall (0 : Fin 2 → ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((continuous_equilateralQuotMk (hconn := hconn) d).comp
    closedBallFin2HomeoStdTriangle.continuous).congr fun y ↦
      (baryTwoCellMap_of_mem M hconn d y.property).symm

private theorem injOn_baryOneCellMap (c : M.Edge ⊕ M.D) :
    Set.InjOn (baryOneCellMap M hconn c) (Metric.ball (0 : Fin 1 → ℝ) 1) := by
  intro x hx y hy heq
  have hx_cl := Metric.ball_subset_closedBall hx; have hy_cl := Metric.ball_subset_closedBall hy
  have htx := (fin1ToI_mem_Ioo_iff hx_cl).mp hx
  have hfx : (fin1ToI x : ℝ) = (fin1ToI y : ℝ) := by
    cases c with
    | inl e =>
      dsimp only [baryOneCellMap] at heq; rw [equilateralQuotMk_eq_iff] at heq
      have hbx := stdTriBary_side0 (fin1ToI x); have hby := stdTriBary_side0 (fin1ToI y)
      rcases heq with ⟨_, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, hcase⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩
      · linarith
      · rcases hv with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · rcases hcase with ⟨_, hz⟩ | ⟨hrev, _⟩
        · have := congrArg (fun w : stdTriangle ↦ stdTriBary 1 w.val) hz; linarith
        · exact absurd hrev.symm (M.edgeRev_ne (edgeRep M e))
      all_goals linarith
    | inr d =>
      dsimp only [baryOneCellMap] at heq; rw [equilateralQuotMk_eq_iff] at heq
      have hbx := stdTriBary_side1 (fin1ToI x); have hby := stdTriBary_side1 (fin1ToI y)
      rcases heq with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> linarith
  rw [fin1ToI_of_mem_closedBall hx_cl, fin1ToI_of_mem_closedBall hy_cl] at hfx
  ext i; rw [Subsingleton.elim i 0]; linarith

private theorem injOn_baryTwoCellMap (d : M.D) :
    Set.InjOn (baryTwoCellMap M hconn d) (Metric.ball (0 : Fin 2 → ℝ) 1) := by
  intro x hx y hy heq
  have hx_cl := Metric.ball_subset_closedBall hx; have hy_cl := Metric.ball_subset_closedBall hy
  rw [baryTwoCellMap_of_mem M hconn d hx_cl, baryTwoCellMap_of_mem M hconn d hy_cl,
    equilateralQuotMk_eq_iff] at heq
  have hpos := (closedBallFin2HomeoStdTriangle_mem_interior_iff ⟨x, hx_cl⟩).mp hx
  have hsum := stdTriBary_sum (closedBallFin2HomeoStdTriangle ⟨x, hx_cl⟩).val
  rcases heq with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, heq'⟩
  · linarith [hpos.1, hpos.2.1]
  · linarith [hpos.2.2]
  · linarith [hpos.2.2]
  · rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hpos.1, hpos.2.1]
  · exact congrArg Subtype.val (closedBallFin2HomeoStdTriangle.injective (congrArg Prod.snd heq'))

private def baryZeroPoint (c : M.Vertex ⊕ M.Face) : EquilateralSurface M hconn :=
  Sum.elim (vertexPoint (hconn := hconn)) (faceCenter (hconn := hconn)) c

private def baryCellMap : (m : ℕ) → BaryCell M m →
    PartialEquiv (Fin m → ℝ) (EquilateralSurface M hconn)
  | 0, c => PartialEquiv.single 0 (baryZeroPoint M hconn c)
  | 1, c => InjOn.toPartialEquiv _ _ (injOn_baryOneCellMap M hconn c)
  | 2, d => InjOn.toPartialEquiv _ _ (injOn_baryTwoCellMap M hconn d)
  | _ + 3, i => PEmpty.elim i

private theorem baryCellMap_zero_ball (c : M.Vertex ⊕ M.Face) :
    baryCellMap M hconn 0 c '' Metric.ball (0 : Fin 0 → ℝ) 1 = {baryZeroPoint M hconn c} :=
  Set.Nonempty.image_const ⟨0, Metric.mem_ball_self one_pos⟩ _

private theorem baryCellMap_zero_closedBall (c : M.Vertex ⊕ M.Face) :
    baryCellMap M hconn 0 c '' Metric.closedBall (0 : Fin 0 → ℝ) 1 = {baryZeroPoint M hconn c} :=
  Set.Nonempty.image_const ⟨0, Metric.mem_closedBall_self zero_le_one⟩ _

private theorem oneCell_ball_not_zeroCell (c : M.Edge ⊕ M.D) {x : Fin 1 → ℝ}
    (hx : x ∈ Metric.ball (0 : Fin 1 → ℝ) 1) (c0 : M.Vertex ⊕ M.Face) :
    baryOneCellMap M hconn c x ≠ baryZeroPoint M hconn c0 := by
  have htx := (fin1ToI_mem_Ioo_iff (Metric.ball_subset_closedBall hx)).mp hx
  cases c with
  | inl e =>
    have hbx := stdTriBary_side0 (fin1ToI x)
    cases c0 with
    | inl v =>
      obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
      dsimp only [baryOneCellMap, baryZeroPoint, Sum.elim]
      rw [vertexPoint_vertexOf, ne_eq, equilateralQuotMk_eq_iff]
      rintro (⟨_, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, hcase⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩)
      · linarith
      · rcases hv with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · rcases hcase with ⟨_, hz⟩ | ⟨_, _, _⟩
        · have := congrArg (fun w : stdTriangle ↦ stdTriBary 1 w.val) hz; linarith
            [stdTriBary_v0.2.1]
        · linarith [stdTriBary_v0.2.1]
      all_goals linarith
    | inr f =>
      obtain ⟨d, rfl⟩ := M.faceOf_surjective f; intro h
      have hc := congrArg (centerHeight (hconn := hconn)) h
      simp only [baryOneCellMap, baryZeroPoint, Sum.elim, faceCenter_faceOf,
        centerHeight_equilateralQuotMk] at hc; linarith [stdTriBary_v2.2.2]
  | inr d =>
    have hbx := stdTriBary_side1 (fin1ToI x)
    cases c0 with
    | inl v =>
      obtain ⟨d', rfl⟩ := M.vertexOf_surjective v; intro h
      have hc := congrArg (centerHeight (hconn := hconn)) h
      simp only [baryOneCellMap, baryZeroPoint, Sum.elim, vertexPoint_vertexOf,
        centerHeight_equilateralQuotMk] at hc; linarith [stdTriBary_v0.2.2]
    | inr f =>
      obtain ⟨d', rfl⟩ := M.faceOf_surjective f; intro h
      have hc := congrArg (centerHeight (hconn := hconn)) h
      simp only [baryOneCellMap, baryZeroPoint, Sum.elim, faceCenter_faceOf,
        centerHeight_equilateralQuotMk] at hc; linarith [stdTriBary_v2.2.2]

private theorem twoCell_ball_not_zero_or_one (d : M.D) {x : Fin 2 → ℝ}
    (hx : x ∈ Metric.ball (0 : Fin 2 → ℝ) 1) {d' : M.D} {z' : stdTriangle}
    (hbdr : stdTriBary 0 z'.val = 0 ∨ stdTriBary 1 z'.val = 0 ∨ stdTriBary 2 z'.val = 0) :
    baryTwoCellMap M hconn d x ≠ equilateralQuotMk (hconn := hconn) d' z' := by
  have hx_cl := Metric.ball_subset_closedBall hx
  rw [baryTwoCellMap_of_mem M hconn d hx_cl, ne_eq, equilateralQuotMk_eq_iff]
  have hpos := (closedBallFin2HomeoStdTriangle_mem_interior_iff ⟨x, hx_cl⟩).mp hx
  have hsum := stdTriBary_sum (closedBallFin2HomeoStdTriangle ⟨x, hx_cl⟩).val
  rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, heq⟩)
  · linarith [hpos.1, hpos.2.1]
  · linarith [hpos.2.2]
  · linarith [hpos.2.2]
  · rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hpos.1, hpos.2.1]
  · have hz : closedBallFin2HomeoStdTriangle ⟨x, hx_cl⟩ = z' := congrArg Prod.snd heq
    rcases hbdr with h | h | h <;> rw [← hz] at h <;> linarith [hpos.1, hpos.2.1, hpos.2.2]

private theorem baryOneCellMap_sphere_endpoint (c : M.Edge ⊕ M.D) {x : Fin 1 → ℝ}
    (hx : x ∈ Metric.sphere (0 : Fin 1 → ℝ) 1) :
    ∃ c0 : M.Vertex ⊕ M.Face, baryOneCellMap M hconn c x = baryZeroPoint M hconn c0 := by
  rcases fin1ToI_sphere hx with hs0 | hs1
  · have h0 : fin1ToI x = 0 := Subtype.ext hs0
    cases c with
    | inl e => exact ⟨Sum.inl (M.vertexOf (edgeRep M e)), by
        dsimp only [baryOneCellMap, baryZeroPoint, Sum.elim]; rw [vertexPoint_vertexOf]
        exact congrArg _ (Subtype.ext (by
          change regularPolyParam 3 0 (fin1ToI x) = regularPolyVertex 3 0
          rw [h0]; exact regularPolyParam_zero 3 0))⟩
    | inr d => exact ⟨Sum.inl (M.vertexOf (M.edgeRev d)), by
        dsimp only [baryOneCellMap, baryZeroPoint, Sum.elim]; rw [← equilateralQuotMk_stdTriV1]
        exact congrArg _ (Subtype.ext (by
          change regularPolyParam 3 1 (fin1ToI x) = regularPolyVertex 3 1
          rw [h0]; exact regularPolyParam_zero 3 1))⟩
  · have h1 : fin1ToI x = 1 := Subtype.ext hs1
    cases c with
    | inl e => exact ⟨Sum.inl (M.vertexOf (M.edgeRev (edgeRep M e))), by
        dsimp only [baryOneCellMap, baryZeroPoint, Sum.elim]
        rw [← equilateralQuotMk_stdTriV1]
        exact congrArg _ (Subtype.ext (by
          change regularPolyParam 3 0 (fin1ToI x) = regularPolyVertex 3 1
          rw [h1]; exact regularPolyParam_one 3 0))⟩
    | inr d => exact ⟨Sum.inr (M.faceOf d), by
        dsimp only [baryOneCellMap, baryZeroPoint, Sum.elim]; rw [faceCenter_faceOf]
        exact congrArg _ (Subtype.ext (by
          change regularPolyParam 3 1 (fin1ToI x) = regularPolyVertex 3 2
          rw [h1]; exact regularPolyParam_one 3 1))⟩

private theorem closedBallFin2_sphere_bdr {x : Fin 2 → ℝ}
    (hx : x ∈ Metric.sphere (0 : Fin 2 → ℝ) 1) :
    let z := (closedBallFin2HomeoStdTriangle ⟨x, Metric.sphere_subset_closedBall hx⟩).val
    stdTriBary 0 z = 0 ∨ stdTriBary 1 z = 0 ∨ stdTriBary 2 z = 0 := by
  dsimp only
  have hx_cl := Metric.sphere_subset_closedBall hx
  have hnot : ¬ (x ∈ Metric.ball (0 : Fin 2 → ℝ) 1) := by
    rw [Metric.mem_sphere, dist_zero_right] at hx; rw [Metric.mem_ball, dist_zero_right]; linarith
  have hge := (mem_stdTriangle_iff (closedBallFin2HomeoStdTriangle ⟨x, hx_cl⟩).val).mp
    (closedBallFin2HomeoStdTriangle ⟨x, hx_cl⟩).property
  by_contra hall; push Not at hall
  exact hnot ((closedBallFin2HomeoStdTriangle_mem_interior_iff ⟨x, hx_cl⟩).mpr
    ⟨lt_of_le_of_ne (hge 0) (Ne.symm hall.1), lt_of_le_of_ne (hge 1) (Ne.symm hall.2.1),
     lt_of_le_of_ne (hge 2) (Ne.symm hall.2.2)⟩)

private theorem pairwiseDisjoint_baryCellMap :
    (univ : Set (Σ m, BaryCell M m)).PairwiseDisjoint
      fun c ↦ baryCellMap M hconn c.1 c.2 '' Metric.ball 0 1 := by
  have h02 (c0 : M.Vertex ⊕ M.Face) (d : M.D) :
      Disjoint (baryCellMap M hconn 0 c0 '' Metric.ball 0 1)
        (baryCellMap M hconn 2 d '' Metric.ball 0 1) := by
    rw [baryCellMap_zero_ball, disjoint_singleton_left]; rintro ⟨x, hx, h⟩
    cases c0 with
    | inl v =>
      obtain ⟨_, rfl⟩ := M.vertexOf_surjective v
      exact twoCell_ball_not_zero_or_one M hconn d hx (Or.inr (Or.inr stdTriBary_v0.2.2)) h
    | inr f =>
      obtain ⟨_, rfl⟩ := M.faceOf_surjective f
      exact twoCell_ball_not_zero_or_one M hconn d hx (Or.inl stdTriBary_v2.1) h
  have h12 (c1 : M.Edge ⊕ M.D) (d : M.D) :
      Disjoint (baryCellMap M hconn 1 c1 '' Metric.ball 0 1)
        (baryCellMap M hconn 2 d '' Metric.ball 0 1) := by
    rw [disjoint_left]; rintro _ ⟨x, _, rfl⟩ ⟨y, hy, h⟩
    cases c1 with
    | inl _ =>
      exact twoCell_ball_not_zero_or_one M hconn d hy
        (Or.inr (Or.inr (stdTriBary_side0 (fin1ToI x)).2.2)) h
    | inr _ =>
      exact twoCell_ball_not_zero_or_one M hconn d hy (Or.inl (stdTriBary_side1 (fin1ToI x)).1) h
  rintro ⟨m, c⟩ - ⟨m', c'⟩ - hne
  match m, c, m', c' with
  | 0, c0, 0, c0' =>
    rw [Function.onFun, baryCellMap_zero_ball, baryCellMap_zero_ball, disjoint_singleton]
    cases c0 <;> cases c0'
    · exact fun h ↦ hne (Sigma.ext rfl (heq_of_eq (congrArg Sum.inl (vertexPoint_injective h))))
    · exact vertexPoint_ne_faceCenter _ _
    · exact (vertexPoint_ne_faceCenter _ _).symm
    · exact fun h ↦ hne (Sigma.ext rfl (heq_of_eq (congrArg Sum.inr (faceCenter_injective h))))
  | 0, c0, 1, c1 =>
    rw [Function.onFun, baryCellMap_zero_ball, disjoint_singleton_left]
    rintro ⟨x, hx, h⟩; exact oneCell_ball_not_zeroCell M hconn c1 hx c0 h
  | 1, c1, 0, c0 =>
    rw [Function.onFun, baryCellMap_zero_ball, disjoint_singleton_right]
    rintro ⟨x, hx, h⟩; exact oneCell_ball_not_zeroCell M hconn c1 hx c0 h
  | 0, c0, 2, d => exact h02 c0 d
  | 2, d, 0, c0 => exact (h02 c0 d).symm
  | 1, c1, 2, d => exact h12 c1 d
  | 2, d, 1, c1 => exact (h12 c1 d).symm
  | 1, c1, 1, c1' =>
    rw [Function.onFun, disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    have htx := (fin1ToI_mem_Ioo_iff (Metric.ball_subset_closedBall hx)).mp hx
    have hty := (fin1ToI_mem_Ioo_iff (Metric.ball_subset_closedBall hy)).mp hy
    change baryOneCellMap M hconn c1' y = baryOneCellMap M hconn c1 x at h
    cases c1 with
    | inl e =>
      cases c1' with
      | inl e' =>
        dsimp only [baryOneCellMap] at h; rw [equilateralQuotMk_eq_iff] at h
        have hby := stdTriBary_side0 (fin1ToI y)
        rcases h with ⟨_, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, hcase⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩
        · linarith
        · rcases hv with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        · have heeq : e = e' := by
            rw [← edgeOf_edgeRep M e, ← edgeOf_edgeRep M e', M.edgeOf_eq_edgeOf_iff]
            rcases hcase with ⟨hd, _⟩ | ⟨hd, _⟩; exacts [Or.inl hd.symm, Or.inr hd]
          exact hne (Sigma.ext rfl (heq_of_eq (congrArg Sum.inl heeq)))
        all_goals linarith
      | inr _ =>
        have hc := congrArg (centerHeight (hconn := hconn)) h
        simp only [baryOneCellMap, centerHeight_equilateralQuotMk] at hc
        linarith [(stdTriBary_side0 (fin1ToI x)).2.2, (stdTriBary_side1 (fin1ToI y)).2.2]
    | inr _ =>
      cases c1' with
      | inl _ =>
        have hc := congrArg (centerHeight (hconn := hconn)) h
        simp only [baryOneCellMap, centerHeight_equilateralQuotMk] at hc
        linarith [(stdTriBary_side1 (fin1ToI x)).2.2, (stdTriBary_side0 (fin1ToI y)).2.2]
      | inr _ =>
        dsimp only [baryOneCellMap] at h; rw [equilateralQuotMk_eq_iff] at h
        have hbx := stdTriBary_side1 (fin1ToI x); have hby := stdTriBary_side1 (fin1ToI y)
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _⟩
        · linarith
        · linarith
        · linarith
        · rcases hs with ⟨_, _, hd⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
          · exact hne (Sigma.ext rfl (heq_of_eq (congrArg Sum.inr hd.symm)))
          all_goals linarith
        · linarith
  | 2, d, 2, d' =>
    rw [Function.onFun, disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    have hx_cl := Metric.ball_subset_closedBall hx; have hy_cl := Metric.ball_subset_closedBall hy
    change baryTwoCellMap M hconn d' y = baryTwoCellMap M hconn d x at h
    rw [baryTwoCellMap_of_mem M hconn d hx_cl, baryTwoCellMap_of_mem M hconn d' hy_cl,
      equilateralQuotMk_eq_iff] at h
    have hpos := (closedBallFin2HomeoStdTriangle_mem_interior_iff ⟨y, hy_cl⟩).mp hy
    have hsum := stdTriBary_sum (closedBallFin2HomeoStdTriangle ⟨y, hy_cl⟩).val
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, heq⟩
    · linarith [hpos.1, hpos.2.1]
    · linarith [hpos.2.2]
    · linarith [hpos.2.2]
    · rcases hs with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hpos.1, hpos.2.1]
    · exact hne (Sigma.ext rfl (heq_of_eq (congrArg Prod.fst heq).symm))
  | _ + 3, i, _, _ | _, _, _ + 3, i => exact PEmpty.elim i

private theorem continuousOn_baryCellMap_symm :
    ∀ (m : ℕ) (c : BaryCell M m),
      ContinuousOn (baryCellMap M hconn m c).symm (baryCellMap M hconn m c).target
  | 0, Sum.inl _ | 0, Sum.inr _ => continuousOn_const
  | 1, c => by
    refine (continuous_baryOneCellMap M hconn c).continuousOn
      |>.continuousOn_invFunOn_image_of_isCompact
      (isCompact_closedBall 0 1) ball_subset_closedBall (injOn_baryOneCellMap M hconn c) ?_
    rw [closedBall_sdiff_ball, disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    obtain ⟨c0, hc0⟩ := baryOneCellMap_sphere_endpoint M hconn c hx
    exact oneCell_ball_not_zeroCell M hconn c hy c0 (heq.trans hc0)
  | 2, d => by
    refine (continuousOn_baryTwoCellMap M hconn d).continuousOn_invFunOn_image_of_isCompact
      (isCompact_closedBall 0 1) ball_subset_closedBall (injOn_baryTwoCellMap M hconn d) ?_
    rw [closedBall_sdiff_ball, disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    rw [baryTwoCellMap_of_mem M hconn d (Metric.sphere_subset_closedBall hx)] at heq
    exact twoCell_ball_not_zero_or_one M hconn d hy (closedBallFin2_sphere_bdr hx) heq
  | _ + 3, i => PEmpty.elim i

private theorem mapsTo_baryCellMap :
    ∀ (m : ℕ) (c : BaryCell M m), MapsTo (baryCellMap M hconn m c) (Metric.sphere 0 1)
      (⋃ (k < m) (c' : BaryCell M k), baryCellMap M hconn k c' '' Metric.closedBall 0 1)
  | 0, _ => fun x hx ↦ ((Metric.sphere_eq_empty_of_subsingleton one_ne_zero).subset hx).elim
  | 1, c => fun x hx ↦ by
    obtain ⟨c0, hc0⟩ := baryOneCellMap_sphere_endpoint M hconn c hx
    refine mem_iUnion₂.mpr ⟨0, zero_lt_one, mem_iUnion.mpr ⟨c0, ?_⟩⟩
    rw [baryCellMap_zero_closedBall, mem_singleton_iff]; exact hc0
  | 2, d => fun x hx ↦ by
    have hx_cl := Metric.sphere_subset_closedBall hx
    set z := closedBallFin2HomeoStdTriangle ⟨x, hx_cl⟩
    have hge := (mem_stdTriangle_iff z.val).mp z.property; have hsum := stdTriBary_sum z.val
    change baryTwoCellMap M hconn d x ∈ _; rw [baryTwoCellMap_of_mem M hconn d hx_cl]
    have hpt (t : I) : ∃ u ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1, fin1ToI u = t := by
      let u : Fin 1 → ℝ := fun _ ↦ 2 * (t : ℝ) - 1
      have hu : u ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [t.property.1,
            t.property.2]
      exact ⟨u, hu, Subtype.ext (by rw [fin1ToI_of_mem_closedBall hu]; dsimp only [u]; ring)⟩
    rcases closedBallFin2_sphere_bdr hx with h0 | h1 | h2
    · let t : I := ⟨stdTriBary 2 z.val, hge 2, by linarith [hge 1]⟩
      obtain ⟨u, hu, hut⟩ := hpt t
      refine mem_iUnion₂.mpr ⟨1, one_lt_two, mem_iUnion.mpr ⟨Sum.inr d, u, hu, ?_⟩⟩
      change equilateralQuotMk (hconn := hconn) d
          ⟨regularPolyParam 3 1 (fin1ToI u), regularPolyParam_mem_regularPolygon 3 1 _⟩ = _
      congr 1; apply stdTriangle_ext_bary
      · rw [hut]; exact (stdTriBary_side1 t).1.trans h0.symm
      · rw [hut]; linarith [(stdTriBary_side1 t).2.1]
      · rw [hut]; linarith [(stdTriBary_side1 t).2.2]
    · let t : I := ⟨stdTriBary 2 z.val, hge 2, by linarith [hge 0]⟩
      obtain ⟨u, hu, hut⟩ := hpt t
      refine mem_iUnion₂.mpr ⟨1, one_lt_two, mem_iUnion.mpr ⟨Sum.inr (M.facePerm⁻¹ d), u, hu, ?_⟩⟩
      change equilateralQuotMk (hconn := hconn) (M.facePerm⁻¹ d)
          ⟨regularPolyParam 3 1 (fin1ToI u), regularPolyParam_mem_regularPolygon 3 1 _⟩ = _
      have hfp : M.facePerm (M.facePerm⁻¹ d) = d := by simp
      rw [equilateralQuotMk_side1, hfp]; congr 1; apply stdTriangle_ext_bary
      · have hsy := unitInterval.coe_symm_eq t
        rw [hut]; linarith [(stdTriBary_side2 (unitInterval.symm t)).1]
      · rw [hut]; exact (stdTriBary_side2 (unitInterval.symm t)).2.1.trans h1.symm
      · have hsy := unitInterval.coe_symm_eq t
        rw [hut]; linarith [(stdTriBary_side2 (unitInterval.symm t)).2.2]
    · let e := M.edgeOf d
      rcases M.edgeOf_eq_edgeOf_iff.mp (edgeOf_edgeRep M e) with hd | hd
      · let t : I := ⟨stdTriBary 1 z.val, hge 1, by linarith [hge 0]⟩
        obtain ⟨u, hu, hut⟩ := hpt t
        refine mem_iUnion₂.mpr ⟨1, one_lt_two, mem_iUnion.mpr ⟨Sum.inl e, u, hu, ?_⟩⟩
        change equilateralQuotMk (hconn := hconn) (edgeRep M e)
            ⟨regularPolyParam 3 0 (fin1ToI u), regularPolyParam_mem_regularPolygon 3 0 _⟩ = _
        rw [hd]; congr 1; apply stdTriangle_ext_bary
        · rw [hut]; linarith [(stdTriBary_side0 t).1]
        · rw [hut]; linarith [(stdTriBary_side0 t).2.1]
        · rw [hut]; linarith [(stdTriBary_side0 t).2.2]
      · let t : I := ⟨stdTriBary 0 z.val, hge 0, by linarith [hge 1]⟩
        obtain ⟨u, hu, hut⟩ := hpt t
        refine mem_iUnion₂.mpr ⟨1, one_lt_two, mem_iUnion.mpr ⟨Sum.inl e, u, hu, ?_⟩⟩
        change equilateralQuotMk (hconn := hconn) (edgeRep M e)
            ⟨regularPolyParam 3 0 (fin1ToI u), regularPolyParam_mem_regularPolygon 3 0 _⟩ = _
        rw [equilateralQuotMk_side0, hd, M.edgeRev_apply_apply]; congr 1; apply stdTriangle_ext_bary
        · have hsy := unitInterval.coe_symm_eq t
          rw [hut]; linarith [(stdTriBary_side0 (unitInterval.symm t)).1]
        · have hsy := unitInterval.coe_symm_eq t
          rw [hut]; linarith [(stdTriBary_side0 (unitInterval.symm t)).2.1]
        · rw [hut]; linarith [(stdTriBary_side0 (unitInterval.symm t)).2.2]
  | _ + 3, i => PEmpty.elim i

private theorem iUnion_image_baryCellMap :
    ⋃ (m : ℕ) (c : BaryCell M m),
      baryCellMap M hconn m c '' Metric.closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  obtain ⟨d, z, rfl⟩ := equilateralQuotMk_surjective (hconn := hconn) p
  let x := closedBallFin2HomeoStdTriangle.symm z
  refine mem_iUnion₂.mpr ⟨2, d, x.val, x.property, ?_⟩
  change baryTwoCellMap M hconn d x.val = equilateralQuotMk (hconn := hconn) d z
  rw [baryTwoCellMap_of_mem M hconn d x.property]
  exact congrArg (equilateralQuotMk (hconn := hconn) d)
    (closedBallFin2HomeoStdTriangle.apply_symm_apply z)

@[instance_reducible]
private def baryCWComplex : CWComplex (univ : Set (EquilateralSurface M hconn)) :=
  CWComplex.mkFinite univ (BaryCell M) (baryCellMap M hconn)
    (Filter.eventually_atTop.2 ⟨3, fun m hm ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact inferInstanceAs (IsEmpty PEmpty)⟩)
    (fun
      | 0 => inferInstanceAs (Finite (M.Vertex ⊕ M.Face))
      | 1 => inferInstanceAs (Finite (M.Edge ⊕ M.D))
      | 2 => inferInstanceAs (Finite M.D)
      | _ + 3 => inferInstanceAs (Finite PEmpty))
    (fun
      | 0, Sum.inl _ => by ext x; simp [baryCellMap, Subsingleton.elim x 0]
      | 0, Sum.inr _ => by ext x; simp [baryCellMap, Subsingleton.elim x 0]
      | 1, _ => rfl
      | 2, _ => rfl
      | _ + 3, i => PEmpty.elim i)
    (fun
      | 0, Sum.inl _ => continuousOn_const
      | 0, Sum.inr _ => continuousOn_const
      | 1, c => (continuous_baryOneCellMap M hconn c).continuousOn
      | 2, d => continuousOn_baryTwoCellMap M hconn d
      | _ + 3, i => PEmpty.elim i)
    (continuousOn_baryCellMap_symm M hconn)
    (pairwiseDisjoint_baryCellMap M hconn)
    (mapsTo_baryCellMap M hconn)
    (iUnion_image_baryCellMap M hconn)

private theorem finite_baryCWComplex :
    let _ := baryCWComplex M hconn
    RelCWComplex.Finite (univ : Set (EquilateralSurface M hconn)) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- **Euler characteristic of `EquilateralSurface M hconn`**: the topological Euler characteristic
equals the combinatorial Euler characteristic `M.eulerChar = V - E + F`. -/
theorem eulerChar_equilateralSurface (M : RibbonGraph.{0}) (hconn : M.IsConnected) :
    TauCeti.eulerChar (EquilateralSurface M hconn) = M.eulerChar := by
  let _ := baryCWComplex M hconn
  have _ := finite_baryCWComplex M hconn
  rw [eulerChar_eq_cwEulerChar (Homeomorph.Set.univ _).symm.toHomotopyEquiv]
  have hcell (m : ℕ) : RelCWComplex.cell (univ : Set (EquilateralSurface M hconn)) m =
      BaryCell M m := rfl
  rw [cwEulerChar_eq_sum_range (C := (univ : Set (EquilateralSurface M hconn))) (N := 3)
    fun m hm ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [hcell]; exact inferInstanceAs (IsEmpty PEmpty)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcell, BaryCell,
    Nat.card_eq_fintype_card, Fintype.card_sum, M.eulerChar_def, M.vertexCount_def, M.edgeCount_def,
    M.faceCount_def]
  push_cast; ring

end CWStructure

/-- **Toroidal classification theorem**: every toroidal ribbon graph (`M.IsToroidal`) realizes a
topological 2-torus `EquilateralSurface M hconn ≃ₜ Circle × Circle`. -/
theorem nonempty_homeomorph_torus_of_isToroidal {M : RibbonGraph.{0}} (hM : M.IsToroidal) :
    Nonempty (EquilateralSurface M (M.isToroidal_iff.mp hM).1 ≃ₜ Circle × Circle) := by
  have hconn := (M.isToroidal_iff.mp hM).1
  have hχ : TauCeti.eulerChar (EquilateralSurface M hconn) = 0 := by
    rw [eulerChar_equilateralSurface, (M.isToroidal_iff.mp hM).2]
  rcases equilateralSurface_classification M hconn with ⟨⟨h⟩⟩ | hT | ⟨g, hg, ⟨h⟩⟩
  · have h2 : TauCeti.eulerChar (EquilateralSurface M hconn) = 2 := by
      rw [h.toHomotopyEquiv.eulerChar_eq]
      simpa using eulerChar_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by rw [finrank_euclideanSpace_fin])
    omega
  · exact hT
  · have _ := finiteCWType_hyperbolicSurface g hg
    have hgχ : TauCeti.eulerChar (EquilateralSurface M hconn) = 2 - 2 * (g : ℤ) := by
      rw [h.toHomotopyEquiv.eulerChar_eq, eulerChar_hyperbolicSurface g hg]
    omega

/-- **Planar classification theorem**: every planar ribbon graph (`M.IsPlanar`) realizes a
topological 2-sphere `EquilateralSurface M hconn ≃ₜ S²`. -/
theorem nonempty_homeomorph_sphere_of_isPlanar {M : RibbonGraph.{0}} (hM : M.IsPlanar) :
    Nonempty (EquilateralSurface M (M.isPlanar_iff.mp hM).1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hconn := (M.isPlanar_iff.mp hM).1
  have hχ : TauCeti.eulerChar (EquilateralSurface M hconn) = 2 := by
    rw [eulerChar_equilateralSurface]
    have h2g := hconn.two_sub_two_mul_genus; have hg0 : M.genus = 0 := (M.isPlanar_iff.mp hM).2
    omega
  rcases equilateralSurface_classification M hconn with hS | ⟨⟨h⟩⟩ | ⟨g, hg, ⟨h⟩⟩
  · exact hS
  · have h0 : TauCeti.eulerChar (EquilateralSurface M hconn) = 0 := by
      rw [h.toHomotopyEquiv.eulerChar_eq, eulerChar_prod, eulerChar_circle]; norm_num
    omega
  · have _ := finiteCWType_hyperbolicSurface g hg
    have hgχ : TauCeti.eulerChar (EquilateralSurface M hconn) = 2 - 2 * (g : ℤ) := by
      rw [h.toHomotopyEquiv.eulerChar_eq, eulerChar_hyperbolicSurface g hg]
    omega

end ClassificationAndEuler

end TauCeti
