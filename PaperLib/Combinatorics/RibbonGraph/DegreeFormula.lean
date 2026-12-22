module

public import TauCeti.Combinatorics.RibbonGraph.BranchPoints
public import TauCeti.Combinatorics.RibbonGraph.Examples

/-!
# Face Valencies, Combinatorial Riemann–Hurwitz Formula, Planarity, and Plane Trees

This module extends `TauCeti.BipartiteRibbonGraph` with explicit face incidence, minimal-period
formulas for vertex and face degrees, branch-point exchange degree identities, valency excesses,
the combinatorial Riemann–Hurwitz identity, planar bipartite ribbon graphs, and Shabat's
characterization of plane bipartite trees:

1. **Face incidence and minimal-period formulas**: `faceOf` sends each edge to its incident face;
   vertex and face degrees equal `Function.minimalPeriod` of `rotB`, `rotW`, and `facePerm`
   respectively, and transform naturally under `swap01` (via `swap01FaceEquiv`) and `swap1Inf`.
2. **Valency excesses and combinatorial Riemann–Hurwitz**: `blackExcess`, `whiteExcess`,
   `faceExcess`, and `totalExcess` sum `deg - 1` over black vertices, white vertices, and faces,
   expressing `2 * |E| - χ(Γ) = totalExcess`, parity `Even Γ.totalExcess`, and for connected
   graphs the combinatorial Riemann–Hurwitz formula `2 * g + 2 * |E| = totalExcess + 2`.
3. **Planar bipartite ribbon graphs and plane trees**: `IsPlanar` (`IsConnected` of genus `0`) is
   characterized equivalently by `χ = 2`, by `|B| + |W| + faceCount = |E| + 2`, and by
   `totalExcess + 2 = 2 * |E|`. Connected graphs satisfy `0 < faceCount` and
   `|B| + |W| ≤ |E| + 1`, with equality characterizing `IsPlaneTree` (`IsPlanar ∧ faceCount = 1`).
   Concrete evaluations on `cyclicDessin`, `segmentDessin`, `s3Dessin`, and `torusDessin` provide
   nontrivial separation witnesses for `IsPlaneTree`, `IsPlanar`, and `IsConnected`.

## Main declarations

* `TauCeti.BipartiteRibbonGraph.faceOf`: face incidence map sending each edge to its `facePerm`
  orbit.
* `TauCeti.BipartiteRibbonGraph.blackDegree_blackEnd_eq_minimalPeriod`,
  `TauCeti.BipartiteRibbonGraph.whiteDegree_whiteEnd_eq_minimalPeriod`,
  `TauCeti.BipartiteRibbonGraph.faceDegree_faceOf_eq_minimalPeriod`: vertex and face degrees as
  minimal periods of `rotB`, `rotW`, and `facePerm`.
* `TauCeti.BipartiteRibbonGraph.swap01FaceEquiv`: explicit equivalence `Γ.swap01.Face ≃ Γ.Face`
  induced by `Γ.rotW`.
* `TauCeti.BipartiteRibbonGraph.blackExcess`, `TauCeti.BipartiteRibbonGraph.whiteExcess`,
  `TauCeti.BipartiteRibbonGraph.faceExcess`, `TauCeti.BipartiteRibbonGraph.totalExcess`: valency
  excess invariants.
* `TauCeti.BipartiteRibbonGraph.two_mul_card_E_sub_eulerChar`,
  `TauCeti.BipartiteRibbonGraph.even_totalExcess`,
  `TauCeti.BipartiteRibbonGraph.IsConnected.riemann_hurwitz`,
  `TauCeti.BipartiteRibbonGraph.IsConnected.two_mul_genus_sub_two`: Euler-characteristic and
  combinatorial Riemann–Hurwitz identities.
* `TauCeti.BipartiteRibbonGraph.IsPlanar`,
  `TauCeti.BipartiteRibbonGraph.isPlanar_iff_eulerChar_eq_two`,
  `TauCeti.BipartiteRibbonGraph.isPlanar_iff_card_cells`,
  `TauCeti.BipartiteRibbonGraph.isPlanar_iff_totalExcess`: planar bipartite ribbon graphs and their
  equivalent characterizations.
* `TauCeti.BipartiteRibbonGraph.IsPlaneTree`,
  `TauCeti.BipartiteRibbonGraph.isPlaneTree_iff_card_B_add_card_W`,
  `TauCeti.BipartiteRibbonGraph.isPlaneTree_iff_isCycle_facePerm`: plane bipartite trees and
  Shabat's vertex-edge criterion.
-/

public section

namespace TauCeti

universe u

namespace BipartiteRibbonGraph

/-! ### Face incidence and minimal-period degree formulas -/

section FaceDegree

variable (Γ : BipartiteRibbonGraph.{u})

/-- The face incident to a given edge, i.e., its orbit under `facePerm`. -/
def faceOf (e : Γ.E) : Γ.Face :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.facePerm) e

/-- Defining equation for `faceOf` as the `SameCycle` quotient projection of `facePerm`. -/
theorem faceOf_def (e : Γ.E) :
    Γ.faceOf e = Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.facePerm) e := (rfl)

/-- Applying the face permutation preserves the incident face. -/
@[simp, grind =]
theorem faceOf_facePerm (e : Γ.E) : Γ.faceOf (Γ.facePerm e) = Γ.faceOf e :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl Γ.facePerm e))

/-- Two edges bound the same face if and only if they lie in the same cycle of `facePerm`. -/
theorem faceOf_eq_faceOf_iff {e e' : Γ.E} :
    Γ.faceOf e = Γ.faceOf e' ↔ Γ.facePerm.SameCycle e e' := by
  rw [faceOf_def, faceOf_def]
  exact ⟨Quotient.exact, @Quotient.sound _ (Equiv.Perm.SameCycle.setoid Γ.facePerm) e e'⟩

/-- Every face of a bipartite ribbon graph is incident to at least one edge. -/
theorem faceOf_surjective : Function.Surjective Γ.faceOf :=
  Quotient.mk_surjective

/-- Every black vertex has degree at least one. -/
theorem one_le_blackDegree (b : Γ.B) : 1 ≤ Γ.blackDegree b :=
  Nat.one_le_of_lt (Γ.blackDegree_pos b)

/-- Every white vertex has degree at least one. -/
theorem one_le_whiteDegree (w : Γ.W) : 1 ≤ Γ.whiteDegree w :=
  Nat.one_le_of_lt (Γ.whiteDegree_pos w)

/-- Every face has degree at least one. -/
theorem one_le_faceDegree (f : Γ.Face) : 1 ≤ Γ.faceDegree f :=
  Nat.one_le_of_lt (Γ.faceDegree_pos f)

private theorem card_fiber_eq_minimalPeriod {α ι : Type*} [Fintype α] [DecidableEq ι]
    (p : α → ι) (σ : Equiv.Perm α) (x : α) (hp : ∀ y, p y = p x ↔ σ.SameCycle y x) :
    Fintype.card {y : α // p y = p x} = Function.minimalPeriod σ x := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ (hp y).trans Equiv.Perm.sameCycle_comm),
    ← Set.ncard_ofPred, σ.ncard_setOf_sameCycle x]

/-- The degree of the black endpoint of `e` is the minimal period of `e` under `rotB`. -/
theorem blackDegree_blackEnd_eq_minimalPeriod (e : Γ.E) :
    Γ.blackDegree (Γ.blackEnd e) = Function.minimalPeriod Γ.rotB e := by
  rw [blackDegree_def]
  exact card_fiber_eq_minimalPeriod Γ.blackEnd Γ.rotB e fun _ ↦ Γ.blackEnd_eq_blackEnd_iff

/-- The degree of the white endpoint of `e` is the minimal period of `e` under `rotW`. -/
theorem whiteDegree_whiteEnd_eq_minimalPeriod (e : Γ.E) :
    Γ.whiteDegree (Γ.whiteEnd e) = Function.minimalPeriod Γ.rotW e := by
  rw [whiteDegree_def]
  exact card_fiber_eq_minimalPeriod Γ.whiteEnd Γ.rotW e fun _ ↦ Γ.whiteEnd_eq_whiteEnd_iff

/-- The degree of the face incident to `e` is the minimal period of `e` under `facePerm`. -/
theorem faceDegree_faceOf_eq_minimalPeriod (e : Γ.E) :
    Γ.faceDegree (Γ.faceOf e) = Function.minimalPeriod Γ.facePerm e := by
  rw [faceDegree_def]
  exact card_fiber_eq_minimalPeriod Γ.faceOf Γ.facePerm e fun _ ↦ Γ.faceOf_eq_faceOf_iff

end FaceDegree

namespace Iso

variable {Γ Δ : BipartiteRibbonGraph.{u}}

/-- The face equivalence of an isomorphism carries the face of an edge to the face of its image. -/
@[simp]
theorem faceEquiv_faceOf (φ : Γ.Iso Δ) (e : Γ.E) :
    φ.faceEquiv (Γ.faceOf e) = Δ.faceOf (φ.edge e) := by
  rw [faceOf_def, faceOf_def, ← Quotient.mk''_eq_mk, ← Quotient.mk''_eq_mk, φ.faceEquiv_mk]

end Iso

/-! ### Branch-point exchange symmetries of vertex and face degrees -/

section BranchPointDegrees

variable (Γ : BipartiteRibbonGraph.{u})

/-- Colour exchange turns white vertex degrees into black vertex degrees. -/
@[simp]
theorem blackDegree_swap01 (w : Γ.W) : Γ.swap01.blackDegree w = Γ.whiteDegree w := by
  let w' : Γ.swap01.B := w
  change Γ.swap01.blackDegree w' = Γ.whiteDegree w
  rw [blackDegree_def, whiteDegree_def]
  exact Fintype.card_congr <| (Equiv.refl Γ.E : Γ.swap01.E ≃ Γ.E).subtypeEquiv fun e ↦
    Iff.of_eq (congrArg (fun x : Γ.W ↦ x = w) (Γ.blackEnd_swap01 e))

/-- Colour exchange turns black vertex degrees into white vertex degrees. -/
@[simp]
theorem whiteDegree_swap01 (b : Γ.B) : Γ.swap01.whiteDegree b = Γ.blackDegree b := by
  let b' : Γ.swap01.W := b
  change Γ.swap01.whiteDegree b' = Γ.blackDegree b
  rw [whiteDegree_def, blackDegree_def]
  exact Fintype.card_congr <| (Equiv.refl Γ.E : Γ.swap01.E ≃ Γ.E).subtypeEquiv fun e ↦
    Iff.of_eq (congrArg (fun x : Γ.B ↦ x = b) (Γ.whiteEnd_swap01 e))

/-- Equivalence between the faces of `Γ.swap01` and the faces of `Γ`, sending the face of `e` in
`Γ.swap01` to the face of `Γ.rotW e` in `Γ` via
`Γ.swap01.facePerm = Γ.rotW⁻¹ * Γ.facePerm * Γ.rotW`. -/
def swap01FaceEquiv : Γ.swap01.Face ≃ Γ.Face :=
  Quotient.congr (Γ.rotW : Γ.swap01.E ≃ Γ.E) fun x y ↦ by
    let x' : Γ.E := x
    let y' : Γ.E := y
    have hconj : (Γ.rotW⁻¹ * Γ.facePerm * Γ.rotW).SameCycle x' y' ↔
        Γ.facePerm.SameCycle (Γ.rotW x') (Γ.rotW y') := by
      simpa only [inv_inv] using
        Equiv.Perm.sameCycle_conj (g := Γ.rotW⁻¹) (f := Γ.facePerm) (x := x') (y := y')
    exact (Iff.of_eq (congrArg (fun σ : Equiv.Perm Γ.swap01.E ↦ σ.SameCycle x y)
      Γ.facePerm_swap01)).trans hconj

/-- `swap01FaceEquiv` sends the face of `e` in `Γ.swap01` to the face of `Γ.rotW e` in `Γ`. -/
@[simp]
theorem swap01FaceEquiv_faceOf (e : Γ.E) :
    Γ.swap01FaceEquiv (Γ.swap01.faceOf e) = Γ.faceOf (Γ.rotW e) := (rfl)

/-- The inverse of `swap01FaceEquiv` sends the face of `e` in `Γ` to the face of `Γ.rotW.symm e`
in `Γ.swap01`. -/
@[simp]
theorem swap01FaceEquiv_symm_faceOf (e : Γ.E) :
    Γ.swap01FaceEquiv.symm (Γ.faceOf e) = Γ.swap01.faceOf (Γ.rotW.symm e) :=
  Γ.swap01FaceEquiv.injective <| by
    rw [Γ.swap01FaceEquiv.apply_symm_apply, swap01FaceEquiv_faceOf, Γ.rotW.apply_symm_apply]

/-- Colour exchange preserves face degrees along `swap01FaceEquiv`. -/
@[simp]
theorem faceDegree_swap01 (f : Γ.swap01.Face) :
    Γ.swap01.faceDegree f = Γ.faceDegree (Γ.swap01FaceEquiv f) := by
  rw [faceDegree_def, faceDegree_def]
  refine Fintype.card_congr <| (Γ.rotW : Γ.swap01.E ≃ Γ.E).subtypeEquiv fun e ↦ ?_
  change Γ.swap01.faceOf e = f ↔ Γ.faceOf (Γ.rotW e) = Γ.swap01FaceEquiv f
  rw [← Γ.swap01FaceEquiv_faceOf e, Γ.swap01FaceEquiv.injective.eq_iff]

/-- Colour exchange preserves the number of faces. -/
@[simp]
theorem faceCount_swap01 : Γ.swap01.faceCount = Γ.faceCount := by
  rw [faceCount_def, faceCount_def]
  exact Fintype.card_congr Γ.swap01FaceEquiv

/-- White-face exchange preserves black vertex degrees. -/
@[simp]
theorem blackDegree_swap1Inf (b : Γ.B) : Γ.swap1Inf.blackDegree b = Γ.blackDegree b := by
  let b' : Γ.swap1Inf.B := b
  change Γ.swap1Inf.blackDegree b' = Γ.blackDegree b
  rw [blackDegree_def, blackDegree_def]
  exact Fintype.card_congr <| (Equiv.refl Γ.E : Γ.swap1Inf.E ≃ Γ.E).subtypeEquiv fun e ↦
    Iff.of_eq (congrArg (fun x : Γ.B ↦ x = b) (Γ.blackEnd_swap1Inf e))

/-- White-face exchange turns face degrees of `Γ` into white vertex degrees of `Γ.swap1Inf`. -/
@[simp]
theorem whiteDegree_swap1Inf (f : Γ.Face) : Γ.swap1Inf.whiteDegree f = Γ.faceDegree f := by
  let f' : Γ.swap1Inf.W := f
  change Γ.swap1Inf.whiteDegree f' = Γ.faceDegree f
  rw [whiteDegree_def, faceDegree_def]
  exact Fintype.card_congr <| (Γ.rotW : Γ.swap1Inf.E ≃ Γ.E).subtypeEquiv fun e ↦
    Iff.of_eq (congrArg (fun x : Γ.Face ↦ x = f)
      ((Γ.whiteEnd_swap1Inf e).trans (Γ.faceOf_def _).symm))

/-- `swap1InfFaceEquivWhite` sends the face of `e` in `Γ.swap1Inf` to `Γ.whiteEnd e`. -/
@[simp]
theorem swap1InfFaceEquivWhite_faceOf (e : Γ.E) :
    Γ.swap1InfFaceEquivWhite (Γ.swap1Inf.faceOf e) = Γ.whiteEnd e :=
  (congrArg Γ.swap1InfFaceEquivWhite (Γ.swap1Inf.faceOf_def e)).trans
    (Γ.swap1InfFaceEquivWhite_mk e)

/-- White-face exchange turns white vertex degrees into face degrees along
`swap1InfFaceEquivWhite`. -/
@[simp]
theorem faceDegree_swap1Inf (f : Γ.swap1Inf.Face) :
    Γ.swap1Inf.faceDegree f = Γ.whiteDegree (Γ.swap1InfFaceEquivWhite f) := by
  rw [faceDegree_def, whiteDegree_def]
  refine Fintype.card_congr <| (Equiv.refl Γ.E : Γ.swap1Inf.E ≃ Γ.E).subtypeEquiv fun e ↦ ?_
  change Γ.swap1Inf.faceOf e = f ↔ Γ.whiteEnd e = Γ.swap1InfFaceEquivWhite f
  rw [← Γ.swap1InfFaceEquivWhite_faceOf e, Γ.swap1InfFaceEquivWhite.injective.eq_iff]

/-- The number of faces of `Γ.swap1Inf` equals the number of white vertices of `Γ`. -/
@[simp]
theorem faceCount_swap1Inf : Γ.swap1Inf.faceCount = Fintype.card Γ.W := by
  rw [faceCount_def]
  exact Fintype.card_congr Γ.swap1InfFaceEquivWhite

end BranchPointDegrees

/-! ### Valency excesses and the combinatorial Riemann–Hurwitz formula -/

private theorem sum_sub_one_add_card {ι : Type*} [Fintype ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    (∑ i, (d i - 1)) + Fintype.card ι = ∑ i, d i := by
  have h1 : Fintype.card ι = ∑ _ : ι, 1 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hd i)

section ValencyExcess

variable (Γ : BipartiteRibbonGraph.{u})

/-- Total ramification excess `∑ b, (blackDegree b - 1)` at the black vertices. -/
def blackExcess : ℕ :=
  ∑ b : Γ.B, (Γ.blackDegree b - 1)

/-- Defining equation for `blackExcess`. -/
theorem blackExcess_def : Γ.blackExcess = ∑ b : Γ.B, (Γ.blackDegree b - 1) := (rfl)

/-- Adding the number of black vertices to `blackExcess` recovers the number of edges. -/
theorem blackExcess_add_card_B : Γ.blackExcess + Fintype.card Γ.B = Fintype.card Γ.E := by
  rw [blackExcess_def, sum_sub_one_add_card Γ.blackDegree_pos, Γ.sum_blackDegree]

/-- Total ramification excess `∑ w, (whiteDegree w - 1)` at the white vertices. -/
def whiteExcess : ℕ :=
  ∑ w : Γ.W, (Γ.whiteDegree w - 1)

/-- Defining equation for `whiteExcess`. -/
theorem whiteExcess_def : Γ.whiteExcess = ∑ w : Γ.W, (Γ.whiteDegree w - 1) := (rfl)

/-- Adding the number of white vertices to `whiteExcess` recovers the number of edges. -/
theorem whiteExcess_add_card_W : Γ.whiteExcess + Fintype.card Γ.W = Fintype.card Γ.E := by
  rw [whiteExcess_def, sum_sub_one_add_card Γ.whiteDegree_pos, Γ.sum_whiteDegree]

/-- Total valency excess `∑ f, (faceDegree f - 1)` across the faces. -/
def faceExcess : ℕ :=
  ∑ f : Γ.Face, (Γ.faceDegree f - 1)

/-- Defining equation for `faceExcess`. -/
theorem faceExcess_def : Γ.faceExcess = ∑ f : Γ.Face, (Γ.faceDegree f - 1) := (rfl)

/-- Adding `faceCount` to `faceExcess` recovers the number of edges. -/
theorem faceExcess_add_faceCount : Γ.faceExcess + Γ.faceCount = Fintype.card Γ.E := by
  rw [faceExcess_def, faceCount_def, sum_sub_one_add_card Γ.faceDegree_pos, Γ.sum_faceDegree]

/-- Total valency excess `blackExcess + whiteExcess + faceExcess` over all three cell types. -/
def totalExcess : ℕ :=
  Γ.blackExcess + Γ.whiteExcess + Γ.faceExcess

/-- Defining equation for `totalExcess`. -/
theorem totalExcess_def :
    Γ.totalExcess = Γ.blackExcess + Γ.whiteExcess + Γ.faceExcess := (rfl)

/-- Adding the total cell count `|B| + |W| + faceCount` to `totalExcess` gives `3 * |E|`. -/
theorem totalExcess_add_cells :
    Γ.totalExcess + (Fintype.card Γ.B + Fintype.card Γ.W + Γ.faceCount) =
      3 * Fintype.card Γ.E := by
  have hB := Γ.blackExcess_add_card_B
  have hW := Γ.whiteExcess_add_card_W
  have hF := Γ.faceExcess_add_faceCount
  rw [totalExcess_def]
  omega

/-- Twice the edge count minus the Euler characteristic equals the total valency excess. -/
theorem two_mul_card_E_sub_eulerChar :
    2 * (Fintype.card Γ.E : ℤ) - Γ.eulerChar = (Γ.totalExcess : ℤ) := by
  have hcells := Γ.totalExcess_add_cells
  rw [eulerChar_def]
  omega

/-- The Euler characteristic equals `2 * |E| - totalExcess`. -/
theorem eulerChar_eq_two_mul_card_E_sub_totalExcess :
    Γ.eulerChar = 2 * (Fintype.card Γ.E : ℤ) - (Γ.totalExcess : ℤ) := by
  have h := Γ.two_mul_card_E_sub_eulerChar
  omega

/-- The total valency excess of any finite bipartite ribbon graph is even. -/
theorem even_totalExcess : Even Γ.totalExcess := by
  obtain ⟨k, hk⟩ := Γ.even_eulerChar
  have h := Γ.two_mul_card_E_sub_eulerChar
  exact ⟨((Fintype.card Γ.E : ℤ) - k).toNat, by omega⟩

/-- Colour exchange swaps `blackExcess` into `whiteExcess`. -/
@[simp]
theorem blackExcess_swap01 : Γ.swap01.blackExcess = Γ.whiteExcess := by
  rw [blackExcess_def, whiteExcess_def]
  refine Fintype.sum_equiv (Equiv.refl Γ.W : Γ.swap01.B ≃ Γ.W) _ _ fun w ↦ ?_
  change Γ.swap01.blackDegree w - 1 = Γ.whiteDegree w - 1
  rw [blackDegree_swap01]

/-- Colour exchange swaps `whiteExcess` into `blackExcess`. -/
@[simp]
theorem whiteExcess_swap01 : Γ.swap01.whiteExcess = Γ.blackExcess := by
  rw [whiteExcess_def, blackExcess_def]
  refine Fintype.sum_equiv (Equiv.refl Γ.B : Γ.swap01.W ≃ Γ.B) _ _ fun b ↦ ?_
  change Γ.swap01.whiteDegree b - 1 = Γ.blackDegree b - 1
  rw [whiteDegree_swap01]

/-- Colour exchange preserves `faceExcess`. -/
@[simp]
theorem faceExcess_swap01 : Γ.swap01.faceExcess = Γ.faceExcess := by
  rw [faceExcess_def, faceExcess_def]
  exact Fintype.sum_equiv Γ.swap01FaceEquiv _ _ fun f ↦ by rw [faceDegree_swap01]

/-- Colour exchange preserves `totalExcess`. -/
@[simp]
theorem totalExcess_swap01 : Γ.swap01.totalExcess = Γ.totalExcess := by
  rw [totalExcess_def, totalExcess_def, blackExcess_swap01, whiteExcess_swap01, faceExcess_swap01]
  omega

/-- White-face exchange preserves `blackExcess`. -/
@[simp]
theorem blackExcess_swap1Inf : Γ.swap1Inf.blackExcess = Γ.blackExcess := by
  rw [blackExcess_def, blackExcess_def]
  refine Fintype.sum_equiv (Equiv.refl Γ.B : Γ.swap1Inf.B ≃ Γ.B) _ _ fun b ↦ ?_
  change Γ.swap1Inf.blackDegree b - 1 = Γ.blackDegree b - 1
  rw [blackDegree_swap1Inf]

/-- White-face exchange turns `faceExcess` into `whiteExcess`. -/
@[simp]
theorem whiteExcess_swap1Inf : Γ.swap1Inf.whiteExcess = Γ.faceExcess := by
  rw [whiteExcess_def, faceExcess_def]
  refine Fintype.sum_equiv (Equiv.refl Γ.Face : Γ.swap1Inf.W ≃ Γ.Face) _ _ fun f ↦ ?_
  change Γ.swap1Inf.whiteDegree f - 1 = Γ.faceDegree f - 1
  rw [whiteDegree_swap1Inf]

/-- White-face exchange turns `whiteExcess` into `faceExcess`. -/
@[simp]
theorem faceExcess_swap1Inf : Γ.swap1Inf.faceExcess = Γ.whiteExcess := by
  rw [faceExcess_def, whiteExcess_def]
  exact Fintype.sum_equiv Γ.swap1InfFaceEquivWhite _ _ fun f ↦ by rw [faceDegree_swap1Inf]

/-- White-face exchange preserves `totalExcess`. -/
@[simp]
theorem totalExcess_swap1Inf : Γ.swap1Inf.totalExcess = Γ.totalExcess := by
  rw [totalExcess_def, totalExcess_def, blackExcess_swap1Inf, whiteExcess_swap1Inf,
    faceExcess_swap1Inf]
  omega

end ValencyExcess

namespace Iso

variable {Γ Δ : BipartiteRibbonGraph.{u}}

/-- Isomorphic bipartite ribbon graphs have the same black valency excess. -/
theorem blackExcess_eq (φ : Γ.Iso Δ) : Γ.blackExcess = Δ.blackExcess := by
  rw [blackExcess_def, blackExcess_def]
  exact Fintype.sum_equiv φ.black _ _ fun b ↦ by rw [φ.blackDegree_eq]

/-- Isomorphic bipartite ribbon graphs have the same white valency excess. -/
theorem whiteExcess_eq (φ : Γ.Iso Δ) : Γ.whiteExcess = Δ.whiteExcess := by
  rw [whiteExcess_def, whiteExcess_def]
  exact Fintype.sum_equiv φ.white _ _ fun w ↦ by rw [φ.whiteDegree_eq]

/-- Isomorphic bipartite ribbon graphs have the same face valency excess. -/
theorem faceExcess_eq (φ : Γ.Iso Δ) : Γ.faceExcess = Δ.faceExcess := by
  rw [faceExcess_def, faceExcess_def]
  exact Fintype.sum_equiv φ.faceEquiv _ _ fun f ↦ by rw [φ.faceDegree_eq]

/-- Isomorphic bipartite ribbon graphs have the same total valency excess. -/
theorem totalExcess_eq (φ : Γ.Iso Δ) : Γ.totalExcess = Δ.totalExcess := by
  rw [totalExcess_def, totalExcess_def, φ.blackExcess_eq, φ.whiteExcess_eq, φ.faceExcess_eq]

end Iso

section RiemannHurwitz

variable {Γ : BipartiteRibbonGraph.{u}}

/-- Integer form of the combinatorial Riemann–Hurwitz formula for a connected bipartite ribbon
graph: `2g - 2 = totalExcess - 2|E|`. -/
theorem IsConnected.two_mul_genus_sub_two (hΓ : Γ.IsConnected) :
    2 * (Γ.genus : ℤ) - 2 = (Γ.totalExcess : ℤ) - 2 * (Fintype.card Γ.E : ℤ) := by
  have hχ := IsConnected.two_sub_two_mul_genus Γ hΓ
  have hex := Γ.two_mul_card_E_sub_eulerChar
  omega

/-- Subtraction-free natural-number combinatorial Riemann–Hurwitz formula for a connected
bipartite ribbon graph: `2g + 2|E| = totalExcess + 2`. -/
theorem IsConnected.riemann_hurwitz (hΓ : Γ.IsConnected) :
    2 * Γ.genus + 2 * Fintype.card Γ.E = Γ.totalExcess + 2 := by
  have h := hΓ.two_mul_genus_sub_two
  omega

end RiemannHurwitz

/-! ### Planar bipartite ribbon graphs and plane bipartite trees -/

section PlanarAndTrees

variable (Γ : BipartiteRibbonGraph.{u})

/-- A bipartite ribbon graph is planar when it is connected and has combinatorial genus zero. -/
def IsPlanar : Prop :=
  Γ.IsConnected ∧ Γ.genus = 0

/-- Defining equivalence for `IsPlanar`. -/
@[grind =]
theorem isPlanar_iff : Γ.IsPlanar ↔ Γ.IsConnected ∧ Γ.genus = 0 :=
  Iff.rfl

/-- A planar bipartite ribbon graph is connected. -/
theorem IsPlanar.isConnected {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsPlanar) :
    Γ.IsConnected :=
  hΓ.1

/-- A planar bipartite ribbon graph has genus zero. -/
theorem IsPlanar.genus_eq_zero {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsPlanar) :
    Γ.genus = 0 :=
  hΓ.2

/-- Planarity is preserved by ribbon-graph isomorphisms. -/
theorem Iso.isPlanar_iff {Γ Δ : BipartiteRibbonGraph.{u}} (φ : Γ.Iso Δ) :
    Γ.IsPlanar ↔ Δ.IsPlanar := by
  rw [BipartiteRibbonGraph.isPlanar_iff, BipartiteRibbonGraph.isPlanar_iff,
    φ.isConnected_iff, φ.genus_eq]

/-- Colour exchange preserves planarity. -/
@[simp]
theorem isPlanar_swap01_iff : Γ.swap01.IsPlanar ↔ Γ.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, isConnected_swap01_iff, genus_swap01]

/-- White-face exchange preserves planarity. -/
@[simp]
theorem isPlanar_swap1Inf_iff : Γ.swap1Inf.IsPlanar ↔ Γ.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, isConnected_swap1Inf_iff, genus_swap1Inf]

/-- A bipartite ribbon graph is planar if and only if it is connected and has Euler
characteristic `2`. -/
theorem isPlanar_iff_eulerChar_eq_two :
    Γ.IsPlanar ↔ Γ.IsConnected ∧ Γ.eulerChar = 2 := by
  rw [isPlanar_iff]
  refine and_congr_right fun hΓ ↦ ?_
  have h := IsConnected.two_sub_two_mul_genus Γ hΓ
  omega

/-- A planar bipartite ribbon graph has Euler characteristic `2`. -/
theorem IsPlanar.eulerChar_eq_two {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsPlanar) :
    Γ.eulerChar = 2 :=
  ((Γ.isPlanar_iff_eulerChar_eq_two).mp hΓ).2

/-- Euler polyhedral characterization of planarity: a bipartite ribbon graph is planar if and
only if it is connected and `|B| + |W| + faceCount = |E| + 2`. -/
theorem isPlanar_iff_card_cells :
    Γ.IsPlanar ↔
      Γ.IsConnected ∧ Fintype.card Γ.B + Fintype.card Γ.W + Γ.faceCount = Fintype.card Γ.E + 2 := by
  have h : Γ.eulerChar = 2 ↔
      Fintype.card Γ.B + Fintype.card Γ.W + Γ.faceCount = Fintype.card Γ.E + 2 := by
    rw [eulerChar_def]
    omega
  rw [isPlanar_iff_eulerChar_eq_two, h]

/-- Riemann–Hurwitz characterization of planarity: a bipartite ribbon graph is planar if and only
if it is connected and `totalExcess + 2 = 2 * |E|`. -/
theorem isPlanar_iff_totalExcess :
    Γ.IsPlanar ↔ Γ.IsConnected ∧ Γ.totalExcess + 2 = 2 * Fintype.card Γ.E := by
  have h : Γ.eulerChar = 2 ↔ Γ.totalExcess + 2 = 2 * Fintype.card Γ.E := by
    have hex := Γ.two_mul_card_E_sub_eulerChar
    omega
  rw [isPlanar_iff_eulerChar_eq_two, h]

/-- Every connected bipartite ribbon graph has at least one face. -/
theorem IsConnected.faceCount_pos {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) :
    0 < Γ.faceCount := by
  obtain ⟨e⟩ := ((Γ.isConnected_def).mp hΓ).1
  rw [faceCount_def]
  exact Fintype.card_pos_iff.mpr ⟨Γ.faceOf e⟩

/-- In any connected bipartite ribbon graph, the total number of vertices satisfies
`|B| + |W| ≤ |E| + 1`. -/
theorem IsConnected.card_B_add_card_W_le_card_E_add_one {Γ : BipartiteRibbonGraph.{u}}
    (hΓ : Γ.IsConnected) :
    Fintype.card Γ.B + Fintype.card Γ.W ≤ Fintype.card Γ.E + 1 := by
  have hle := IsConnected.eulerChar_le_two Γ hΓ
  have hpos := hΓ.faceCount_pos
  rw [eulerChar_def] at hle
  omega

/-- A plane bipartite tree (Shabat tree) is a planar bipartite ribbon graph with a single face. -/
def IsPlaneTree : Prop :=
  Γ.IsPlanar ∧ Γ.faceCount = 1

/-- Defining equivalence for `IsPlaneTree`. -/
@[grind =]
theorem isPlaneTree_iff : Γ.IsPlaneTree ↔ Γ.IsPlanar ∧ Γ.faceCount = 1 :=
  Iff.rfl

/-- Every plane bipartite tree is planar. -/
theorem IsPlaneTree.isPlanar {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsPlaneTree) :
    Γ.IsPlanar :=
  hΓ.1

/-- Every plane bipartite tree is connected. -/
theorem IsPlaneTree.isConnected {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsPlaneTree) :
    Γ.IsConnected :=
  hΓ.isPlanar.isConnected

/-- Every plane bipartite tree has exactly one face. -/
theorem IsPlaneTree.faceCount_eq_one {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsPlaneTree) :
    Γ.faceCount = 1 :=
  hΓ.2

/-- Being a plane bipartite tree is preserved by ribbon-graph isomorphisms. -/
theorem Iso.isPlaneTree_iff {Γ Δ : BipartiteRibbonGraph.{u}} (φ : Γ.Iso Δ) :
    Γ.IsPlaneTree ↔ Δ.IsPlaneTree := by
  rw [BipartiteRibbonGraph.isPlaneTree_iff, BipartiteRibbonGraph.isPlaneTree_iff,
    φ.isPlanar_iff, φ.faceCount_eq]

/-- Colour exchange preserves plane bipartite trees. -/
@[simp]
theorem isPlaneTree_swap01_iff : Γ.swap01.IsPlaneTree ↔ Γ.IsPlaneTree := by
  rw [isPlaneTree_iff, isPlaneTree_iff, isPlanar_swap01_iff, faceCount_swap01]

/-- Shabat's plane-tree criterion: a bipartite ribbon graph is a plane tree if and only if it is
connected and `|B| + |W| = |E| + 1`. Planarity and `faceCount = 1` are forced automatically by the
connected Euler bound `χ ≤ 2` and `faceCount ≥ 1`. -/
theorem isPlaneTree_iff_card_B_add_card_W :
    Γ.IsPlaneTree ↔
      Γ.IsConnected ∧ Fintype.card Γ.B + Fintype.card Γ.W = Fintype.card Γ.E + 1 := by
  rw [isPlaneTree_iff, isPlanar_iff_card_cells]
  constructor
  · rintro ⟨⟨hΓ, hcells⟩, hF⟩
    exact ⟨hΓ, by omega⟩
  · rintro ⟨hΓ, hBW⟩
    have hle := IsConnected.eulerChar_le_two Γ hΓ
    have hpos := hΓ.faceCount_pos
    rw [eulerChar_def] at hle
    exact ⟨⟨hΓ, by omega⟩, by omega⟩

/-- A bipartite ribbon graph is a plane tree if and only if it is planar and `facePerm` acts as a
single cycle on all edges. -/
theorem isPlaneTree_iff_isCycle_facePerm :
    Γ.IsPlaneTree ↔ Γ.IsPlanar ∧ ∀ e e' : Γ.E, Γ.facePerm.SameCycle e e' := by
  rw [isPlaneTree_iff]
  refine and_congr_right fun hplan ↦ ?_
  rw [faceCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
  constructor
  · intro h e e'
    have hsub := h.1
    exact (Γ.faceOf_eq_faceOf_iff).mp (Subsingleton.elim (Γ.faceOf e) (Γ.faceOf e'))
  · intro hsc
    obtain ⟨e₀⟩ := ((Γ.isConnected_def).mp hplan.isConnected).1
    refine ⟨⟨fun f f' ↦ ?_⟩, ⟨Γ.faceOf e₀⟩⟩
    obtain ⟨e, rfl⟩ := Γ.faceOf_surjective f
    obtain ⟨e', rfl⟩ := Γ.faceOf_surjective f'
    exact (Γ.faceOf_eq_faceOf_iff).mpr (hsc e e')

end PlanarAndTrees

/-! ### Concrete evaluations and nontrivial separation witnesses -/

/-- In positive degree `n`, the `n`-star `cyclicDessin n` has total valency excess `2n - 2`. -/
@[simp]
theorem totalExcess_cyclicDessin {n : ℕ} (hn : n ≠ 0) :
    (cyclicDessin n).totalExcess = 2 * n - 2 := by
  have h := (cyclicDessin n).two_mul_card_E_sub_eulerChar
  rw [card_E_cyclicDessin, eulerChar_cyclicDessin hn] at h
  omega

/-- The two-edge segment dessin has total valency excess `2`. -/
@[simp]
theorem totalExcess_segmentDessin : segmentDessin.totalExcess = 2 := by
  have h := segmentDessin.two_mul_card_E_sub_eulerChar
  rw [card_E_segmentDessin, eulerChar_segmentDessin] at h
  omega

/-- The symmetric degree-three dessin has total valency excess `4`. -/
@[simp]
theorem totalExcess_s3Dessin : s3Dessin.totalExcess = 4 := by
  have h := s3Dessin.two_mul_card_E_sub_eulerChar
  rw [card_E_s3Dessin, eulerChar_s3Dessin] at h
  omega

/-- The four-edge torus dessin has total valency excess `8`. -/
@[simp]
theorem totalExcess_torusDessin : torusDessin.totalExcess = 8 := by
  have h := torusDessin.two_mul_card_E_sub_eulerChar
  rw [card_E_torusDessin, eulerChar_torusDessin] at h
  omega

/-- The cyclic dessin `cyclicDessin n` is planar if and only if `n ≠ 0`. -/
@[simp]
theorem isPlanar_cyclicDessin_iff {n : ℕ} : (cyclicDessin n).IsPlanar ↔ n ≠ 0 := by
  rw [isPlanar_iff, isConnected_cyclicDessin_iff]
  exact ⟨fun h ↦ h.1, fun hn ↦ ⟨hn, genus_cyclicDessin hn⟩⟩

/-- The cyclic dessin `cyclicDessin n` is a plane bipartite tree if and only if `n ≠ 0`. -/
@[simp]
theorem isPlaneTree_cyclicDessin_iff {n : ℕ} : (cyclicDessin n).IsPlaneTree ↔ n ≠ 0 := by
  rw [isPlaneTree_iff, isPlanar_cyclicDessin_iff]
  exact ⟨fun h ↦ h.1, fun hn ↦ ⟨hn, faceCount_cyclicDessin hn⟩⟩

/-- The two-edge Chebyshev segment dessin is planar. -/
@[simp]
theorem isPlanar_segmentDessin : segmentDessin.IsPlanar :=
  ⟨isConnected_segmentDessin, genus_segmentDessin⟩

/-- The two-edge Chebyshev segment dessin is a plane bipartite tree. -/
@[simp]
theorem isPlaneTree_segmentDessin : segmentDessin.IsPlaneTree :=
  ⟨isPlanar_segmentDessin, faceCount_segmentDessin⟩

/-- The degree-three `S₃` dessin is planar. -/
@[simp]
theorem isPlanar_s3Dessin : s3Dessin.IsPlanar :=
  ⟨isConnected_s3Dessin, genus_s3Dessin⟩

/-- The degree-three `S₃` dessin has two faces, so it is planar but not a plane tree. -/
theorem not_isPlaneTree_s3Dessin : ¬ s3Dessin.IsPlaneTree := by
  intro h
  have hF := h.faceCount_eq_one
  rw [faceCount_s3Dessin] at hF
  omega

/-- The four-edge Euclidean torus dessin has genus one, so it is connected but not planar. -/
theorem not_isPlanar_torusDessin : ¬ torusDessin.IsPlanar := by
  intro h
  have hg := h.genus_eq_zero
  rw [genus_torusDessin] at hg
  omega

/-- Non-vacuity and strict separation of `IsPlaneTree` inside `IsPlanar` on ribbon graphs with
nontrivial edge sets (`segmentDessin` has `2` edges and `1` face; `s3Dessin` has `3` edges and
`2` faces). -/
theorem exists_nontrivial_isPlaneTree_and_isPlanar_not_isPlaneTree :
    (∃ Γ : BipartiteRibbonGraph.{0}, Nontrivial Γ.E ∧ Γ.IsPlaneTree) ∧
      (∃ Γ : BipartiteRibbonGraph.{0}, Nontrivial Γ.E ∧ Γ.IsPlanar ∧ ¬ Γ.IsPlaneTree) :=
  ⟨⟨segmentDessin, Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_E_segmentDessin]; omega),
      isPlaneTree_segmentDessin⟩,
    ⟨s3Dessin, Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_E_s3Dessin]; omega),
      isPlanar_s3Dessin, not_isPlaneTree_s3Dessin⟩⟩

/-- Non-vacuity and strict separation of `IsPlanar` inside `IsConnected` on ribbon graphs with
nontrivial edge sets (`s3Dessin` has genus `0`; `torusDessin` has `4` edges and genus `1`). -/
theorem exists_nontrivial_isPlanar_and_isConnected_not_isPlanar :
    (∃ Γ : BipartiteRibbonGraph.{0}, Nontrivial Γ.E ∧ Γ.IsPlanar) ∧
      (∃ Γ : BipartiteRibbonGraph.{0}, Nontrivial Γ.E ∧ Γ.IsConnected ∧ ¬ Γ.IsPlanar) :=
  ⟨⟨s3Dessin, Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_E_s3Dessin]; omega),
      isPlanar_s3Dessin⟩,
    ⟨torusDessin, Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_E_torusDessin]; omega),
      isConnected_torusDessin, not_isPlanar_torusDessin⟩⟩

end BipartiteRibbonGraph

end TauCeti
