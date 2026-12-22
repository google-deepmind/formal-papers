/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityHomology
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Basic.Rel
public import TauCeti.Algebra.Homology.TotalComplex.Basic

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Category.ModuleCat.AB

/-!
# The Functorial Dowker Theorem for Binary Relations

This module proves the functorial Dowker theorem for arbitrary binary relations
`r : SetRel X Y` over an arbitrary associative unital ring `R`: the left and right Dowker
simplicial precomplexes `dowkerLeft r` (faces on `X` with a common `r`-witness in `Y`) and
`dowkerRight r` (faces on `Y` with a common `r`-witness in `X`) have canonically isomorphic
simplicial homology in every degree `k : ℕ`, naturally in relation inclusions `r ≤ r'`.

Using `TauCeti.orderedSimplicialChainComplex` and `HomologicalComplex₂`, we construct the
first-quadrant Dowker double complex `dowkerBicomplex R r` spanned by pairs of cells `(c, d)` with
`c × d ⊆ r`. Fixing a `q`-cell `d` of `dowkerRight r`, the `q`-th row is augmented by
`orderedSimplicialChainComplex (dowkerRight r).vertexComplex R` in degree `0` and admits an
explicit horizontal coning homotopy via `TauCeti.OrderedSimplicialChain.tupleChain` at any chosen
common witness `x ∈ X` of `d`. By `HomologicalComplex₂.quasiIso_totalAugmentation_of_rows`, the
total complex augmentation to the right Dowker chain complex is a quasi-isomorphism. Applying
transpose symmetry `(dowkerBicomplex R r).flip ≅ dowkerBicomplex R r.inv` together with
`HomologicalComplex₂.totalFlipIso` yields a zig-zag of quasi-isomorphisms and natural homology
isomorphisms for both ordered homology (`dowkerHomologyIso`) and order-free homology
(`dowkerHomologyOrderFreeIso`), lifting directly to persistent homology diagrams of filtered
relations (`dowkerLeftAntitoneDiagramIsoDowkerRight`, `dowkerLeftMonotoneDiagramIsoDowkerRight`).

## Main declarations

- **Dowker complexes**: `PreAbstractSimplicialComplex.dowkerLeft`,
  `PreAbstractSimplicialComplex.dowkerRight`, `PreAbstractSimplicialComplex.dowkerLeft_mono`,
  `PreAbstractSimplicialComplex.dowkerRight_mono`, `PreAbstractSimplicialComplex.dowkerLeft_inv`,
  `PreAbstractSimplicialComplex.dowkerRight_inv`.
- **Functorial Dowker theorem**: `PreAbstractSimplicialComplex.dowkerHomologyIso`,
  `PreAbstractSimplicialComplex.dowkerHomologyIso_hom_naturality`,
  `PreAbstractSimplicialComplex.dowkerHomologyOrderFreeIso`,
  `PreAbstractSimplicialComplex.dowkerHomologyOrderFreeIso_hom_naturality`,
  `PreAbstractSimplicialComplex.dowkerLeftAntitoneDiagramIsoDowkerRight`,
  `PreAbstractSimplicialComplex.dowkerLeftMonotoneDiagramIsoDowkerRight`.
- **Witnesses**: `PreAbstractSimplicialComplex.dowkerLeft_empty`,
  `PreAbstractSimplicialComplex.dowkerRight_empty`,
  `PreAbstractSimplicialComplex.subsingleton_dowkerHomologyOrderFree_empty`,
  `PreAbstractSimplicialComplex.dowkerCycleRel`,
  `PreAbstractSimplicialComplex.nontrivial_dowkerHomologyOrderFree_cycle_left`,
  `PreAbstractSimplicialComplex.nontrivial_dowkerHomologyOrderFree_cycle_right`.
## References
* Tom Needham, Ethan Semrad, *Stability of Hypergraph Invariants and Transformations*,
  arXiv:2412.02020 (2024) (CC0 1.0). -/

@[expose] public section

noncomputable section

open CategoryTheory Limits Finsupp _root_.AbstractSimplicialComplex

universe u v

namespace PreAbstractSimplicialComplex

section DowkerDefs

variable {X : Type*} {Y : Type*}

/-- The left Dowker simplicial precomplex of a binary relation `r : SetRel X Y`: faces are
nonempty finite subsets `σ ⊆ X` whose elements share at least one `r`-related element `y : Y`. -/
def dowkerLeft (r : SetRel X Y) : PreAbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, (x, y) ∈ r}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, y, hy⟩
    exact ⟨hσ, fun τ hτσ hτ ↦ ⟨hτ, y, fun x hx ↦ hy x (hτσ hx)⟩⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.dowkerLeft`. -/
lemma dowkerLeft_def (r : SetRel X Y) :
    (dowkerLeft r).faces = {σ : Finset X | σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, (x, y) ∈ r} := rfl

@[simp, grind =]
lemma mem_dowkerLeft_iff {r : SetRel X Y} {σ : Finset X} :
    σ ∈ dowkerLeft r ↔ σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, (x, y) ∈ r := Iff.rfl

/-- Inclusion of relations induces inclusion of left Dowker precomplexes. -/
theorem dowkerLeft_mono {r r' : SetRel X Y} (h : r ≤ r') : dowkerLeft r ≤ dowkerLeft r' :=
  fun _ ⟨hσ, y, hy⟩ ↦ ⟨hσ, y, fun x hx ↦ h (hy x hx)⟩

/-- The right Dowker simplicial precomplex of a binary relation `r : SetRel X Y`: faces are
nonempty finite subsets `τ ⊆ Y` whose elements share at least one `r`-related element `x : X`. -/
def dowkerRight (r : SetRel X Y) : PreAbstractSimplicialComplex Y where
  faces := {τ : Finset Y | τ.Nonempty ∧ ∃ x : X, ∀ y ∈ τ, (x, y) ∈ r}
  isRelLowerSet_faces := by
    rintro τ ⟨hτ, x, hx⟩
    exact ⟨hτ, fun σ hστ hσ ↦ ⟨hσ, x, fun y hy ↦ hx y (hστ hy)⟩⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.dowkerRight`. -/
lemma dowkerRight_def (r : SetRel X Y) :
    (dowkerRight r).faces = {τ : Finset Y | τ.Nonempty ∧ ∃ x : X, ∀ y ∈ τ, (x, y) ∈ r} := rfl

@[simp, grind =]
lemma mem_dowkerRight_iff {r : SetRel X Y} {τ : Finset Y} :
    τ ∈ dowkerRight r ↔ τ.Nonempty ∧ ∃ x : X, ∀ y ∈ τ, (x, y) ∈ r := Iff.rfl

/-- Inclusion of relations induces inclusion of right Dowker precomplexes. -/
theorem dowkerRight_mono {r r' : SetRel X Y} (h : r ≤ r') : dowkerRight r ≤ dowkerRight r' :=
  fun _ ⟨hτ, x, hx⟩ ↦ ⟨hτ, x, fun y hy ↦ h (hx y hy)⟩

/-- The left Dowker complex of the transpose relation `r.inv` equals `dowkerRight r`. -/
@[simp]
theorem dowkerLeft_inv (r : SetRel X Y) : dowkerLeft r.inv = dowkerRight r := rfl

/-- The right Dowker complex of the transpose relation `r.inv` equals `dowkerLeft r`. -/
@[simp]
theorem dowkerRight_inv (r : SetRel X Y) : dowkerRight r.inv = dowkerLeft r := rfl
end DowkerDefs

/-! ### Dowker Double Complex and Exact Row Augmentations -/

section DowkerBicomplex
private lemma isIso_homologyMap_of_quasiIso {C : Type*} [Category* C] [Abelian C]
    {K L : ChainComplex C ℕ} (φ : K ⟶ L) (h : QuasiIso φ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap φ n) :=
  (quasiIsoAt_iff_isIso_homologyMap φ n).mp ((quasiIso_iff φ).mp h n)

private lemma neg_one_pow_comm {R : Type v} [Ring R] (a b : ℕ) :
    (-1 : R) ^ a * (-1 : R) ^ b = (-1 : R) ^ b * (-1 : R) ^ a := by
  rw [← pow_add, ← pow_add, add_comm]

private lemma neg_one_pow_mul_smul {R : Type v} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (a b : ℕ) (x : M) : (-1 : R) ^ a • ((-1 : R) ^ b • x) = ((-1 : R) ^ a * (-1 : R) ^ b) • x :=
  smul_smul _ _ _

/-- Vertex inclusion map induced by an inclusion `K ≤ K'` of simplicial precomplexes. -/
def inclusionVertexMap {X : Type u} [LinearOrder X]
    {K K' : PreAbstractSimplicialComplex X} (h : K ≤ K') :
    @SimplicialMap K.vertices K'.vertices LinearOrder.toDecidableEq
      K.vertexComplex.toPreAbstractSimplicialComplex
      K'.vertexComplex.toPreAbstractSimplicialComplex :=
  castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
    (@SimplicialMap.onVertexComplex X X LinearOrder.toDecidableEq K K'
      LinearOrder.toDecidableEq (@SimplicialMap.inclusion X K K' LinearOrder.toDecidableEq h))

@[simp]
private lemma inclusionVertexMap_apply {X : Type u} [LinearOrder X]
    {K K' : PreAbstractSimplicialComplex X} (h : K ≤ K') (v : K.vertices) :
    inclusionVertexMap h v = ⟨v.val, vertices_mono h v.property⟩ := by
  simp [inclusionVertexMap]

private lemma strictMono_inclusionVertexMap {X : Type u} [LinearOrder X]
    {K K' : PreAbstractSimplicialComplex X} (h : K ≤ K') :
    StrictMono (inclusionVertexMap h) :=
  fun _ _ hlt ↦ by simpa using hlt

/-- A compatible pair `(c, d)` of ordered simplices of `dowkerLeft r` and `dowkerRight r` such that
every vertex of `c` is `r`-related to every vertex of `d`. -/
@[ext]
structure DowkerBicell {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) (p q : ℕ) where
  /-- Left simplex in `dowkerLeft r`. -/
  left : RealizationCell (dowkerLeft r).vertexComplex p
  /-- Right simplex in `dowkerRight r`. -/
  right : RealizationCell (dowkerRight r).vertexComplex q
  /-- All vertex pairs `(x, y) ∈ left × right` lie in `r`. -/
  mem_rel : ∀ x ∈ left.val.val, ∀ y ∈ right.val.val, (x.val, y.val) ∈ r

/-- Transpose swap sending a bicell `(c, d)` for `r` to `(d, c)` for `r.inv`. -/
def DowkerBicell.swap {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    {r : SetRel X Y} {p q : ℕ} (b : DowkerBicell r p q) :
    DowkerBicell r.inv q p where
  left := b.right
  right := b.left
  mem_rel y hy x hx := b.mem_rel x hx y hy

/-- Horizontal face operator deleting the `i`-th vertex of the left simplex in a Dowker bicell. -/
def DowkerBicell.faceLeft {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    {r : SetRel X Y} {p q : ℕ} (b : DowkerBicell r (p + 1) q) (i : Fin (p + 2)) :
    DowkerBicell r p q where
  left := b.left.face i
  right := b.right
  mem_rel x hx y hy := b.mem_rel x (b.left.face_val_subset i hx) y hy

/-- Vertical face operator deleting the `j`-th vertex of the right simplex in a Dowker bicell. -/
def DowkerBicell.faceRight {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    {r : SetRel X Y} {p q : ℕ} (b : DowkerBicell r p (q + 1)) (j : Fin (q + 2)) :
    DowkerBicell r p q where
  left := b.left
  right := b.right.face j
  mem_rel x hx y hy := b.mem_rel x hx y (b.right.face_val_subset j hy)

/-- Pushforward of a Dowker bicell along an inclusion of binary relations `r ≤ r'`. -/
private def DowkerBicell.map {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    {r r' : SetRel X Y} (h : r ≤ r') {p q : ℕ} (b : DowkerBicell r p q) :
    DowkerBicell r' p q where
  left := @RealizationCell.map _ _ _ _ _ LinearOrder.toDecidableEq b.left
    (inclusionVertexMap (dowkerLeft_mono h))
    (strictMono_inclusionVertexMap (dowkerLeft_mono h)).injective.injOn
  right := @RealizationCell.map _ _ _ _ _ LinearOrder.toDecidableEq b.right
    (inclusionVertexMap (dowkerRight_mono h))
    (strictMono_inclusionVertexMap (dowkerRight_mono h)).injective.injOn
  mem_rel := fun x' hx' y' hy' ↦ by
    have hx'' : (x' : (dowkerLeft r').vertices) ∈
        ((@RealizationCell.map _ _ _ _ _ LinearOrder.toDecidableEq b.left
          (inclusionVertexMap (dowkerLeft_mono h))
          (strictMono_inclusionVertexMap (dowkerLeft_mono h)).injective.injOn).val.val :
          Set (dowkerLeft r').vertices) := hx'
    have hy'' : (y' : (dowkerRight r').vertices) ∈
        ((@RealizationCell.map _ _ _ _ _ LinearOrder.toDecidableEq b.right
          (inclusionVertexMap (dowkerRight_mono h))
          (strictMono_inclusionVertexMap (dowkerRight_mono h)).injective.injOn).val.val :
          Set (dowkerRight r').vertices) := hy'
    rw [@RealizationCell.coe_map_face _ _ _ _ _ LinearOrder.toDecidableEq] at hx'' hy''
    obtain ⟨x, hx, rfl⟩ := hx''
    obtain ⟨y, hy, rfl⟩ := hy''
    simpa using h (b.mem_rel x hx y hy)

private lemma DowkerBicell.map_faceLeft {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    {r r' : SetRel X Y} (h : r ≤ r') {p q : ℕ} (b : DowkerBicell r (p + 1) q) (i : Fin (p + 2)) :
    (b.faceLeft i).map h = (b.map h).faceLeft i :=
  DowkerBicell.ext
    (RealizationCell.face_map b.left (inclusionVertexMap (dowkerLeft_mono h))
      ((strictMono_inclusionVertexMap (dowkerLeft_mono h)).strictMonoOn _) i)
    rfl

private lemma DowkerBicell.map_faceRight {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    {r r' : SetRel X Y} (h : r ≤ r') {p q : ℕ} (b : DowkerBicell r p (q + 1)) (j : Fin (q + 2)) :
    (b.faceRight j).map h = (b.map h).faceRight j :=
  DowkerBicell.ext rfl
    (RealizationCell.face_map b.right (inclusionVertexMap (dowkerRight_mono h))
      ((strictMono_inclusionVertexMap (dowkerRight_mono h)).strictMonoOn _) j)

/-- The free `R`-module of `(p, q)`-chains of the Dowker double complex of `r`. -/
abbrev DowkerChain (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) (p q : ℕ) :=
  DowkerBicell r p q →₀ R

/-- Vertical boundary map on Dowker `(p, q + 1)`-chains. -/
def dowkerVertBoundary (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) (p q : ℕ) :
    DowkerChain R r p (q + 1) →ₗ[R] DowkerChain R r p q :=
  Finsupp.linearCombination R fun b ↦
    ∑ j : Fin (q + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (b.faceRight j) 1

private lemma dowkerVertBoundary_single (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r : SetRel X Y} {p q : ℕ}
    (b : DowkerBicell r p (q + 1)) (a : R) :
    dowkerVertBoundary R r p q (Finsupp.single b a) =
      ∑ j : Fin (q + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (b.faceRight j) a := by
  have hc : ∀ j : ℕ, a * (-1 : R) ^ j = (-1) ^ j * a := fun j ↦
    ((Commute.neg_one_right a).pow_right j).eq
  simp only [dowkerVertBoundary, Finsupp.linearCombination_single, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul, mul_one, hc]

private lemma dowkerVertBoundary_comp (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (p q : ℕ) :
    dowkerVertBoundary R r p q ∘ₗ dowkerVertBoundary R r p (q + 1) = 0 := by
  refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    dowkerVertBoundary_single, map_sum, map_smul, Finset.smul_sum]
  have h := TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ Finsupp.single ((b.faceRight i).faceRight j) (1 : R)) fun i j hij ↦
    congrArg (fun d ↦ Finsupp.single d (1 : R)) <| DowkerBicell.ext rfl <| by
      simpa [DowkerBicell.faceRight, Fin.succAbove_castSucc_of_le i j hij,
        Fin.predAbove_castSucc_of_le j i hij] using (b.right.face_face i.castSucc j).symm
  simp_rw [← Int.cast_smul_eq_zsmul R] at h
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.smul_sum] using h

/-- Horizontal boundary map on Dowker `(p + 1, q)`-chains. -/
def dowkerHorizBoundary (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) (p q : ℕ) :
    DowkerChain R r (p + 1) q →ₗ[R] DowkerChain R r p q :=
  Finsupp.linearCombination R fun b ↦
    ∑ i : Fin (p + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (b.faceLeft i) 1

private lemma dowkerHorizBoundary_single (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r : SetRel X Y} {p q : ℕ}
    (b : DowkerBicell r (p + 1) q) (a : R) :
    dowkerHorizBoundary R r p q (Finsupp.single b a) =
      ∑ i : Fin (p + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (b.faceLeft i) a := by
  have hc : ∀ i : ℕ, a * (-1 : R) ^ i = (-1) ^ i * a := fun i ↦
    ((Commute.neg_one_right a).pow_right i).eq
  simp only [dowkerHorizBoundary, Finsupp.linearCombination_single, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul, mul_one, hc]

private lemma dowkerHorizBoundary_comp (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (p q : ℕ) :
    dowkerHorizBoundary R r p q ∘ₗ dowkerHorizBoundary R r (p + 1) q = 0 := by
  refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    dowkerHorizBoundary_single, map_sum, map_smul, Finset.smul_sum]
  have h := TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ Finsupp.single ((b.faceLeft i).faceLeft j) (1 : R)) fun i j hij ↦
    congrArg (fun d ↦ Finsupp.single d (1 : R)) <| DowkerBicell.ext (by
      simpa [DowkerBicell.faceLeft, Fin.succAbove_castSucc_of_le i j hij,
        Fin.predAbove_castSucc_of_le j i hij] using (b.left.face_face i.castSucc j).symm) rfl
  simp_rw [← Int.cast_smul_eq_zsmul R] at h
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.smul_sum] using h

private lemma dowkerVert_comp_horiz (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (p q : ℕ) :
    dowkerVertBoundary R r p q ∘ₗ dowkerHorizBoundary R r p (q + 1) =
      dowkerHorizBoundary R r p q ∘ₗ dowkerVertBoundary R r (p + 1) q := by
  refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    dowkerHorizBoundary_single, dowkerVertBoundary_single, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_one_pow_mul_smul, neg_one_pow_mul_smul, neg_one_pow_comm (j : ℕ) (i : ℕ)]
  rfl

/-- The `p`-th column chain complex of the Dowker double complex of `r`. -/
def dowkerColumn (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) (p : ℕ) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun q ↦ ModuleCat.of R (DowkerChain R r p q))
    (fun q ↦ ModuleCat.ofHom (dowkerVertBoundary R r p q)) fun q ↦ by
      rw [← ModuleCat.ofHom_comp, dowkerVertBoundary_comp]
      rfl

@[simp]
private lemma dowkerColumn_X (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) (p q : ℕ) :
    (dowkerColumn R r p).X q = ModuleCat.of R (DowkerChain R r p q) := rfl

@[simp]
private lemma dowkerColumn_d (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) (p q : ℕ) :
    (dowkerColumn R r p).d (q + 1) q = ModuleCat.ofHom (dowkerVertBoundary R r p q) :=
  ChainComplex.of_d (fun q ↦ ModuleCat.of R (DowkerChain R r p q))
    (fun q ↦ ModuleCat.ofHom (dowkerVertBoundary R r p q)) _

/-- The first-quadrant Dowker double complex `B_{p,q}(r)` over `R`, spanned by compatible pairs of
ordered cells `(c, d)` with `c × d ⊆ r`. -/
def dowkerBicomplex (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) :
    HomologicalComplex₂ (ModuleCat.{max u v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) where
  X p := dowkerColumn R r p
  d p' p :=
    if h : p + 1 = p' then
      { f := fun q ↦ h ▸ ModuleCat.ofHom (dowkerHorizBoundary R r p q)
        comm' := fun q' q hq ↦ by
          simp only [ComplexShape.down_Rel] at hq
          subst h hq
          dsimp
          simp only [dowkerColumn_d, ← ModuleCat.ofHom_comp, dowkerVert_comp_horiz] }
    else 0
  shape p' p h := dite_eq_right_iff.mpr fun h' ↦ False.elim (h h')
  d_comp_d' p'' p' p h₁ h₂ := by
    simp only [ComplexShape.down_Rel] at h₁ h₂
    subst h₁ h₂
    ext q
    dsimp
    simp only [dite_eq_left trivial, ← ModuleCat.ofHom_comp, dowkerHorizBoundary_comp]
    rfl

@[simp]
private lemma dowkerBicomplex_X_X (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (p q : ℕ) :
    ((dowkerBicomplex R r).X p).X q = ModuleCat.of R (DowkerChain R r p q) :=
  dowkerColumn_X R r p q

@[simp]
private lemma dowkerBicomplex_X_d (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (p q : ℕ) :
    ((dowkerBicomplex R r).X p).d (q + 1) q = ModuleCat.ofHom (dowkerVertBoundary R r p q) :=
  dowkerColumn_d R r p q

@[simp]
private lemma dowkerBicomplex_d_f (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (p q : ℕ) :
    ((dowkerBicomplex R r).d (p + 1) p).f q = ModuleCat.ofHom (dowkerHorizBoundary R r p q) := by
  dsimp [dowkerBicomplex]
  rw [dite_eq_left rfl]

/-- Horizontal augmentation map projecting `(0, q)`-bicells `(c, d)` onto `d`. -/
def dowkerHorizAug (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) (q : ℕ) :
    DowkerChain R r 0 q →ₗ[R]
      TauCeti.OrderedSimplicialChain (dowkerRight r).vertexComplex R q :=
  Finsupp.linearCombination R fun b ↦ Finsupp.single b.right 1

@[simp]
private lemma dowkerHorizAug_single (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) {q : ℕ}
    (b : DowkerBicell r 0 q) (a : R) :
    dowkerHorizAug R r q (Finsupp.single b a) = Finsupp.single b.right a := by
  simp [dowkerHorizAug]

private lemma dowkerHorizAug_comp_horizBoundary (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (q : ℕ) :
    dowkerHorizAug R r q ∘ₗ dowkerHorizBoundary R r 0 q = 0 := by
  refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  simp [dowkerHorizBoundary_single, DowkerBicell.faceLeft, Fin.sum_univ_two]

private lemma boundary_comp_dowkerHorizAug (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (q : ℕ) :
    TauCeti.OrderedSimplicialChain.boundary R q ∘ₗ dowkerHorizAug R r (q + 1) =
      dowkerHorizAug R r q ∘ₗ dowkerVertBoundary R r 0 q := by
  refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  simp [dowkerVertBoundary_single, DowkerBicell.faceRight,
    TauCeti.OrderedSimplicialChain.boundary_single]

/-- Chain map augmenting column `0` of the Dowker double complex into the ordered chain complex
of `dowkerRight r`. -/
def dowkerBicomplexAugColZero (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) :
    (dowkerBicomplex R r).X 0 ⟶
      TauCeti.orderedSimplicialChainComplex (dowkerRight r).vertexComplex R where
  f q := (ModuleCat.ofHom (dowkerHorizAug R r q) :
      ((dowkerBicomplex R r).X 0).X q ⟶
        ModuleCat.of R (TauCeti.OrderedSimplicialChain (dowkerRight r).vertexComplex R q)) ≫
    eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm
  comm' := fun _ q h ↦ by
    simp only [ComplexShape.down_Rel] at h
    subst h
    rw [TauCeti.orderedSimplicialChainComplex_d, dowkerBicomplex_X_d]
    change (ModuleCat.ofHom (dowkerHorizAug R r (q + 1)) ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X R (q + 1)).symm) ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R (q + 1)) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary R q) ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm =
      ModuleCat.ofHom (dowkerVertBoundary R r 0 q) ≫
        ModuleCat.ofHom (dowkerHorizAug R r q) ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
      ← ModuleCat.ofHom_comp, ← Category.assoc, ← ModuleCat.ofHom_comp]
    congr 1
    exact ModuleCat.hom_ext (boundary_comp_dowkerHorizAug R r q)

@[simp]
private lemma dowkerBicomplexAugColZero_f (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (q : ℕ) :
    (dowkerBicomplexAugColZero R r).f q =
      (ModuleCat.ofHom (dowkerHorizAug R r q) :
        ((dowkerBicomplex R r).X 0).X q ⟶
          ModuleCat.of R (TauCeti.OrderedSimplicialChain (dowkerRight r).vertexComplex R q)) ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm := rfl

/-- Vanishing of the composition `(dowkerBicomplex R r).d 1 0 ≫ dowkerBicomplexAugColZero R r`. -/
theorem dowkerBicomplexAugColZero_d (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) :
    (dowkerBicomplex R r).d 1 0 ≫ dowkerBicomplexAugColZero R r = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ ?_
  rw [HomologicalComplex.comp_f, dowkerBicomplex_d_f, dowkerBicomplexAugColZero_f,
    HomologicalComplex.zero_f]
  change (ModuleCat.ofHom (dowkerHorizBoundary R r 0 q) ≫
      ModuleCat.ofHom (dowkerHorizAug R r q)) ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm = 0
  rw [← ModuleCat.ofHom_comp, dowkerHorizAug_comp_horizBoundary]
  simp

/-- Bicomplex augmentation morphism from `dowkerBicomplex R r` to the degree-`0` complex
concentrated at `orderedSimplicialChainComplex (dowkerRight r).vertexComplex R`. -/
def dowkerBicomplexAug (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) :
    dowkerBicomplex R r ⟶
      (HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj
        (TauCeti.orderedSimplicialChainComplex (dowkerRight r).vertexComplex R) :=
  (ChainComplex.toSingle₀Equiv (dowkerBicomplex R r) _).symm
    ⟨dowkerBicomplexAugColZero R r, dowkerBicomplexAugColZero_d R r⟩

@[simp]
private lemma dowkerBicomplexAug_f_zero (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) :
    (dowkerBicomplexAug R r).f 0 =
      dowkerBicomplexAugColZero R r ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
          (TauCeti.orderedSimplicialChainComplex (dowkerRight r).vertexComplex R)).inv := by
  simp [dowkerBicomplexAug, ChainComplex.toSingle₀Equiv]

private lemma dowkerBicomplex_xWitness {X Y : Type u} [LinearOrder Y]
    {r : SetRel X Y} {q : ℕ} (d : RealizationCell (dowkerRight r).vertexComplex q) :
    ∃ x : (dowkerLeft r).vertices, ∀ y ∈ d.val.val, (x.val, y.val) ∈ r := by
  have hmem : d.val.val.image Subtype.val ∈ dowkerRight r := d.val.property
  rw [mem_dowkerRight_iff] at hmem
  obtain ⟨-, x, hx⟩ := hmem
  have hne : d.val.val.Nonempty := Finset.card_pos.mp (by rw [d.property]; omega)
  obtain ⟨y₀, hy₀⟩ := hne
  have hx0 : x ∈ (dowkerLeft r).vertices := by
    rw [mem_vertices, mem_dowkerLeft_iff]
    exact ⟨Finset.singleton_nonempty x, y₀.val, fun x' hx' ↦ by
      rw [Finset.mem_singleton.mp hx']
      exact hx y₀.val (Finset.mem_image_of_mem Subtype.val hy₀)⟩
  exact ⟨⟨x, hx0⟩, fun y hy ↦ hx y.val (Finset.mem_image_of_mem Subtype.val hy)⟩

private def xWitness {X Y : Type u} [LinearOrder Y]
    {r : SetRel X Y} {q : ℕ} (d : RealizationCell (dowkerRight r).vertexComplex q) :
    (dowkerLeft r).vertices :=
  (dowkerBicomplex_xWitness d).choose

private lemma xWitness_mem_rel {X Y : Type u} [LinearOrder Y]
    {r : SetRel X Y} {q : ℕ} (d : RealizationCell (dowkerRight r).vertexComplex q) :
    ∀ y ∈ d.val.val, ((xWitness d).val, y.val) ∈ r :=
  (dowkerBicomplex_xWitness d).choose_spec

private def embedRight (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) (p : ℕ) {q : ℕ} (d : RealizationCell (dowkerRight r).vertexComplex q) :
    TauCeti.OrderedSimplicialChain (dowkerLeft r).vertexComplex R p →ₗ[R]
      DowkerChain R r p q :=
  Finsupp.linearCombination R fun c ↦ by
    classical
    exact if h : ∀ x ∈ c.val.val, ∀ y ∈ d.val.val, (x.val, y.val) ∈ r then
      Finsupp.single ⟨c, d, h⟩ 1
    else 0

private lemma embedRight_single (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r : SetRel X Y} {p q : ℕ}
    {d : RealizationCell (dowkerRight r).vertexComplex q}
    {c : RealizationCell (dowkerLeft r).vertexComplex p}
    (hc : ∀ x ∈ c.val.val, ∀ y ∈ d.val.val, (x.val, y.val) ∈ r) (a : R) :
    embedRight R r p d (Finsupp.single c a) = Finsupp.single ⟨c, d, hc⟩ a := by
  classical
  simp only [embedRight, Finsupp.linearCombination_single, dite_eq_left hc, Finsupp.smul_single,
    smul_eq_mul, mul_one]

private lemma horizBoundary_embedRight_tupleChain (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r : SetRel X Y} {p q : ℕ}
    (d : RealizationCell (dowkerRight r).vertexComplex q)
    {g : Fin (p + 2) → (dowkerLeft r).vertices}
    (hg : ∀ i : Fin (p + 2), ∀ y ∈ d.val.val, ((g i).val, y.val) ∈ r) :
    dowkerHorizBoundary R r p q
        (embedRight R r (p + 1) d (TauCeti.OrderedSimplicialChain.tupleChain R g)) =
      embedRight R r p d (TauCeti.OrderedSimplicialChain.boundary R p
        (TauCeti.OrderedSimplicialChain.tupleChain R g)) := by
  by_cases hinj : Function.Injective g
  · have hmem :
        @Finset.image (Fin (p + 2)) (dowkerLeft r).vertices LinearOrder.toDecidableEq g
          Finset.univ ∈ (dowkerLeft r).vertexComplex := by
      rw [mem_vertexComplex, mem_dowkerLeft_iff]
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by rw [d.property]; omega)
      refine ⟨⟨(g 0).val, Finset.mem_image_of_mem Subtype.val
          ((@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mpr
            ⟨0, Finset.mem_univ 0, rfl⟩)⟩,
        y₀.val, fun x hx ↦ ?_⟩
      obtain ⟨v, hv, rfl⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp hx
      obtain ⟨i, -, rfl⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp hv
      exact hg i y₀ hy₀
    obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hmem
    have hc : ∀ x ∈ c.val.val, ∀ y ∈ d.val.val, (x.val, y.val) ∈ r := fun x hx y hy ↦ by
      have hx' := c.image_vertexEmbedding ▸ hx
      obtain ⟨i, -, rfl⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp hx'
      simpa using hg (σ.symm i) y hy
    rw [TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      ← Int.cast_smul_eq_zsmul R, map_smul, map_smul, map_smul, map_smul, embedRight_single R hc]
    refine congrArg (fun z : DowkerChain R r p q ↦ ((Equiv.Perm.sign σ : ℤ) : R) • z) ?_
    simp only [TauCeti.OrderedSimplicialChain.boundary_single, dowkerHorizBoundary_single, map_sum,
      map_smul, DowkerBicell.faceLeft]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [embedRight_single R fun x hx y hy ↦ hc x (c.face_val_subset i hx) y hy]
  · simp [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]

private def consVert {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    {r : SetRel X Y} {p q : ℕ} (b : DowkerBicell r p q) (i : Fin (p + 2)) :
    (dowkerLeft r).vertices :=
  Fin.cases (xWitness b.right) (fun j ↦ b.left.vertexEmbedding j) i

private def dowkerHorizCone (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (p q : ℕ) :
    DowkerChain R r p q →ₗ[R] DowkerChain R r (p + 1) q :=
  Finsupp.linearCombination R fun b ↦
    embedRight R r (p + 1) b.right
      (TauCeti.OrderedSimplicialChain.tupleChain R (consVert b))

private lemma dowkerHorizCone_single (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r : SetRel X Y} {p q : ℕ}
    (b : DowkerBicell r p q) (a : R) :
    dowkerHorizCone R r p q (Finsupp.single b a) =
      a • embedRight R r (p + 1) b.right
        (TauCeti.OrderedSimplicialChain.tupleChain R (consVert b)) := by
  simp [dowkerHorizCone]

private lemma fin_cons_mem_dowkerLeft {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    {r : SetRel X Y} {p q : ℕ} (b : DowkerBicell r p q) :
    @Finset.image (Fin (p + 2)) (dowkerLeft r).vertices LinearOrder.toDecidableEq
      (consVert b) Finset.univ ∈ (dowkerLeft r).vertexComplex := by
  rw [mem_vertexComplex, mem_dowkerLeft_iff]
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by rw [b.right.property]; omega)
  refine ⟨⟨(consVert b 0).val, Finset.mem_image_of_mem Subtype.val
      ((@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mpr
        ⟨0, Finset.mem_univ 0, rfl⟩)⟩,
    y₀.val, fun x hx ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp hx
  obtain ⟨i, -, rfl⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp hv
  refine Fin.cases (xWitness_mem_rel b.right y₀ hy₀) (fun j ↦ ?_) i
  exact b.mem_rel _ (b.left.vertexEmbedding_mem j) y₀ hy₀

private lemma fin_cons_mem_rel {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    {r : SetRel X Y} {p q : ℕ} (b : DowkerBicell r p q) :
    ∀ i : Fin (p + 2), ∀ y ∈ b.right.val.val, ((consVert b i).val, y.val) ∈ r :=
  fun i y hy ↦ Fin.cases (xWitness_mem_rel b.right y hy)
    (fun j ↦ b.mem_rel _ (b.left.vertexEmbedding_mem j) y hy) i

private lemma horizBoundary_horizCone_zero (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r : SetRel X Y} {q : ℕ} (z : DowkerChain R r 0 q)
    (hz : dowkerHorizAug R r q z = 0) :
    dowkerHorizBoundary R r 0 q (dowkerHorizCone R r 0 q z) = z := by
  classical
  let pt (d : RealizationCell (dowkerRight r).vertexComplex q) : DowkerBicell r 0 q :=
    ⟨RealizationCell.vertex _ (xWitness d), d, fun x hx y hy ↦ by
      rw [RealizationCell.vertex_val, Finset.mem_singleton] at hx
      subst hx
      exact xWitness_mem_rel d y hy⟩
  have hsingle : ∀ (b : DowkerBicell r 0 q) (a : R),
      dowkerHorizBoundary R r 0 q (dowkerHorizCone R r 0 q (Finsupp.single b a)) =
        Finsupp.single b a - Finsupp.single (pt b.right) a := by
    intro b a
    simp only [dowkerHorizCone_single, map_smul,
      horizBoundary_embedRight_tupleChain _ _ (fin_cons_mem_rel b),
      TauCeti.OrderedSimplicialChain.boundary_tupleChain (fin_cons_mem_dowkerLeft b)]
    rw [Fin.sum_univ_two]
    have h0 : consVert b ∘ (0 : Fin 2).succAbove = b.left.vertexEmbedding := by
      ext j; rfl
    have h1 : consVert b ∘ (1 : Fin 2).succAbove =
        (RealizationCell.vertex (dowkerLeft r).vertexComplex
          (xWitness b.right)).vertexEmbedding := by
      ext j : 1
      fin_cases j
      have hmem := (RealizationCell.vertex (dowkerLeft r).vertexComplex
        (xWitness b.right)).vertexEmbedding_mem 0
      rw [RealizationCell.vertex_val, Finset.mem_singleton] at hmem
      exact Subtype.ext (congrArg Subtype.val hmem.symm)
    rw [h0, h1, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding,
      TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding, Fin.val_zero, pow_zero, one_smul,
      Fin.val_one, pow_one, neg_one_smul, map_add, map_neg, embedRight_single R b.mem_rel,
      embedRight_single R fun x hx y hy ↦ by
        rw [RealizationCell.vertex_val, Finset.mem_singleton] at hx
        subst hx
        exact xWitness_mem_rel b.right y hy, sub_eq_add_neg, smul_add, smul_neg,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hsum :
      dowkerHorizBoundary R r 0 q (dowkerHorizCone R r 0 q z) =
        z - ∑ b ∈ z.support, Finsupp.single (pt b.right) (z b) := by
    conv_lhs => rw [← Finsupp.sum_single z]
    conv_rhs => lhs; rw [← Finsupp.sum_single z]
    simp only [Finsupp.sum, map_sum, hsingle, Finset.sum_sub_distrib]
  have hvanish : ∑ b ∈ z.support, Finsupp.single (pt b.right) (z b) = 0 := by
    have hsum_apply : ∀ (s : Finset (DowkerBicell r 0 q))
        (f : DowkerBicell r 0 q → TauCeti.OrderedSimplicialChain (dowkerRight r).vertexComplex R q)
        (d : RealizationCell (dowkerRight r).vertexComplex q),
        (∑ b ∈ s, f b) d = ∑ b ∈ s, f b d := fun s f d ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.sum_insert ha, add_apply, ih]
    have haug : ∀ d, dowkerHorizAug R r q z d =
        ∑ b ∈ z.support.filter (fun b ↦ b.right = d), z b := fun d ↦ by
      conv_lhs => rw [← Finsupp.sum_single z]
      simp only [Finsupp.sum, map_sum, dowkerHorizAug_single]
      rw [hsum_apply]
      simp only [Finsupp.single_apply, Finset.sum_filter, eq_comm (a := d)]
    have hgroup :
        ∑ b ∈ z.support, Finsupp.single (pt b.right) (z b) =
          ∑ d ∈ z.support.image DowkerBicell.right,
            Finsupp.single (pt d) (dowkerHorizAug R r q z d) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun (b : DowkerBicell r 0 q) ↦ b.right)
        (fun b hb ↦ Finset.mem_image_of_mem _ hb)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [haug d, ← Finsupp.sum_single (Finsupp.single (pt d) _)]
      have hfib :
          ∑ b ∈ z.support.filter (fun b ↦ b.right = d), Finsupp.single (pt b.right) (z b) =
            ∑ b ∈ z.support.filter (fun b ↦ b.right = d), z b • Finsupp.single (pt d) (1 : R) := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [(Finset.mem_filter.mp hb).2, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hfib, ← Finset.sum_smul, Finsupp.sum_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hgroup]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    simp [hz]
  rw [hsum, hvanish, sub_zero]

private lemma horizBoundary_horizCone_succ (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r : SetRel X Y} {m q : ℕ} (z : DowkerChain R r (m + 1) q) :
    dowkerHorizBoundary R r (m + 1) q (dowkerHorizCone R r (m + 1) q z) +
      dowkerHorizCone R r m q (dowkerHorizBoundary R r m q z) = z := by
  have hsingle : ∀ (b : DowkerBicell r (m + 1) q) (a : R),
      dowkerHorizBoundary R r (m + 1) q (dowkerHorizCone R r (m + 1) q (Finsupp.single b a)) +
        dowkerHorizCone R r m q (dowkerHorizBoundary R r m q (Finsupp.single b a)) =
          Finsupp.single b a := by
    intro b a
    simp only [dowkerHorizCone_single, map_smul,
      horizBoundary_embedRight_tupleChain _ _ (fin_cons_mem_rel b),
      TauCeti.OrderedSimplicialChain.boundary_tupleChain (fin_cons_mem_dowkerLeft b)]
    rw [Fin.sum_univ_succ]
    have h0 : consVert b ∘ (0 : Fin (m + 3)).succAbove = b.left.vertexEmbedding := by
      ext j; rfl
    rw [h0, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding, Fin.val_zero, pow_zero,
      one_smul, map_add, map_sum, embedRight_single R b.mem_rel]
    simp_rw [map_smul]
    have htail :
        ∑ i : Fin (m + 2), (-1 : R) ^ (i.succ : ℕ) •
            embedRight R r (m + 1) b.right (TauCeti.OrderedSimplicialChain.tupleChain R
              (consVert b ∘ i.succ.succAbove)) =
          -(∑ i : Fin (m + 2), (-1 : R) ^ (i : ℕ) •
            dowkerHorizCone R r m q (Finsupp.single (b.faceLeft i) 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : consVert b ∘ i.succ.succAbove = consVert (b.faceLeft i) := by
        ext j : 1
        induction j using Fin.cases with
        | zero => rfl
        | succ j => simp [Function.comp_apply, consVert, DowkerBicell.faceLeft]
      rw [dowkerHorizCone_single, hi, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, one_smul]
      rfl
    rw [htail, dowkerHorizBoundary_single, map_sum]
    have hrest :
        a • ∑ i : Fin (m + 2), (-1 : R) ^ (i : ℕ) •
            dowkerHorizCone R r m q (Finsupp.single (b.faceLeft i) 1) =
          ∑ i : Fin (m + 2), dowkerHorizCone R r m q
            ((-1 : R) ^ (i : ℕ) • Finsupp.single (b.faceLeft i) a) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dowkerHorizCone_single, Finsupp.smul_single, dowkerHorizCone_single, smul_eq_mul,
        smul_smul, smul_smul, mul_one,
        ((Commute.neg_one_right a).pow_right (i : ℕ)).eq]
    rw [smul_add, smul_neg, hrest, neg_add_cancel_right, Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [← Finsupp.sum_single z]
  conv_rhs => rw [← Finsupp.sum_single z]
  simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib, hsingle]

private lemma quasiIso_dowkerBicomplexAug_rows (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (q : ℕ) :
    QuasiIso (((HomologicalComplex.eval (ModuleCat.{max u v} R) (ComplexShape.down ℕ)
      q).mapHomologicalComplex (ComplexShape.down ℕ)).map (dowkerBicomplexAug R r)) := by
  let E := TauCeti.orderedSimplicialChainComplex (dowkerRight r).vertexComplex R
  let Kq := ((HomologicalComplex.eval (ModuleCat.{max u v} R) (ComplexShape.down ℕ)
    q).mapHomologicalComplex (ComplexShape.down ℕ)).obj (dowkerBicomplex R r)
  let Sq := ((HomologicalComplex.eval (ModuleCat.{max u v} R) (ComplexShape.down ℕ)
    q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      ((HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj E)
  let φq : Kq ⟶ Sq := ((HomologicalComplex.eval (ModuleCat.{max u v} R) (ComplexShape.down ℕ)
    q).mapHomologicalComplex (ComplexShape.down ℕ)).map (dowkerBicomplexAug R r)
  have hS_zero : ∀ p : ℕ, p ≠ 0 → IsZero (Sq.X p) := fun p hp ↦
    (HomologicalComplex.eval (ModuleCat.{max u v} R) (ComplexShape.down ℕ) q).map_isZero
      (HomologicalComplex.isZero_single_obj_X _ 0 E p hp)
  rw [quasiIso_iff]
  intro p
  cases p with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by simp)
      ((hS_zero 1 one_ne_zero).eq_of_src _ _) rfl]
    let e : Sq.X 0 ≅ ModuleCat.of R (TauCeti.OrderedSimplicialChain
        (dowkerRight r).vertexComplex R q) :=
      ((HomologicalComplex.eval _ (ComplexShape.down ℕ) q).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 E)) ≪≫
        eqToIso (TauCeti.orderedSimplicialChainComplex_X R q)
    let aug₀ : Kq.X 0 ⟶ ModuleCat.of R (TauCeti.OrderedSimplicialChain
        (dowkerRight r).vertexComplex R q) :=
      ModuleCat.ofHom (dowkerHorizAug R r q)
    have haug_f : φq.f 0 ≫ e.hom = aug₀ := by
      have h0 : (dowkerBicomplexAug R r).f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 E).hom =
          dowkerBicomplexAugColZero R r := by
        rw [dowkerBicomplexAug_f_zero, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have h0q := congrArg (fun ψ : (dowkerBicomplex R r).X 0 ⟶ E ↦
          ψ.f q ≫ eqToHom (TauCeti.orderedSimplicialChainComplex_X R q)) h0
      have hcancel : (dowkerBicomplexAugColZero R r).f q ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X R q) = aug₀ := by
        change (ModuleCat.ofHom (dowkerHorizAug R r q) ≫
            eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm) ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X R q) =
          ModuleCat.ofHom (dowkerHorizAug R r q)
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      change (((dowkerBicomplexAug R r).f 0).f q ≫
          ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 E).hom.f q ≫
            eqToHom (TauCeti.orderedSimplicialChainComplex_X R q))) = aug₀
      rw [← Category.assoc]
      exact h0q.trans hcancel
    have hd_aug : Kq.d 1 0 ≫ aug₀ = 0 := by
      change ModuleCat.ofHom (dowkerHorizBoundary R r 0 q) ≫
          ModuleCat.ofHom (dowkerHorizAug R r q) = 0
      rw [← ModuleCat.ofHom_comp, dowkerHorizAug_comp_horizBoundary]; rfl
    let S₂ := ShortComplex.mk (Kq.d 1 0) aug₀ hd_aug
    refine ⟨?_, ?_⟩
    · refine (ShortComplex.exact_iff_of_iso (S₂ := S₂) ?_).mpr
        ((ShortComplex.moduleCat_exact_iff S₂).mpr ?_)
      · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
          (by change 𝟙 _ ≫ S₂.f = Kq.d 1 0 ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
          (by change 𝟙 _ ≫ S₂.g = φq.f 0 ≫ e.hom; rw [Category.id_comp]; exact haug_f.symm)
      · intro z hz
        have hz' : dowkerHorizAug R r q z = 0 := hz
        refine ⟨dowkerHorizCone R r 0 q z, ?_⟩
        have hq_d : (S₂.f).hom (dowkerHorizCone R r 0 q z) =
            dowkerHorizBoundary R r 0 q (dowkerHorizCone R r 0 q z) := by
          change (Kq.d 1 0).hom _ = _
          simp only [Kq, Functor.mapHomologicalComplex_obj_d, HomologicalComplex.eval_map,
            dowkerBicomplex_d_f]
          rfl
        exact hq_d.trans (horizBoundary_horizCone_zero R z hz')
    · have hepi : Epi aug₀ := by
        rw [ModuleCat.epi_iff_surjective]
        intro w
        classical
        let pt : (dowkerRight r).vertexComplex.RealizationCell q → DowkerBicell r 0 q :=
          fun d ↦ ⟨RealizationCell.vertex (dowkerLeft r).vertexComplex (xWitness d), d,
            fun x hx y hy ↦ by
              rw [RealizationCell.vertex_val, Finset.mem_singleton] at hx
              subst hx
              exact xWitness_mem_rel d y hy⟩
        let z := Finsupp.linearCombination R (fun d ↦ Finsupp.single (pt d) (1 : R)) w
        refine ⟨z, ?_⟩
        change dowkerHorizAug R r q z = w
        conv_rhs => rw [← Finsupp.sum_single w]
        dsimp [z]
        rw [Finsupp.linearCombination_apply]
        simp only [Finsupp.sum, map_sum, dowkerHorizAug_single, Finsupp.smul_single,
          smul_eq_mul, mul_one]
        rfl
      have : Epi aug₀ := hepi
      change Epi (φq.f 0)
      rw [(Iso.eq_comp_inv e).mpr haug_f]
      exact epi_comp aug₀ e.inv
  | succ m =>
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hK_exact : Kq.ExactAt (m + 1) := by
      rw [HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro z hz
      let z' : DowkerChain R r (m + 1) q := z
      have h0 : dowkerHorizBoundary R r m q z' = 0 := by
        have hq_d : (Kq.d (m + 1) m).hom z = dowkerHorizBoundary R r m q z' := by
          simp only [Kq, Functor.mapHomologicalComplex_obj_d, HomologicalComplex.eval_map,
            dowkerBicomplex_d_f]
          rfl
        exact hq_d.symm.trans hz
      refine ⟨(dowkerHorizCone R r (m + 1) q z' : Kq.X (m + 2)), ?_⟩
      have hid := horizBoundary_horizCone_succ R z'
      rw [h0, map_zero, add_zero] at hid
      have hq_d : (Kq.d (m + 2) (m + 1)).hom (dowkerHorizCone R r (m + 1) q z') =
          dowkerHorizBoundary R r (m + 1) q (dowkerHorizCone R r (m + 1) q z') := by
        simp only [Kq, Functor.mapHomologicalComplex_obj_d, HomologicalComplex.eval_map,
          dowkerBicomplex_d_f]
        rfl
      exact hq_d.trans hid
    have hsrc : IsZero (Kq.homology (m + 1)) := hK_exact.isZero_homology
    have htgt : IsZero (Sq.homology (m + 1)) := by
      have hcyc : IsZero (Sq.cycles (m + 1)) :=
        (hS_zero (m + 1) (Nat.succ_ne_zero m)).of_mono (Sq.iCycles (m + 1))
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (Sq.homologyπ (m + 1)), Category.comp_id,
        Limits.comp_zero]
      exact hcyc.eq_of_src (Sq.homologyπ (m + 1)) 0
    exact ⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩

/-! ### Total Complex Augmentation, Transpose Symmetry, and Naturality -/

/-- Total complex augmentation from `(dowkerBicomplex R r).total` into the ordered chain complex
of `dowkerRight r`. -/
def dowkerRightTotalAug (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) :
    (dowkerBicomplex R r).total (ComplexShape.down ℕ) ⟶
      TauCeti.orderedSimplicialChainComplex (dowkerRight r).vertexComplex R :=
  (dowkerBicomplex R r).totalAugmentation (dowkerBicomplexAugColZero R r)
    (dowkerBicomplexAugColZero_d R r)

/-- The total complex augmentation `dowkerRightTotalAug R r` is a quasi-isomorphism. -/
theorem quasiIso_dowkerRightTotalAug (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) :
    QuasiIso (dowkerRightTotalAug R r) :=
  HomologicalComplex₂.quasiIso_totalAugmentation_of_rows_of_quasiIso
    (dowkerBicomplexAug R r) (quasiIso_dowkerBicomplexAug_rows R r) (𝟙 _)
    (dowkerBicomplexAugColZero_d R r) (by simp)

/-- Canonical homology isomorphism induced by the total complex augmentation of the Dowker double
complex to the ordered chain complex of the right Dowker complex. -/
def dowkerTotalToRightHomologyIso (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) (k : ℕ) :
    ((dowkerBicomplex R r).total (ComplexShape.down ℕ)).homology k ≅
      precomplexHomology R (dowkerRight r) k :=
  @asIso _ _ _ _ _ ((quasiIsoAt_iff_isIso_homologyMap _ k).mp
    ((quasiIso_iff _).mp (quasiIso_dowkerRightTotalAug R r) k))

private def dowkerBicomplexMap (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    {r r' : SetRel X Y} (h : r ≤ r') :
    dowkerBicomplex R r ⟶ dowkerBicomplex R r' where
  f p :=
    { f := fun q ↦
        (ModuleCat.ofHom (Finsupp.lmapDomain R R (DowkerBicell.map h) :
          DowkerChain R r p q →ₗ[R] DowkerChain R r' p q) :
          ((dowkerBicomplex R r).X p).X q ⟶ ((dowkerBicomplex R r').X p).X q)
      comm' := fun _ q hq ↦ by
        simp only [ComplexShape.down_Rel] at hq
        subst hq
        dsimp [dowkerBicomplex]
        simp only [dowkerColumn_d, ← ModuleCat.ofHom_comp]
        refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_)
        simp [dowkerVertBoundary_single, map_sum, DowkerBicell.map_faceRight] }
  comm' := fun _ p hp ↦ by
    simp only [ComplexShape.down_Rel] at hp
    subst hp
    refine HomologicalComplex.hom_ext _ _ fun q ↦ ?_
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_)
    simp only [HomologicalComplex.comp_f, dowkerBicomplex_d_f]
    change dowkerHorizBoundary R r' p q
        (Finsupp.lmapDomain R R (DowkerBicell.map h) (Finsupp.single b 1)) =
      Finsupp.lmapDomain R R (DowkerBicell.map h)
        (dowkerHorizBoundary R r p q (Finsupp.single b 1))
    simp [dowkerHorizBoundary_single, map_sum, DowkerBicell.map_faceLeft]

private lemma dowkerBicomplexMap_colZero_aug (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r r' : SetRel X Y} (h : r ≤ r') :
    (dowkerBicomplexMap R h).f 0 ≫ dowkerBicomplexAugColZero R r' =
      dowkerBicomplexAugColZero R r ≫
        TauCeti.orderedSimplicialChainComplexMap R (inclusionVertexMap (dowkerRight_mono h)) := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, dowkerBicomplexAugColZero_f,
    dowkerBicomplexAugColZero_f, TauCeti.orderedSimplicialChainComplexMap_f]
  change ModuleCat.ofHom (Finsupp.lmapDomain R R (DowkerBicell.map h)) ≫
      ModuleCat.ofHom (dowkerHorizAug R r' q) ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm =
    (ModuleCat.ofHom (dowkerHorizAug R r q) ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm) ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X R q) ≫
      ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R
        (inclusionVertexMap (dowkerRight_mono h)) q) ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Category.assoc, ← ModuleCat.ofHom_comp, ← Category.assoc, ← ModuleCat.ofHom_comp]
  congr 1
  exact congrArg ModuleCat.ofHom (Finsupp.lhom_ext' fun (b : DowkerBicell r 0 q) ↦
    LinearMap.ext_ring (by
      simp [dowkerHorizAug_single, DowkerBicell.map,
        TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn
          (inclusionVertexMap (dowkerRight_mono h)) b.right
          ((strictMono_inclusionVertexMap (dowkerRight_mono h)).strictMonoOn _) (1 : R)]))

private lemma dowkerTotalToRightHomologyIso_hom_naturality (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r r' : SetRel X Y} (h : r ≤ r') (k : ℕ) :
    HomologicalComplex.homologyMap
        (HomologicalComplex₂.total.map (dowkerBicomplexMap R h) (ComplexShape.down ℕ)) k ≫
      (dowkerTotalToRightHomologyIso R r' k).hom =
      (dowkerTotalToRightHomologyIso R r k).hom ≫
        precomplexHomologyMap R (SimplicialMap.inclusion (dowkerRight_mono h)) k := by
  have hchain :
      HomologicalComplex₂.total.map (dowkerBicomplexMap R h) (ComplexShape.down ℕ) ≫
        dowkerRightTotalAug R r' =
      dowkerRightTotalAug R r ≫
        TauCeti.orderedSimplicialChainComplexMap R (inclusionVertexMap (dowkerRight_mono h)) := by
    dsimp [dowkerRightTotalAug]
    rw [HomologicalComplex₂.total_map_totalAugmentation, HomologicalComplex₂.totalAugmentation_comp]
    congr 1
    exact dowkerBicomplexMap_colZero_aug R h
  change HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map (dowkerBicomplexMap R h) (ComplexShape.down ℕ)) k ≫
    HomologicalComplex.homologyMap (dowkerRightTotalAug R r') k =
    HomologicalComplex.homologyMap (dowkerRightTotalAug R r) k ≫
      HomologicalComplex.homologyMap
        (TauCeti.orderedSimplicialChainComplexMap R (inclusionVertexMap (dowkerRight_mono h))) k
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun φ ↦ HomologicalComplex.homologyMap φ k) hchain

/-- Canonical isomorphism between the flipped Dowker double complex of `r` and the Dowker double
complex of the transpose relation `r.inv`. -/
def dowkerBicomplexFlipIso (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] (r : SetRel X Y) :
    (dowkerBicomplex R r).flip ≅ dowkerBicomplex R r.inv :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ HomologicalComplex.Hom.isoOfComponents
      (fun p ↦
        let swapInv : DowkerBicell r.inv q p → DowkerBicell r p q :=
          fun b ↦ ⟨b.right, b.left, fun x hx y hy ↦ b.mem_rel y hy x hx⟩
        { hom := (ModuleCat.ofHom (Finsupp.lmapDomain R R (DowkerBicell.swap (r := r)) :
            DowkerChain R r p q →ₗ[R] DowkerChain R r.inv q p) :
            ((dowkerBicomplex R r).flip.X q).X p ⟶ ((dowkerBicomplex R r.inv).X q).X p)
          inv := (ModuleCat.ofHom (Finsupp.lmapDomain R R swapInv :
            DowkerChain R r.inv q p →ₗ[R] DowkerChain R r p q) :
            ((dowkerBicomplex R r.inv).X q).X p ⟶ ((dowkerBicomplex R r).flip.X q).X p)
          hom_inv_id := by
            refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_)
            change Finsupp.lmapDomain R R swapInv
                (Finsupp.lmapDomain R R (DowkerBicell.swap (r := r)) (Finsupp.single b 1)) =
              Finsupp.single b 1
            simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl
          inv_hom_id := by
            refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_)
            change Finsupp.lmapDomain R R (DowkerBicell.swap (r := r))
                (Finsupp.lmapDomain R R swapInv (Finsupp.single b 1)) =
              Finsupp.single b 1
            simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl })
      (fun _ p hp ↦ by
        simp only [ComplexShape.down_Rel] at hp; subst hp
        dsimp [dowkerBicomplex]; simp only [dowkerColumn_d]
        refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_)
        change dowkerVertBoundary R r.inv q p
            (Finsupp.lmapDomain R R (DowkerBicell.swap (r := r)) (Finsupp.single b 1)) =
          Finsupp.lmapDomain R R (DowkerBicell.swap (r := r))
            (dowkerHorizBoundary R r p q (Finsupp.single b 1))
        simp only [dowkerHorizBoundary_single, dowkerVertBoundary_single, Finsupp.lmapDomain_apply,
          map_sum, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]; rfl))
    (fun _ q hq ↦ by
      simp only [ComplexShape.down_Rel] at hq; subst hq
      refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
      dsimp [dowkerBicomplex]; simp only [dowkerColumn_d]
      refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_)
      change dowkerHorizBoundary R r.inv q p
          (Finsupp.lmapDomain R R (DowkerBicell.swap (r := r)) (Finsupp.single b 1)) =
        Finsupp.lmapDomain R R (DowkerBicell.swap (r := r))
          (dowkerVertBoundary R r p q (Finsupp.single b 1))
      simp only [dowkerHorizBoundary_single, dowkerVertBoundary_single, Finsupp.lmapDomain_apply,
        map_sum, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]; rfl)

private lemma dowkerBicomplexFlipIso_hom_naturality (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r r' : SetRel X Y} (h : r ≤ r') :
    (HomologicalComplex₂.flipFunctor _ _ _).map (dowkerBicomplexMap R h) ≫
      (dowkerBicomplexFlipIso R r').hom =
      (dowkerBicomplexFlipIso R r).hom ≫ dowkerBicomplexMap R (fun _ hp ↦ h hp) := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ HomologicalComplex.hom_ext _ _ fun p ↦ ?_
  refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_)
  change Finsupp.lmapDomain R R (DowkerBicell.swap (r := r'))
      (Finsupp.lmapDomain R R (DowkerBicell.map h) (Finsupp.single b 1)) =
    Finsupp.lmapDomain R R (DowkerBicell.map (r := r.inv) (r' := r'.inv) (fun _ hp ↦ h hp))
      (Finsupp.lmapDomain R R (DowkerBicell.swap (r := r)) (Finsupp.single b 1))
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg (fun d ↦ Finsupp.single d (1 : R))
    (DowkerBicell.ext (Subtype.ext (Subtype.ext rfl)) (Subtype.ext (Subtype.ext rfl)))

end DowkerBicomplex
/-! ### Functorial Dowker Theorem and Persistence Diagram Isomorphisms -/
section FunctorialDowker
/-- **Functorial Dowker Theorem (Ordered Homology)**: for any binary relation `r : SetRel X Y` on
linearly ordered sets and any associative unital ring `R`, the left and right Dowker simplicial
precomplexes have canonically isomorphic ordered simplicial homology in every degree `k : ℕ`. -/
def dowkerHomologyIso (R : Type v) [Ring R] {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    (r : SetRel X Y) (k : ℕ) :
    precomplexHomology R (dowkerLeft r) k ≅ precomplexHomology R (dowkerRight r) k :=
  (dowkerTotalToRightHomologyIso R r.inv k).symm ≪≫
    ((HomologicalComplex.homologyFunctor _ _ k).mapIso
      { hom := HomologicalComplex₂.total.map (dowkerBicomplexFlipIso R r).symm.hom
          (ComplexShape.down ℕ)
        inv := HomologicalComplex₂.total.map (dowkerBicomplexFlipIso R r).symm.inv
          (ComplexShape.down ℕ)
        hom_inv_id := by
          rw [← HomologicalComplex₂.total.map_comp, Iso.hom_inv_id,
            HomologicalComplex₂.total.map_id]
        inv_hom_id := by
          rw [← HomologicalComplex₂.total.map_comp, Iso.inv_hom_id,
            HomologicalComplex₂.total.map_id] }) ≪≫
    ((HomologicalComplex.homologyFunctor _ _ k).mapIso
      ((dowkerBicomplex R r).totalFlipIso (ComplexShape.down ℕ))) ≪≫
    dowkerTotalToRightHomologyIso R r k

/-- **Naturality of the Ordered Dowker Isomorphism**: for every inclusion of relations `r ≤ r'`,
`dowkerHomologyIso` commutes with the morphisms induced by the canonical inclusions
`dowkerLeft r ≤ dowkerLeft r'` and `dowkerRight r ≤ dowkerRight r'`. -/
theorem dowkerHomologyIso_hom_naturality (R : Type v) [Ring R] {X Y : Type u}
    [LinearOrder X] [LinearOrder Y] {r r' : SetRel X Y} (h : r ≤ r') (k : ℕ) :
    precomplexHomologyMap R (SimplicialMap.inclusion (dowkerLeft_mono h)) k ≫
      (dowkerHomologyIso R r' k).hom =
    (dowkerHomologyIso R r k).hom ≫
      precomplexHomologyMap R (SimplicialMap.inclusion (dowkerRight_mono h)) k := by
  have hinv : r.inv ≤ r'.inv := fun _ hp ↦ h hp
  let φL : precomplexHomology R (dowkerRight r.inv) k ⟶
      precomplexHomology R (dowkerRight r'.inv) k :=
    precomplexHomologyMap R (SimplicialMap.inclusion (dowkerLeft_mono h)) k
  have h1 :
      φL ≫ (dowkerTotalToRightHomologyIso R r'.inv k).inv =
        (dowkerTotalToRightHomologyIso R r.inv k).inv ≫
          HomologicalComplex.homologyMap
            (HomologicalComplex₂.total.map (dowkerBicomplexMap R hinv)
              (ComplexShape.down ℕ)) k := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (dowkerTotalToRightHomologyIso_hom_naturality R hinv k).symm
  let flipMap : (dowkerBicomplex R r).flip ⟶ (dowkerBicomplex R r').flip :=
    (HomologicalComplex₂.flipFunctor (ModuleCat R) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)).map (dowkerBicomplexMap R h)
  have hflip_inv :
      dowkerBicomplexMap R hinv ≫ (dowkerBicomplexFlipIso R r').inv =
        (dowkerBicomplexFlipIso R r).inv ≫ flipMap := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (dowkerBicomplexFlipIso_hom_naturality R h).symm
  have h2 :
      HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map (dowkerBicomplexMap R hinv) (ComplexShape.down ℕ)) k ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map (dowkerBicomplexFlipIso R r').inv
            (ComplexShape.down ℕ)) k =
      HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map (dowkerBicomplexFlipIso R r).inv
            (ComplexShape.down ℕ)) k ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map flipMap (ComplexShape.down ℕ)) k := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp, hflip_inv]
  have h3 :
      HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map flipMap (ComplexShape.down ℕ)) k ≫
        HomologicalComplex.homologyMap
          ((dowkerBicomplex R r').totalFlipIso (ComplexShape.down ℕ)).hom k =
      HomologicalComplex.homologyMap
          ((dowkerBicomplex R r).totalFlipIso (ComplexShape.down ℕ)).hom k ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map (dowkerBicomplexMap R h) (ComplexShape.down ℕ)) k := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun φ ↦ HomologicalComplex.homologyMap φ k)
      (HomologicalComplex₂.total_map_flip_totalFlipIso_hom (dowkerBicomplexMap R h)
        (ComplexShape.down ℕ))
  change φL ≫
      ((dowkerTotalToRightHomologyIso R r'.inv k).inv ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map (dowkerBicomplexFlipIso R r').inv
            (ComplexShape.down ℕ)) k ≫
        HomologicalComplex.homologyMap
          ((dowkerBicomplex R r').totalFlipIso (ComplexShape.down ℕ)).hom k ≫
        (dowkerTotalToRightHomologyIso R r' k).hom) =
    ((dowkerTotalToRightHomologyIso R r.inv k).inv ≫
      HomologicalComplex.homologyMap
        (HomologicalComplex₂.total.map (dowkerBicomplexFlipIso R r).inv
          (ComplexShape.down ℕ)) k ≫
      HomologicalComplex.homologyMap
        ((dowkerBicomplex R r).totalFlipIso (ComplexShape.down ℕ)).hom k ≫
      (dowkerTotalToRightHomologyIso R r k).hom) ≫
    precomplexHomologyMap R (SimplicialMap.inclusion (dowkerRight_mono h)) k
  rw [← Category.assoc, h1, Category.assoc, Category.assoc]
  conv_lhs => arg 2; rw [← Category.assoc, h2, Category.assoc]
  conv_lhs => arg 2; arg 2; rw [← Category.assoc, h3, Category.assoc,
    dowkerTotalToRightHomologyIso_hom_naturality R h k]
  simp only [Category.assoc]

/-- **Functorial Dowker Theorem (Order-Free Homology)**: for any binary relation `r : SetRel X Y`
on arbitrary vertex sets and any associative unital ring `R`,
`precomplexHomologyOrderFree R (dowkerLeft r) k ≅
precomplexHomologyOrderFree R (dowkerRight r) k`. -/
def dowkerHomologyOrderFreeIso (R : Type v) [Ring R] {X Y : Type u}
    (r : SetRel X Y) (k : ℕ) :
    precomplexHomologyOrderFree R (dowkerLeft r) k ≅
      precomplexHomologyOrderFree R (dowkerRight r) k :=
  @dowkerHomologyIso R _ X Y (wellOrderLinearOrder X) (wellOrderLinearOrder Y) r k

/-- **Naturality of the Order-Free Dowker Isomorphism**: for every inclusion of relations `r ≤ r'`,
`dowkerHomologyOrderFreeIso` commutes with the morphisms induced on `precomplexHomologyOrderFree`
by the canonical inclusions `dowkerLeft r ≤ dowkerLeft r'` and `dowkerRight r ≤ dowkerRight r'`. -/
theorem dowkerHomologyOrderFreeIso_hom_naturality (R : Type v) [Ring R] {X Y : Type u}
    [dX : DecidableEq X] [dY : DecidableEq Y]
    {r r' : SetRel X Y} (h : r ≤ r') (k : ℕ) :
    precomplexHomologyMapOrderFree R (SimplicialMap.inclusion (dowkerLeft_mono h)) k ≫
      (dowkerHomologyOrderFreeIso R r' k).hom =
    (dowkerHomologyOrderFreeIso R r k).hom ≫
      precomplexHomologyMapOrderFree R (SimplicialMap.inclusion (dowkerRight_mono h)) k := by
  let instX := wellOrderLinearOrder X
  let instY := wellOrderLinearOrder Y
  obtain rfl := Subsingleton.elim dX instX.toDecidableEq
  obtain rfl := Subsingleton.elim dY instY.toDecidableEq
  exact @dowkerHomologyIso_hom_naturality R _ X Y instX instY r r' h k

/-- **Persistent Dowker Duality (Antitone Filtrations)**: for any antitone family of relations
`F : ℝ → SetRel X Y` (`δ' ≤ δ → F δ ≤ F δ'`), the degree-`k` order-free persistent homology
diagrams of `t ↦ dowkerLeft (F (-t))` and `t ↦ dowkerRight (F (-t))` are naturally isomorphic. -/
def dowkerLeftAntitoneDiagramIsoDowkerRight (R : Type v) [Ring R] {X Y : Type u}
    {F : ℝ → SetRel X Y} (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ ≤ F δ') (k : ℕ) :
    contravariantPrecomplexHomologyDiagram R (F := fun δ ↦ dowkerLeft (F δ))
        (fun {_δ' _δ} h ↦ dowkerLeft_mono (hF h)) k ≅
      contravariantPrecomplexHomologyDiagram R (F := fun δ ↦ dowkerRight (F δ))
        (fun {_δ' _δ} h ↦ dowkerRight_mono (hF h)) k :=
  NatIso.ofComponents
    (F := contravariantPrecomplexHomologyDiagram R (F := fun δ ↦ dowkerLeft (F δ))
      (fun {_δ' _δ} h ↦ dowkerLeft_mono (hF h)) k)
    (G := contravariantPrecomplexHomologyDiagram R (F := fun δ ↦ dowkerRight (F δ))
      (fun {_δ' _δ} h ↦ dowkerRight_mono (hF h)) k)
    (fun t ↦ dowkerHomologyOrderFreeIso R (F (-t)) k)
    (naturality := fun {t₁ t₂} h ↦ by
      classical
      rw [← homOfLE_leOfHom h, contravariantPrecomplexHomologyDiagram_map,
        contravariantPrecomplexHomologyDiagram_map]
      exact dowkerHomologyOrderFreeIso_hom_naturality R (hF (neg_le_neg (leOfHom h))) k)

/-- **Persistent Dowker Duality (Monotone Filtrations)**: for any monotone family of relations
`F : ℝ → SetRel X Y` (`t' ≤ t → F t' ≤ F t`), the degree-`k` order-free persistent homology
diagrams of `t ↦ dowkerLeft (F t)` and `t ↦ dowkerRight (F t)` are naturally isomorphic. -/
def dowkerLeftMonotoneDiagramIsoDowkerRight (R : Type v) [Ring R] {X Y : Type u}
    {F : ℝ → SetRel X Y} (hF : ∀ {t' t : ℝ}, t' ≤ t → F t' ≤ F t) (k : ℕ) :
    precomplexHomologyDiagram R (F := fun t ↦ dowkerLeft (F t))
        (fun {_t' _t} h ↦ dowkerLeft_mono (hF h)) k ≅
      precomplexHomologyDiagram R (F := fun t ↦ dowkerRight (F t))
        (fun {_t' _t} h ↦ dowkerRight_mono (hF h)) k :=
  NatIso.ofComponents
    (F := precomplexHomologyDiagram R (F := fun t ↦ dowkerLeft (F t))
      (fun {_t' _t} h ↦ dowkerLeft_mono (hF h)) k)
    (G := precomplexHomologyDiagram R (F := fun t ↦ dowkerRight (F t))
      (fun {_t' _t} h ↦ dowkerRight_mono (hF h)) k)
    (fun t ↦ dowkerHomologyOrderFreeIso R (F t) k)
    (naturality := fun {t₁ t₂} h ↦ by
      classical
      rw [← homOfLE_leOfHom h, precomplexHomologyDiagram_map, precomplexHomologyDiagram_map]
      exact dowkerHomologyOrderFreeIso_hom_naturality R (hF (leOfHom h)) k)

end FunctorialDowker
/-! ### Base-Case and Nontrivial Homology Witnesses -/
section DowkerWitnesses
/-- The left Dowker complex of the empty relation `∅ : SetRel X Y` is empty. -/
@[simp]
theorem dowkerLeft_empty (X : Type*) (Y : Type*) :
    dowkerLeft (∅ : SetRel X Y) = ⊥ := by
  ext σ
  exact ⟨fun ⟨⟨x, hx⟩, _, hy⟩ ↦ hy x hx, False.elim⟩

/-- The right Dowker complex of the empty relation `∅ : SetRel X Y` is empty. -/
@[simp]
theorem dowkerRight_empty (X : Type*) (Y : Type*) :
    dowkerRight (∅ : SetRel X Y) = ⊥ := by
  ext τ
  exact ⟨fun ⟨⟨y, hy'⟩, _, hy⟩ ↦ hy y hy', False.elim⟩

private lemma subsingleton_precomplexHomology_bot (R : Type v) [Ring R]
    {X : Type u} [LinearOrder X] (k : ℕ) :
    Subsingleton (precomplexHomology R (⊥ : PreAbstractSimplicialComplex X) k) := by
  rw [precomplexHomology_def]
  let K : PreAbstractSimplicialComplex X := ⊥
  let C := TauCeti.orderedSimplicialChainComplex K.vertexComplex R
  let S := C.sc k
  have hX₂ : Subsingleton S.X₂ := by
    let e : S.X₂ ≃ TauCeti.OrderedSimplicialChain K.vertexComplex R k :=
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X R k)).toLinearEquiv.toEquiv
    have hempty : IsEmpty (RealizationCell K.vertexComplex k) := ⟨fun c ↦ by
      obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [c.property]; omega)
      exact v.property⟩
    exact e.subsingleton
  have hH : Subsingleton S.moduleCatLeftHomologyData.H := by
    change Subsingleton (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  exact S.moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton

/-- On the empty relation `∅`, the order-free Dowker homology vanishes in every degree `k`. -/
theorem subsingleton_dowkerHomologyOrderFree_empty (R : Type v) [Ring R]
    (X Y : Type u) (k : ℕ) :
    Subsingleton (precomplexHomologyOrderFree R (dowkerLeft (∅ : SetRel X Y)) k) := by
  rw [dowkerLeft_empty, precomplexHomologyOrderFree_def]
  exact @subsingleton_precomplexHomology_bot R _ X (wellOrderLinearOrder X) k

private def precomplexHomologyOrderIso (R : Type v) [Ring R] {X : Type u}
    (ord₁ ord₂ : LinearOrder X) (K : PreAbstractSimplicialComplex X) (k : ℕ) :
    @precomplexHomology X ord₁ R _ K k ≅ @precomplexHomology X ord₂ R _ K k where
  hom := @precomplexHomologyMap X X ord₁ ord₂ R _ K K (@SimplicialMap.id X ord₂.toDecidableEq K) k
  inv := @precomplexHomologyMap X X ord₂ ord₁ R _ K K (@SimplicialMap.id X ord₁.toDecidableEq K) k
  hom_inv_id := by
    rw [← @precomplexHomologyMap_comp X X X ord₁ ord₂ ord₁ R _ K K K]
    convert @precomplexHomologyMap_id X ord₁ R _ K k
    exact DFunLike.ext _ _ fun _ ↦ by simp
  inv_hom_id := by
    rw [← @precomplexHomologyMap_comp X X X ord₂ ord₁ ord₂ R _ K K K]
    convert @precomplexHomologyMap_id X ord₂ R _ K k
    exact DFunLike.ext _ _ fun _ ↦ by simp

/-- The 4-cycle vertex-edge incidence relation on `Fin 4 × Fin 4`, relating `x` to `x` and `x + 1`.
Both its left and right Dowker complexes are isomorphic to the hollow 4-cycle, giving nontrivial
first homology `H₁` over any nontrivial ring. -/
def dowkerCycleRel : SetRel (Fin 4) (Fin 4) := {p | p.2 = p.1 ∨ p.2 = p.1 + 1}

private lemma dowkerCycleRel_left_card_le_two {σ : Finset (Fin 4)}
    (hσ : σ ∈ dowkerLeft dowkerCycleRel) : σ.card ≤ 2 := by
  obtain ⟨-, y, hy⟩ := hσ
  have hsub : σ ⊆ ({y, y - 1} : Finset (Fin 4)) := fun x hx ↦ by
    have hmem : y = x ∨ y = x + 1 := hy x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    revert hmem; fin_cases x <;> fin_cases y <;> decide
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private def cycleVert (x : Fin 4) : (dowkerLeft dowkerCycleRel).vertices :=
  ⟨x, ⟨Finset.singleton_nonempty x, x, fun x' hx' ↦ by
    rw [Finset.mem_singleton.mp hx']; exact Or.inl rfl⟩⟩

private lemma cycleEdge_mem (a b y : Fin 4)
    (ha : y = a ∨ y = a + 1) (hb : y = b ∨ y = b + 1) :
    ({cycleVert a, cycleVert b} : Finset (dowkerLeft dowkerCycleRel).vertices) ∈
      (dowkerLeft dowkerCycleRel).vertexComplex := by
  refine ⟨Finset.image_nonempty.mpr ⟨cycleVert a, Finset.mem_insert_self _ _⟩, y, fun x hx ↦ ?_⟩
  simp only [Finset.image_insert, Finset.image_singleton, cycleVert, Finset.mem_insert,
    Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

private theorem zero_eq_three_add_one : (0 : Fin 4) = 3 + 1 := by decide

private lemma pair_img {V : Type u} [DecidableEq V] (u w : V) :
    Finset.univ.image (![u, w] : Fin 2 → V) = {u, w} := by
  ext z; simp [Fin.exists_fin_two, eq_comm]

private lemma pair_inj_img {V : Type u} [DecidableEq V] {K : AbstractSimplicialComplex V}
    {u w : V} (huw : u ≠ w) (hmem : ({u, w} : Finset V) ∈ K) :
    Function.Injective (![u, w] : Fin 2 → V) ∧ Finset.univ.image (![u, w] : Fin 2 → V) ∈ K :=
  ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, (pair_img u w).symm ▸ hmem⟩

private lemma tupleChain_pair_ne_zero {V : Type u} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (R : Type v) [Ring R] [Nontrivial R]
    {u w : V} (huw : u ≠ w) (hmem : ({u, w} : Finset V) ∈ K) :
    TauCeti.OrderedSimplicialChain.tupleChain (K := K) R ![u, w] ≠ 0 := by
  obtain ⟨c, σ, hσ⟩ := RealizationCell.exists_eq_vertexEmbedding_comp
    (pair_inj_img huw hmem).1 (pair_inj_img huw hmem).2
  rw [hσ, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_ne_zero]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1 <;> simp [*]

private lemma tupleChain_pair_apply_eq_zero {V : Type u} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (R : Type v) [Ring R]
    {u w : V} (huw : u ≠ w) (hmem : ({u, w} : Finset V) ∈ K)
    {c : RealizationCell K 1} (hc : c.val.val ≠ {u, w}) :
    TauCeti.OrderedSimplicialChain.tupleChain (K := K) R ![u, w] c = 0 := by
  obtain ⟨c', σ, hσ⟩ := RealizationCell.exists_eq_vertexEmbedding_comp
    (pair_inj_img huw hmem).1 (pair_inj_img huw hmem).2
  have hc'_eq : c'.val.val = {u, w} := by
    rw [← c'.image_vertexEmbedding]
    have h1 :
        Finset.univ.image (c'.vertexEmbedding ∘ σ) = Finset.univ.image c'.vertexEmbedding := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨σ i, Finset.mem_univ _, hi⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨σ.symm i, Finset.mem_univ _, by simp [hi]⟩
    rw [← h1, ← hσ, pair_img]
  have hne : c' ≠ c := fun h ↦ hc (h ▸ hc'_eq)
  rw [hσ, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_of_ne hne.symm]

private theorem boundary_edge_pair {V : Type u} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (R : Type v) [Ring R]
    {u w : V} (hmem : ({u, w} : Finset V) ∈ K) :
    TauCeti.OrderedSimplicialChain.boundary R 0
        (TauCeti.OrderedSimplicialChain.tupleChain (K := K) R ![u, w]) =
      TauCeti.OrderedSimplicialChain.tupleChain R ![w] -
        TauCeti.OrderedSimplicialChain.tupleChain R ![u] := by
  rw [TauCeti.OrderedSimplicialChain.boundary_tupleChain ((pair_img u w).symm ▸ hmem),
    Fin.sum_univ_two]
  have h0 : (![u, w] : Fin 2 → V) ∘ (0 : Fin 2).succAbove = ![w] := by ext i; fin_cases i; rfl
  have h1 : (![u, w] : Fin 2 → V) ∘ (1 : Fin 2).succAbove = ![u] := by ext i; fin_cases i; rfl
  rw [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, h0, h1,
    sub_eq_add_neg]

private lemma nontrivial_dowkerHomology_cycle_left_std (R : Type v) [Ring R] [Nontrivial R] :
    Nontrivial (precomplexHomology R (dowkerLeft dowkerCycleRel) 1) := by
  classical
  rw [precomplexHomology_def]
  let K := (dowkerLeft dowkerCycleRel).vertexComplex
  let C := TauCeti.orderedSimplicialChainComplex K R
  let S := C.sc 1
  have hcell2 : IsEmpty (RealizationCell K 2) := ⟨fun c ↦ by
    have hcard : (c.val.val.image Subtype.val).card = 3 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, c.property]
    have hle := dowkerCycleRel_left_card_le_two c.val.property
    omega⟩
  have hX₁ : Subsingleton S.X₁ := by
    have hprev : (ComplexShape.down ℕ).prev 1 = 2 := by simp
    change Subsingleton (C.X ((ComplexShape.down ℕ).prev 1))
    rw [hprev]
    exact (eqToIso (TauCeti.orderedSimplicialChainComplex_X R 2)).toLinearEquiv.toEquiv.subsingleton
  have hrange : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]
  let eQ : S.moduleCatLeftHomologyData.H ≃ₗ[R] LinearMap.ker S.g.hom :=
    Submodule.quotEquivOfEqBot _ hrange
  let eX₂ : S.X₂ ≃ₗ[R] TauCeti.OrderedSimplicialChain K R 1 :=
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X R 1)).toLinearEquiv
  have hnext : (ComplexShape.down ℕ).next 1 = 0 := by simp
  have hm01 : ({cycleVert 0, cycleVert 1} : Finset (dowkerLeft dowkerCycleRel).vertices) ∈ K := by
    convert cycleEdge_mem 0 1 1 (Or.inr rfl) (Or.inl rfl)
  have hm12 : ({cycleVert 1, cycleVert 2} : Finset (dowkerLeft dowkerCycleRel).vertices) ∈ K := by
    convert cycleEdge_mem 1 2 2 (Or.inr rfl) (Or.inl rfl)
  have hm23 : ({cycleVert 2, cycleVert 3} : Finset (dowkerLeft dowkerCycleRel).vertices) ∈ K := by
    convert cycleEdge_mem 2 3 3 (Or.inr rfl) (Or.inl rfl)
  have hm03 : ({cycleVert 0, cycleVert 3} : Finset (dowkerLeft dowkerCycleRel).vertices) ∈ K := by
    convert cycleEdge_mem 0 3 0 (Or.inl rfl) (Or.inr zero_eq_three_add_one)
  let e01 := TauCeti.OrderedSimplicialChain.tupleChain (K := K) R ![cycleVert 0, cycleVert 1]
  let e12 := TauCeti.OrderedSimplicialChain.tupleChain (K := K) R ![cycleVert 1, cycleVert 2]
  let e23 := TauCeti.OrderedSimplicialChain.tupleChain (K := K) R ![cycleVert 2, cycleVert 3]
  let e03 := TauCeti.OrderedSimplicialChain.tupleChain (K := K) R ![cycleVert 0, cycleVert 3]
  let γ : TauCeti.OrderedSimplicialChain K R 1 := e01 + e12 + e23 - e03
  have hcycle : TauCeti.OrderedSimplicialChain.boundary R 0 γ = 0 := by
    dsimp only [γ, e01, e12, e23, e03]
    simp only [map_sub, map_add, boundary_edge_pair R (by convert hm01),
      boundary_edge_pair R (by convert hm12), boundary_edge_pair R (by convert hm23),
      boundary_edge_pair R (by convert hm03)]
    abel
  have hne01 : cycleVert 0 ≠ cycleVert 1 := by decide
  have hne12 : cycleVert 1 ≠ cycleVert 2 := by decide
  have hne23 : cycleVert 2 ≠ cycleVert 3 := by decide
  have hne03 : cycleVert 0 ≠ cycleVert 3 := by decide
  have hpair_ne : ∀ (a b d f : Fin 4),
      ({a, b} : Finset (Fin 4)) ≠ {d, f} →
      ({cycleVert a, cycleVert b} : Finset (dowkerLeft dowkerCycleRel).vertices) ≠
        {cycleVert d, cycleVert f} := by
    intro a b d f hne heq
    apply hne
    simpa [cycleVert] using
      congrArg (Finset.image (Subtype.val : (dowkerLeft dowkerCycleRel).vertices → Fin 4)) heq
  have hγ_ne : γ ≠ 0 := by
    obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.mpr (tupleChain_pair_ne_zero R hne01 hm01)
    have hsupp : c.val.val = {cycleVert 0, cycleVert 1} := by
      by_contra hne_s
      exact Finsupp.mem_support_iff.mp hc (tupleChain_pair_apply_eq_zero R hne01 hm01 hne_s)
    intro h0
    have hc0 : γ c = 0 := by simp [h0]
    have h12_0 := tupleChain_pair_apply_eq_zero R hne12 hm12 (hsupp ▸ hpair_ne 0 1 1 2 (by decide))
    have h23_0 := tupleChain_pair_apply_eq_zero R hne23 hm23 (hsupp ▸ hpair_ne 0 1 2 3 (by decide))
    have h03_0 := tupleChain_pair_apply_eq_zero R hne03 hm03 (hsupp ▸ hpair_ne 0 1 0 3 (by decide))
    have he01_0 : e01 c = 0 := by
      have : (e01 + e12 + e23 - e03) c = 0 := hc0
      rw [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
        Pi.add_apply, h12_0, h23_0, h03_0] at this
      abel_nf at this
      exact this
    exact Finsupp.mem_support_iff.mp hc he01_0
  have hmem_ker : eX₂.symm γ ∈ LinearMap.ker S.g.hom := by
    rw [LinearMap.mem_ker]
    have hg : S.g = C.d 1 0 ≫ eqToHom (congrArg C.X hnext.symm) := by
      change C.d 1 ((ComplexShape.down ℕ).next 1) = C.d 1 0 ≫ eqToHom (congrArg C.X hnext.symm)
      generalize (ComplexShape.down ℕ).next 1 = j at hnext ⊢
      subst hnext
      simp
    have hcomm :
        (eqToIso (TauCeti.orderedSimplicialChainComplex_X R 0)).toLinearEquiv
          ((C.d 1 0).hom (eX₂.symm γ)) =
        TauCeti.OrderedSimplicialChain.boundary R 0 γ := by
      have hsymm : (eX₂.symm γ : C.X 1) =
          (eqToHom (TauCeti.orderedSimplicialChainComplex_X R 1).symm).hom γ := rfl
      rw [hsymm, TauCeti.orderedSimplicialChainComplex_d]
      change (eqToHom (TauCeti.orderedSimplicialChainComplex_X R 1).symm ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R 1) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary R 0) ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R 0).symm ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R 0)).hom γ = _
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans,
        Category.comp_id, ModuleCat.hom_ofHom]
    have hd0 : (C.d 1 0).hom (eX₂.symm γ) = 0 :=
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X R 0)).toLinearEquiv.injective
        (hcomm.trans (hcycle.trans (map_zero _).symm))
    rw [hg]
    change (eqToHom (congrArg C.X hnext.symm)).hom ((C.d 1 0).hom (eX₂.symm γ)) = 0
    rw [hd0, map_zero]
  let zH : C.homology 1 := S.moduleCatHomologyIso.inv.hom (eQ.symm ⟨eX₂.symm γ, hmem_ker⟩)
  refine ⟨⟨zH, 0, fun hz ↦ hγ_ne ?_⟩⟩
  have hz0 : S.moduleCatHomologyIso.hom.hom zH =
      S.moduleCatHomologyIso.hom.hom (0 : S.homology) := congrArg _ hz
  have hz1 : eQ (S.moduleCatHomologyIso.hom.hom zH) = 0 := by
    rw [hz0, map_zero, map_zero]
  have hz2 : (⟨eX₂.symm γ, hmem_ker⟩ : LinearMap.ker S.g.hom) = 0 := by
    have hinv : S.moduleCatHomologyIso.hom.hom zH = eQ.symm ⟨eX₂.symm γ, hmem_ker⟩ := by
      dsimp [zH]
      exact congrArg (fun f : S.moduleCatLeftHomologyData.H ⟶ _ ↦ f.hom _)
        S.moduleCatHomologyIso.inv_hom_id
    rw [hinv, eQ.apply_symm_apply] at hz1
    exact hz1
  simpa using congrArg eX₂ (congrArg Subtype.val hz2)

/-- **Nontriviality Witness**: for the 4-cycle relation `dowkerCycleRel` and any nontrivial
associative unital ring `R`, the first order-free Dowker homology module
`H₁(dowkerLeft dowkerCycleRel; R)` is nontrivial. -/
theorem nontrivial_dowkerHomologyOrderFree_cycle_left (R : Type v) [Ring R] [Nontrivial R] :
    Nontrivial (precomplexHomologyOrderFree R (dowkerLeft dowkerCycleRel) 1) := by
  rw [precomplexHomologyOrderFree_def]
  exact @Equiv.nontrivial _ _ (precomplexHomologyOrderIso R (wellOrderLinearOrder (Fin 4))
    inferInstance (dowkerLeft dowkerCycleRel) 1).toLinearEquiv.toEquiv
    (nontrivial_dowkerHomology_cycle_left_std R)

/-- **Nontriviality Witness**: for the 4-cycle relation `dowkerCycleRel` and any nontrivial
associative unital ring `R`, the first order-free Dowker homology module
`H₁(dowkerRight dowkerCycleRel; R)` is nontrivial. -/
theorem nontrivial_dowkerHomologyOrderFree_cycle_right (R : Type v) [Ring R] [Nontrivial R] :
    Nontrivial (precomplexHomologyOrderFree R (dowkerRight dowkerCycleRel) 1) :=
  @Equiv.nontrivial _ _ (dowkerHomologyOrderFreeIso R dowkerCycleRel 1).toLinearEquiv.toEquiv.symm
    (nontrivial_dowkerHomologyOrderFree_cycle_left R)
end DowkerWitnesses
end PreAbstractSimplicialComplex
