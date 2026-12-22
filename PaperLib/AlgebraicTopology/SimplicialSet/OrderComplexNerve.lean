/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Fatness
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
import TauCeti.Order.Chain

/-!
# Poset Nerves, Order Complexes, and Simplicial Approximation

This module bridges the geometric realization of the simplicial-set nerve of a partially ordered
type (`|nerve P|`) with the weak geometric realization of its abstract simplicial order complex
(`AbstractSimplicialComplex.Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)`), and
establishes the classical simplicial approximation theorem for finite abstract simplicial complexes
via edgewise subdivision.

## Main declarations

- `CategoryTheory.nerve.instFinite`: the nerve of a finite partially ordered type is a finite
  simplicial set.
- `CategoryTheory.nerve.toTopOrderComplexHomeomorph`: canonical homeomorphism
  `|nerve P| ≃ₜ AbstractSimplicialComplex.Realization (orderComplex P)` for any partial order `P`.
- `CategoryTheory.nerve.toTopOrderComplexHomeomorph_toTopObjMk_val`: on a simplex `c` with
  barycentric weights `w`, the homeomorphism pushes `w` forward along `c.obj`.
- `CategoryTheory.nerve.toTopOrderComplexHomeomorph_naturality`: naturality of the homeomorphism
  with respect to order homomorphisms `f : P →o Q`.
- `CategoryTheory.nerve.maxOrderHom`: the monotone map sending each nonempty finite chain in `Q`
  to its greatest element.
- `CategoryTheory.nerve.homotopic_orderComplexMap_maxOrderHom_barycentricSubdivision` and
  `CategoryTheory.nerve.homotopic_nerveMap_maxOrderHom_barycentricSubdivision`: the greatest-element
  map on the face poset of `orderComplex Q` induces a realization map homotopic to the canonical
  barycentric subdivision homeomorphism.
- `AbstractSimplicialComplex.exists_edgewise_simplicial_approximation`: classical simplicial
  approximation theorem for continuous maps between realizations of finite abstract simplicial
  complexes, using edgewise subdivisions.

## References

* Oren Ben-Bassat, *On a Conjecture of Fiedorowicz*, arXiv:2610.38760 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

universe u v

open CategoryTheory Opposite Simplicial Convexity TauCeti TauCeti.SetLike
open AbstractSimplicialComplex

namespace CategoryTheory.nerve

section FiniteNerve

/-- The nerve of a finite partially ordered type is a finite simplicial set: every nondegenerate
simplex is strictly monotone, hence has dimension strictly less than the cardinality of `P`. -/
instance instFinite (P : Type u) [PartialOrder P] [_root_.Finite P] : (nerve P).Finite := by
  let _ : Fintype P := Fintype.ofFinite P
  have hdim : (nerve P).HasDimensionLT (Fintype.card P) := by
    refine ⟨fun n hn ↦ ?_⟩
    ext s
    simp only [SSet.mem_degenerate_iff_notMem_nonDegenerate, Set.top_eq_univ, Set.mem_univ,
      iff_true]
    intro hs
    have hinj : Function.Injective s.obj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_injective s).mp hs
    have hcard : n + 1 ≤ Fintype.card P := by
      simpa using Fintype.card_le_of_injective s.obj hinj
    omega
  refine SSet.finite_of_hasDimensionLT (nerve P) (Fintype.card P) fun i _ ↦ ?_
  refine _root_.Finite.of_injective (fun s : (nerve P).nonDegenerate i ↦ s.val.obj) ?_
  intro s t hst
  exact Subtype.ext (nerve.ext_of_isThin hst)

end FiniteNerve

section OrderComplexHomeomorph

variable {P : Type u} [PartialOrder P]

/-- The image of a simplex of `nerve P` is a nonempty finite chain, hence a face of
`orderComplex P`. -/
private lemma image_obj_mem_orderComplex [DecidableEq P] {n : ℕ} (c : (nerve P) _⦋n⦌) :
    Finset.univ.image c.obj ∈ TauCeti.AbstractSimplicialComplex.orderComplex P := by
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]
  refine ⟨⟨c.obj 0, Finset.mem_image_of_mem c.obj (Finset.mem_univ 0)⟩, ?_⟩
  have hchain : IsChain (· ≤ ·) (Set.univ : Set (Fin (n + 1))) :=
    fun _ _ _ _ _ ↦ le_total _ _
  simpa only [Finset.coe_image, Finset.coe_univ] using c.monotone.isChain_image hchain

/-- On each simplex `c` of `nerve P`, push barycentric coordinates forward into the closed simplex
spanned by the vertices of `c` in `Realization (orderComplex P)`. -/
private def simplexToOrderComplex [DecidableEq P] {n : ℕ} (c : (nerve P) _⦋n⦌) :
    C(StdSimplex ℝ (Fin (n + 1)),
      Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :=
  let σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex P) :=
    ⟨Finset.univ.image c.obj, image_obj_mem_orderComplex c⟩
  let g : Fin (n + 1) → σ.val :=
    fun i ↦ ⟨c.obj i, Finset.mem_image_of_mem c.obj (Finset.mem_univ i)⟩
  ⟨fun w ↦ faceInclusion (TauCeti.AbstractSimplicialComplex.orderComplex P) σ
      ((Finset.standardSimplexHomeomorph σ.val).symm (w.map g)),
    (continuous_faceInclusion _ σ).comp
      ((Finset.standardSimplexHomeomorph σ.val).symm.continuous.comp
        (StdSimplex.continuous_map ℝ g))⟩

private lemma simplexToOrderComplex_val [DecidableEq P] {n : ℕ} (c : (nerve P) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (simplexToOrderComplex c w : P →₀ ℝ) = Finsupp.mapDomain c.obj w.weights := by
  simp only [simplexToOrderComplex, ContinuousMap.coe_mk, faceInclusion_val,
    Finset.standardSimplexHomeomorph_symm_val, StdSimplex.weights_map, ← Finsupp.mapDomain_comp]
  rfl

variable (P) in
/-- Simplicial-set morphism from `nerve P` to the singular complex of
`Realization (orderComplex P)`. -/
private def nerveToSingOrderComplex :
    nerve P ⟶ TopCat.toSSet.obj
      (TopCat.of (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P))) where
  app n := TypeCat.ofHom fun c ↦
    let _ := Classical.decEq P
    (TopCat.toSSetObjEquiv
      (TopCat.of (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P))) n).symm
      (simplexToOrderComplex c)
  naturality {n m} θ := by
    let _ := Classical.decEq P
    let T : TopCat.{u} :=
      TopCat.of (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P))
    ext c
    apply (TopCat.toSSetObjEquiv T m).injective
    refine ContinuousMap.ext fun w ↦ Subtype.ext ?_
    simp only [TypeCat.Fun.toFun_apply]
    have hL :
        ((TopCat.toSSetObjEquiv T m
          (((nerve P).map θ ≫
            TypeCat.ofHom fun c' ↦ (TopCat.toSSetObjEquiv T m).symm (simplexToOrderComplex c')) c)
            w) : P →₀ ℝ) =
          Finsupp.mapDomain ((nerve P).map θ c).obj w.weights := by
      change ((TopCat.toSSetObjEquiv T m
        ((TopCat.toSSetObjEquiv T m).symm (simplexToOrderComplex ((nerve P).map θ c))) w) :
        P →₀ ℝ) = _
      rw [Equiv.apply_symm_apply, simplexToOrderComplex_val]
    have hR :
        ((TopCat.toSSetObjEquiv T m
          (((TypeCat.ofHom fun c' ↦ (TopCat.toSSetObjEquiv T n).symm (simplexToOrderComplex c')) ≫
            (TopCat.toSSet.obj T).map θ) c) w) : P →₀ ℝ) =
          Finsupp.mapDomain c.obj (StdSimplex.map θ.unop w).weights := by
      change ((TopCat.toSSetObjEquiv T m
        ((TopCat.toSSet.obj T).map θ.unop.op
          ((TopCat.toSSetObjEquiv T n).symm (simplexToOrderComplex c))) w) : P →₀ ℝ) = _
      rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply, simplexToOrderComplex_val]
    rw [hL, hR, StdSimplex.weights_map, ← Finsupp.mapDomain_comp]
    rfl

variable (P) in
/-- The forward continuous map `|nerve P| ⟶ Realization (orderComplex P)` obtained by adjunction
from `nerveToSingOrderComplex`. -/
private def toOrderComplexHom :
    |nerve P| ⟶ TopCat.of (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :=
  (sSetTopAdj.homEquiv (nerve P)
    (TopCat.of (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)))).symm
      (nerveToSingOrderComplex P)

private lemma toOrderComplexHom_toTopObjMk_val {n : ℕ} (c : (nerve P) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toOrderComplexHom P (SSet.toTopObjMk c w) : P →₀ ℝ) = Finsupp.mapDomain c.obj w.weights := by
  let _ := Classical.decEq P
  let T : TopCat.{u} :=
    TopCat.of (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P))
  rw [SSet.apply_toTopObjMk, toOrderComplexHom, Equiv.apply_symm_apply]
  change ((TopCat.toSSetObjEquiv T (op ⦋n⦌)
    ((TopCat.toSSetObjEquiv T (op ⦋n⦌)).symm (simplexToOrderComplex c)) w) : P →₀ ℝ) = _
  rw [Equiv.apply_symm_apply, simplexToOrderComplex_val]

/-- Increasing enumeration `Fin ((σ.1.card - 1) + 1) ≃o σ.1` of a face of `orderComplex P`. -/
private def faceOrderIso (σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    Fin ((σ.val.card - 1) + 1) ≃o σ.val := by
  classical
  have hσ := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp σ.property
  have hlt : IsChain (· < ·) (σ.val : Set P) := by
    intro a ha b hb hne
    rcases hσ.2 ha hb hne with h | h
    · exact Or.inl (lt_of_le_of_ne h hne)
    · exact Or.inr (lt_of_le_of_ne h hne.symm)
  let _ : LinearOrder σ.val := hlt.linearOrder
  have hcard : (Finset.univ : Finset σ.val).card = (σ.val.card - 1) + 1 := by
    rw [Finset.card_univ, Fintype.card_coe, Nat.sub_add_cancel (Finset.card_pos.mpr hσ.1)]
  refine ((Finset.univ : Finset σ.val).orderIsoOfFin hcard).trans
    { toFun := Subtype.val
      invFun := fun a ↦ ⟨a, Finset.mem_univ a⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

/-- The nondegenerate simplex of `nerve P` corresponding to a face `σ` of `orderComplex P`. -/
private def faceSimplex (σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    (nerve P) _⦋σ.val.card - 1⦌ :=
  (OrderHom.monotone
    { toFun := fun i ↦ (faceOrderIso σ i).val
      monotone' := fun _ _ h ↦ (faceOrderIso σ).monotone h }).functor

private lemma faceSimplex_obj (σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex P))
    (i : Fin ((σ.val.card - 1) + 1)) :
    (faceSimplex σ).obj i = (faceOrderIso σ i).val :=
  rfl

/-- Continuous map on a single closed simplex `StandardSimplex σ.1` into `|nerve P|`. -/
private def faceToTop (σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    StandardSimplex σ.val → |nerve P| :=
  fun x ↦ SSet.toTopObjMk (faceSimplex σ)
    ((Finset.standardSimplexHomeomorph σ.val x).map (faceOrderIso σ).symm)

private lemma continuous_faceToTop (σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    Continuous (faceToTop σ) :=
  (SSet.continuous_toTopObjMk (faceSimplex σ)).comp
    ((StdSimplex.continuous_map ℝ (faceOrderIso σ).symm).comp
      (Finset.standardSimplexHomeomorph σ.val).continuous)

/-- Pushing the weights of `faceToTop σ x` forward along `faceSimplex σ` recovers `x.1`. -/
private lemma mapDomain_faceToTop_weights
    (σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex P)) (x : StandardSimplex σ.val) :
    Finsupp.mapDomain (faceSimplex σ).obj
      ((Finset.standardSimplexHomeomorph σ.val x).map (faceOrderIso σ).symm).weights = x.val := by
  rw [StdSimplex.weights_map, ← Finsupp.mapDomain_comp]
  have hcomp : (faceSimplex σ).obj ∘ (faceOrderIso σ).symm = Subtype.val := by
    funext a
    simp [faceSimplex_obj]
  rw [hcomp, ← Finset.standardSimplexHomeomorph_symm_val, Homeomorph.symm_apply_apply]

/-- Compatibility of `faceToTop` under face inclusions `τ ⊆ σ`. -/
private lemma faceToTop_eq_of_subset
    {τ σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex P)}
    (hsub : τ.val ⊆ σ.val) (x : StandardSimplex τ.val) (y : StandardSimplex σ.val)
    (hxy : x.val = y.val) :
    faceToTop τ x = faceToTop σ y := by
  let θ : ⦋τ.val.card - 1⦌ ⟶ ⦋σ.val.card - 1⦌ :=
    SimplexCategory.Hom.mk
      { toFun := fun i ↦ (faceOrderIso σ).symm ⟨(faceOrderIso τ i).val,
        hsub (faceOrderIso τ i).property⟩
        monotone' := fun i j hij ↦ by
          have hle : (faceOrderIso τ i).val ≤ (faceOrderIso τ j).val :=
            (faceOrderIso τ).monotone hij
          exact (faceOrderIso σ).symm.monotone
            (show (⟨(faceOrderIso τ i).val, _⟩ : σ.val) ≤ _ from hle) }
  have hθ (i : Fin ((τ.val.card - 1) + 1)) : (faceSimplex σ).obj (θ i) = (faceSimplex τ).obj i := by
    change (faceOrderIso σ ((faceOrderIso σ).symm ⟨(faceOrderIso τ i).val, _⟩)).val =
      (faceOrderIso τ i).val
    rw [OrderIso.apply_symm_apply]
  have hmap : (nerve P).map θ.op (faceSimplex σ) = faceSimplex τ := by
    apply nerve.ext_of_isThin
    funext i
    exact hθ i
  have hweights :
      StdSimplex.map θ ((Finset.standardSimplexHomeomorph τ.val x).map (faceOrderIso τ).symm) =
        (Finset.standardSimplexHomeomorph σ.val y).map (faceOrderIso σ).symm := by
    apply StdSimplex.ext
    have hinj : Function.Injective (faceSimplex σ).obj :=
      Subtype.val_injective.comp (faceOrderIso σ).injective
    apply Finsupp.mapDomain_injective hinj
    rw [StdSimplex.weights_map, ← Finsupp.mapDomain_comp, mapDomain_faceToTop_weights]
    have hcomp : (faceSimplex σ).obj ∘ (θ : Fin _ → Fin _) = (faceSimplex τ).obj := funext hθ
    rw [hcomp, mapDomain_faceToTop_weights, hxy]
  change SSet.toTopObjMk (faceSimplex τ) _ = SSet.toTopObjMk (faceSimplex σ) _
  rw [← hmap, SSet.toTopObjMk_map, hweights]

variable (P) in
/-- The inverse map `Realization (orderComplex P) → |nerve P|`, defined via each point's carrier. -/
private def fromOrderComplexFun
    (z : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) : |nerve P| :=
  faceToTop (carrier _ z) ⟨z.val, mem_convexHull_carrier _ z⟩

private lemma fromOrderComplexFun_faceInclusion
    (σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex P)) (x : StandardSimplex σ.val) :
    fromOrderComplexFun P (faceInclusion _ σ x) = faceToTop σ x :=
  faceToTop_eq_of_subset
    (by
      rw [carrier_val, faceInclusion_val]
      exact StandardSimplex.support_subset x)
    ⟨_, mem_convexHull_carrier _ _⟩ x (faceInclusion_val _ σ x)

variable (P) in
private lemma continuous_fromOrderComplexFun : Continuous (fromOrderComplexFun P) := by
  apply continuous_iff_faceInclusion.mpr
  intro σ
  exact (continuous_faceToTop σ).congr fun x ↦ (fromOrderComplexFun_faceInclusion σ x).symm

variable (P) in
/-- The canonical homeomorphism between the geometric realization of the nerve of a partially
ordered type `P` and the weak geometric realization of its abstract simplicial order complex. -/
def toTopOrderComplexHomeomorph :
    |nerve P| ≃ₜ Realization (TauCeti.AbstractSimplicialComplex.orderComplex P) where
  toFun := toOrderComplexHom P
  invFun := fromOrderComplexFun P
  left_inv := by
    let g : |nerve P| ⟶ |nerve P| :=
      TopCat.ofHom ⟨fromOrderComplexFun P ∘ toOrderComplexHom P,
        (continuous_fromOrderComplexFun P).comp (toOrderComplexHom P).hom.continuous⟩
    have hEq : g = 𝟙 |nerve P| := by
      refine SSet.toTop_hom_ext fun n c w ↦ ?_
      classical
      change fromOrderComplexFun P (toOrderComplexHom P (SSet.toTopObjMk c w)) =
        SSet.toTopObjMk c w
      let σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex P) :=
        ⟨Finset.univ.image c.obj, image_obj_mem_orderComplex c⟩
      let x : StandardSimplex σ.val :=
        (Finset.standardSimplexHomeomorph σ.val).symm
          (w.map fun i ↦ ⟨c.obj i, Finset.mem_image_of_mem c.obj (Finset.mem_univ i)⟩)
      have hx_val : x.val = Finsupp.mapDomain c.obj w.weights := by
        simp only [x, Finset.standardSimplexHomeomorph_symm_val, StdSimplex.weights_map,
          ← Finsupp.mapDomain_comp]
        rfl
      have hz : toOrderComplexHom P (SSet.toTopObjMk c w) = faceInclusion _ σ x := by
        apply Subtype.ext
        rw [toOrderComplexHom_toTopObjMk_val, faceInclusion_val, hx_val]
      rw [hz, fromOrderComplexFun_faceInclusion]
      let φ : ⦋n⦌ ⟶ ⦋σ.val.card - 1⦌ :=
        SimplexCategory.Hom.mk
          { toFun := fun i ↦
              (faceOrderIso σ).symm ⟨c.obj i, Finset.mem_image_of_mem c.obj (Finset.mem_univ i)⟩
            monotone' := fun i j hij ↦
              (faceOrderIso σ).symm.monotone
                (show (⟨c.obj i, _⟩ : σ.val) ≤ ⟨c.obj j, _⟩ from c.monotone hij) }
      have hφ (i : Fin (n + 1)) : (faceSimplex σ).obj (φ i) = c.obj i := by
        change (faceOrderIso σ ((faceOrderIso σ).symm ⟨c.obj i, _⟩)).val = c.obj i
        rw [OrderIso.apply_symm_apply]
      have hmap : (nerve P).map φ.op (faceSimplex σ) = c := by
        apply nerve.ext_of_isThin
        funext i
        exact hφ i
      have hweights :
          StdSimplex.map φ w =
            (Finset.standardSimplexHomeomorph σ.val x).map (faceOrderIso σ).symm := by
        apply StdSimplex.ext
        have hinj : Function.Injective (faceSimplex σ).obj :=
          Subtype.val_injective.comp (faceOrderIso σ).injective
        apply Finsupp.mapDomain_injective hinj
        rw [StdSimplex.weights_map, ← Finsupp.mapDomain_comp, mapDomain_faceToTop_weights]
        have hcomp : (faceSimplex σ).obj ∘ (φ : Fin _ → Fin _) = c.obj := funext hφ
        rw [hcomp, hx_val]
      change SSet.toTopObjMk (faceSimplex σ) _ = SSet.toTopObjMk c w
      rw [← hweights, ← SSet.toTopObjMk_map, hmap]
    exact fun y ↦ ConcreteCategory.congr_hom hEq y
  right_inv z := by
    apply Subtype.ext
    rw [fromOrderComplexFun, faceToTop, toOrderComplexHom_toTopObjMk_val,
      mapDomain_faceToTop_weights]
  continuous_toFun := (toOrderComplexHom P).hom.continuous
  continuous_invFun := continuous_fromOrderComplexFun P

/-- On a point `SSet.toTopObjMk c w` of `|nerve P|`, `toTopOrderComplexHomeomorph P` pushes the
barycentric weight distribution `w` forward along `c.obj`. -/
@[simp]
theorem toTopOrderComplexHomeomorph_toTopObjMk_val {n : ℕ} (c : (nerve P) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopOrderComplexHomeomorph P (SSet.toTopObjMk c w) : P →₀ ℝ) =
      Finsupp.mapDomain c.obj w.weights :=
  toOrderComplexHom_toTopObjMk_val c w

/-- Naturality of `toTopOrderComplexHomeomorph` with respect to order homomorphisms `f : P →o Q`. -/
theorem toTopOrderComplexHomeomorph_naturality {Q : Type u} [PartialOrder Q] [DecidableEq Q]
    (f : P →o Q) (z : |nerve P|) :
    toTopOrderComplexHomeomorph Q (SSet.toTop.map (nerveMap f.monotone.functor) z) =
      (TauCeti.AbstractSimplicialComplex.orderComplexMap f).realizationMap
        (toTopOrderComplexHomeomorph P z) := by
  let lhs : |nerve P| ⟶
      TopCat.of (Realization (TauCeti.AbstractSimplicialComplex.orderComplex Q)) :=
    SSet.toTop.map (nerveMap f.monotone.functor) ≫ toOrderComplexHom Q
  let rhs : |nerve P| ⟶
      TopCat.of (Realization (TauCeti.AbstractSimplicialComplex.orderComplex Q)) :=
    toOrderComplexHom P ≫
      TopCat.ofHom (TauCeti.AbstractSimplicialComplex.orderComplexMap f).realizationMap
  have hEq : lhs = rhs := by
    refine SSet.toTop_hom_ext fun n c w ↦ ?_
    apply Subtype.ext
    change (toOrderComplexHom Q
      (SSet.toTop.map (nerveMap f.monotone.functor) (SSet.toTopObjMk c w)) : Q →₀ ℝ) =
      ((TauCeti.AbstractSimplicialComplex.orderComplexMap f).realizationMap
        (toOrderComplexHom P (SSet.toTopObjMk c w)) : Q →₀ ℝ)
    rw [SSet.toTop_map_toTopObjMk, toOrderComplexHom_toTopObjMk_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      TauCeti.AbstractSimplicialComplex.coe_orderComplexMap,
      toOrderComplexHom_toTopObjMk_val, ← Finsupp.mapDomain_comp]
    rfl
  exact ConcreteCategory.congr_hom hEq z

end OrderComplexHomeomorph

section MaxOrderHomBarycentric

variable (Q : Type u) [PartialOrder Q]

/-- The monotone map sending each nonempty finite chain `σ` in `Q` (a face of `orderComplex Q`) to
its greatest element in `Q`. -/
def maxOrderHom :
    Face (TauCeti.AbstractSimplicialComplex.orderComplex Q) →o Q where
  toFun σ :=
    have hσ := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp σ.property
    (hσ.2.exists_isGreatest σ.val.finite_toSet hσ.1).choose
  monotone' σ τ hστ := by
    have hσ := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp σ.property
    have hτ := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp τ.property
    have hgσ := (hσ.2.exists_isGreatest σ.val.finite_toSet hσ.1).choose_spec
    have hgτ := (hτ.2.exists_isGreatest τ.val.finite_toSet hτ.1).choose_spec
    exact hgτ.2 (hστ hgσ.1)

variable {Q}

/-- The greatest element selected by `maxOrderHom Q` belongs to the chain. -/
theorem maxOrderHom_mem (σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex Q)) :
    maxOrderHom Q σ ∈ σ.val := by
  have hσ := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp σ.property
  exact (hσ.2.exists_isGreatest σ.val.finite_toSet hσ.1).choose_spec.1

/-- Every element of a chain `σ` is at most `maxOrderHom Q σ`. -/
theorem le_maxOrderHom {σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex Q)}
    {q : Q} (hq : q ∈ σ.val) : q ≤ maxOrderHom Q σ := by
  have hσ := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp σ.property
  exact (hσ.2.exists_isGreatest σ.val.finite_toSet hσ.1).choose_spec.2 hq

/-- Characterization of `maxOrderHom Q σ` as the unique greatest element of `σ`. -/
theorem maxOrderHom_eq_of_isGreatest
    {σ : Face (TauCeti.AbstractSimplicialComplex.orderComplex Q)} {q : Q}
    (hq : IsGreatest (σ.val : Set Q) q) : maxOrderHom Q σ = q := by
  have hσ := TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp σ.property
  exact (hσ.2.exists_isGreatest σ.val.finite_toSet hσ.1).choose_spec.unique hq

variable (Q) in
/-- The simplicial realization of `maxOrderHom Q` is homotopic (via straight-line interpolation in
each closed simplex) to the canonical barycentric subdivision homeomorphism of `orderComplex Q`. -/
theorem homotopic_orderComplexMap_maxOrderHom_barycentricSubdivision [DecidableEq Q] :
    ContinuousMap.Homotopic
      (TauCeti.AbstractSimplicialComplex.orderComplexMap (maxOrderHom Q)).realizationMap
      (ContinuousMap.ofClass (barycentricSubdivisionRealizationHomeomorph
        (TauCeti.AbstractSimplicialComplex.orderComplex Q))) := by
  let B := TauCeti.AbstractSimplicialComplex.orderComplex Q
  let f₀ : C(Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      B.toPreAbstractSimplicialComplex), Realization B) :=
    (TauCeti.AbstractSimplicialComplex.orderComplexMap (maxOrderHom Q)).realizationMap
  let f₁ : C(Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      B.toPreAbstractSimplicialComplex), Realization B) :=
    ContinuousMap.ofClass (barycentricSubdivisionRealizationHomeomorph B)
  -- For any chain `ρ` of faces of `B` with greatest face `σ`, both `f₀` and `f₁` send
  -- `StandardSimplex ρ` into `StandardSimplex σ`.
  have hmem_face (ρ : Face (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      B.toPreAbstractSimplicialComplex)) (σ : Face B) (hmax : ∀ τ ∈ ρ.val, τ ≤ σ)
      (x : StandardSimplex ρ.val) (t : unitInterval) :
      AffineMap.lineMap (f₀ (faceInclusion _ ρ x) : Q →₀ ℝ)
        (f₁ (faceInclusion _ ρ x) : Q →₀ ℝ) (t : ℝ) ∈
        convexHull ℝ ((fun v : Q ↦ Finsupp.single v (1 : ℝ)) '' (σ.val : Set Q)) := by
    refine (convex_convexHull ℝ _).lineMap_mem ?_ ?_ t.property
    · rw [mem_standardSimplex_iff]
      refine ⟨Realization.nonneg B _, Realization.sum_eq_one B _, ?_⟩
      intro q hq
      have hval : (f₀ (faceInclusion _ ρ x) : Q →₀ ℝ) = Finsupp.mapDomain (maxOrderHom Q) x.val :=
        (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
          (TauCeti.AbstractSimplicialComplex.orderComplexMap (maxOrderHom Q))
          (faceInclusion _ ρ x)).trans
            (by
              rw [TauCeti.AbstractSimplicialComplex.coe_orderComplexMap]
              exact congrArg (Finsupp.mapDomain (maxOrderHom Q)) (faceInclusion_val _ ρ x))
      rw [hval] at hq
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
      exact hmax τ (StandardSimplex.support_subset x hτ) (maxOrderHom_mem τ)
    · have h1 := barycentricSubdivisionRealizationMap_comp_faceInclusion B ρ σ hmax
      have h1x : (f₁ (faceInclusion _ ρ x) : Q →₀ ℝ) =
          (barycentricSubdivisionFaceMap B σ hmax x : Q →₀ ℝ) := by
        have h1' := congrArg Subtype.val (congrFun h1 x)
        simpa only [f₁, ContinuousMap.coe_ofClass,
          barycentricSubdivisionRealizationHomeomorph_apply, Function.comp_apply,
          faceInclusion_val] using h1'
      rw [h1x]
      simpa only [Finset.coe_image] using (barycentricSubdivisionFaceMap B σ hmax x).property
  have hmem (z : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      B.toPreAbstractSimplicialComplex)) (t : unitInterval) :
      AffineMap.lineMap (f₀ z : Q →₀ ℝ) (f₁ z : Q →₀ ℝ) (t : ℝ) ∈
        (standardGeometricComplex B).space := by
    let ρ := carrier _ z
    have hρ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp ρ.property
    obtain ⟨σ, _, hmax⟩ := hρ.2.exists_isGreatest ρ.val.finite_toSet hρ.1
    rw [mem_realization_iff]
    refine ⟨σ.val, σ.property, ?_⟩
    have hz : faceInclusion _ ρ ⟨z.val, mem_convexHull_carrier _ z⟩ = z :=
      Subtype.ext (faceInclusion_val _ _ _)
    have hch : AffineMap.lineMap (f₀ z : Q →₀ ℝ) (f₁ z : Q →₀ ℝ) (t : ℝ) ∈
        convexHull ℝ ((fun v : Q ↦ Finsupp.single v (1 : ℝ)) '' (σ.val : Set Q)) := by
      simpa only [hz] using hmem_face ρ σ hmax ⟨z.val, mem_convexHull_carrier _ z⟩ t
    simpa only [Finset.coe_image] using hch
  refine ⟨{
    toFun := fun p ↦ ⟨AffineMap.lineMap (f₀ p.2 : Q →₀ ℝ) (f₁ p.2 : Q →₀ ℝ) (p.1 : ℝ),
      hmem p.2 p.1⟩
    continuous_toFun := by
      apply continuous_prod_iff_faceInclusion.mpr
      intro ρ
      have hρ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp ρ.property
      obtain ⟨σ, _, hmax⟩ := hρ.2.exists_isGreatest ρ.val.finite_toSet hρ.1
      let g : unitInterval × StandardSimplex ρ.val → StandardSimplex σ.val := fun p ↦
        ⟨AffineMap.lineMap (f₀ (faceInclusion _ ρ p.2) : Q →₀ ℝ)
          (f₁ (faceInclusion _ ρ p.2) : Q →₀ ℝ) (p.1 : ℝ), by
            simpa only [Finset.coe_image] using hmem_face ρ σ hmax p.2 p.1⟩
      have hg : Continuous g := by
        apply continuous_induced_rng.mpr
        apply continuous_pi
        intro q
        have hc₀ : Continuous fun x : StandardSimplex ρ.val ↦ (f₀ (faceInclusion _ ρ x)).val q :=
          ((continuous_apply q).comp (continuous_realization_coe B)).comp
            (f₀.continuous.comp (continuous_faceInclusion _ ρ))
        have hc₁ : Continuous fun x : StandardSimplex ρ.val ↦ (f₁ (faceInclusion _ ρ x)).val q :=
          ((continuous_apply q).comp (continuous_realization_coe B)).comp
            (f₁.continuous.comp (continuous_faceInclusion _ ρ))
        have ht : Continuous fun p : unitInterval × StandardSimplex ρ.val ↦ (p.1 : ℝ) :=
          continuous_subtypeVal.comp continuous_fst
        have hlin : Continuous fun p : unitInterval × StandardSimplex ρ.val ↦
            (1 - (p.1 : ℝ)) * (f₀ (faceInclusion _ ρ p.2)).val q +
              (p.1 : ℝ) * (f₁ (faceInclusion _ ρ p.2)).val q :=
          ((continuous_const.sub ht).mul (hc₀.comp continuous_snd)).add
            (ht.mul (hc₁.comp continuous_snd))
        simpa only [Function.comp_def, g, AffineMap.lineMap_apply_module, add_apply,
          smul_apply, smul_eq_mul] using hlin
      exact ((continuous_faceInclusion B σ).comp hg).congr fun p ↦
        Subtype.ext (faceInclusion_val B σ (g p))
    map_zero_left := fun z ↦
      Subtype.ext (AffineMap.lineMap_apply_zero (f₀ z : Q →₀ ℝ) (f₁ z : Q →₀ ℝ))
    map_one_left := fun z ↦
      Subtype.ext (AffineMap.lineMap_apply_one (f₀ z : Q →₀ ℝ) (f₁ z : Q →₀ ℝ))
  }⟩

variable (Q) in
/-- Nerve-level formulation: transporting `|nerveMap maxOrderHom|` across
`toTopOrderComplexHomeomorph` yields a map homotopic to the barycentric subdivision homeomorphism
of `orderComplex Q`. -/
theorem homotopic_nerveMap_maxOrderHom_barycentricSubdivision :
    ContinuousMap.Homotopic
      ((ContinuousMap.ofClass (toTopOrderComplexHomeomorph Q)).comp
        ((SSet.toTop.map (nerveMap (maxOrderHom Q).monotone.functor)).hom.comp
          (ContinuousMap.ofClass (toTopOrderComplexHomeomorph
            (Face (TauCeti.AbstractSimplicialComplex.orderComplex Q))).symm)))
      (ContinuousMap.ofClass (barycentricSubdivisionRealizationHomeomorph
        (TauCeti.AbstractSimplicialComplex.orderComplex Q))) := by
  classical
  have hEq :
      ((ContinuousMap.ofClass (toTopOrderComplexHomeomorph Q)).comp
        ((SSet.toTop.map (nerveMap (maxOrderHom Q).monotone.functor)).hom.comp
          (ContinuousMap.ofClass (toTopOrderComplexHomeomorph
            (Face (TauCeti.AbstractSimplicialComplex.orderComplex Q))).symm))) =
        (TauCeti.AbstractSimplicialComplex.orderComplexMap (maxOrderHom Q)).realizationMap := by
    refine ContinuousMap.ext fun z ↦ ?_
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass]
    rw [toTopOrderComplexHomeomorph_naturality (maxOrderHom Q), Homeomorph.apply_symm_apply]
  rw [hEq]
  exact homotopic_orderComplexMap_maxOrderHom_barycentricSubdivision Q

end MaxOrderHomBarycentric

end CategoryTheory.nerve

namespace AbstractSimplicialComplex

section SimplicialApproximation

/-- **Simplicial Approximation Theorem (via edgewise subdivision).**
Every continuous map `f : |A| → |B|` between geometric realizations of finite abstract simplicial
complexes admits a positive integer `m` and a simplicial map `φ : A.edgewiseSubdivision m → B`
whose realization is homotopic to `f` composed with the canonical edgewise subdivision
homeomorphism `|A.edgewiseSubdivision m| ≃ₜ |A|`. -/
theorem exists_edgewise_simplicial_approximation
    {α : Type u} {β : Type v} [LinearOrder α] [Finite α] [Finite β] [DecidableEq β]
    (A : AbstractSimplicialComplex α) (B : AbstractSimplicialComplex β)
    (f : C(Realization A, Realization B)) :
    ∃ (m : ℕ) (hm : 0 < m)
      (φ : PreAbstractSimplicialComplex.SimplicialMap
        (A.edgewiseSubdivision m).toPreAbstractSimplicialComplex
        B.toPreAbstractSimplicialComplex),
      ContinuousMap.Homotopic
        φ.realizationMap
        (f.comp (ContinuousMap.ofClass (edgewiseSubdivisionRealizationHomeomorph A hm.ne'))) := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hfinA : A.faces.Finite := Set.toFinite A.faces
  have hfinB : B.faces.Finite := Set.toFinite B.faces
  let eA := A.realizationHomeomorphRange hfinA
  have _ : CompactSpace (Set.range fun x : Realization A ↦ (x.val : α → ℝ)) := eA.compactSpace
  -- Pull the open star cover of `|B|` back to the compact metric coordinate model of `|A|`.
  let U : β → Set (Set.range fun x : Realization A ↦ (x.val : α → ℝ)) :=
    fun w ↦ (f ∘ eA.symm) ⁻¹' B.openStarRealization w
  have hUopen : ∀ w, IsOpen (U w) := fun w ↦
    (B.isOpen_openStarRealization w).preimage (f.continuous.comp eA.symm.continuous)
  have hUcov : (Set.univ : Set (Set.range fun x : Realization A ↦ (x.val : α → ℝ))) ⊆ ⋃ w, U w := by
    intro p _
    obtain ⟨w, hw⟩ := B.exists_mem_openStarRealization (f (eA.symm p))
    exact Set.mem_iUnion.mpr ⟨w, hw⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hUopen hUcov
  obtain ⟨m, hmδ⟩ := exists_nat_gt δ⁻¹
  have hm : 0 < m := by
    have : (0 : ℝ) < m := (inv_pos.mpr hδ).trans hmδ
    exact_mod_cast this
  have hm_inv : (m : ℝ)⁻¹ < δ := inv_lt_of_inv_lt₀ hδ hmδ
  let h := edgewiseSubdivisionRealizationHomeomorph A hm.ne'
  -- For each vertex `u` of `A.edgewiseSubdivision m`, pick `φFun u` whose open star contains the
  -- `δ`-ball around `h (vertex _ u)`.
  have hchoose (u : A.EdgewiseVertex m) :
      ∃ w : β, Metric.ball (eA (h (vertex _ u))) δ ⊆ U w :=
    hleb (eA (h (vertex _ u))) (Set.mem_univ _)
  choose φFun hφFun using hchoose
  -- Any point in the open star of `u` maps under `h` within sup-norm distance `1 / m < δ` of
  -- `edgewisePoint u.1`.
  have hstar_ball (u : A.EdgewiseVertex m) (x : Realization (A.edgewiseSubdivision m))
      (hx : x ∈ (A.edgewiseSubdivision m).openStarRealization u) :
      eA (h x) ∈ Metric.ball (eA (h (vertex _ u))) δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm,
      coe_realizationHomeomorphRange_apply, coe_realizationHomeomorphRange_apply]
    refine lt_of_le_of_lt ?_ hm_inv
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a ↦ ?_
    have hu : u ∈ x.val.support :=
      ((A.edgewiseSubdivision m).mem_openStarRealization_iff_mem_support).mp hx
    have hρ : x.val.support ∈ A.edgewiseSubdivision m := support_mem _ x
    have hsum1 : ∑ v ∈ x.val.support, x.val v = 1 := by
      simpa [Finsupp.sum] using Realization.sum_eq_one _ x
    have hcoord : (h x).val a = ∑ v ∈ x.val.support, x.val v * edgewisePoint v.val a := by
      rw [edgewiseSubdivisionRealizationHomeomorph_apply, edgewiseSubdivisionRealizationMap_val,
        Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
      simp only [smul_apply, smul_eq_mul]
    have hvert : (h (vertex _ u)).val a = edgewisePoint u.val a := by
      rw [edgewiseSubdivisionRealizationHomeomorph_apply, edgewiseSubdivisionRealizationMap_vertex]
    have hdiff :
        (∑ v ∈ x.val.support, x.val v * edgewisePoint v.val a) - edgewisePoint u.val a =
          ∑ v ∈ x.val.support, x.val v * (edgewisePoint v.val a - edgewisePoint u.val a) := by
      calc
        (∑ v ∈ x.val.support, x.val v * edgewisePoint v.val a) - edgewisePoint u.val a
          = (∑ v ∈ x.val.support, x.val v * edgewisePoint v.val a) -
              (∑ v ∈ x.val.support, x.val v) * edgewisePoint u.val a := by rw [hsum1, one_mul]
        _ = (∑ v ∈ x.val.support, x.val v * edgewisePoint v.val a) -
              ∑ v ∈ x.val.support, x.val v * edgewisePoint u.val a := by rw [Finset.sum_mul]
        _ = ∑ v ∈ x.val.support, x.val v * (edgewisePoint v.val a - edgewisePoint u.val a) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [Pi.sub_apply, hcoord, hvert, Real.norm_eq_abs, hdiff]
    calc
      |∑ v ∈ x.val.support, x.val v * (edgewisePoint v.val a - edgewisePoint u.val a)|
        ≤ ∑ v ∈ x.val.support, |x.val v * (edgewisePoint v.val a - edgewisePoint u.val a)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ x.val.support, x.val v * (m : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [abs_mul, abs_of_nonneg (Realization.nonneg _ x v)]
          refine mul_le_mul_of_nonneg_left ?_ (Realization.nonneg _ x v)
          have hpair :=
            PreAbstractSimplicialComplex.norm_edgewisePoint_sub_edgewisePoint_le
              (K := A.toPreAbstractSimplicialComplex) hρ hv hu Finset.univ
          have hle := norm_le_pi_norm
            ((fun i : (Finset.univ : Finset α) ↦ edgewisePoint v.val i) -
              fun i : (Finset.univ : Finset α) ↦ edgewisePoint u.val i)
            ⟨a, Finset.mem_univ a⟩
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using hle.trans hpair
      _ = (m : ℝ)⁻¹ := by rw [← Finset.sum_mul, hsum1, one_mul]
  -- Star condition: `u ∈ x.1.support` implies `φFun u ∈ (f (h x)).1.support`.
  have hstar (u : A.EdgewiseVertex m) (x : Realization (A.edgewiseSubdivision m))
      (hu : u ∈ x.val.support) : φFun u ∈ (f (h x)).val.support := by
    have hmem : eA (h x) ∈ U (φFun u) :=
      hφFun u (hstar_ball u x
        (((A.edgewiseSubdivision m).mem_openStarRealization_iff_mem_support).mpr hu))
    have hmem' : f (h x) ∈ B.openStarRealization (φFun u) := by
      simpa only [U, Set.mem_preimage, Function.comp_apply, Homeomorph.symm_apply_apply] using hmem
    exact (B.mem_openStarRealization_iff_mem_support).mp hmem'
  -- Build the simplicial map `φ`.
  let φ : PreAbstractSimplicialComplex.SimplicialMap
      (A.edgewiseSubdivision m).toPreAbstractSimplicialComplex
      B.toPreAbstractSimplicialComplex :=
    { toFun := φFun
      map_face' := by
        intro ρ hρ
        rw [mem_toPreAbstractSimplicialComplex] at hρ ⊢
        have hρne : ρ.Nonempty := (PreAbstractSimplicialComplex.mem_edgewiseSubdivision_iff.mp hρ).1
        let b : Realization (A.edgewiseSubdivision m) :=
          faceInclusion _ ⟨ρ, hρ⟩ ⟨faceBarycenter _ ⟨ρ, hρ⟩, faceBarycenter_mem _ ⟨ρ, hρ⟩⟩
        have hsub : ρ.image φFun ⊆ (f (h b)).val.support := by
          intro w hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          refine hstar u b ?_
          rw [Finsupp.mem_support_iff, faceInclusion_val, faceBarycenter_apply]
          simp only [hu, ↓reduceIte]
          exact inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hρne).ne')
        exact (B.isRelLowerSet_faces (support_mem B (f (h b)))).2 hsub (hρne.image φFun) }
  refine ⟨m, hm, φ, ?_⟩
  -- Straight-line homotopy in `|B|` between `φ.realizationMap` and `f ∘ h`.
  have hline_mem (x : Realization (A.edgewiseSubdivision m)) (t : unitInterval) :
      AffineMap.lineMap (φ.realizationMap x : β →₀ ℝ) (f (h x) : β →₀ ℝ) (t : ℝ) ∈
        (standardGeometricComplex B).space := by
    rw [mem_realization_iff]
    refine ⟨(f (h x)).val.support, support_mem B (f (h x)), ?_⟩
    have hch : AffineMap.lineMap (φ.realizationMap x : β →₀ ℝ) (f (h x) : β →₀ ℝ) (t : ℝ) ∈
        convexHull ℝ ((fun v : β ↦ Finsupp.single v (1 : ℝ)) '' ((f (h x)).val.support : Set β))
          := by
      refine (convex_convexHull ℝ _).lineMap_mem ?_ ?_ t.property
      · rw [mem_standardSimplex_iff]
        refine ⟨Realization.nonneg B _, Realization.sum_eq_one B _, ?_⟩
        intro w hw
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val] at hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
        exact hstar u x hu
      · simpa only [carrier_val, Finset.coe_image] using mem_convexHull_carrier B (f (h x))
    simpa only [Finset.coe_image] using hch
  refine ⟨{
    toFun := fun p ↦
      ⟨AffineMap.lineMap (φ.realizationMap p.2 : β →₀ ℝ) (f (h p.2) : β →₀ ℝ) (p.1 : ℝ),
        hline_mem p.2 p.1⟩
    continuous_toFun := by
      refine (B.isClosedEmbedding_realization_coe hfinB).isEmbedding.continuous_iff.mpr ?_
      refine continuous_pi fun b ↦ ?_
      have hc₀ : Continuous fun x ↦ (φ.realizationMap x).val b :=
        ((continuous_apply b).comp (continuous_realization_coe B)).comp φ.realizationMap.continuous
      have hc₁ : Continuous fun x ↦ (f (h x)).val b :=
        ((continuous_apply b).comp (continuous_realization_coe B)).comp
          (f.continuous.comp h.continuous)
      have ht : Continuous fun p : unitInterval × Realization (A.edgewiseSubdivision m) ↦
          (p.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
      have hlin : Continuous fun p : unitInterval × Realization (A.edgewiseSubdivision m) ↦
          (1 - (p.1 : ℝ)) * (φ.realizationMap p.2).val b + (p.1 : ℝ) * (f (h p.2)).val b :=
        ((continuous_const.sub ht).mul (hc₀.comp continuous_snd)).add
          (ht.mul (hc₁.comp continuous_snd))
      simpa only [Function.comp_def, AffineMap.lineMap_apply_module, add_apply,
        smul_apply, smul_eq_mul] using hlin
    map_zero_left := fun x ↦ Subtype.ext (by simp)
    map_one_left := fun x ↦ Subtype.ext (by simp [h])
  }⟩

end SimplicialApproximation

end AbstractSimplicialComplex
