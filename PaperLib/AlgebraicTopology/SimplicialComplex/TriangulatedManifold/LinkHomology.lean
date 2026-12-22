module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
public import PaperLib.Topology.Manifold.HomologyManifold.Basic

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Order.Interval.Set.IsoIoo
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.HomotopyEquiv
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.AlgebraicTopology.Singular.ProdThomPair

/-!
# Face-Link Homology and Combinatorial Link Euler Characteristics of Triangulated Manifolds

Local homology desuspension across Cartesian products with $\mathbb{R}$, general-coefficient local
homology manifold points, radial product decompositions of punctured open vertex stars, and the
Lefschetz--Galewski--Stern face-link homology theorem under standard Lean axioms: in any finite
simplicial triangulation of a topological $d$-manifold (or homology $d$-manifold), the underlying
complex is pure of dimension $d$, every proper $n$-face link has the reduced and ordinary singular
homology of $S^{d - n - 1}$, and every $n$-face link has combinatorial Euler characteristic
$1 - (-1)^{d + n}$.

## Main definitions

- `PaperLib.TopologicalSpace.IsLocalHomologyManifoldAt`: `R`-coefficient local homology
  `d`-manifold point predicate (`H_d(X, X \ {x}; R) ≅ R` and `H_k(X, X \ {x}; R) = 0` for
  `k ≠ d`).
- `PaperLib.PreAbstractSimplicialComplex.activeComplexMapRealizationHomeomorph`: homeomorphism
  between realizations of active-vertex complexes induced by an injective vertex map.
- `PaperLib.AbstractSimplicialComplex.puncturedOpenStarHomeomorph`: radial homeomorphism
  `st°_|K|(v) \ {v} ≃ₜ L_v × (0, 1)` on punctured open vertex stars.
- `PaperLib.AbstractSimplicialComplex.geometricLinkHomeomorphActiveComplex`: homeomorphism between
  the geometric vertex link `K.geometricLink v` and `|(link K {v}).activeComplex|`.
- `PaperLib.AbstractSimplicialComplex.puncturedOpenStarHomeomorphLinkProdReal`: radial product
  decomposition `st°_|K|(v) \ {v} ≃ₜ |(link K {v}).activeComplex| × ℝ`.

## Main results

- `PaperLib.TopologicalSpace.isZero_localHomology_prod_real_zero`,
  `PaperLib.TopologicalSpace.localHomologyProdRealSuccIso`,
  `PaperLib.TopologicalSpace.not_isHomologyInteriorPoint_prod_real_zero`,
  `PaperLib.TopologicalSpace.isHomologyInteriorPoint_prod_real_iff`: local homology desuspension
  across `Y × ℝ` via relative Mayer--Vietoris on half-rays.
- `PaperLib.TopologicalSpace.isLocalHomologyManifoldAt_def`,
  `PaperLib.TopologicalSpace.isLocalHomologyManifoldAt_iff`,
  `PaperLib.TopologicalSpace.IsLocalHomologyManifoldAt.eq_of_not_isZero`,
  `PaperLib.Topology.IsOpenEmbedding.isLocalHomologyManifoldAt_iff`,
  `PaperLib.Homeomorph.isLocalHomologyManifoldAt_iff`,
  `PaperLib.TopologicalSpace.not_isLocalHomologyManifoldAt_prod_real_zero`,
  `PaperLib.TopologicalSpace.isLocalHomologyManifoldAt_prod_real_iff`,
  `PaperLib.TopologicalSpace.isLocalHomologyManifoldAt_ulift_int_iff`,
  `PaperLib.TopologicalSpace.isLocalHomologyManifoldAt_of_openPartialHomeomorph`,
  `PaperLib.TopologicalSpace.isLocalHomologyManifoldAt_of_chartedSpace`,
  `PaperLib.TopologicalSpace.isLocalHomologyManifoldAt_realization_of_homeomorph_chartedSpace`:
  invariance, desuspension, integral specialization, and chart properties of
  `IsLocalHomologyManifoldAt`.
- `PaperLib.PreAbstractSimplicialComplex.finite_faces_activeComplex`,
  `PaperLib.PreAbstractSimplicialComplex.eulerChar_activeComplex`,
  `PaperLib.AbstractSimplicialComplex.finite_vertices_of_finite_faces`,
  `PaperLib.AbstractSimplicialComplex.contractibleSpace_openStarRealization`: finiteness and Euler
  preservation for active-vertex complexes and contractibility of open vertex stars.
- `PaperLib.AbstractSimplicialComplex.localHomologyVertexSuccIsoReducedLink`,
  `PaperLib.AbstractSimplicialComplex.link_singleton_eq_bot_of_isLocalHomologyManifoldAt_zero`,
  `PaperLib.AbstractSimplicialComplex.link_singleton_ne_bot_of_isLocalHomologyManifoldAt_succ`,
  `PaperLib.AbstractSimplicialComplex.isLocalHomologyManifoldAt_link_singleton_of_succ`,
  `PaperLib.AbstractSimplicialComplex.reducedSingularHomologyVertexLinkIsoSphere`,
  `PaperLib.AbstractSimplicialComplex.singularHomologyVertexLinkIsoSphere`: vertex-link local
  homology inheritance and sphere homology.
- `PaperLib.AbstractSimplicialComplex.isPure_of_isLocalHomologyManifoldAt`,
  `PaperLib.AbstractSimplicialComplex.card_le_of_isLocalHomologyManifoldAt`,
  `PaperLib.AbstractSimplicialComplex.link_ne_bot_of_isLocalHomologyManifoldAt`,
  `PaperLib.AbstractSimplicialComplex.isLocalHomologyManifoldAt_link_of_lt`,
  `PaperLib.AbstractSimplicialComplex.reducedSingularHomologyLinkIsoSphere`,
  `PaperLib.AbstractSimplicialComplex.singularHomologyLinkIsoSphere`,
  `PaperLib.AbstractSimplicialComplex.isPure_of_homeomorph_chartedSpace`,
  `PaperLib.AbstractSimplicialComplex.reducedSingularHomologyLinkIsoSphereOfChartedSpace`,
  `PaperLib.AbstractSimplicialComplex.singularHomologyLinkIsoSphereOfChartedSpace`,
  `PaperLib.AbstractSimplicialComplex.eulerChar_link_of_homeomorph_chartedSpace`,
  `PaperLib.AbstractSimplicialComplex.isPure_of_homeomorph_isHomologyManifold`,
  `PaperLib.AbstractSimplicialComplex.reducedSingularHomologyLinkIsoSphereOfIsHomologyManifold`,
  `PaperLib.AbstractSimplicialComplex.singularHomologyLinkIsoSphereOfIsHomologyManifold`: the
  Galewski--Stern face-link homology theorem, purity, and exact link Euler characteristics for
  triangulated topological and homology manifolds.
- `PaperLib.AbstractSimplicialComplex.eulerChar_link_standardSuccSimplexBoundary`,
  `PaperLib.AbstractSimplicialComplex.not_exists_homeomorph_chartedSpace_top_fin_succ`:
  boundary-simplex link Euler characteristic and non-triangulability of a closed simplex of
  dimension `≥ 1`.

## References

* [J. R. Munkres, *Elements of Algebraic Topology*][munkres2018] (2018), CRC Press,
  doi:10.1201/9780429493911.
* [D. E. Galewski and R. J. Stern, *Classification of Simplicial Triangulations of Topological
  Manifolds*][galewski-stern1980] (1980), *Annals of Mathematics*, doi:10.2307/1971215.
* Alexey V. Gavrilov, *The Euler characteristic of a triangulated manifold in terms of
  even-dimensional faces*, arXiv:2510.23623 (2025) (source licensed under CC BY 4.0).

## Tags

simplicial complex, triangulated manifold, local homology, homology manifold, vertex link,
Galewski-Stern theorem, Euler characteristic
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology
open scoped ContinuousMap

universe w v u

private lemma not_isZero_ulift_int : ¬ IsZero (ModuleCat.of ℤ (ULift.{w} ℤ)) :=
  fun hz ↦ zero_ne_one (congrArg ULift.down
    ((ModuleCat.subsingleton_of_isZero hz).elim (ULift.up (0 : ℤ)) (ULift.up 1)))

/-! ### 1. Local homology desuspension across `× ℝ` -/

section ProdRealAndLocalHomology

open TauCeti TopologicalSpace

namespace PaperLib.TopologicalSpace

section ProdReal

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {Y : Type w} [TopologicalSpace Y]

private lemma isZero_singularHomology_compl_singleton_prod_half (y : Y) {S : Set ℝ} {c : ℝ}
    (hc : c ∉ S) (hseg : ∀ (t : unitInterval) {s : ℝ}, s ∉ S → (1 - (t : ℝ)) * s + (t : ℝ) * c ∉ S)
    (n : ℕ) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (Y × ℝ)) ({y} ×ˢ S)ᶜ).singularHomology R n) := by
  let W : Set (TopCat.of (Y × ℝ)) := ({y} ×ˢ S)ᶜ
  let P := TopPair.ofSubset W
  have hmem (p : Y × ℝ) : (p.1, c) ∈ W := fun h ↦ hc h.2
  let f₀ : TopCat.of (Y × ℝ) ⟶ TopCat.of (Y × ℝ) := TopCat.ofHom ⟨fun p ↦ (p.1, c), by fun_prop⟩
  let H : (TopCat.Hom.hom (𝟙 (TopCat.of (Y × ℝ)))).Homotopy f₀.hom :=
    { toFun q := (q.2.1, (1 - (q.1 : ℝ)) * q.2.2 + (q.1 : ℝ) * c)
      continuous_toFun := by fun_prop
      map_zero_left _ := by simp
      map_one_left _ := by simp [f₀] }
  have hHW (τ : unitInterval) (p : TopCat.of (Y × ℝ)) (hp : p ∈ W) : H (τ, p) ∈ W := fun h ↦
    hp ⟨h.1, by_contra fun hs ↦ hseg τ hs h.2⟩
  let g : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun p ↦ ⟨(p.1, c), hmem p⟩, by fun_prop⟩
  refine TopPair.isZero_singularHomology_of_homotopy
    (f := TopPair.ofSubsetMap f₀ fun p _ ↦ hmem p) ?_ g ?_ R n
  · rw [← TopPair.ofSubsetMap_id (B := W) fun _ hx ↦ hx]
    exact TopPair.ofSubsetHomotopy H hHW
  · ext p
    exact (TopPair.ofSubsetMap_fst_apply _ _ p).symm

private lemma isZero_singularHomology_compl_singleton_prod_Iic (y : Y) (n : ℕ) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (Y × ℝ))
      ({y} ×ˢ Set.Iic (0 : ℝ))ᶜ).singularHomology R n) :=
  isZero_singularHomology_compl_singleton_prod_half R y (c := 1)
    (fun h ↦ by linarith [Set.mem_Iic.mp h])
    (fun t {s} hs hle ↦ by
      have hspos : 0 < s := not_le.mp hs
      have h1 := Set.mem_Iic.mp hle
      have ha := mul_le_mul_of_nonneg_left (min_le_left s 1) (unitInterval.one_sub_nonneg t)
      have hb := mul_le_mul_of_nonneg_left (min_le_right s 1) t.property.1
      have hsum : (1 - (t : ℝ)) * min s 1 + (t : ℝ) * min s 1 = min s 1 := by ring
      linarith [lt_min hspos zero_lt_one, ha, hb, hsum, h1]) n

private lemma isZero_singularHomology_compl_singleton_prod_Ici (y : Y) (n : ℕ) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (Y × ℝ))
      ({y} ×ˢ Set.Ici (0 : ℝ))ᶜ).singularHomology R n) :=
  isZero_singularHomology_compl_singleton_prod_half R y (c := -1)
    (fun h ↦ by linarith [Set.mem_Ici.mp h])
    (fun t {s} hs hge ↦ by
      have hsneg : s < 0 := not_le.mp hs
      have h1 := Set.mem_Ici.mp hge
      have ha := mul_le_mul_of_nonneg_left (le_max_left s (-1)) (unitInterval.one_sub_nonneg t)
      have hb := mul_le_mul_of_nonneg_left (le_max_right s (-1)) t.property.1
      have hsum : (1 - (t : ℝ)) * max s (-1) + (t : ℝ) * max s (-1) = max s (-1) := by ring
      linarith [max_lt hsneg (by norm_num : (-1 : ℝ) < 0), ha, hb, hsum, h1]) n

private lemma isZero_biprod_compl_singleton_prod_rays (y : Y) (n : ℕ) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (Y × ℝ)) ({y} ×ˢ Set.Iic (0 : ℝ))ᶜ).singularHomology
        R n ⊞
      (TopPair.ofSubset (X := TopCat.of (Y × ℝ)) ({y} ×ˢ Set.Ici (0 : ℝ))ᶜ).singularHomology R n) :=
  (biprod_isZero_iff _ _).mpr ⟨isZero_singularHomology_compl_singleton_prod_Iic R y n,
    isZero_singularHomology_compl_singleton_prod_Ici R y n⟩

private def complSingletonProdRealPairIso (y : Y) (k : ℕ) :
    (TopPair.ofSubset (X := TopCat.of (Y × ℝ))
      (({y}ᶜ : Set Y) ×ˢ (Set.univ : Set ℝ))).singularHomology R k ≅
      localHomology R ({y} : Set Y) k := by
  let U : Set (TopCat.of (Y × ℝ)) := ({y}ᶜ : Set Y) ×ˢ (Set.univ : Set ℝ)
  let π : TopCat.of (Y × ℝ) ⟶ TopCat.of Y := TopCat.ofHom ContinuousMap.fst
  have hπ : Set.MapsTo π U ({y}ᶜ : Set (TopCat.of Y)) := fun p hp ↦ hp.1
  let f := TopPair.ofSubsetMap π hπ
  have hfst (m : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) R m) := by
    have h := ((ContinuousMap.HomotopyEquiv.prodContractible Y ℝ).singularHomologyIso R m).isIso_hom
    rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
      ContinuousMap.HomotopyEquiv.prodContractible_toFun,
      TauCeti.singularHomologyFunctor_obj_map] at h
    dsimp only [f]
    erw [TopPair.ofSubsetMap_fst]
    exact h
  let eSndHomeo : ↥U ≃ₜ ↥({y}ᶜ : Set Y) × ℝ :=
    { toFun := fun p ↦ (⟨p.val.1, p.property.1⟩, p.val.2)
      invFun := fun q ↦ ⟨(q.1.val, q.2), ⟨q.1.property, trivial⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eSnd : ↥U ≃ₕ ↥({y}ᶜ : Set Y) :=
    eSndHomeo.toHomotopyEquiv.trans (ContinuousMap.HomotopyEquiv.prodContractible ↥({y}ᶜ : Set Y) ℝ)
  have hsnd_eq : TopPair.Hom.snd f = TopCat.ofHom eSnd.toFun := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p : ↥U ↦ Subtype.ext ?_)
    have h1 : (TopPair.Hom.snd f p).val = π p.val := TopPair.ofSubsetMap_snd_apply π hπ p
    have h2 : (eSnd.toFun p).val = p.val.1 := by
      change ((ContinuousMap.HomotopyEquiv.prodContractible ↥({y}ᶜ : Set Y) ℝ) (eSndHomeo p)).val =
        p.val.1
      simp [eSndHomeo]
    exact h1.trans h2.symm
  have hsnd (m : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) R m) := by
    have h := (eSnd.singularHomologyIso R m).isIso_hom
    rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
      TauCeti.singularHomologyFunctor_obj_map] at h
    rw [hsnd_eq]
    exact h
  have : IsIso (TopPair.singularHomologyMap f R k) :=
    TopPair.isIso_singularHomologyMap_of_isIso R f k (hfst k) (hsnd k)
      (fun m _ ↦ hfst m) (fun m _ ↦ hsnd m)
  exact asIso (TopPair.singularHomologyMap f R k)

variable [T1Space Y]

private lemma isOpen_compl_singleton_prod_Iic (y : Y) :
    IsOpen (({y} ×ˢ Set.Iic (0 : ℝ))ᶜ : Set (TopCat.of (Y × ℝ))) :=
  (isClosed_singleton.prod isClosed_Iic).isOpen_compl

private lemma isOpen_compl_singleton_prod_Ici (y : Y) :
    IsOpen (({y} ×ˢ Set.Ici (0 : ℝ))ᶜ : Set (TopCat.of (Y × ℝ))) :=
  (isClosed_singleton.prod isClosed_Ici).isOpen_compl

private def prodRealOriginUnionIso (y : Y) :
    TopPair.ofSubset (X := TopCat.of (Y × ℝ)) ({(y, (0 : ℝ))} : Set (Y × ℝ))ᶜ ≅
      TopPair.ofSubset (X := TopCat.of (Y × ℝ))
        (({y} ×ˢ Set.Iic (0 : ℝ))ᶜ ∪ ({y} ×ˢ Set.Ici (0 : ℝ))ᶜ) :=
  TopPair.ofSubsetIso (Homeomorph.refl _) fun p ↦ by
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_prod,
      Set.mem_Iic, Set.mem_Ici, Prod.ext_iff, le_antisymm_iff]
    tauto

private def prodRealOriginInterIso (y : Y) :
    TopPair.ofSubset (X := TopCat.of (Y × ℝ))
        (({y} ×ˢ Set.Iic (0 : ℝ))ᶜ ∩ ({y} ×ˢ Set.Ici (0 : ℝ))ᶜ) ≅
      TopPair.ofSubset (X := TopCat.of (Y × ℝ)) (({y}ᶜ : Set Y) ×ˢ (Set.univ : Set ℝ)) :=
  TopPair.ofSubsetIso (Homeomorph.refl _) fun p ↦ by
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_Iic, Set.mem_Ici, Set.mem_univ, and_true]
    exact ⟨fun ⟨h1, h2⟩ hy ↦ (le_total p.2 0).elim (fun h ↦ h1 ⟨hy, h⟩) (fun h ↦ h2 ⟨hy, h⟩),
      fun hy ↦ ⟨fun h ↦ hy h.1, fun h ↦ hy h.1⟩⟩

/-- Degree-zero singular local homology of `Y × ℝ` at `(y, 0)` vanishes for any `T₁` space `Y`. -/
theorem isZero_localHomology_prod_real_zero (y : Y) :
    IsZero (localHomology R ({(y, (0 : ℝ))} : Set (Y × ℝ)) 0) := by
  let _ := isOpen_compl_singleton_prod_Iic y
  have := TopCat.epi_relativeMayerVietorisFromBiprod_zero R (X := TopCat.of (Y × ℝ))
    (U := ({y} ×ˢ Set.Iic (0 : ℝ))ᶜ) (V := ({y} ×ˢ Set.Ici (0 : ℝ))ᶜ)
  exact ((isZero_biprod_compl_singleton_prod_rays R y 0).of_epi
    (TopCat.relativeMayerVietorisFromBiprod R _ _ 0)).of_iso
      (asIso (TopPair.singularHomologyMap (prodRealOriginUnionIso y).hom R 0))

/-- Relative Mayer--Vietoris desuspension isomorphism
`H_{k + 1}(Y × ℝ, (Y × ℝ) \ {(y, 0)}; R) ≅ H_k(Y, Y \ {y}; R)` for a `T₁` space `Y`. -/
def localHomologyProdRealSuccIso (y : Y) (k : ℕ) :
    localHomology R ({(y, (0 : ℝ))} : Set (Y × ℝ)) (k + 1) ≅ localHomology R ({y} : Set Y) k := by
  have := (TopCat.relativeMayerVietoris_exact₃ R (isOpen_compl_singleton_prod_Iic y)
    (isOpen_compl_singleton_prod_Ici y) (k + 1) k rfl).mono_g
      ((isZero_biprod_compl_singleton_prod_rays R y (k + 1)).eq_of_src _ _)
  have := (TopCat.relativeMayerVietoris_exact₁ R (isOpen_compl_singleton_prod_Iic y)
    (isOpen_compl_singleton_prod_Ici y) (k + 1) k rfl).epi_f
      ((isZero_biprod_compl_singleton_prod_rays R y k).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (TopCat.relativeMayerVietorisδ R
    (isOpen_compl_singleton_prod_Iic y) (isOpen_compl_singleton_prod_Ici y) (k + 1) k rfl)
  exact asIso (TopPair.singularHomologyMap (prodRealOriginUnionIso y).hom R (k + 1)) ≪≫
    asIso (TopCat.relativeMayerVietorisδ R (isOpen_compl_singleton_prod_Iic y)
      (isOpen_compl_singleton_prod_Ici y) (k + 1) k rfl) ≪≫
    asIso (TopPair.singularHomologyMap (prodRealOriginInterIso y).hom R k) ≪≫
    complSingletonProdRealPairIso R y k

end ProdReal

/-! ### 2. General-coefficient local-homology manifolds and punctured vertex stars -/

section LocalHomologyManifoldAt

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

/-- A point `x : X` is an `R`-coefficient *local homology `d`-manifold point* if
`H_d(X, X \ {x}; R) ≅ R` and `H_k(X, X \ {x}; R) = 0` for all `k ≠ d`. -/
@[expose]
def IsLocalHomologyManifoldAt (R : C) (d : ℕ) (X : Type w) [TopologicalSpace X] (x : X) : Prop :=
  Nonempty (localHomology R ({x} : Set X) d ≅ R) ∧
    ∀ k : ℕ, k ≠ d → IsZero (localHomology R ({x} : Set X) k)

theorem isLocalHomologyManifoldAt_def (R : C) (d : ℕ) (X : Type w) [TopologicalSpace X] (x : X) :
    IsLocalHomologyManifoldAt R d X x =
      (Nonempty (localHomology R ({x} : Set X) d ≅ R) ∧
        ∀ k : ℕ, k ≠ d → IsZero (localHomology R ({x} : Set X) k)) := rfl

@[grind =]
theorem isLocalHomologyManifoldAt_iff {R : C} {d : ℕ} {X : Type w} [TopologicalSpace X] {x : X} :
    IsLocalHomologyManifoldAt R d X x ↔
      Nonempty (localHomology R ({x} : Set X) d ≅ R) ∧
        ∀ k : ℕ, k ≠ d → IsZero (localHomology R ({x} : Set X) k) := Iff.rfl

/-- Uniqueness of local homology dimension when the coefficient object `R` is nonzero. -/
theorem IsLocalHomologyManifoldAt.eq_of_not_isZero {R : C} (hR : ¬ IsZero R) {d₁ d₂ : ℕ}
    {X : Type w} [TopologicalSpace X] {x : X}
    (h₁ : IsLocalHomologyManifoldAt R d₁ X x) (h₂ : IsLocalHomologyManifoldAt R d₂ X x) :
    d₁ = d₂ := by
  by_contra hne
  exact hR ((h₂.2 d₁ hne).of_iso h₁.1.some.symm)

end LocalHomologyManifoldAt

end PaperLib.TopologicalSpace

namespace PaperLib

section LocalHomologyInvariance

open PaperLib.TopologicalSpace

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

/-- Open embeddings into `T₁` spaces preserve and reflect `IsLocalHomologyManifoldAt`. -/
theorem Topology.IsOpenEmbedding.isLocalHomologyManifoldAt_iff {R : C} {d : ℕ}
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {j : X → Y}
    (hj : IsOpenEmbedding j) (x : X) :
    IsLocalHomologyManifoldAt R d X x ↔ IsLocalHomologyManifoldAt R d Y (j x) :=
  ⟨fun ⟨⟨iso⟩, hz⟩ ↦ ⟨⟨(localHomologyIsoOfIsOpenEmbedding R hj x d).symm ≪≫ iso⟩,
      fun k hk ↦ (hz k hk).of_iso (localHomologyIsoOfIsOpenEmbedding R hj x k).symm⟩,
    fun ⟨⟨iso⟩, hz⟩ ↦ ⟨⟨localHomologyIsoOfIsOpenEmbedding R hj x d ≪≫ iso⟩,
      fun k hk ↦ (hz k hk).of_iso (localHomologyIsoOfIsOpenEmbedding R hj x k)⟩⟩

/-- Homeomorphisms into `T₁` spaces preserve and reflect `IsLocalHomologyManifoldAt`. -/
theorem Homeomorph.isLocalHomologyManifoldAt_iff {R : C} {d : ℕ} {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] (e : X ≃ₜ Y) (x : X) :
    IsLocalHomologyManifoldAt R d X x ↔ IsLocalHomologyManifoldAt R d Y (e x) :=
  Topology.IsOpenEmbedding.isLocalHomologyManifoldAt_iff e.isOpenEmbedding x

end LocalHomologyInvariance

end PaperLib

namespace PaperLib.TopologicalSpace

section LocalHomologyManifoldAtCont

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

/-- For nonzero `R`, no point `(y, 0)` of `Y × ℝ` (`Y` a `T₁` space) is a `0`-dimensional local
homology manifold point. -/
theorem not_isLocalHomologyManifoldAt_prod_real_zero {R : C} (hR : ¬ IsZero R)
    {Y : Type w} [TopologicalSpace Y] [T1Space Y] (y : Y) :
    ¬ IsLocalHomologyManifoldAt R 0 (Y × ℝ) (y, (0 : ℝ)) :=
  fun h ↦ hR ((isZero_localHomology_prod_real_zero R y).of_iso h.1.some.symm)

/-- Desuspension equivalence for `IsLocalHomologyManifoldAt` across `Y × ℝ` at `(y, 0)`. -/
@[simp]
theorem isLocalHomologyManifoldAt_prod_real_iff (R : C) (d : ℕ) {Y : Type w}
    [TopologicalSpace Y] [T1Space Y] (y : Y) :
    IsLocalHomologyManifoldAt R (d + 1) (Y × ℝ) (y, (0 : ℝ)) ↔
      IsLocalHomologyManifoldAt R d Y y := by
  refine ⟨fun ⟨⟨iso⟩, hz⟩ ↦ ⟨⟨(localHomologyProdRealSuccIso R y d).symm ≪≫ iso⟩, fun k hk ↦
      (hz (k + 1) (Nat.add_right_cancel_iff.ne.mpr hk)).of_iso
        (localHomologyProdRealSuccIso R y k).symm⟩,
    fun ⟨⟨iso⟩, hz⟩ ↦ ⟨⟨localHomologyProdRealSuccIso R y d ≪≫ iso⟩, ?_⟩⟩
  rintro (_ | k) hk
  · exact isZero_localHomology_prod_real_zero R y
  · exact (hz k fun hkd ↦ hk (congrArg (· + 1) hkd)).of_iso (localHomologyProdRealSuccIso R y k)

/-- With `ULift ℤ` coefficients, `IsLocalHomologyManifoldAt` coincides with
`TopologicalSpace.IsHomologyInteriorPoint`. -/
@[simp]
theorem isLocalHomologyManifoldAt_ulift_int_iff {d : ℕ} {X : Type w} [TopologicalSpace X]
    {x : X} :
    IsLocalHomologyManifoldAt (ModuleCat.of ℤ (ULift.{w} ℤ)) d X x ↔
      IsHomologyInteriorPoint d X x := by
  rw [isLocalHomologyManifoldAt_iff, isHomologyInteriorPoint_iff]

/-- At any point in the source of an open partial homeomorphism to a `d`-dimensional real normed
space, `IsLocalHomologyManifoldAt R d` holds for every abelian coefficient object `R`. -/
theorem isLocalHomologyManifoldAt_of_openPartialHomeomorph (R : C) {d : ℕ} {M E : Type w}
    [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)
    (hdim : finrank ℝ E = d) : IsLocalHomologyManifoldAt R d M x :=
  ⟨⟨eqToIso (by rw [hdim]) ≪≫ singularHomologyComplSingletonFinrankIso R φ hx⟩,
    fun _ hk ↦ isZero_singularHomology_complSingleton_of_ne R φ hx hdim hk⟩

private noncomputable def euclideanSpaceUliftHomeomorph' (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (ULift.{w} (Fin d)) where
  toFun x := WithLp.toLp 2 fun i ↦ x.ofLp i.down
  invFun y := WithLp.toLp 2 fun i ↦ y.ofLp (ULift.up i)
  left_inv _ := by ext; rfl
  right_inv _ := by ext ⟨_⟩; rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_apply i.down).comp (PiLp.continuous_ofLp 2 _))
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_apply (ULift.up i)).comp (PiLp.continuous_ofLp 2 _))

/-- Every point of a `T₁` topological `d`-manifold without boundary satisfies
`IsLocalHomologyManifoldAt R d` for every abelian coefficient object `R`. -/
theorem isLocalHomologyManifoldAt_of_chartedSpace (R : C) (d : ℕ) (M : Type w)
    [TopologicalSpace M] [T1Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) :
    IsLocalHomologyManifoldAt R d M x :=
  isLocalHomologyManifoldAt_of_openPartialHomeomorph R
    ((chartAt (EuclideanSpace ℝ (Fin d)) x).transHomeomorph (euclideanSpaceUliftHomeomorph'.{w} d))
    (by simp) (finrank_euclideanSpace_ulift_fin.{w} d)

/-- If `Realization K` is homeomorphic to a charted `d`-manifold `M`, every point of
`Realization K` satisfies `IsLocalHomologyManifoldAt R d` (without assuming `T1Space M`). -/
theorem isLocalHomologyManifoldAt_realization_of_homeomorph_chartedSpace (R : C) {d : ℕ}
    {ι : Type w} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {K : AbstractSimplicialComplex ι} (e : AbstractSimplicialComplex.Realization K ≃ₜ M)
    (x : AbstractSimplicialComplex.Realization K) :
    IsLocalHomologyManifoldAt R d (AbstractSimplicialComplex.Realization K) x :=
  isLocalHomologyManifoldAt_of_openPartialHomeomorph R
    ((e.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin d)) (e x))).transHomeomorph
      (euclideanSpaceUliftHomeomorph'.{w} d))
    (by simp) (finrank_euclideanSpace_ulift_fin.{w} d)

end LocalHomologyManifoldAtCont

section ProdRealAndInterval

variable {Y : Type w} [TopologicalSpace Y] [T1Space Y]

/-- No point `(y, 0)` of `Y × ℝ` (`Y` a `T₁` space) is a `0`-dimensional homology interior point. -/
theorem not_isHomologyInteriorPoint_prod_real_zero (y : Y) :
    ¬ IsHomologyInteriorPoint 0 (Y × ℝ) (y, (0 : ℝ)) := by
  rw [← isLocalHomologyManifoldAt_ulift_int_iff]
  exact not_isLocalHomologyManifoldAt_prod_real_zero not_isZero_ulift_int y

/-- Desuspension equivalence for `IsHomologyInteriorPoint` across `Y × ℝ` at `(y, 0)`. -/
@[grind =]
theorem isHomologyInteriorPoint_prod_real_iff (d : ℕ) (y : Y) :
    IsHomologyInteriorPoint (d + 1) (Y × ℝ) (y, (0 : ℝ)) ↔ IsHomologyInteriorPoint d Y y := by
  rw [← isLocalHomologyManifoldAt_ulift_int_iff, ← isLocalHomologyManifoldAt_ulift_int_iff]
  exact isLocalHomologyManifoldAt_prod_real_iff (ModuleCat.of ℤ (ULift.{w} ℤ)) d y

end ProdRealAndInterval

end PaperLib.TopologicalSpace

end ProdRealAndLocalHomology

section ActiveComplexSection

open PreAbstractSimplicialComplex

namespace PaperLib.PreAbstractSimplicialComplex

section ActiveComplexExtras

/-- Restricting a finite-face precomplex to its active vertices preserves face finiteness. -/
theorem finite_faces_activeComplex {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) : (activeComplex K).faces.Finite :=
  hfin.preimage (Finset.map_injective
    (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K)).injOn

/-- The active-vertex complex of `K` has the same combinatorial Euler characteristic as `K`. -/
@[simp, grind =]
theorem eulerChar_activeComplex {ι : Type*} (K : PreAbstractSimplicialComplex ι) :
    (activeComplex K).eulerChar = K.eulerChar := by
  classical
  let p : ι → Prop := fun v ↦ ({v} : Finset ι) ∈ K
  let emb : {v : ι // p v} ↪ ι := Function.Embedding.subtype p
  have hsub {τ : Finset ι} (hτ : τ ∈ K) : (τ.subtype p).map emb = τ := by
    ext y
    simp only [emb, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
      Subtype.exists]
    exact ⟨fun ⟨a, _, ha, hay⟩ ↦ hay ▸ ha,
      fun hy ↦ ⟨y, singleton_mem_of_mem hτ hy, hy, rfl⟩⟩
  let eFace : TauCeti.SetLike.Face (activeComplex K).toPreAbstractSimplicialComplex ≃
      TauCeti.SetLike.Face K :=
    { toFun := fun σ ↦ ⟨σ.val.map emb, σ.property⟩
      invFun := fun τ ↦ ⟨τ.val.subtype p, by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_activeComplex_iff]
        exact (hsub τ.property).symm ▸ τ.property⟩
      left_inv := fun σ ↦ Subtype.ext (Finset.map_injective emb (hsub σ.property))
      right_inv := fun τ ↦ Subtype.ext (hsub τ.property) }
  rw [AbstractSimplicialComplex.eulerChar_def, eulerChar_def, eulerChar_def,
    ← finsum_comp_equiv eFace]
  exact finsum_congr fun σ ↦ by simp [eFace]

/-- An injective vertex map `f : α ↪ β` induces a homeomorphism between the realizations of the
active-vertex complexes of `P` and `P.map f`. -/
def activeComplexMapRealizationHomeomorph {α β : Type*} [DecidableEq β]
    (P : PreAbstractSimplicialComplex α) (f : α ↪ β) :
    AbstractSimplicialComplex.Realization (activeComplex P) ≃ₜ
      AbstractSimplicialComplex.Realization (activeComplex (P.map f)) := by
  let _ : DecidableEq α := Classical.decEq α
  let jα : {a : α // ({a} : Finset α) ∈ P} ↪ α := Function.Embedding.subtype _
  let jβ : {b : β // ({b} : Finset β) ∈ P.map f} ↪ β := Function.Embedding.subtype _
  have hmap : (activeComplex P).toPreAbstractSimplicialComplex.map (jα.trans f) = P.map f := by
    change (activeComplex P).toPreAbstractSimplicialComplex.map (f ∘ Subtype.val) = P.map f
    rw [← map_map, map_val_activeComplex]
  exact ((activeComplex P).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      (L := (⊤ : AbstractSimplicialComplex β)) (jα.trans f) hmap rfl (le_top (P.map f))).trans
    ((activeComplex (P.map f)).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      (L := (⊤ : AbstractSimplicialComplex β)) jβ (map_val_activeComplex (P.map f)) rfl
      (le_top (P.map f))).symm

end ActiveComplexExtras

end PaperLib.PreAbstractSimplicialComplex

end ActiveComplexSection

section TriangulatedManifoldLinks

open AbstractSimplicialComplex
open PaperLib.TopologicalSpace
open PaperLib.PreAbstractSimplicialComplex

namespace PaperLib.AbstractSimplicialComplex

section OpenStarAndLinkHomeomorph

/-- Any abstract simplicial complex with finitely many faces has a finite vertex type. -/
theorem finite_vertices_of_finite_faces {ι : Type*} {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) : Finite ι := by
  have : Finite K.faces := hfin.to_subtype
  exact Finite.of_injective (fun v : ι ↦ (⟨{v}, K.singleton_mem v⟩ : K.faces))
    fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h)

/-- Every open vertex star `K.openStarRealization v` is contractible. -/
theorem contractibleSpace_openStarRealization {ι : Type*} (K : AbstractSimplicialComplex ι)
    (v : ι) : ContractibleSpace (K.openStarRealization v) := by
  let _ : Unique (Realization (K.restrict ({v} : Set ι))) :=
    { default := vertex (K.restrict ({v} : Set ι)) ⟨v, rfl⟩
      uniq := fun x ↦ Realization.eq_vertex_of_support_eq (K.restrict ({v} : Set ι)) x <| by
        ext u
        have hu : u = ⟨v, rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp u.property)
        subst hu
        simp only [Finset.mem_singleton, iff_true]
        obtain ⟨w, hw⟩ := (K.restrict ({v} : Set ι)).isRelLowerSet_faces.prop_of_mem
          (support_mem _ x)
        have hw' : w = ⟨v, rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp w.property)
        exact hw' ▸ hw }
  let e : K.openStarRealization v ≃ₕ Realization (K.restrict ({v} : Set ι)) :=
    (Homeomorph.setCongr (K.openStarRealizationSet_singleton v).symm).toHomotopyEquiv.trans
      (K.openStarHomotopyEquiv ({v} : Set ι))
  exact e.contractibleSpace

/-- Instance registering contractibility of `K.openStarRealization v`. -/
local instance instContractibleSpaceOpenStarRealization {ι : Type*}
    (K : AbstractSimplicialComplex ι) (v : ι) : ContractibleSpace (K.openStarRealization v) :=
  contractibleSpace_openStarRealization K v

/-- Radial homeomorphism of a punctured open vertex star with `K.geometricLink v × (0, 1)` for a
complex with finitely many faces. -/
def puncturedOpenStarHomeomorph {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (v : ι) :
    ↥(K.openStarRealization v \ {vertex K v}) ≃ₜ K.geometricLink v × Set.Ioo (0 : ℝ) 1 := by
  have hInd : Topology.IsInducing (fun x : Realization K ↦ (x.val : ι → ℝ)) :=
    (K.isClosedEmbedding_realization_coe hfin).isInducing
  have hsub {x : Realization K} (hx : x ∈ K.openStarRealization v \ {vertex K v}) :
      x ∈ K.puncturedClosedStar v := by
    rw [K.puncturedClosedStar_eq_sdiff_vertex]
    exact ⟨K.openStarRealization_subset_closedStarRealization v hx.1, hx.2⟩
  have hnotv (z : K.puncturedClosedStar v) : z.val ∉ ({vertex K v} : Set (Realization K)) := by
    have hz : z.val ∈ K.closedStarRealization {v} \ {vertex K v} :=
      K.puncturedClosedStar_eq_sdiff_vertex v ▸ z.property
    exact hz.2
  let S₁ : Set (K.puncturedClosedStar v) := {z | 0 < z.val.val v}
  let S₂ : Set (K.geometricLink v × Set.Ico (0 : ℝ) 1) := {p | 0 < (p.2 : ℝ)}
  let e₁ : ↥(K.openStarRealization v \ {vertex K v}) ≃ₜ ↥S₁ :=
    { toFun := fun x ↦ ⟨⟨x.val, hsub x.property⟩, (K.mem_openStarRealization).mp x.property.1⟩
      invFun := fun z ↦ ⟨z.val.val, (K.mem_openStarRealization).mpr z.property, hnotv z.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₂ : ↥S₁ ≃ₜ ↥S₂ :=
    (K.puncturedClosedStarHomeomorph v hInd).subtype (q := (· ∈ S₂)) fun z ↦ by
      simp [S₁, S₂, K.puncturedClosedStarHomeomorph_apply]
  let e₃ : ↥S₂ ≃ₜ K.geometricLink v × Set.Ioo (0 : ℝ) 1 :=
    { toFun := fun p ↦ (p.val.1, ⟨p.val.2.val, p.property, p.val.2.property.2⟩)
      invFun := fun q ↦ ⟨(q.1, ⟨q.2.val, q.2.property.1.le, q.2.property.2⟩), q.2.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (e₁.trans e₂).trans e₃

/-- Homeomorphism between the geometric link `K.geometricLink v` and the realization of the
active-vertex complex of `link K {v}`. -/
def geometricLinkHomeomorphActiveComplex {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (v : ι) :
    K.geometricLink v ≃ₜ
      Realization (activeComplex
        (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v})) :=
  (Homeomorph.setCongr
    (s := K.geometricLink v)
    (t := {x : Realization K |
      x.val.support ∈ PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}})
    (Set.ext (K.mem_geometricLink_iff v))).trans
    ((activeComplex (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex
      {v})).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      (L := K) (Function.Embedding.subtype _)
      (map_val_activeComplex _) rfl
      PreAbstractSimplicialComplex.link_le).symm

/-- Radial homeomorphism of a punctured open vertex star with
`Realization (link K {v}).activeComplex × ℝ` for a finite-face complex `K`. -/
def puncturedOpenStarHomeomorphLinkProdReal {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) (v : ι) :
    ↥(K.openStarRealization v \ {vertex K v}) ≃ₜ
      Realization (activeComplex
        (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v})) × ℝ :=
  (puncturedOpenStarHomeomorph hfin v).trans
    ((geometricLinkHomeomorphActiveComplex K v).prodCongr
      (((Homeomorph.image (affineHomeomorph (2 : ℝ) (-1) (by norm_num)) (Set.Ioo 0 1)).trans
        (Homeomorph.setCongr
          (by rw [affineHomeomorph_image_Ioo _ _ _ _ (by norm_num)]; norm_num))).trans
        (orderIsoIooNegOneOne ℝ).toHomeomorph.symm))

end OpenStarAndLinkHomeomorph

section VertexLinkHomology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {ι : Type w} [DecidableEq ι] {K : AbstractSimplicialComplex ι}

private def openStarPuncturedSubtypeHomeomorph (K : AbstractSimplicialComplex ι) (v : ι) :
    ↥(({⟨vertex K v, by simp [mem_openStarRealization]⟩} : Set (K.openStarRealization v))ᶜ) ≃ₜ
      ↥(K.openStarRealization v \ {vertex K v}) where
  toFun z := ⟨z.val.val, z.val.property, fun h ↦ z.property (Subtype.ext h)⟩
  invFun w := ⟨⟨w.val, w.property.1⟩, fun h ↦ w.property.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Excision and connecting-morphism isomorphism
`H_{q + 1}(|K|, |K| \ {v}; R) ≅ H̃_q(|(link K {v}).activeComplex|; R)` at any vertex `v` of a
finite-face simplicial complex `K`. -/
def localHomologyVertexSuccIsoReducedLink (hfin : K.faces.Finite) (v : ι) (q : ℕ) :
    TauCeti.localHomology R ({vertex K v} : Set (Realization K)) (q + 1) ≅
      (TauCeti.reducedSingularHomologyFunctor R q).obj (TopCat.of (Realization (activeComplex
        (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v})))) := by
  let U := K.openStarRealization v
  let v₀ : ↥U := ⟨vertex K v, by simp [U, mem_openStarRealization]⟩
  have hj : IsOpenEmbedding (Subtype.val : ↥U → Realization K) :=
    (K.isOpen_openStarRealization v).isOpenEmbedding_subtypeVal
  let P := TopPair.ofSubset ({v₀}ᶜ : Set (TopCat.of ↥U))
  let _ : ContractibleSpace ↥U := contractibleSpace_openStarRealization K v
  have : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace ↥U)
  let A := activeComplex (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v})
  let hEqv : ↥({v₀}ᶜ : Set ↥U) ≃ₕ Realization A :=
    ((openStarPuncturedSubtypeHomeomorph K v).trans
      (puncturedOpenStarHomeomorphLinkProdReal hfin v)).toHomotopyEquiv.trans
        (ContinuousMap.HomotopyEquiv.prodContractible (Realization A) ℝ)
  exact (TauCeti.localHomologyIsoOfIsOpenEmbedding R hj v₀ (q + 1)).symm ≪≫
    asIso (P.reducedSingularHomologyδ R q) ≪≫ hEqv.reducedSingularHomologyIso R q

private lemma nonempty_realization_activeComplex_iff {α : Type*}
    {P : PreAbstractSimplicialComplex α} :
    Nonempty (Realization (activeComplex P)) ↔ P ≠ ⊥ := by
  refine ⟨fun ⟨x⟩ hbot ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨u, _⟩ := (activeComplex P).isRelLowerSet_faces.prop_of_mem (support_mem _ x)
    exact (hbot ▸ u.property : ({u.val} : Finset α) ∈ (⊥ : PreAbstractSimplicialComplex α))
  · obtain ⟨σ, hσ, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hne)
    obtain ⟨u, hu⟩ := (P.isRelLowerSet_faces hσ).1
    exact ⟨vertex (activeComplex P) ⟨u, PreAbstractSimplicialComplex.singleton_mem_of_mem hσ hu⟩⟩

private def localHomologyVertexZeroIsoOfLinkEqBot (hfin : K.faces.Finite) {v : ι}
    (hbot : PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} = ⊥) :
    TauCeti.localHomology R ({vertex K v} : Set (Realization K)) 0 ≅ R := by
  let U := K.openStarRealization v
  let v₀ : ↥U := ⟨vertex K v, by simp [U, mem_openStarRealization]⟩
  have hj : IsOpenEmbedding (Subtype.val : ↥U → Realization K) :=
    (K.isOpen_openStarRealization v).isOpenEmbedding_subtypeVal
  let P := TopPair.ofSubset ({v₀}ᶜ : Set (TopCat.of ↥U))
  have hEmptyA : IsEmpty (Realization (activeComplex
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}))) :=
    not_nonempty_iff.mp fun hne ↦ nonempty_realization_activeComplex_iff.mp hne hbot
  let eSub := (openStarPuncturedSubtypeHomeomorph K v).trans
    (puncturedOpenStarHomeomorphLinkProdReal hfin v)
  have : IsEmpty P.snd := ⟨fun z ↦ hEmptyA.false (eSub z).1⟩
  let _ : ContractibleSpace ↥U := contractibleSpace_openStarRealization K v
  have : PathConnectedSpace P.fst := inferInstanceAs (PathConnectedSpace ↥U)
  have : IsIso ((TopPair.toSSetPair.obj P).right.homology₀ε R) :=
    inferInstanceAs (IsIso (P.fst.singularHomology₀ε R))
  exact (TauCeti.localHomologyIsoOfIsOpenEmbedding R hj v₀ 0).symm ≪≫
    (asIso (P.singularHomologyπ R 0)).symm ≪≫
    asIso ((TopPair.toSSetPair.obj P).right.homology₀ε R)

private lemma isZero_localHomology_vertex_zero_of_link_ne_bot (hfin : K.faces.Finite) {v : ι}
    (hne : PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} ≠ ⊥) :
    IsZero (TauCeti.localHomology R ({vertex K v} : Set (Realization K)) 0) := by
  let U := K.openStarRealization v
  let v₀ : ↥U := ⟨vertex K v, by simp [U, mem_openStarRealization]⟩
  have hj : IsOpenEmbedding (Subtype.val : ↥U → Realization K) :=
    (K.isOpen_openStarRealization v).isOpenEmbedding_subtypeVal
  let P := TopPair.ofSubset ({v₀}ᶜ : Set (TopCat.of ↥U))
  obtain ⟨y₀⟩ := nonempty_realization_activeComplex_iff.mpr hne
  let eSub := (openStarPuncturedSubtypeHomeomorph K v).trans
    (puncturedOpenStarHomeomorphLinkProdReal hfin v)
  let _ : ContractibleSpace ↥U := contractibleSpace_openStarRealization K v
  have : PathConnectedSpace P.fst := inferInstanceAs (PathConnectedSpace ↥U)
  have : Nonempty P.snd := ⟨eSub.symm (y₀, 0)⟩
  exact (TopPair.isZero_singularHomology_zero P R).of_iso
    (TauCeti.localHomologyIsoOfIsOpenEmbedding R hj v₀ 0).symm

/-- If `Realization K` is a `0`-dimensional local homology manifold over `R ≠ 0`, every vertex
link of `K` is void (`⊥`). -/
theorem link_singleton_eq_bot_of_isLocalHomologyManifoldAt_zero {R : C} (hR : ¬ IsZero R)
    (hfin : K.faces.Finite)
    (hK : ∀ x : Realization K, IsLocalHomologyManifoldAt R 0 (Realization K) x) (v : ι) :
    PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} = ⊥ := by
  by_contra hne
  exact hR ((isZero_localHomology_vertex_zero_of_link_ne_bot R hfin hne).of_iso
    (hK (vertex K v)).1.some.symm)

/-- If `Realization K` is an `(m + 1)`-dimensional local homology manifold over `R ≠ 0`, every
vertex link of `K` is nonvoid (`≠ ⊥`). -/
theorem link_singleton_ne_bot_of_isLocalHomologyManifoldAt_succ {R : C} (hR : ¬ IsZero R)
    {m : ℕ} (hfin : K.faces.Finite)
    (hK : ∀ x : Realization K, IsLocalHomologyManifoldAt R (m + 1) (Realization K) x)
    (v : ι) : PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} ≠ ⊥ := by
  intro hbot
  exact hR (((hK (vertex K v)).2 0 (Nat.zero_ne_add_one m)).of_iso
    (localHomologyVertexZeroIsoOfLinkEqBot R hfin hbot).symm)

/-- If `Realization K` satisfies `IsLocalHomologyManifoldAt R (m + 1)` everywhere, then every
point of `Realization (link K {v}).activeComplex` satisfies `IsLocalHomologyManifoldAt R m`. -/
theorem isLocalHomologyManifoldAt_link_singleton_of_succ {R : C} {m : ℕ} (hfin : K.faces.Finite)
    (hK : ∀ x : Realization K, IsLocalHomologyManifoldAt R (m + 1) (Realization K) x)
    (v : ι) (y : Realization (activeComplex
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}))) :
    IsLocalHomologyManifoldAt R m _ y := by
  have hOpenPunc : IsOpen (K.openStarRealization v \ {vertex K v}) :=
    (K.isOpen_openStarRealization v).sdiff isClosed_singleton
  have hj : IsOpenEmbedding ((Subtype.val : ↥(K.openStarRealization v \ {vertex K v}) →
      Realization K) ∘ (puncturedOpenStarHomeomorphLinkProdReal hfin v).symm) :=
    hOpenPunc.isOpenEmbedding_subtypeVal.comp
      (puncturedOpenStarHomeomorphLinkProdReal hfin v).symm.isOpenEmbedding
  exact (isLocalHomologyManifoldAt_prod_real_iff R m y).mp
    ((PaperLib.Topology.IsOpenEmbedding.isLocalHomologyManifoldAt_iff hj (y, (0 : ℝ))).mpr
      (hK _))

/-- Reduced singular homology isomorphism between `Realization (link K {v}).activeComplex` and
`TopCat.sphere m` when `Realization K` satisfies `IsLocalHomologyManifoldAt R (m + 1)`. -/
def reducedSingularHomologyVertexLinkIsoSphere {R : C} {m : ℕ} (hfin : K.faces.Finite)
    (hK : ∀ x : Realization K, IsLocalHomologyManifoldAt R (m + 1) (Realization K) x)
    (v : ι) (q : ℕ) :
    (TauCeti.reducedSingularHomologyFunctor R q).obj (TopCat.of (Realization (activeComplex
        (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v})))) ≅
      (TauCeti.reducedSingularHomologyFunctor R q).obj (TopCat.sphere.{w} m) := by
  by_cases hqm : q = m
  · subst hqm
    exact (localHomologyVertexSuccIsoReducedLink R hfin v q).symm ≪≫
      (hK (vertex K v)).1.some ≪≫ (TauCeti.reducedSingularHomologyTopCatSphereIso R q).symm
  · exact (((hK (vertex K v)).2 (q + 1) (Nat.add_right_cancel_iff.ne.mpr hqm)).of_iso
      (localHomologyVertexSuccIsoReducedLink R hfin v q).symm).iso
      (TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne R hqm)

private def singularHomologyIsoOfReducedIso {X Y : TopCat.{w}} [Nonempty X] [Nonempty Y]
    (redIso : ∀ q : ℕ, (TauCeti.reducedSingularHomologyFunctor R q).obj X ≅
      (TauCeti.reducedSingularHomologyFunctor R q).obj Y) :
    (q : ℕ) → ((AlgebraicTopology.singularHomologyFunctor C q).obj R).obj X ≅
      ((AlgebraicTopology.singularHomologyFunctor C q).obj R).obj Y
  | 0 =>
    TauCeti.singularHomology₀SplitIso R (Classical.arbitrary X) ≪≫
      biprod.mapIso (redIso 0) (Iso.refl R) ≪≫
      (TauCeti.singularHomology₀SplitIso R (Classical.arbitrary Y)).symm
  | q + 1 =>
    ((TauCeti.reducedSingularHomologySuccIso R q).app X).symm ≪≫ redIso (q + 1) ≪≫
      (TauCeti.reducedSingularHomologySuccIso R q).app Y

/-- Ordinary singular homology isomorphism between `Realization (link K {v}).activeComplex` and
`TopCat.sphere m` when `Realization K` satisfies `IsLocalHomologyManifoldAt R (m + 1)` and
`link K {v} ≠ ⊥` (automatic when `¬ IsZero R`). -/
def singularHomologyVertexLinkIsoSphere {R : C} {m : ℕ} (hfin : K.faces.Finite)
    (hK : ∀ x : Realization K, IsLocalHomologyManifoldAt R (m + 1) (Realization K) x)
    {v : ι} (hne : PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} ≠ ⊥)
    (q : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C q).obj R).obj (TopCat.of (Realization
        (activeComplex
          (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v})))) ≅
      ((AlgebraicTopology.singularHomologyFunctor C q).obj R).obj (TopCat.sphere.{w} m) :=
  let _ : Nonempty (TopCat.of (Realization (activeComplex
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v})))) :=
    nonempty_realization_activeComplex_iff.mpr hne
  singularHomologyIsoOfReducedIso R (reducedSingularHomologyVertexLinkIsoSphere hfin hK v) q

end VertexLinkHomology

/-! ### 3. Galewski--Stern face-link homology theorem -/

section GalewskiStern

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]

private def activeComplexCongr {α : Type*} {P₁ P₂ : PreAbstractSimplicialComplex α}
    (h : P₁ = P₂) : Realization (activeComplex P₁) ≃ₜ Realization (activeComplex P₂) :=
  h ▸ Homeomorph.refl _

private lemma lift_erase_mem_activeComplex {ι : Type w} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {σ : Finset ι} {v : ι} (hσ : σ ∈ K) (hv : v ∈ σ)
    (hne : (σ.erase v).Nonempty) :
    let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
    ∃ τ' : Finset {u : ι // ({u} : Finset ι) ∈ L},
      τ' ∈ activeComplex L ∧ τ'.card = (σ.erase v).card ∧
        (PreAbstractSimplicialComplex.link (activeComplex L).toPreAbstractSimplicialComplex
          τ').map (Function.Embedding.subtype fun u : ι ↦ ({u} : Finset ι) ∈ L) =
          PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ := by
  classical
  intro L
  have hτL : σ.erase v ∈ L := PreAbstractSimplicialComplex.mem_link_nonempty.mpr
    ⟨hne, Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ), by
      rwa [Finset.union_singleton, Finset.insert_erase hv]⟩
  let p : ι → Prop := fun u ↦ ({u} : Finset ι) ∈ L
  let τ' : Finset {u : ι // p u} := (σ.erase v).subtype p
  have himg : τ'.image Subtype.val = σ.erase v := by
    ext u
    simp only [τ', Finset.mem_image, Finset.mem_subtype, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, hau⟩ ↦ hau ▸ ha,
      fun hu ↦ ⟨u, PreAbstractSimplicialComplex.singleton_mem_of_mem hτL hu, hu, rfl⟩⟩
  have hmap : τ'.map (Function.Embedding.subtype p) = σ.erase v :=
    (Finset.map_eq_image (Function.Embedding.subtype p) τ').trans himg
  refine ⟨τ', ?_, by rw [← Finset.card_map (Function.Embedding.subtype p), hmap], ?_⟩
  · rw [mem_activeComplex_iff]
    exact hmap.symm ▸ hτL
  · change (PreAbstractSimplicialComplex.link
        (activeComplex L).toPreAbstractSimplicialComplex τ').map Subtype.val =
      PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ
    rw [PreAbstractSimplicialComplex.map_link Subtype.val
        Subtype.val_injective,
      map_val_activeComplex, himg,
      PreAbstractSimplicialComplex.link_link
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v σ)),
      Finset.singleton_union, Finset.insert_erase hv]

/-- **Purity from local homology**: if `K` has finitely many faces and `Realization K` satisfies
`IsLocalHomologyManifoldAt R d` at every point for some `R` with `¬ IsZero R`, then `K` is pure of
dimension `d`. -/
theorem isPure_of_isLocalHomologyManifoldAt {R : C} (hR : ¬ IsZero R) {d : ℕ} :
    ∀ {ι : Type w} {K : AbstractSimplicialComplex ι}, K.faces.Finite →
      (∀ x : Realization K, IsLocalHomologyManifoldAt R d (Realization K) x) →
      K.toPreAbstractSimplicialComplex.IsPure d := by
  induction d with
  | zero =>
    intro ι K hfin hK
    classical
    refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    have hbot := link_singleton_eq_bot_of_isLocalHomologyManifoldAt_zero hR hfin hK v
    have herase : σ.erase v = ∅ := by
      by_contra hne
      have hmem : σ.erase v ∈ PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex
          {v} := PreAbstractSimplicialComplex.mem_link_nonempty.mpr
        ⟨Finset.ne_empty_iff_nonempty.mp hne,
          Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ), by
            rwa [Finset.union_singleton, Finset.insert_erase hv]⟩
      rw [hbot] at hmem
      exact hmem
    have hσeq : σ = {v} := by rw [← Finset.insert_erase hv, herase, Finset.insert_empty]
    exact ⟨{v}, hσeq ▸ hσ, hσeq.le, Finset.card_singleton v⟩
  | succ m ih =>
    intro ι K hfin hK
    classical
    refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
    have hLne : L ≠ ⊥ := link_singleton_ne_bot_of_isLocalHomologyManifoldAt_succ hR hfin hK v
    have hLpure : L.IsPure m := by
      rw [← map_val_activeComplex L,
        PreAbstractSimplicialComplex.isPure_map_iff Subtype.val Subtype.val_injective]
      exact ih (finite_faces_activeComplex (hfin.subset PreAbstractSimplicialComplex.link_le))
        (isLocalHomologyManifoldAt_link_singleton_of_succ hfin hK v)
    obtain ⟨τ, hτ, hsub, hcard⟩ : ∃ τ ∈ L, σ.erase v ⊆ τ ∧ τ.card = m + 1 := by
      rcases (σ.erase v).eq_empty_or_nonempty with hempty | hne
      · obtain ⟨ρ, hρ, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hLne)
        obtain ⟨τ, hτ, -, hcard⟩ := hLpure.exists_coface hρ
        exact ⟨τ, hτ, by simp [hempty], hcard⟩
      · exact hLpure.exists_coface (PreAbstractSimplicialComplex.mem_link_nonempty.mpr
          ⟨hne, Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ), by
            rwa [Finset.union_singleton, Finset.insert_erase hv]⟩)
    obtain ⟨-, hdis, hface⟩ := PreAbstractSimplicialComplex.mem_link_nonempty.mp hτ
    refine ⟨insert v τ, by rwa [Finset.union_singleton] at hface, ?_, ?_⟩
    · rw [← Finset.insert_erase hv]
      exact Finset.insert_subset_insert v hsub
    · rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_right.mp hdis), hcard]

/-- Under `IsLocalHomologyManifoldAt R d` (`¬ IsZero R`) on a finite-face complex `K`, every face
has cardinality at most `d + 1`. -/
theorem card_le_of_isLocalHomologyManifoldAt {R : C} (hR : ¬ IsZero R) {d : ℕ} {ι : Type w}
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (hK : ∀ x : Realization K, IsLocalHomologyManifoldAt R d (Realization K) x) :
    ∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ d + 1 :=
  fun _ hσ ↦ (isPure_of_isLocalHomologyManifoldAt hR hfin hK).card_le hσ

/-- Under `IsLocalHomologyManifoldAt R d` (`¬ IsZero R`) on a finite-face complex `K`, the link of
every face `σ ∈ K` with `σ.card = n + 1` and `n < d` is nonvoid (`≠ ⊥`). -/
theorem link_ne_bot_of_isLocalHomologyManifoldAt {R : C} (hR : ¬ IsZero R) {d n : ℕ}
    {ι : Type w} [DecidableEq ι] {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (hK : ∀ x : Realization K, IsLocalHomologyManifoldAt R d (Realization K) x)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card = n + 1) (hn : n < d) :
    PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ ≠ ⊥ :=
  fun hbot ↦ by
    have := ((isPure_of_isLocalHomologyManifoldAt hR hfin hK).link_eq_bot_iff hσ).mp hbot
    omega

/-- Inductive propagation of `IsLocalHomologyManifoldAt R` to the link of any proper face `σ ∈ K`
(`σ.card = n + 1`, `n < d`). -/
theorem isLocalHomologyManifoldAt_link_of_lt {R : C} {n : ℕ} :
    ∀ {d : ℕ} {ι : Type w} [DecidableEq ι] {K : AbstractSimplicialComplex ι},
      K.faces.Finite →
      (∀ x : Realization K, IsLocalHomologyManifoldAt R d (Realization K) x) →
      ∀ {σ : Finset ι}, σ ∈ K → σ.card = n + 1 → n < d →
      ∀ y : Realization (activeComplex
        (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ)),
        IsLocalHomologyManifoldAt R (d - n - 1) _ y := by
  induction n with
  | zero =>
    rintro (_ | m) ι _ K hfin hK σ _ hcard hn y
    · exact absurd hn (Nat.not_lt_zero 0)
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      simpa using isLocalHomologyManifoldAt_link_singleton_of_succ hfin hK v y
  | succ n ih =>
    rintro (_ | m) ι _ K hfin hK σ hσ hcard hn y
    · exact absurd hn (Nat.not_lt_zero _)
    · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
      have hne : (σ.erase v).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, hcard]; omega)
      obtain ⟨τ', hτ', hτ'c, hmap⟩ := lift_erase_mem_activeComplex hσ hv hne
      let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
      let eHomeo := (activeComplexMapRealizationHomeomorph
          (PreAbstractSimplicialComplex.link (activeComplex L).toPreAbstractSimplicialComplex τ')
          (Function.Embedding.subtype _)).trans (activeComplexCongr hmap)
      have hih := ih
        (finite_faces_activeComplex (hfin.subset PreAbstractSimplicialComplex.link_le))
        (isLocalHomologyManifoldAt_link_singleton_of_succ hfin hK v)
        hτ' (by rw [hτ'c, Finset.card_erase_of_mem hv, hcard]; omega) (by omega) (eHomeo.symm y)
      rw [show m - n - 1 = m + 1 - (n + 1) - 1 by omega] at hih
      simpa [eHomeo.apply_symm_apply] using
        (PaperLib.Homeomorph.isLocalHomologyManifoldAt_iff eHomeo (eHomeo.symm y)).mp hih

/-- **Galewski--Stern reduced link homology isomorphism**: if `K` has finitely many faces and
`Realization K` satisfies `IsLocalHomologyManifoldAt R d` everywhere, then for every `σ ∈ K` with
`σ.card = n + 1` and `n < d`, the reduced singular homology of
`Realization (link K σ).activeComplex` with coefficients in `R` is isomorphic in every degree `q`
to that of `TopCat.sphere (d - n - 1)`. -/
def reducedSingularHomologyLinkIsoSphere {R : C} {n : ℕ} :
    ∀ {d : ℕ} {ι : Type w} [DecidableEq ι] {K : AbstractSimplicialComplex ι},
      K.faces.Finite →
      (∀ x : Realization K, IsLocalHomologyManifoldAt R d (Realization K) x) →
      ∀ {σ : Finset ι}, σ ∈ K → σ.card = n + 1 → n < d → ∀ (q : ℕ),
      (TauCeti.reducedSingularHomologyFunctor R q).obj (TopCat.of (Realization (activeComplex
        (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ)))) ≅
        (TauCeti.reducedSingularHomologyFunctor R q).obj (TopCat.sphere.{w} (d - n - 1)) := by
  induction n with
  | zero =>
    rintro (_ | m) ι _ K hfin hK σ _ hcard hn q
    · exact absurd hn (Nat.not_lt_zero 0)
    · let v := (Finset.card_eq_one.mp hcard).choose
      have hv : σ = {v} := (Finset.card_eq_one.mp hcard).choose_spec
      exact eqToIso (by rw [hv]) ≪≫ reducedSingularHomologyVertexLinkIsoSphere hfin hK v q ≪≫
        eqToIso (by simp)
  | succ n ih =>
    rintro (_ | m) ι _ K hfin hK σ hσ hcard hn q
    · exact absurd hn (Nat.not_lt_zero _)
    · let v := (K.isRelLowerSet_faces hσ).1.choose
      have hv : v ∈ σ := (K.isRelLowerSet_faces hσ).1.choose_spec
      have hne : (σ.erase v).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, hcard]; omega)
      let hl := lift_erase_mem_activeComplex hσ hv hne
      let τ' := hl.choose
      have hτ' : τ' ∈ _ := hl.choose_spec.1
      have hτ'c : τ'.card = n + 1 := by
        rw [hl.choose_spec.2.1, Finset.card_erase_of_mem hv, hcard]; omega
      let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
      let eHomeo := (activeComplexMapRealizationHomeomorph
          (PreAbstractSimplicialComplex.link (activeComplex L).toPreAbstractSimplicialComplex τ')
          (Function.Embedding.subtype _)).trans (activeComplexCongr hl.choose_spec.2.2)
      exact eHomeo.symm.toHomotopyEquiv.reducedSingularHomologyIso R q ≪≫
        ih (finite_faces_activeComplex (hfin.subset PreAbstractSimplicialComplex.link_le))
          (isLocalHomologyManifoldAt_link_singleton_of_succ hfin hK v)
          hτ' hτ'c (by omega) q ≪≫
        eqToIso (by congr 2; omega)

/-- **Galewski--Stern ordinary link homology isomorphism**: under `IsLocalHomologyManifoldAt R d`
(`¬ IsZero R`) on a finite-face complex `K`, for every `σ ∈ K` with `σ.card = n + 1` and `n < d`,
the ordinary singular homology of `Realization (link K σ).activeComplex` with coefficients in `R`
is isomorphic in every degree `q` to that of `TopCat.sphere (d - n - 1)`. -/
def singularHomologyLinkIsoSphere {R : C} (hR : ¬ IsZero R) {n d : ℕ} {ι : Type w}
    [DecidableEq ι] {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (hK : ∀ x : Realization K, IsLocalHomologyManifoldAt R d (Realization K) x)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card = n + 1) (hn : n < d) (q : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C q).obj R).obj (TopCat.of (Realization
        (activeComplex
          (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ)))) ≅
      ((AlgebraicTopology.singularHomologyFunctor C q).obj R).obj
        (TopCat.sphere.{w} (d - n - 1)) :=
  let _ : Nonempty (TopCat.of (Realization (activeComplex
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ)))) :=
    nonempty_realization_activeComplex_iff.mpr
      (link_ne_bot_of_isLocalHomologyManifoldAt hR hfin hK hσ hcard hn)
  singularHomologyIsoOfReducedIso R (reducedSingularHomologyLinkIsoSphere hfin hK hσ hcard hn) q

/-! #### Specialization to triangulated topological manifolds -/

/-- Any finite simplicial complex `K` whose realization is homeomorphic to a topological
`d`-manifold without boundary is pure of dimension `d`. -/
theorem isPure_of_homeomorph_chartedSpace {d : ℕ} {ι : Type w} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (e : Realization K ≃ₜ M) :
    K.toPreAbstractSimplicialComplex.IsPure d :=
  isPure_of_isLocalHomologyManifoldAt not_isZero_ulift_int.{w} hfin
    (isLocalHomologyManifoldAt_realization_of_homeomorph_chartedSpace
      (ModuleCat.of ℤ (ULift.{w} ℤ)) e)

/-- **Galewski--Stern reduced link homology theorem for triangulated topological manifolds**: for
any finite triangulation `e : Realization K ≃ₜ M` of a topological `d`-manifold `M` without
boundary, any face `σ ∈ K` with `σ.card = n + 1` and `n < d`, and any abelian coefficient object
`R`, the reduced singular homology of `Realization (link K σ).activeComplex` is isomorphic to that
of `TopCat.sphere (d - n - 1)` in every degree `q`. -/
def reducedSingularHomologyLinkIsoSphereOfChartedSpace (R : C) {d n : ℕ} {ι : Type w}
    [DecidableEq ι] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) (e : Realization K ≃ₜ M)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card = n + 1) (hn : n < d) (q : ℕ) :
    (TauCeti.reducedSingularHomologyFunctor R q).obj (TopCat.of (Realization (activeComplex
        (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ)))) ≅
      (TauCeti.reducedSingularHomologyFunctor R q).obj (TopCat.sphere.{w} (d - n - 1)) :=
  reducedSingularHomologyLinkIsoSphere hfin
    (isLocalHomologyManifoldAt_realization_of_homeomorph_chartedSpace R e) hσ hcard hn q

/-- **Galewski--Stern ordinary link homology theorem for triangulated topological manifolds**: for
any finite triangulation `e : Realization K ≃ₜ M` of a topological `d`-manifold `M` without
boundary, any face `σ ∈ K` with `σ.card = n + 1` and `n < d`, and any abelian coefficient object
`R`, the ordinary singular homology of `Realization (link K σ).activeComplex` is isomorphic to that
of `TopCat.sphere (d - n - 1)` in every degree `q`. -/
def singularHomologyLinkIsoSphereOfChartedSpace (R : C) {d n : ℕ} {ι : Type w} [DecidableEq ι]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) (e : Realization K ≃ₜ M)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card = n + 1) (hn : n < d) (q : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C q).obj R).obj (TopCat.of (Realization
        (activeComplex
          (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ)))) ≅
      ((AlgebraicTopology.singularHomologyFunctor C q).obj R).obj
        (TopCat.sphere.{w} (d - n - 1)) := by
  have hne : PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ ≠ ⊥ :=
    fun hbot ↦ by
      have := ((isPure_of_homeomorph_chartedSpace (d := d) hfin e).link_eq_bot_iff hσ).mp hbot
      omega
  let _ : Nonempty (TopCat.of (Realization (activeComplex
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ)))) :=
    nonempty_realization_activeComplex_iff.mpr hne
  exact singularHomologyIsoOfReducedIso R
    (reducedSingularHomologyLinkIsoSphereOfChartedSpace R hfin e hσ hcard hn) q

/-- **Exact combinatorial link Euler characteristic on triangulated topological manifolds**: for
every finite triangulation `e : Realization K ≃ₜ M` of a topological `d`-manifold `M` without
boundary and every face `σ ∈ K` with `σ.card = n + 1`,
`(link K σ).eulerChar = 1 - (-1) ^ (d + n)`. -/
theorem eulerChar_link_of_homeomorph_chartedSpace {d n : ℕ} {ι : Type w} [DecidableEq ι]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) (e : Realization K ≃ₜ M)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card = n + 1) :
    (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ).eulerChar =
      1 - (-1 : ℤ) ^ (d + n) := by
  have hpure := isPure_of_homeomorph_chartedSpace (d := d) hfin e
  have hle : n ≤ d := by have := hpure.card_le hσ; omega
  rcases lt_or_eq_of_le hle with hn | rfl
  · let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ
    let A := activeComplex L
    have hfinA : A.faces.Finite :=
      finite_faces_activeComplex (hfin.subset PreAbstractSimplicialComplex.link_le)
    have : Finite (TauCeti.SetLike.Face A) := hfinA
    let 𝔽 := ULift.{w} ℚ
    let M𝔽 := ModuleCat.of 𝔽 𝔽
    have hfinSupp (a : ℕ) (b : ℤ) : (Function.support fun q : ℕ ↦ if q = a then b else 0).Finite :=
      (Set.finite_singleton a).subset fun q hq ↦ by_contra fun hqa ↦ hq (ite_eq_right hqa)
    rw [← eulerChar_activeComplex L,
      ← eulerChar_realization_eq_eulerChar A,
      TauCeti.eulerChar_eq_finsum_finrank_singularHomology (Realization A) 𝔽]
    have hterm (q : ℕ) : (-1 : ℤ) ^ q * ↑(finrank 𝔽
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} 𝔽) q).obj M𝔽).obj
          (TopCat.of (Realization A)))) =
        (if q = d - n - 1 then (-1 : ℤ) ^ (d - n - 1) else 0) + (if q = 0 then 1 else 0) := by
      rw [(singularHomologyLinkIsoSphereOfChartedSpace M𝔽 (d := d) hfin e hσ hcard hn
          q).toLinearEquiv.finrank_eq,
        ModuleCat.finrank_singularHomology_sphere M𝔽 (d - n - 1) q,
        show finrank 𝔽 M𝔽 = 1 from Module.finrank_self 𝔽]
      by_cases h1 : q = d - n - 1 <;> by_cases h2 : q = 0
      · subst h2; rw [← h1]; norm_num
      · subst h1; simp [h2]
      · subst h2; simp [h1]
      · simp [h1, h2]
    rw [finsum_congr hterm, finsum_add_distrib (hfinSupp (d - n - 1) _) (hfinSupp 0 1),
      finsum_eq_single _ (d - n - 1) fun q hq ↦ ite_eq_right hq,
      finsum_eq_single _ 0 fun q hq ↦ ite_eq_right hq]
    simp only [↓reduceIte]
    rw [show d + n = (d - n - 1) + 2 * n + 1 by omega, pow_add, pow_add, pow_mul]
    norm_num
    ring
  · have hbot : PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ = ⊥ :=
      (hpure.link_eq_bot_iff hσ).mpr hcard
    rw [hbot, PreAbstractSimplicialComplex.eulerChar_bot, show n + n = 2 * n by omega, pow_mul]
    norm_num

/-! #### Specialization to triangulated homology manifolds -/

/-- Any finite simplicial complex `K` whose realization is homeomorphic to a homology `d`-manifold
`M` is pure of dimension `d`. -/
theorem isPure_of_homeomorph_isHomologyManifold {d : ℕ} {ι M : Type w} [TopologicalSpace M]
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) (e : Realization K ≃ₜ M)
    (hM : TopologicalSpace.IsHomologyManifold d M) :
    K.toPreAbstractSimplicialComplex.IsPure d :=
  isPure_of_isLocalHomologyManifoldAt not_isZero_ulift_int.{w} hfin
    (fun x ↦ isLocalHomologyManifoldAt_ulift_int_iff.mpr
      (((PaperLib.Homeomorph.isHomologyManifold_iff e).mpr hM).2.2.2 x))

/-- **Reduced integral link homology on triangulated homology manifolds**: for a finite
triangulation `e : Realization K ≃ₜ M` of a homology `d`-manifold `M` and `σ ∈ K` with
`σ.card = n + 1` (`n < d`), the reduced integral singular homology of
`Realization (link K σ).activeComplex` is isomorphic to that of `TopCat.sphere (d - n - 1)`. -/
def reducedSingularHomologyLinkIsoSphereOfIsHomologyManifold {d n : ℕ} {ι M : Type w}
    [DecidableEq ι] [TopologicalSpace M] {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (e : Realization K ≃ₜ M) (hM : TopologicalSpace.IsHomologyManifold d M) {σ : Finset ι}
    (hσ : σ ∈ K) (hcard : σ.card = n + 1) (hn : n < d) (q : ℕ) :
    (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) q).obj
        (TopCat.of (Realization (activeComplex
          (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ)))) ≅
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) q).obj
        (TopCat.sphere.{w} (d - n - 1)) :=
  reducedSingularHomologyLinkIsoSphere hfin
    (fun x ↦ isLocalHomologyManifoldAt_ulift_int_iff.mpr
      (((PaperLib.Homeomorph.isHomologyManifold_iff e).mpr hM).2.2.2 x)) hσ hcard hn q

/-- **Ordinary integral link homology on triangulated homology manifolds**: for a finite
triangulation `e : Realization K ≃ₜ M` of a homology `d`-manifold `M` and `σ ∈ K` with
`σ.card = n + 1` (`n < d`), the ordinary integral singular homology of
`Realization (link K σ).activeComplex` is isomorphic to that of `TopCat.sphere (d - n - 1)`. -/
def singularHomologyLinkIsoSphereOfIsHomologyManifold {d n : ℕ} {ι M : Type w} [DecidableEq ι]
    [TopologicalSpace M] {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (e : Realization K ≃ₜ M) (hM : TopologicalSpace.IsHomologyManifold d M) {σ : Finset ι}
    (hσ : σ ∈ K) (hcard : σ.card = n + 1) (hn : n < d) (q : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} ℤ) q).obj
        (ModuleCat.of ℤ (ULift.{w} ℤ))).obj
        (TopCat.of (Realization (activeComplex
          (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ)))) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} ℤ) q).obj
        (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.sphere.{w} (d - n - 1)) :=
  singularHomologyLinkIsoSphere not_isZero_ulift_int hfin
    (fun x ↦ isLocalHomologyManifoldAt_ulift_int_iff.mpr
      (((PaperLib.Homeomorph.isHomologyManifold_iff e).mpr hM).2.2.2 x)) hσ hcard hn q

end GalewskiStern

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Every `(n + 1)`-vertex face `σ` of `standardSuccSimplexBoundary d` has combinatorial link Euler
characteristic `1 - (-1) ^ (d + n)`, recovered from its homeomorphism with the charted `d`-sphere.
-/
theorem eulerChar_link_standardSuccSimplexBoundary (d n : ℕ) {σ : Finset (Fin (d + 2))}
    (hσ : σ ∈ standardSuccSimplexBoundary d) (hcard : σ.card = n + 1) :
    (PreAbstractSimplicialComplex.link
      (standardSuccSimplexBoundary d).toPreAbstractSimplicialComplex σ).eulerChar =
      1 - (-1 : ℤ) ^ (d + n) := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact eulerChar_link_of_homeomorph_chartedSpace (d := d) (Set.toFinite _)
    (realizationStandardSuccSimplexBoundaryHomeomorphSphere d) hσ hcard

/-- Non-vacuity `[Nontrivial]` witness: the tetrahedral `2`-sphere `standardSuccSimplexBoundary 2`
on `Fin 4` is a nontrivial triangulated topological `2`-manifold satisfying purity and the exact
link Euler formula `1 - (-1) ^ (2 + n)` on all faces. -/
private theorem exists_nontrivial_triangulatedManifold_link_witness :
    ∃ (ι : Type) (_ : DecidableEq ι) (_ : Nontrivial ι) (K : AbstractSimplicialComplex ι)
      (M : Type) (_ : TopologicalSpace M) (_ : Nontrivial M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M) (_ : Realization K ≃ₜ M),
      K.faces.Finite ∧ K.toPreAbstractSimplicialComplex.IsPure 2 ∧
        ∀ (n : ℕ) (σ : Finset ι), σ ∈ K → σ.card = n + 1 →
          (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex σ).eulerChar =
            1 - (-1 : ℤ) ^ (2 + n) := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e := realizationStandardSuccSimplexBoundaryHomeomorphSphere 2
  have : Nontrivial (Realization (standardSuccSimplexBoundary 2)) :=
    ⟨⟨vertex _ 0, vertex _ 1, fun h ↦ by simpa using vertex_injective _ h⟩⟩
  have : Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := e.symm.nontrivial
  exact ⟨Fin 4, inferInstance, inferInstance, standardSuccSimplexBoundary 2,
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, inferInstance, inferInstance, inferInstance, e,
    Set.toFinite _, isPure_of_homeomorph_chartedSpace (d := 2) (Set.toFinite _) e,
    fun n _ hσ hc ↦ eulerChar_link_of_homeomorph_chartedSpace (d := 2) (Set.toFinite _) e hσ hc⟩

/-- Non-triangulability of a closed `d`-simplex (`1 ≤ d`) as a manifold without boundary: for
`1 ≤ d`, the realization of `(⊤ : AbstractSimplicialComplex (Fin (d + 1)))` is not homeomorphic to
any topological `d`-manifold without boundary, since its vertex links have Euler characteristic `1`
rather than `1 - (-1) ^ d`. -/
theorem not_exists_homeomorph_chartedSpace_top_fin_succ {d : ℕ} (hd : 1 ≤ d) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] :
    IsEmpty (Realization (⊤ : AbstractSimplicialComplex (Fin (d + 1))) ≃ₜ M) := by
  refine ⟨fun e ↦ ?_⟩
  let K : AbstractSimplicialComplex (Fin (d + 1)) := ⊤
  have h0 : ({(0 : Fin (d + 1))} : Finset (Fin (d + 1))) ∈ K := K.singleton_mem 0
  have hchi := eulerChar_link_of_homeomorph_chartedSpace (d := d) (Set.toFinite _) e h0
    (Finset.card_singleton (0 : Fin (d + 1)))
  have hlink : PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {0} =
      PreAbstractSimplicialComplex.simplex (Finset.univ.erase 0) := by
    refine SetLike.ext fun τ ↦ ?_
    rw [PreAbstractSimplicialComplex.mem_link_nonempty, PreAbstractSimplicialComplex.mem_simplex,
      Finset.disjoint_singleton_right]
    refine ⟨fun ⟨hne, hnot, _⟩ ↦ ⟨hne, fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hx0 ↦ hnot (hx0 ▸ hx), Finset.mem_univ x⟩⟩, fun ⟨hne, hsub⟩ ↦ ⟨hne,
      fun h0τ ↦ (Finset.mem_erase.mp (hsub h0τ)).1 rfl,
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (hne.mono Finset.subset_union_left)⟩⟩
  have hne : (Finset.univ.erase (0 : Fin (d + 1))).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)
  rw [hlink, PreAbstractSimplicialComplex.eulerChar_simplex hne, add_zero] at hchi
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [pow_mul] at hchi; norm_num at hchi
  · rw [pow_add, pow_mul] at hchi; norm_num at hchi

/-- Non-tautology `[Nontrivial]` witness: on `Fin 3`, the filled triangle `⊤` is pure of dimension
`2` with nontrivial realization, yet cannot triangulate any closed topological `2`-manifold. -/
private theorem exists_nontrivial_not_homeomorph_chartedSpace_witness :
    ∃ (ι : Type) (_ : Nontrivial ι) (K : AbstractSimplicialComplex ι),
      Nontrivial (Realization K) ∧ K.faces.Finite ∧ K.toPreAbstractSimplicialComplex.IsPure 2 ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M],
          IsEmpty (Realization K ≃ₜ M) :=
  ⟨Fin 3, inferInstance, ⊤,
    ⟨⟨vertex _ 0, vertex _ 1, fun h ↦ by simpa using vertex_injective _ h⟩⟩,
    Set.toFinite _,
    PreAbstractSimplicialComplex.isPure_iff.mpr fun σ _ ↦
      ⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty,
        Finset.subset_univ σ, by simp⟩,
    fun M _ _ ↦ not_exists_homeomorph_chartedSpace_top_fin_succ (by decide) M⟩

end Witnesses

end PaperLib.AbstractSimplicialComplex

end TriangulatedManifoldLinks
