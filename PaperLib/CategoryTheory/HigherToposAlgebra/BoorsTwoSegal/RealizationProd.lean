module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationNorm
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite

import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Realization
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.OrderedCoupling.Existence
import TauCeti.Data.Finsupp.OrderedCoupling.Uniqueness
import TauCeti.Topology.Category.TopCat.Monoidal
import TauCeti.Topology.Homeomorph.Sigma

/-!
# Product Realization and Finite Pullbacks

This module proves:

1. **Product with a Standard Simplex (`SSet.toTopProdStdSimplexHomeo`)**:
   `|X ⊗ Δ[q]| ≃ₜ |X| × StdSimplex ℝ (Fin (q + 1))` for every simplicial set `X`.
2. **Pullbacks (`SSet.toTop_pullback_bijective`, `SSet.toTopPullbackHomeoOfFinite`)**:
   geometric realization induces a continuous bijection on all pullbacks, which is a homeomorphism
   for finite simplicial sets with Hausdorff realizations.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  Convexity Topology
open CategoryTheory.Limits hiding prodComparison prodComparison_natural

universe u

namespace SSet

/-! ### 1. Product Realization `|X ⊗ Δ[q]| ≃ₜ |X| × Δ^q` -/

section ProductRealization

private lemma prodComparison_toTop_toTopObjMk' {X Y : SSet.{u}} {n : ℕ} (z : (X ⊗ Y) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    prodComparison toTop X Y (toTopObjMk z w) = (toTopObjMk z.1 w, toTopObjMk z.2 w) := by
  rw [TopCat.prodComparison_apply, toTop_map_toTopObjMk, toTop_map_toTopObjMk,
    Functor.Monoidal.fst_app_apply, Functor.Monoidal.snd_app_apply]

private lemma prodComparison_toTop_map_tensorHom' {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (p : |X ⊗ Y|) :
    prodComparison toTop X' Y' (toTop.map (f ⊗ₘ g) p) =
      (toTop.map f (prodComparison toTop X Y p).1, toTop.map g (prodComparison toTop X Y p).2) := by
  rw [← ConcreteCategory.comp_apply, prodComparison_natural, ConcreteCategory.comp_apply,
    TopCat.tensor_apply]

private lemma toTopHomeo_toTopObjMk_fst' {p q n : ℕ} (z : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ⦋p⦌.toTopHomeo.{u} (toTopObjMk z.1 w) =
      (w.map (prodStdSimplex.objEquiv z)).map Prod.fst := by
  rw [stdSimplex.toTopHomeo_toTopObjMk, StdSimplex.map_map]
  exact congrArg (StdSimplex.map · w)
    (funext fun i ↦ (prodStdSimplex.objEquiv_apply_fst z i).symm)

private lemma toTopHomeo_toTopObjMk_snd' {p q n : ℕ} (z : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ⦋q⦌.toTopHomeo.{u} (toTopObjMk z.2 w) =
      (w.map (prodStdSimplex.objEquiv z)).map Prod.snd := by
  rw [stdSimplex.toTopHomeo_toTopObjMk, StdSimplex.map_map]
  exact congrArg (StdSimplex.map · w)
    (funext fun i ↦ (prodStdSimplex.objEquiv_apply_snd z i).symm)

private lemma prodComparison_toTop_stdSimplex_injective' {p q : ℕ} :
    Function.Injective (prodComparison toTop (Δ[p] : SSet.{u}) Δ[q]) := by
  intro a b hab
  obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk a
  obtain ⟨n', x', w', rfl⟩ := exists_toTopObjMk b
  rw [prodComparison_toTop_toTopObjMk', prodComparison_toTop_toTopObjMk'] at hab
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
  have h₁' := congrArg (fun t ↦ (⦋p⦌.toTopHomeo.{u} t).weights) h₁
  have h₂' := congrArg (fun t ↦ (⦋q⦌.toTopHomeo.{u} t).weights) h₂
  simp only [toTopHomeo_toTopObjMk_fst', toTopHomeo_toTopObjMk_snd', StdSimplex.weights_map]
    at h₁' h₂'
  refine prodStdSimplex.toTopObjMk_eq_of_map_eq (StdSimplex.ext ?_)
  simp only [StdSimplex.weights_map]
  exact Finsupp.eq_of_mapDomain_eq_of_isChain_support _ _
    (w.weights.mapDomain_nonneg w.nonneg) (w'.weights.mapDomain_nonneg w'.nonneg)
    (Finsupp.isChain_support_mapDomain (prodStdSimplex.objEquiv x).monotone w.weights)
    (Finsupp.isChain_support_mapDomain (prodStdSimplex.objEquiv x').monotone w'.weights) h₁' h₂'

private lemma prodComparison_toTop_stdSimplex_surjective' {p q : ℕ} :
    Function.Surjective (prodComparison toTop (Δ[p] : SSet.{u}) Δ[q]) := by
  rintro ⟨a, b⟩
  obtain ⟨v, rfl⟩ := ⦋p⦌.toTopHomeo.{u}.symm.surjective a
  obtain ⟨v', rfl⟩ := ⦋q⦌.toTopHomeo.{u}.symm.surjective b
  obtain ⟨W, hW, hc, h₁, h₂⟩ := Finsupp.exists_nonneg_isChain_mapDomain v.weights v'.weights
    v.nonneg v'.nonneg (v.total.trans v'.total.symm)
  have htot : W.sum (fun _ r ↦ r) = 1 := by
    rw [← v.total, ← h₁, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  let W' : StdSimplex ℝ (Fin (p + 1) × Fin (q + 1)) := ⟨W, hW, htot⟩
  have hσ : W.support ∈ TauCeti.AbstractSimplicialComplex.orderComplex
      (Fin (p + 1) × Fin (q + 1)) :=
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.2 ⟨W'.support_weights_nonempty, hc⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero W'.support_weights_nonempty.card_pos.ne'
  let e := (Fin.castOrderIso hr).symm.trans
    (TauCeti.AbstractSimplicialComplex.orderIsoFinOfMemOrderComplex hσ)
  let f : Fin (r + 1) →o Fin (p + 1) × Fin (q + 1) :=
    (OrderEmbedding.subtype _).toOrderHom.comp e.toOrderEmbedding.toOrderHom
  obtain ⟨u, hu⟩ := (StdSimplex.mem_range_map_iff f W').2 fun z hz ↦ by
    by_contra h
    exact hz ⟨e.symm ⟨z, Finsupp.mem_support_iff.2 h⟩, by simp [f]⟩
  refine ⟨toTopObjMk (prodStdSimplex.objEquiv.symm f) u, ?_⟩
  rw [prodComparison_toTop_toTopObjMk']
  refine Prod.ext (⦋p⦌.toTopHomeo.{u}.injective ?_) (⦋q⦌.toTopHomeo.{u}.injective ?_)
  · rw [toTopHomeo_toTopObjMk_fst', Homeomorph.apply_symm_apply,
      prodStdSimplex.objEquiv_apply_symm_apply, hu]
    exact StdSimplex.ext h₁
  · rw [toTopHomeo_toTopObjMk_snd', Homeomorph.apply_symm_apply,
      prodStdSimplex.objEquiv_apply_symm_apply, hu]
    exact StdSimplex.ext h₂

private lemma isHomeomorph_prodComparison_toTop_stdSimplex' {p q : ℕ} :
    IsHomeomorph (prodComparison toTop (Δ[p] : SSet.{u}) Δ[q]) := by
  have : T2Space ↑(|(Δ[p] : SSet.{u})| ⊗ |(Δ[q] : SSet.{u})|) :=
    inferInstanceAs (T2Space (|(Δ[p] : SSet.{u})| × |(Δ[q] : SSet.{u})|))
  exact isHomeomorph_iff_continuous_bijective.2 ⟨(prodComparison toTop _ _).hom.continuous,
    prodComparison_toTop_stdSimplex_injective', prodComparison_toTop_stdSimplex_surjective'⟩

private lemma prodComparison_toTop_injective' (X Y : SSet.{u}) :
    Function.Injective (prodComparison toTop X Y) := by
  intro a b hab
  obtain ⟨n, z, w, -, hw, rfl⟩ := exists_toTopObjMk_weights_ne_zero a
  obtain ⟨n', z', w', -, hw', rfl⟩ := exists_toTopObjMk_weights_ne_zero b
  rw [prodComparison_toTop_toTopObjMk', prodComparison_toTop_toTopObjMk'] at hab
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
  obtain ⟨k, x, π, π', -, -, hx, hx', hπ⟩ := exists_map_eq_of_toTopObjMk_eq hw hw' h₁
  obtain ⟨l, y, ρ, ρ', -, -, hy, hy', hρ⟩ := exists_map_eq_of_toTopObjMk_eq hw hw' h₂
  have key {m : ℕ} (z : (X ⊗ Y) _⦋m⦌) (v : StdSimplex ℝ (Fin (m + 1))) (θ : ⦋m⦌ ⟶ ⦋k⦌)
      (θ' : ⦋m⦌ ⟶ ⦋l⦌) (h₁ : X.map θ.op x = z.1) (h₂ : Y.map θ'.op y = z.2) :
      toTopObjMk z v = toTop.map (yonedaEquiv.symm x.val ⊗ₘ yonedaEquiv.symm y.val)
        (toTopObjMk ((stdSimplex.objEquiv.symm θ, stdSimplex.objEquiv.symm θ') :
          (Δ[k] ⊗ Δ[l] : SSet.{u}) _⦋m⦌) v) := by
    simp [h₁, h₂]
  rw [key z w π ρ hx hy, key z' w' π' ρ' hx' hy']
  refine congrArg _ (prodComparison_toTop_stdSimplex_injective' ?_)
  rw [prodComparison_toTop_toTopObjMk', prodComparison_toTop_toTopObjMk']
  exact Prod.ext (stdSimplex.toTopObjMk_objEquiv_symm_eq_iff.2 hπ)
    (stdSimplex.toTopObjMk_objEquiv_symm_eq_iff.2 hρ)

private lemma prodComparison_toTop_surjective' (X Y : SSet.{u}) :
    Function.Surjective (prodComparison toTop X Y) := by
  rintro ⟨a, b⟩
  obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk a
  obtain ⟨m, y, v, rfl⟩ := exists_toTopObjMk b
  obtain ⟨c, hc⟩ := (isHomeomorph_prodComparison_toTop_stdSimplex' (p := n) (q := m)).surjective
    (⦋n⦌.toTopHomeo.{u}.symm w, ⦋m⦌.toTopHomeo.{u}.symm v)
  refine ⟨toTop.map (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y) c, Prod.ext ?_ ?_⟩ <;>
    simp only [prodComparison_toTop_map_tensorHom', hc, toTop_map_yonedaEquiv_symm_toTopHomeo_symm]

private lemma isHomeomorph_prodComparison_toTop_stdSimplex_right (X : SSet.{u}) (q : ℕ) :
    IsHomeomorph (prodComparison toTop X (Δ[q] : SSet.{u})) := by
  let e := Equiv.ofBijective _
    ⟨prodComparison_toTop_injective' X Δ[q], prodComparison_toTop_surjective' X Δ[q]⟩
  have hA {k l : ℕ} (x : X _⦋k⦌) (y : (Δ[q] : SSet.{u}) _⦋l⦌) :
      Continuous fun v : StdSimplex ℝ (Fin (k + 1)) × StdSimplex ℝ (Fin (l + 1)) ↦
        e.symm (toTopObjMk x v.1, toTopObjMk y v.2) := by
    let e' := (isHomeomorph_prodComparison_toTop_stdSimplex'.{u} (p := k) (q := l)).homeomorph
    have h (v : StdSimplex ℝ (Fin (k + 1)) × StdSimplex ℝ (Fin (l + 1))) :
        toTop.map (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y)
          (e'.symm (⦋k⦌.toTopHomeo.{u}.symm v.1, ⦋l⦌.toTopHomeo.{u}.symm v.2)) =
          e.symm (toTopObjMk x v.1, toTopObjMk y v.2) := by
      rw [← e.symm_apply_apply (toTop.map _ _),
        show e (toTop.map _ _) = prodComparison toTop X Δ[q] (toTop.map _ _) from rfl,
        prodComparison_toTop_map_tensorHom']
      have he : prodComparison toTop (Δ[k] : SSet.{u}) Δ[l]
          (e'.symm (⦋k⦌.toTopHomeo.{u}.symm v.1, ⦋l⦌.toTopHomeo.{u}.symm v.2)) =
          (⦋k⦌.toTopHomeo.{u}.symm v.1, ⦋l⦌.toTopHomeo.{u}.symm v.2) :=
        e'.apply_symm_apply _
      simp only [he, toTop_map_yonedaEquiv_symm_toTopHomeo_symm]
    refine Continuous.congr ?_ h
    exact (toTop.map _).hom.continuous.comp (e'.symm.continuous.comp
      ((⦋k⦌.toTopHomeo.symm.continuous.comp continuous_fst).prodMk
        (⦋l⦌.toTopHomeo.symm.continuous.comp continuous_snd)))
  have hcont : Continuous e.symm := by
    refine (isQuotientMap_sigma_toTopObjMk X).continuous_lift_prod_left ?_
    refine continuous_sigma_prod fun s ↦ ?_
    refine (isQuotientMap_sigma_toTopObjMk Δ[q]).continuous_lift_prod_right ?_
    exact continuous_prod_sigma fun t ↦ hA s.simplex t.simplex
  exact (Homeomorph.mk e (prodComparison toTop X Δ[q]).hom.continuous hcont).isHomeomorph

/-- For every simplicial set `X` and `q : ℕ`, the geometric realization of `X ⊗ Δ[q]` is
homeomorphic to `|X| × StdSimplex ℝ (Fin (q + 1))`. -/
noncomputable def toTopProdStdSimplexHomeo (X : SSet.{u}) (q : ℕ) :
    |X ⊗ Δ[q]| ≃ₜ |X| × StdSimplex ℝ (Fin (q + 1)) :=
  (isHomeomorph_prodComparison_toTop_stdSimplex_right X q).homeomorph.trans
    ((Homeomorph.refl |X|).prodCongr ⦋q⦌.toTopHomeo)

@[simp]
lemma toTopProdStdSimplexHomeo_fst (X : SSet.{u}) (q : ℕ) (z : |X ⊗ Δ[q]|) :
    (toTopProdStdSimplexHomeo X q z).1 = toTop.map (fst X Δ[q]) z := by
  change (prodComparison toTop X Δ[q] z).1 = _
  rw [TopCat.prodComparison_apply]

@[simp]
lemma toTopProdStdSimplexHomeo_snd (X : SSet.{u}) (q : ℕ) (z : |X ⊗ Δ[q]|) :
    (toTopProdStdSimplexHomeo X q z).2 = ⦋q⦌.toTopHomeo (toTop.map (snd X Δ[q]) z) := by
  change ⦋q⦌.toTopHomeo (prodComparison toTop X Δ[q] z).2 = _
  rw [TopCat.prodComparison_apply]

end ProductRealization

/-! ### 2. Bijection and Homeomorphism on Realizations of Pullbacks -/

section PullbackBijection

/-- The canonical continuous map from `|pullback f g|` to the topological pullback
`{ p : |X| × |Y| // |f| p.1 = |g| p.2 }` is bijective for all morphisms `f, g` in `SSet`. -/
theorem toTop_pullback_bijective {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Function.Bijective (fun w : |pullback f g| ↦
      (⟨(toTop.map (pullback.fst f g) w, toTop.map (pullback.snd f g) w), by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, pullback.condition, Functor.map_comp,
          ConcreteCategory.comp_apply]⟩ :
        { p : |X| × |Y| // toTop.map f p.1 = toTop.map g p.2 })) := by
  let Psub : (X ⊗ Y).Subcomplex :=
    { obj := fun m ↦ { xy | f.app m xy.1 = g.app m xy.2 }
      map := fun θ xy hxy ↦ by
        change f.app _ (X.map θ xy.1) = g.app _ (Y.map θ xy.2)
        rw [NatTrans.naturality_apply f θ, NatTrans.naturality_apply g θ, hxy] }
  let homP : pullback f g ⟶ (Psub : SSet.{u}) :=
    Subcomplex.lift (lift (pullback.fst f g) (pullback.snd f g)) (by
      rintro m _ ⟨w, rfl⟩
      change f.app m ((pullback.fst f g).app m w) = g.app m ((pullback.snd f g).app m w)
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := f) (g := g)) m) w)
  have hhomP_ι : homP ≫ Psub.ι = lift (pullback.fst f g) (pullback.snd f g) :=
    Subcomplex.lift_ι _ _
  let invP : (Psub : SSet.{u}) ⟶ pullback f g :=
    pullback.lift (Psub.ι ≫ fst X Y) (Psub.ι ≫ snd X Y) (by
      ext m ⟨xy, hxy⟩
      exact hxy)
  let eP : pullback f g ≅ (Psub : SSet.{u}) :=
    { hom := homP
      inv := invP
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hhomP_ι, lift_fst,
            Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hhomP_ι, lift_snd,
            Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono Psub.ι, Category.assoc, hhomP_ι, Category.id_comp]
        ext : 1
        · rw [Category.assoc, lift_fst, pullback.lift_fst]
        · rw [Category.assoc, lift_snd, pullback.lift_snd] }
  have h1 : eP.hom ≫ Psub.ι ≫ fst X Y = pullback.fst f g := by
    rw [← Category.assoc]; exact (congrArg (· ≫ fst X Y) hhomP_ι).trans (lift_fst _ _)
  have h2 : eP.hom ≫ Psub.ι ≫ snd X Y = pullback.snd f g := by
    rw [← Category.assoc]; exact (congrArg (· ≫ snd X Y) hhomP_ι).trans (lift_snd _ _)
  have hcomp_eq : (fun w : |pullback f g| ↦
      (toTop.map (pullback.fst f g) w, toTop.map (pullback.snd f g) w)) =
      (prodComparison toTop X Y) ∘ toTop.map Psub.ι ∘ toTop.map eP.hom := by
    funext w
    dsimp only [Function.comp_apply]
    rw [TopCat.prodComparison_apply]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, Category.assoc, h1, h2]
  constructor
  · intro w₁ w₂ hw
    have hw' : (toTop.map (pullback.fst f g) w₁, toTop.map (pullback.snd f g) w₁) =
        (toTop.map (pullback.fst f g) w₂, toTop.map (pullback.snd f g) w₂) :=
      congrArg Subtype.val hw
    have h1' : toTop.map Psub.ι (toTop.map eP.hom w₁) =
        toTop.map Psub.ι (toTop.map eP.hom w₂) := by
      apply prodComparison_toTop_injective' X Y
      have ha1 := congrFun hcomp_eq w₁
      have ha2 := congrFun hcomp_eq w₂
      dsimp only [Function.comp_apply] at ha1 ha2
      exact ha1.symm.trans (hw'.trans ha2)
    have h2' := toTop_map_ι_injective Psub h1'
    have h3 := congrArg (toTop.map eP.inv) h2'
    simpa [← ConcreteCategory.comp_apply, ← Functor.map_comp] using h3
  · rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨u, hu⟩ := prodComparison_toTop_surjective' X Y (a, b)
    have hu' : (toTop.map (fst X Y) u, toTop.map (snd X Y) u) = (a, b) :=
      (TopCat.prodComparison_apply toTop X Y u).symm.trans hu
    have hua : toTop.map (fst X Y) u = a := congrArg Prod.fst hu'
    have hub : toTop.map (snd X Y) u = b := congrArg Prod.snd hu'
    have hu_mem : u ∈ Set.range (toTop.map Psub.ι) := by
      rw [mem_range_toTop_subcomplex_iff]
      rcases hnu : toTopNormalForm (X ⊗ Y) u with ⟨n, xy, ⟨w, hw⟩⟩
      have hu_eq : u = toTopObjMk xy.val w := by
        rw [← (toTopNormalForm (X ⊗ Y)).symm_apply_apply u, hnu, toTopNormalForm_symm_apply]
      have hfg : toTopObjMk (f.app (op ⦋n⦌) xy.val.1) w =
          toTopObjMk (g.app (op ⦋n⦌) xy.val.2) w := by
        rw [← toTop_map_toTopObjMk, ← toTop_map_toTopObjMk]
        have hfst : toTopObjMk xy.val.1 w = toTop.map (fst X Y) (toTopObjMk xy.val w) :=
          (toTop_map_toTopObjMk (fst X Y) xy.val w).symm
        have hsnd : toTopObjMk xy.val.2 w = toTop.map (snd X Y) (toTopObjMk xy.val w) :=
          (toTop_map_toTopObjMk (snd X Y) xy.val w).symm
        rw [hfst, hsnd, ← hu_eq, hua, hub]
        exact hab
      exact toTopObjMk_injective_of_weights_ne_zero Z hw hfg
    obtain ⟨v, hv⟩ := hu_mem
    refine ⟨toTop.map eP.inv v, Subtype.ext ?_⟩
    have hv' : toTop.map Psub.ι (toTop.map eP.hom (toTop.map eP.inv v)) = u := by
      have hid : toTop.map eP.hom (toTop.map eP.inv v) = v := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, eP.inv_hom_id,
          CategoryTheory.Functor.map_id, TopCat.id_app]
      rw [hid, hv]
    have h1' := congrFun hcomp_eq (toTop.map eP.inv v)
    simp only [Function.comp_apply, hv'] at h1'
    exact h1'.trans hu

/-- If `X` and `Y` are finite simplicial sets whose geometric realizations are Hausdorff, then
`|pullback f g|` is homeomorphic to the topological pullback `|X| ×_{|Z|} |Y|`. -/
noncomputable def toTopPullbackHomeoOfFinite {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [X.Finite] [Y.Finite] [T2Space |X|] [T2Space |Y|] :
    |pullback f g| ≃ₜ { p : |X| × |Y| // toTop.map f p.1 = toTop.map g p.2 } :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (toTop_pullback_bijective f g))
    (Continuous.subtype_mk
      ((toTop.map (pullback.fst f g)).hom.continuous.prodMk
        (toTop.map (pullback.snd f g)).hom.continuous) _)

end PullbackBijection

end SSet
