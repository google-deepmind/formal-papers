module

public import PaperLib.AlgebraicTopology.SimplicialSet.MinimalKan
public import PaperLib.CategoryTheory.HigherToposAlgebra.RealizationCW
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.Topology.Category.TopCat.MappingSpace
import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Realization
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic
import TauCeti.AlgebraicTopology.TopologicalSimplex
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.OrderedCoupling.Existence
import TauCeti.Data.Finsupp.OrderedCoupling.Uniqueness
import TauCeti.Topology.Category.TopCat.Monoidal
import TauCeti.Topology.Homeomorph.Sigma

/-!
# Finite Product and Pullback Realization of Simplicial Sets

This module proves that geometric realization `SSet.toTop` commutes with finite products and
pullbacks along finite simplicial sets, yielding explicit homeomorphisms `SSet.toTopProdHomeo`,
`SSet.toTopPullbackHomeo`, and `SSet.sfToTopFibHomeo`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  Convexity Topology
open CategoryTheory.Limits hiding prodComparison prodComparison_natural

universe u

namespace SSet

section ProductPullback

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
  have : SSet.Finite ((Δ[p] : SSet.{u}) ⊗ Δ[q]) :=
    SSet.finite_of_hasDimensionLT _ (p + q + 1) fun _ _ ↦
      Finite.of_injective (f := Subtype.val) Subtype.val_injective
  have : CompactSpace |((Δ[p] : SSet.{u}) ⊗ Δ[q])| := compactSpace_toTop_of_finite _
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

private lemma isHomeomorph_prodComparison_toTop_of_finite_right (X Y : SSet.{u}) [Y.Finite] :
    IsHomeomorph (prodComparison toTop X Y) := by
  have : CompactSpace |Y| := compactSpace_toTop_of_finite Y
  let e := Equiv.ofBijective _
    ⟨prodComparison_toTop_injective' X Y, prodComparison_toTop_surjective' X Y⟩
  have hA {k l : ℕ} (x : X _⦋k⦌) (y : Y _⦋l⦌) :
      Continuous fun v : StdSimplex ℝ (Fin (k + 1)) × StdSimplex ℝ (Fin (l + 1)) ↦
        e.symm (toTopObjMk x v.1, toTopObjMk y v.2) := by
    let e' := (isHomeomorph_prodComparison_toTop_stdSimplex'.{u} (p := k) (q := l)).homeomorph
    have h (v : StdSimplex ℝ (Fin (k + 1)) × StdSimplex ℝ (Fin (l + 1))) :
        toTop.map (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y)
          (e'.symm (⦋k⦌.toTopHomeo.{u}.symm v.1, ⦋l⦌.toTopHomeo.{u}.symm v.2)) =
          e.symm (toTopObjMk x v.1, toTopObjMk y v.2) := by
      rw [← e.symm_apply_apply (toTop.map _ _),
        show e (toTop.map _ _) = prodComparison toTop X Y (toTop.map _ _) from rfl,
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
    refine (isQuotientMap_sigma_toTopObjMk Y).continuous_lift_prod_right ?_
    exact continuous_prod_sigma fun t ↦ hA s.simplex t.simplex
  exact (Homeomorph.mk e (prodComparison toTop X Y).hom.continuous hcont).isHomeomorph

/-- Homeomorphism `|X ⊗ Y| ≃ₜ |X| × |Y|` for any simplicial set `X` and finite simplicial
set `Y`. -/
noncomputable def toTopProdHomeo (X Y : SSet.{u}) [Y.Finite] : |X ⊗ Y| ≃ₜ |X| × |Y| :=
  (isHomeomorph_prodComparison_toTop_of_finite_right X Y).homeomorph

@[simp]
lemma toTopProdHomeo_apply (X Y : SSet.{u}) [Y.Finite] (z : |X ⊗ Y|) :
    toTopProdHomeo X Y z = (toTop.map (fst X Y) z, toTop.map (snd X Y) z) :=
  TopCat.prodComparison_apply toTop X Y z

private lemma exists_toTopPullbackHomeo {E B Y : SSet.{u}} [Y.Finite] (p : E ⟶ B) (f : Y ⟶ B) :
    ∃ e : |pullback p f| ≃ₜ {z : |E| × |Y| // toTop.map p z.1 = toTop.map f z.2},
      ∀ x, (e x).val = (toTop.map (pullback.fst p f) x, toTop.map (pullback.snd p f) x) := by
  let incl : pullback p f ⟶ E ⊗ Y := lift (pullback.fst p f) (pullback.snd p f)
  have hmono : Mono incl := by
    refine ⟨fun {Z} g₁ g₂ h ↦ pullback.hom_ext ?_ ?_⟩
    · simpa [incl] using congrArg (· ≫ fst E Y) h
    · simpa [incl] using congrArg (· ≫ snd E Y) h
  have hce : Topology.IsClosedEmbedding (toTop.map incl) :=
    isClosedEmbedding_toTop_map_of_mono incl
  let ψ : |pullback p f| → |E| × |Y| := fun z ↦ (toTop.map (pullback.fst p f) z,
    toTop.map (pullback.snd p f) z)
  have hψ_eq : ψ = toTopProdHomeo E Y ∘ toTop.map incl := by
    ext z
    · change toTop.map (pullback.fst p f) z = toTop.map (fst E Y) (toTop.map incl z)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; simp [incl]
    · change toTop.map (pullback.snd p f) z = toTop.map (snd E Y) (toTop.map incl z)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; simp [incl]
  have hψ_emb : Topology.IsClosedEmbedding ψ := by
    rw [hψ_eq]
    exact (toTopProdHomeo E Y).isClosedEmbedding.comp hce
  have hmem (z : |pullback p f|) : toTop.map p (ψ z).1 = toTop.map f (ψ z).2 := by
    simp only [ψ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, pullback.condition]
  have hsurj : ∀ z : {z : |E| × |Y| // toTop.map p z.1 = toTop.map f z.2},
      ∃ x : |pullback p f|, ψ x = z.val := by
    rintro ⟨⟨e, y⟩, hpy⟩
    obtain ⟨c, hc⟩ := prodComparison_toTop_surjective' E Y (e, y)
    obtain ⟨k, z, u, -, hu, rfl⟩ := exists_toTopObjMk_weights_ne_zero c
    rw [prodComparison_toTop_toTopObjMk'] at hc
    have he : toTopObjMk z.1 u = e := congrArg Prod.fst hc
    have hy : toTopObjMk z.2 u = y := congrArg Prod.snd hc
    have hpeq : toTopObjMk (p.app (op ⦋k⦌) z.1) u = toTopObjMk (f.app (op ⦋k⦌) z.2) u := by
      rw [← toTop_map_toTopObjMk, ← toTop_map_toTopObjMk, he, hy, hpy]
    obtain ⟨r, τ, α, β, -, -, hα, hβ, hw⟩ := exists_map_eq_of_toTopObjMk_eq hu hu hpeq
    have hαβ : α = β := SimplexCategory.eq_of_stdSimplex_map_eq_of_weights_ne_zero hu hw
    have hpx : p.app (op ⦋k⦌) z.1 = f.app (op ⦋k⦌) z.2 := by
      rw [← hα, ← hβ, hαβ]
    have hpb_cond : yonedaEquiv.symm z.1 ≫ p = yonedaEquiv.symm z.2 ≫ f := by
      apply yonedaEquiv.injective
      simpa [yonedaEquiv_comp] using hpx
    let σPB : (pullback p f) _⦋k⦌ := yonedaEquiv
      (pullback.lift (yonedaEquiv.symm z.1) (yonedaEquiv.symm z.2) hpb_cond)
    refine ⟨toTopObjMk σPB u, Prod.ext ?_ ?_⟩
    · change toTop.map (pullback.fst p f) (toTopObjMk σPB u) = e
      rw [toTop_map_toTopObjMk, ← he]
      congr 1
      have := yonedaEquiv_comp
        (pullback.lift (yonedaEquiv.symm z.1) (yonedaEquiv.symm z.2) hpb_cond) (pullback.fst p f)
      simpa [σPB] using this.symm
    · change toTop.map (pullback.snd p f) (toTopObjMk σPB u) = y
      rw [toTop_map_toTopObjMk, ← hy]
      congr 1
      have := yonedaEquiv_comp
        (pullback.lift (yonedaEquiv.symm z.1) (yonedaEquiv.symm z.2) hpb_cond) (pullback.snd p f)
      simpa [σPB] using this.symm
  let φ : |pullback p f| → {z : |E| × |Y| // toTop.map p z.1 = toTop.map f z.2} :=
    fun x ↦ ⟨ψ x, hmem x⟩
  have hφ_emb : Topology.IsEmbedding φ :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff).1 hψ_emb.isEmbedding
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_emb.injective, fun z ↦ let ⟨x, hx⟩ := hsurj z; ⟨x, Subtype.ext hx⟩⟩
  refine ⟨hφ_emb.toHomeomorphOfSurjective hφ_bij.2, fun x ↦ ?_⟩
  simp [φ, ψ]

/-- **Pullback realization along finite simplicial sets**: for any `p : E ⟶ B` and `f : Y ⟶ B` with
`Y.Finite`, `|pullback p f|` is canonically homeomorphic to the topological pullback
`{z : |E| × |Y| // toTop.map p z.1 = toTop.map f z.2}`. -/
noncomputable def toTopPullbackHomeo {E B Y : SSet.{u}} [Y.Finite] (p : E ⟶ B) (f : Y ⟶ B) :
    |pullback p f| ≃ₜ {z : |E| × |Y| // toTop.map p z.1 = toTop.map f z.2} :=
  (exists_toTopPullbackHomeo p f).choose

@[simp]
lemma toTopPullbackHomeo_apply {E B Y : SSet.{u}} [Y.Finite] (p : E ⟶ B) (f : Y ⟶ B)
    (x : |pullback p f|) :
    (toTopPullbackHomeo p f x).val = (toTop.map (pullback.fst p f) x,
      toTop.map (pullback.snd p f) x) :=
  (exists_toTopPullbackHomeo p f).choose_spec x

/-- Realization commutes with simplicial fibers:
`|fiber p b| ≃ₜ (toTop.map p) ⁻¹' {toTopPoint b}`. -/
noncomputable def sfToTopFibHomeo {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌) :
    |(fiber p b : SSet.{u})| ≃ₜ ((toTop.map p) ⁻¹' {toTopPoint b} : Set |E|) := by
  let e1 : (fiber p b : SSet.{u}) ≅ pullback p (const b : Δ[0] ⟶ B) :=
    (fiber.isPullback p b).isoPullback
  let hPB := toTopPullbackHomeo p (const b : Δ[0] ⟶ B)
  have hconst : (const b : Δ[0] ⟶ B).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = b := by
    simp [const]
  let e2 : {z : |E| × |(Δ[0] : SSet.{u})| //
        toTop.map p z.1 = toTop.map (const b : Δ[0] ⟶ B) z.2} ≃ₜ
      ((toTop.map p) ⁻¹' {toTopPoint b} : Set |E|) :=
    { toFun z := ⟨z.val.1, by
        change toTop.map p z.val.1 = toTopPoint b
        rw [z.property]
        have hz2 : z.val.2 = toTopPoint (stdSimplex.obj₀Equiv.symm 0) := Subsingleton.elim _ _
        rw [hz2, toTop_map_toTopPoint, hconst]⟩
      invFun e := ⟨(e.val, toTopPoint (stdSimplex.obj₀Equiv.symm 0)), by
        rw [toTop_map_toTopPoint, hconst]
        exact e.property⟩
      left_inv z := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (TopCat.homeoOfIso (toTop.mapIso e1)).trans (hPB.trans e2)

end ProductPullback

end SSet
